"""
Command-line interface (`verified-ortc` / `python -m verified_ortc`).

Supports compressing IPv4/IPv6 CIDR routing & ACL tables from text, CSV, or JSON,
exporting to text, JSON, Linux `ip route`, or eBPF `BPF_MAP_TYPE_LPM_TRIE` descriptors,
with optional post-compression boundary verification (`--verify`) and TCAM stats (`--stats`).
"""

from __future__ import annotations

import argparse
import csv
import ipaddress
import json
import sys
from typing import List, Optional, Sequence, Tuple

from .cidr import (
    CIDRLookupTable,
    compress_dual_stack,
    to_ebpf_lpm_entries,
    to_linux_ip_routes,
)


def _parse_input_rules(raw_text: str, fmt: str) -> List[Tuple[str, str]]:
    if fmt == "json":
        data = json.loads(raw_text)
        if not isinstance(data, list):
            raise ValueError("JSON input must be a list of {'cidr': ..., 'action': ...} objects")
        rules: List[Tuple[str, str]] = []
        for item in data:
            if isinstance(item, (list, tuple)) and len(item) == 2:
                rules.append((str(item[0]), str(item[1])))
            elif isinstance(item, dict):
                cidr = item.get("cidr") or item.get("prefix")
                if cidr is None or "action" not in item:
                    raise ValueError(f"Invalid JSON rule entry: {item!r}")
                rules.append((str(cidr), str(item["action"])))
            else:
                raise ValueError(f"Unsupported JSON rule item: {item!r}")
        return rules

    if fmt == "csv":
        reader = csv.reader(raw_text.splitlines())
        rules = []
        for row in reader:
            if not row or row[0].strip().startswith("#"):
                continue
            if len(row) < 2:
                raise ValueError(f"Malformed CSV row: {row!r}")
            if row[0].strip().lower() in ("cidr", "prefix") and not rules:
                continue
            rules.append((row[0].strip(), row[1].strip()))
        return rules

    # Default whitespace-separated `<cidr> <action>`
    rules = []
    for line in raw_text.splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split(maxsplit=1)
        if len(parts) != 2:
            raise ValueError(f"Expected '<cidr> <action>', got: {line!r}")
        rules.append((parts[0], parts[1]))
    return rules


def _verify_boundary_equivalence(
    orig_rules: Sequence[Tuple[str, str]],
    comp_rules: Sequence[Tuple[str, str]],
    default_v4: str,
    default_v6: str,
    *,
    strict: bool,
) -> int:
    """Defense-in-depth boundary probe verifier across every input & output CIDR block."""
    orig_tbl = CIDRLookupTable(orig_rules, default_v4, default_v6, strict=strict)
    comp_tbl = CIDRLookupTable(comp_rules, default_v4, default_v6, strict=True)

    probe_ips = ["0.0.0.0", "255.255.255.255", "::", "ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff"]
    for cidr, _ in list(orig_rules) + list(comp_rules):
        net = ipaddress.ip_network(cidr, strict=False)
        first = int(net.network_address)
        last = int(net.broadcast_address)
        max_ip = (1 << 32) - 1 if net.version == 4 else (1 << 128) - 1
        cls = ipaddress.IPv4Address if net.version == 4 else ipaddress.IPv6Address
        probe_ips.append(str(cls(first)))
        probe_ips.append(str(cls(last)))
        if first > 0:
            probe_ips.append(str(cls(first - 1)))
        if last < max_ip:
            probe_ips.append(str(cls(last + 1)))

    for ip in probe_ips:
        a_orig = orig_tbl.lookup(ip)
        a_comp = comp_tbl.lookup(ip)
        if a_orig != a_comp:
            raise AssertionError(
                f"Verification failure on {ip}: original={a_orig!r} != compressed={a_comp!r}"
            )
    return len(probe_ips)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="verified-ortc",
        description="Formally verified (Lean 4) optimal IPv4/IPv6 CIDR & LPM table compressor.",
    )
    parser.add_argument("input", nargs="?", default="-", help="Input file path or '-' for stdin")
    parser.add_argument("-f", "--input-format", choices=["text", "csv", "json"], default="text")
    parser.add_argument(
        "-o",
        "--output-format",
        choices=["text", "json", "ip-route", "ebpf"],
        default="text",
    )
    parser.add_argument("-d", "--default", default="DROP", help="Default IPv4/IPv6 fallback action")
    parser.add_argument("--default-v6", default=None, help="Optional distinct IPv6 fallback action")
    parser.add_argument(
        "--non-strict",
        action="store_true",
        help="Mask host bits on non-canonical CIDR inputs instead of raising an error",
    )
    parser.add_argument(
        "--default-keyword",
        action="store_true",
        help="Emit 'default' instead of 0.0.0.0/0 or ::/0 when --output-format=ip-route",
    )
    parser.add_argument("--verify", action="store_true", help="Run boundary LPM equivalence check")
    parser.add_argument("--stats", action="store_true", help="Print compression metrics to stderr")
    args = parser.parse_args(argv)

    if args.input == "-":
        raw_text = sys.stdin.read()
    else:
        with open(args.input, "r", encoding="utf-8") as fh:
            raw_text = fh.read()

    strict = not args.non_strict
    default_v6 = args.default if args.default_v6 is None else args.default_v6
    rules = _parse_input_rules(raw_text, args.input_format)
    result = compress_dual_stack(rules, args.default, default_v6, strict=strict)

    probes_checked = 0
    if args.verify:
        probes_checked = _verify_boundary_equivalence(
            rules, result.all_rules, args.default, default_v6, strict=strict
        )

    if args.output_format == "json":
        payload = [{"cidr": c, "action": a} for c, a in result.all_rules]
        sys.stdout.write(json.dumps(payload, indent=2) + "\n")
    elif args.output_format == "ip-route":
        for cmd in to_linux_ip_routes(
            result.all_rules, use_default_keyword=args.default_keyword
        ):
            sys.stdout.write(cmd + "\n")
    elif args.output_format == "ebpf":
        sys.stdout.write(json.dumps(to_ebpf_lpm_entries(result.all_rules), indent=2) + "\n")
    else:
        for cidr, act in result.all_rules:
            sys.stdout.write(f"{cidr}\t{act}\n")

    if args.stats:
        st = result.total_stats
        verify_msg = f", verified {probes_checked} boundary probes" if args.verify else ""
        sys.stderr.write(
            f"[verified-ortc] {st.original_count} -> {st.compressed_count} prefixes "
            f"({st.reduction_percent:.1f}% reduction{verify_msg})\n"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
