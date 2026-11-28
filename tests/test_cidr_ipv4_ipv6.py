"""
Realistic IPv4 (`/0`..`/32`) and IPv6 (`/0`..`/128`) CIDR, ACL, CLI, and eBPF export tests.
"""

from __future__ import annotations

import io
import json
import random
import sys
import unittest
from contextlib import redirect_stderr, redirect_stdout
from typing import List, Tuple

from verified_ortc import (
    CIDRLookupTable,
    build_raw_trie,
    compress_dual_stack,
    compress_ipv4,
    compress_ipv6,
    lpm_lookup_trie,
    ortc_compress_bits,
    to_ebpf_lpm_entries,
    to_linux_ip_routes,
)
from verified_ortc.cli import main as cli_main


class TestCIDRIPv4IPv6(unittest.TestCase):
    def test_ipv4_bgp_scale_and_boundary_probes(self) -> None:
        rng = random.Random(2026)
        rules: List[Tuple[str, int]] = []
        seen = set()
        for _ in range(2000):
            plen = rng.choice([8, 12, 16, 18, 20, 22, 24])
            bits = "".join(rng.choice("01") for _ in range(plen))
            if bits not in seen:
                seen.add(bits)
                rules.append((bits, rng.randint(0, 5)))

        orig_trie = build_raw_trie(rules, max_width=32)
        comp_rules = ortc_compress_bits(rules, default=0, max_width=32)
        comp_trie = build_raw_trie(comp_rules, max_width=32)

        self.assertLess(len(comp_rules), len(rules))

        probes = [f"{rng.getrandbits(32):032b}" for _ in range(15000)]
        for b, _ in rules:
            probes.append(b.ljust(32, "0"))
            probes.append(b.ljust(32, "1"))

        for addr in probes:
            self.assertEqual(
                lpm_lookup_trie(orig_trie, 0, addr),
                lpm_lookup_trie(comp_trie, 0, addr),
            )

        # Idempotence & order-independence (reversed compressed rules)
        self.assertEqual(
            len(ortc_compress_bits(comp_rules, default=0, max_width=32)),
            len(comp_rules),
        )
        rev_trie = build_raw_trie(list(reversed(comp_rules)), max_width=32)
        for addr in probes[:3000]:
            self.assertEqual(
                lpm_lookup_trie(orig_trie, 0, addr),
                lpm_lookup_trie(rev_trie, 0, addr),
            )

    def test_ipv6_deep_128_and_dual_stack_lookup(self) -> None:
        v6_rules = [
            ("2001:db8::/33", "nh-core-1"),
            ("2001:db8:8000::/33", "nh-core-1"),
            ("2001:db8:0:1::/64", "BLACKHOLE"),
            ("2001:db8:0:1::1/128", "nh-vip"),
            ("2001:db8:0:1::/127", "nh-vip"),
        ]
        comp_v6 = compress_ipv6(v6_rules, default="DROP")
        # 2001:db8::/33 + 2001:db8:8000::/33 collapse into 2001:db8::/32!
        self.assertEqual(comp_v6[0], ("2001:db8::/32", "nh-core-1"))

        v4_rules = [
            ("10.0.0.0/9", "ALLOW"),
            ("10.128.0.0/9", "ALLOW"),
            ("10.1.0.0/16", "DENY"),
            ("192.168.0.0/24", "DROP"),  # redundant with default DROP!
        ]
        comp_v4 = compress_ipv4(v4_rules, default="DROP")
        self.assertEqual(comp_v4, [("10.0.0.0/8", "ALLOW"), ("10.1.0.0/16", "DENY")])

        mixed = v4_rules + v6_rules
        ds = compress_dual_stack(mixed, default_v4="DROP", default_v6="DROP")
        self.assertLess(ds.total_stats.compressed_count, ds.total_stats.original_count)

        raw_tbl = CIDRLookupTable(mixed, default_v4="DROP", default_v6="DROP")
        opt_tbl = CIDRLookupTable(ds.all_rules, default_v4="DROP", default_v6="DROP")

        test_ips = [
            "10.0.0.1",
            "10.200.5.9",
            "10.1.42.7",
            "192.168.0.55",
            "8.8.8.8",
            "2001:db8::abcd",
            "2001:db8:ffff::1",
            "2001:db8:0:1::dead",
            "2001:db8:0:1::",
            "2001:db8:0:1::1",
            "2606:4700:4700::1111",
        ]
        for ip in test_ips:
            self.assertEqual(opt_tbl.lookup(ip), raw_tbl.lookup(ip), f"Mismatch on {ip}")

    def test_cli_and_exporters(self) -> None:
        res = compress_dual_stack(
            [
                ("10.0.0.0/25", "192.0.2.1"),
                ("10.0.0.128/25", "192.0.2.1"),
                ("10.0.0.64/26", "BLACKHOLE"),
                ("2001:db8::/49", "eth0"),
                ("2001:db8:0:8000::/49", "eth0"),
            ],
            default_v4="DROP",
        )
        self.assertEqual(
            res.ipv4_rules,
            [("10.0.0.0/24", "192.0.2.1"), ("10.0.0.64/26", "BLACKHOLE")],
        )
        self.assertEqual(res.ipv6_rules, [("2001:db8::/48", "eth0")])

        ip_cmds = "\n".join(to_linux_ip_routes(res.all_rules))
        self.assertIn("ip route replace 10.0.0.0/24 via 192.0.2.1", ip_cmds)
        self.assertIn("ip route replace blackhole 10.0.0.64/26", ip_cmds)
        self.assertIn("ip -6 route replace 2001:db8::/48 dev eth0", ip_cmds)

        ebpf = to_ebpf_lpm_entries(res.all_rules)
        self.assertEqual(len(ebpf), 3)
        self.assertEqual(ebpf[0]["prefixlen"], 24)

        payload = json.dumps(
            [
                {"cidr": "172.16.0.0/17", "action": "ALLOW"},
                {"cidr": "172.16.128.0/17", "action": "ALLOW"},
            ]
        )
        out_buf = io.StringIO()
        err_buf = io.StringIO()
        orig_stdin = sys.stdin
        try:
            sys.stdin = io.StringIO(payload)
            with redirect_stdout(out_buf), redirect_stderr(err_buf):
                rc = cli_main(
                    ["-", "-f", "json", "-o", "json", "-d", "DENY", "--verify", "--stats"]
                )
        finally:
            sys.stdin = orig_stdin

        self.assertEqual(rc, 0)
        parsed = json.loads(out_buf.getvalue())
        self.assertEqual(parsed, [{"cidr": "172.16.0.0/16", "action": "ALLOW"}])
        self.assertIn("50.0% reduction", err_buf.getvalue())

    def test_zero_length_root_prefix_exporters(self) -> None:
        """Verify `/0` sibling collapse (`0.0.0.0/0` & `::/0`) in ip-route and eBPF exporters."""
        ds = compress_dual_stack(
            [
                ("0.0.0.0/1", "192.0.2.254"),
                ("128.0.0.0/1", "192.0.2.254"),
                ("::/1", "fe80::1"),
                ("8000::/1", "fe80::1"),
            ],
            default_v4="DROP",
            default_v6="DROP",
        )
        self.assertEqual(ds.ipv4_rules, [("0.0.0.0/0", "192.0.2.254")])
        self.assertEqual(ds.ipv6_rules, [("::/0", "fe80::1")])

        cmds_cidr = to_linux_ip_routes(ds.all_rules)
        self.assertEqual(
            cmds_cidr,
            [
                "ip route replace 0.0.0.0/0 via 192.0.2.254",
                "ip -6 route replace ::/0 via fe80::1",
            ],
        )
        cmds_def = to_linux_ip_routes(ds.all_rules, use_default_keyword=True)
        self.assertEqual(
            cmds_def,
            [
                "ip route replace default via 192.0.2.254",
                "ip -6 route replace default via fe80::1",
            ],
        )

        ebpf = to_ebpf_lpm_entries(ds.all_rules)
        self.assertEqual(ebpf[0]["prefixlen"], 0)
        self.assertEqual(ebpf[0]["data_hex"], "00000000")
        self.assertEqual(ebpf[1]["prefixlen"], 0)
        self.assertEqual(ebpf[1]["data_hex"], "00" * 16)


if __name__ == "__main__":
    unittest.main()
