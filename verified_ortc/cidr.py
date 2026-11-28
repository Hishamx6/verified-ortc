"""
IPv4 & IPv6 CIDR routing table / ACL / Linux eBPF LPM_TRIE compression (`verified_ortc.cidr`).
"""

from __future__ import annotations

import ipaddress
from dataclasses import dataclass
from typing import Any, Dict, Generic, Hashable, Iterable, List, Optional, Sequence, Tuple, TypeVar

from .core import RawTrieNode, build_raw_trie, lpm_lookup_trie, ortc_compress_bits

A = TypeVar("A", bound=Hashable)


@dataclass(frozen=True, slots=True)
class CompressionStats:
    """Summary metrics before and after ORTC compression."""

    original_count: int
    compressed_count: int

    @property
    def saved_count(self) -> int:
        return self.original_count - self.compressed_count

    @property
    def reduction_ratio(self) -> float:
        if self.original_count == 0:
            return 0.0
        return 1.0 - (self.compressed_count / self.original_count)

    @property
    def reduction_percent(self) -> float:
        return self.reduction_ratio * 100.0


@dataclass(frozen=True, slots=True)
class DualStackResult(Generic[A]):
    """Compressed IPv4 and IPv6 tables with per-family statistics."""

    ipv4_rules: List[Tuple[str, A]]
    ipv6_rules: List[Tuple[str, A]]
    ipv4_stats: CompressionStats
    ipv6_stats: CompressionStats

    @property
    def all_rules(self) -> List[Tuple[str, A]]:
        return self.ipv4_rules + self.ipv6_rules

    @property
    def total_stats(self) -> CompressionStats:
        return CompressionStats(
            original_count=self.ipv4_stats.original_count + self.ipv6_stats.original_count,
            compressed_count=self.ipv4_stats.compressed_count + self.ipv6_stats.compressed_count,
        )


def cidr_to_bits(cidr: str, *, strict: bool = True) -> Tuple[int, str]:
    """Convert an IPv4 or IPv6 CIDR string (e.g. `'10.1.0.0/16'`, `'2001:db8::/32'`) to `(version, bits)`."""
    net = ipaddress.ip_network(cidr.strip(), strict=strict)
    if isinstance(net, ipaddress.IPv4Network):
        bits = f"{int(net.network_address):032b}"[: net.prefixlen]
        return 4, bits
    bits = f"{int(net.network_address):0128b}"[: net.prefixlen]
    return 6, bits


def bits_to_cidr(version: int, bits: str) -> str:
    """Convert `(version, prefix_bits)` back to canonical IPv4 or RFC 5952 IPv6 CIDR notation."""
    if version == 4:
        if len(bits) > 32:
            raise ValueError(f"IPv4 prefix bit-length {len(bits)} exceeds 32")
        val = int(bits.ljust(32, "0"), 2) if bits else 0
        return f"{ipaddress.IPv4Address(val)}/{len(bits)}"
    if version == 6:
        if len(bits) > 128:
            raise ValueError(f"IPv6 prefix bit-length {len(bits)} exceeds 128")
        val = int(bits.ljust(128, "0"), 2) if bits else 0
        return f"{ipaddress.IPv6Address(val)}/{len(bits)}"
    raise ValueError(f"Unsupported IP version {version!r}; expected 4 or 6")


def ip_to_bits(ip: str) -> Tuple[int, str]:
    """Convert a single IPv4 or IPv6 host address into `(version, full_bitstring)`."""
    addr = ipaddress.ip_address(ip.strip())
    if isinstance(addr, ipaddress.IPv4Address):
        return 4, f"{int(addr):032b}"
    return 6, f"{int(addr):0128b}"


def compress_ipv4(
    rules: Iterable[Tuple[str, A]],
    default: A,
    *,
    strict: bool = True,
) -> List[Tuple[str, A]]:
    """Compress an IPv4 CIDR table (`W = 32`) to the globally minimal prefix set."""
    bit_rules: List[Tuple[str, A]] = []
    for cidr, act in rules:
        ver, bits = cidr_to_bits(cidr, strict=strict)
        if ver != 4:
            raise ValueError(f"Expected IPv4 CIDR prefix, got IPv{ver}: {cidr!r}")
        bit_rules.append((bits, act))
    comp_bits = ortc_compress_bits(bit_rules, default, max_width=32)
    return [(bits_to_cidr(4, b), act) for b, act in comp_bits]


def compress_ipv6(
    rules: Iterable[Tuple[str, A]],
    default: A,
    *,
    strict: bool = True,
) -> List[Tuple[str, A]]:
    """Compress an IPv6 CIDR table (`W = 128`) to the globally minimal prefix set."""
    bit_rules: List[Tuple[str, A]] = []
    for cidr, act in rules:
        ver, bits = cidr_to_bits(cidr, strict=strict)
        if ver != 6:
            raise ValueError(f"Expected IPv6 CIDR prefix, got IPv{ver}: {cidr!r}")
        bit_rules.append((bits, act))
    comp_bits = ortc_compress_bits(bit_rules, default, max_width=128)
    return [(bits_to_cidr(6, b), act) for b, act in comp_bits]


def compress_dual_stack(
    rules: Iterable[Tuple[str, A]],
    default_v4: A,
    default_v6: Optional[A] = None,
    *,
    strict: bool = True,
) -> DualStackResult[A]:
    """Partition and optimally compress a mixed IPv4 + IPv6 CIDR routing/ACL table."""
    eff_default_v6: A = default_v4 if default_v6 is None else default_v6
    v4_bits: List[Tuple[str, A]] = []
    v6_bits: List[Tuple[str, A]] = []

    for cidr, act in rules:
        ver, bits = cidr_to_bits(cidr, strict=strict)
        if ver == 4:
            v4_bits.append((bits, act))
        else:
            v6_bits.append((bits, act))

    comp_v4_bits = ortc_compress_bits(v4_bits, default_v4, max_width=32) if v4_bits else []
    comp_v6_bits = ortc_compress_bits(v6_bits, eff_default_v6, max_width=128) if v6_bits else []

    comp_v4 = [(bits_to_cidr(4, b), act) for b, act in comp_v4_bits]
    comp_v6 = [(bits_to_cidr(6, b), act) for b, act in comp_v6_bits]

    return DualStackResult(
        ipv4_rules=comp_v4,
        ipv6_rules=comp_v6,
        ipv4_stats=CompressionStats(len(v4_bits), len(comp_v4)),
        ipv6_stats=CompressionStats(len(v6_bits), len(comp_v6)),
    )


class CIDRLookupTable(Generic[A]):
    """Fast O(W) dual-stack Longest-Prefix Match table for IPv4 & IPv6 addresses."""

    def __init__(
        self,
        rules: Iterable[Tuple[str, A]],
        default_v4: A,
        default_v6: Optional[A] = None,
        *,
        strict: bool = True,
    ) -> None:
        self.default_v4: A = default_v4
        self.default_v6: A = default_v4 if default_v6 is None else default_v6
        v4_bits: List[Tuple[str, A]] = []
        v6_bits: List[Tuple[str, A]] = []
        for cidr, act in rules:
            ver, bits = cidr_to_bits(cidr, strict=strict)
            if ver == 4:
                v4_bits.append((bits, act))
            else:
                v6_bits.append((bits, act))
        self._trie_v4: RawTrieNode[A] = build_raw_trie(v4_bits, max_width=32)
        self._trie_v6: RawTrieNode[A] = build_raw_trie(v6_bits, max_width=128)

    def lookup(self, ip: str) -> A:
        """Return the LPM action for an IPv4 or IPv6 address string."""
        ver, bits = ip_to_bits(ip)
        if ver == 4:
            return lpm_lookup_trie(self._trie_v4, self.default_v4, bits)
        return lpm_lookup_trie(self._trie_v6, self.default_v6, bits)


def to_linux_ip_routes(
    rules: Sequence[Tuple[str, str]],
    *,
    use_default_keyword: bool = False,
) -> List[str]:
    """Render compressed `(cidr, action)` rules as `ip route replace` / `ip -6 route replace` commands.

    If `use_default_keyword=True`, `/0` prefixes (`0.0.0.0/0` and `::/0`) are rendered using
    iproute2's `default` keyword instead of explicit `/0` CIDR notation (both are accepted by
    Linux `iproute2`).
    """
    special = {"blackhole", "unreachable", "prohibit", "throw"}
    drop_aliases = {"drop", "deny"}
    cmds: List[str] = []
    for cidr, action in rules:
        net = ipaddress.ip_network(cidr, strict=True)
        flag = "-6 " if net.version == 6 else ""
        dest = "default" if (use_default_keyword and net.prefixlen == 0) else net.with_prefixlen
        act_str = action.strip()
        low = act_str.lower()
        if low in special:
            cmds.append(f"ip {flag}route replace {low} {dest}")
        elif low in drop_aliases:
            cmds.append(f"ip {flag}route replace blackhole {dest}")
        elif low.startswith("via ") or low.startswith("dev "):
            cmds.append(f"ip {flag}route replace {dest} {act_str}")
        else:
            # Check if action parses as an IP next-hop; otherwise treat as interface name
            try:
                ipaddress.ip_address(act_str)
                cmds.append(f"ip {flag}route replace {dest} via {act_str}")
            except ValueError:
                cmds.append(f"ip {flag}route replace {dest} dev {act_str}")
    return cmds


def to_ebpf_lpm_entries(rules: Sequence[Tuple[str, Any]]) -> List[Dict[str, Any]]:
    """Serialize compressed CIDR rules as Linux `BPF_MAP_TYPE_LPM_TRIE` key/value descriptors.

    By Corollary 4 & 5 (`ortc_nodup_prefixes` and `ortc_order_independent` in `Optimality.lean`),
    keys are guaranteed duplicate-free and map insertion order cannot affect LPM semantics.
    """
    entries: List[Dict[str, Any]] = []
    for cidr, action in rules:
        net = ipaddress.ip_network(cidr, strict=True)
        raw_bytes = net.network_address.packed
        entries.append(
            {
                "family": f"IPv{net.version}",
                "cidr": net.with_prefixlen,
                "prefixlen": net.prefixlen,
                "data_hex": raw_bytes.hex(),
                "action": action,
            }
        )
    return entries
