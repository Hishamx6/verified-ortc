"""
verified_ortc
=============
Production IPv4/IPv6 CIDR & Longest-Prefix Match (LPM) table compressor backed by
a complete machine-checked proof of semantic equivalence and global optimality in Pure Lean 4.

Algorithm credit:
  Richard P. Draves, Christopher King, Srinivasan Venkatachary, and Brian N. Zill,
  "Constructing Optimal IP Routing Tables", IEEE INFOCOM '99 (MSR-TR-98-59, 1998).
"""

from .cidr import (
    CIDRLookupTable,
    CompressionStats,
    DualStackResult,
    bits_to_cidr,
    cidr_to_bits,
    compress_dual_stack,
    compress_ipv4,
    compress_ipv6,
    ip_to_bits,
    to_ebpf_lpm_entries,
    to_linux_ip_routes,
)
from .core import (
    RawTrieNode,
    build_raw_trie,
    lpm_lookup_linear,
    lpm_lookup_trie,
    ortc_compress_bits,
)

__all__ = [
    "CIDRLookupTable",
    "CompressionStats",
    "DualStackResult",
    "RawTrieNode",
    "bits_to_cidr",
    "build_raw_trie",
    "cidr_to_bits",
    "compress_dual_stack",
    "compress_ipv4",
    "compress_ipv6",
    "ip_to_bits",
    "lpm_lookup_linear",
    "lpm_lookup_trie",
    "ortc_compress_bits",
    "to_ebpf_lpm_entries",
    "to_linux_ip_routes",
]
