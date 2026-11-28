# `verified-ortc` — Formally Verified Optimal CIDR / IPv4 / IPv6 Routing Table Compression

[![CI](https://github.com/Hishamx6/verified-ortc/actions/workflows/ci.yml/badge.svg)](https://github.com/Hishamx6/verified-ortc/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0_(Pure,_No_Mathlib)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**`verified-ortc`** pairs a **complete, zero-`sorry`, zero-Mathlib formal proof in Pure Lean 4** (`Lean 4.36.0`) of the **Optimal Routing Table Constructor (ORTC)** algorithm with a **zero-dependency, production-ready Python IPv4/IPv6 CIDR & ACL compressor** (`verified_ortc`) validated via exhaustive brute-force enumeration and live differential fuzzing against the compiled Lean 4 binary.

---

## Honest Literature Positioning (Line-1 Disclosure)

* **The algorithm is not new:** The **Optimal Routing Table Constructor (ORTC)** was invented by **Richard P. Draves, Christopher King, Srinivasan Venkatachary, and Brian N. Zill**, first released as Microsoft Research Technical Report **MSR-TR-98-59** (November 1998) and published as *"Constructing Optimal IP Routing Tables"* in **Proceedings of IEEE INFOCOM '99** (March 1999, pp. 88–97). On real enterprise and BGP forwarding tables, ORTC typically reduces FIB/TCAM prefix counts by **30%–55%** down to the mathematical global minimum.
* **What this repository contributes:**
  1. **End-to-end mechanized proof in Pure Lean 4 (no Mathlib, zero custom axioms, zero `sorry`):** Mechanizes the three-pass ORTC pipeline over arbitrary `[DecidableEq α]` action types and proves **both** exact Longest-Prefix Match (LPM) semantic equivalence across all $W$-bit addresses ($2^{32}$ for IPv4, $2^{128}$ for IPv6) **and** sharp global optimality over **all** finite prefix tables of arbitrary depth, rule order, or duplicate prefixes — plus uniqueness of emitted prefixes and permutation invariance for unordered hardware FIBs and Linux `BPF_MAP_TYPE_LPM_TRIE` maps.
  2. **Iterative Dual-Stack IPv4/IPv6 CIDR Compressor & CLI:** Handles `/0`–`/32` IPv4 and `/0`–`/128` IPv6 prefixes in $O(W \cdot |T|)$ time using explicit stacks (no recursion depth limits on `/128` host routes), arbitrary hashable actions (`ALLOW`, `DENY`, `DROP`, `BLACKHOLE`, next-hop IPs, interfaces), Linux `ip route` batch generation, `BPF_MAP_TYPE_LPM_TRIE` JSON serialization, and optional `--verify` runtime boundary checking.

---

## Mathematical Specification & Subtle Formalization Pitfalls

### Explicit Domain Conditions

1. **Explicit Default-Route Expressibility:** As in real routers, firewalls, and eBPF LPM maps, the fallback action $d \in \mathcal{A}$ (such as `DROP` or `BLACKHOLE`) is permitted to appear as an explicit prefix rule `(p, d)` (for example, punching a `BLACKHOLE` hole inside a broader `/8` aggregate).
2. **Why Fixed Bit-Width $W$ (`ValidWidth W T`) Matters — Counterexample on $\{0, 1\}^*$:**
   Stating semantic equivalence over *all* variable-length strings $x \in \{0, 1\}^*$ is **false**: for $d = 0$ and $T = \{(\texttt{"0"}, 1), (\texttt{"1"}, 1)\}$, ORTC merges the sibling prefixes into $\{(\varepsilon, 1)\}$, which evaluates to $1$ on the empty bitstring $x = \varepsilon$ whereas $\operatorname{lpm}(T, 0, \varepsilon) = 0$. Sibling prefixes `p ++ [0]` and `p ++ [1]` partition **fixed-width $W$-bit addresses $\{0, 1\}^W$** whenever every prefix in $T$ has length $\le W$ (`ValidWidth W T`), covering IPv4 ($W = 32$), IPv6 ($W = 128$), and every $W \in \mathbb{N}$.
3. **No Finiteness Assumption on Actions (`[DecidableEq α]` Only):**
   Although textbook proofs define $f(u, h)$ by taking $\min_{h' \in \mathcal{A}} g(h')$ over a finite action alphabet $\mathcal{A}$, our Lean 4 formalization proves Cost Dichotomy constructively for **any** type `α` with `[DecidableEq α]` (finite or infinite, e.g., `Nat`, `String`, next-hop records).

### Minimal Trusted Computing Base (`VerifiedORTC/Spec.lean`)

`lpm` is defined directly on flat `(Prefix × α)` rule lists **without referencing any trie data structure**, and proven identical to a left-to-right `foldl` table scan (`lpmFoldl_eq_lpm`):

```lean
abbrev Prefix := List Bool
abbrev Addr   := List Bool
abbrev Rule (α : Type)  := Prefix × α
abbrev Table (α : Type) := List (Rule α)

def ValidWidth (W : Nat) (T : Table α) : Prop :=
  ∀ r ∈ T, r.1.length ≤ W
```

### Machine-Checked Theorems (`VerifiedORTC/`)

| Theorem / Lemma | Module | Formal Guarantee |
| :--- | :--- | :--- |
| `lpmFoldl_eq_lpm` | `VerifiedORTC/Spec.lean` | Recursive `lpm` specification equals imperative `foldl` LPM scan on all tables and addresses. |
| `lpm_cons` | `VerifiedORTC/Spec.lean` | Exact root/branch LPM decomposition `lpm T h (b :: xs) = lpm (branchRules b T) (rootAction T h) xs` regardless of rule order or duplicates. |
| `ortc_lpm_equiv` | `VerifiedORTC/Optimality.lean` | **Theorem 1 (Semantic Equivalence):** `ValidWidth W T → x.length = W → lpm (ortc T d) d x = lpm T d x`. |
| `ortc_cost_dichotomy` | `VerifiedORTC/Optimality.lean` | **Theorem 2 (Cost Dichotomy):** Characterizes exact subtree minimum cost $m(u)$ vs $m(u)+1$ across all inherited actions $h$ and competing tables $T'$ of any depth. |
| `ortc_globally_optimal` | `VerifiedORTC/Optimality.lean` | **Theorem 3 (Sharp Global Optimality):** Any finite table $T'$ (even using deeper prefixes, duplicates, or omitting `/0`) agreeing with $T$ on $\{0,1\}^W$ satisfies `(ortc T d).length ≤ T'.length`. |
| `ortc_valid_width` | `VerifiedORTC/Optimality.lean` | Emitted prefixes never exceed width $W$. |
| `ortc_le_input_length` | `VerifiedORTC/Optimality.lean` | `(ortc T d).length ≤ T.length` (strictly non-expanding). |
| `ortc_idempotent_size` | `VerifiedORTC/Optimality.lean` | `(ortc (ortc T d) d).length = (ortc T d).length` (exact size idempotence). |
| `ortc_nodup_prefixes` | `VerifiedORTC/Optimality.lean` | Emitted prefixes are pairwise distinct. |
| `ortc_order_independent` | `VerifiedORTC/Optimality.lean` | Any permutation `T_perm` of `ortc T d` preserves exact LPM lookup on all $W$-bit addresses (safe for unordered hardware TCAMs and Linux `BPF_MAP_TYPE_LPM_TRIE`). |

---

## Repository Structure

```text
verified_ortc_compression/
├── VerifiedORTC/
│   ├── Spec.lean                      # Minimal TCB: flat-list LPM semantics & root/branch decomposition
│   ├── Trie.lean                      # Pass 1: RawTrie construction, NormTree normalization & depth bounds
│   ├── ORTC.lean                      # Pass 2 & Pass 3: optSet, minCost, emit, ortc, unique-prefix proof
│   └── Optimality.lean                # Theorems 1–3 (Equivalence, Cost Dichotomy, Global Optimality) & corollaries
├── VerifiedORTC.lean                  # Root Lean 4 library export
├── Main.lean                          # Native Lean 4 CLI oracle (`verified-ortc-oracle`)
├── verified_ortc/
│   ├── core.py                        # Iterative arbitrary-width ORTC engine (isomorphic to Lean 4 model)
│   ├── cidr.py                        # IPv4 (/32), IPv6 (/128), Dual-Stack router, ip-route & eBPF exporters
│   └── cli.py                         # Production CLI (`python -m verified_ortc`)
└── tests/
    ├── test_exhaustive_optimality.py  # Brute-force check over all 16,384 W=2 tables (81 functions) + deeper competitors
    ├── test_cidr_ipv4_ipv6.py         # 2,000-prefix IPv4 BGP simulation, IPv6 /128 tests, exporters & CLI tests
    └── test_differential_lean.py      # 200+ randomized differential fuzzing trials vs compiled Lean 4 binary
```

---

## Quick Start & Verification

### 1. Build Pure Lean 4 Proofs & Native Oracle

```bash
lake build
./.lake/build/bin/verified-ortc-oracle --self-test
```

### 2. Run Exhaustive, CIDR, and Live Lean-vs-Python Differential Tests

```bash
python -m unittest discover -s tests -v
```

### 3. Python API Example (IPv4 + IPv6 Dual-Stack)

```python
from verified_ortc import compress_dual_stack, to_linux_ip_routes, to_ebpf_lpm_entries

rules = [
    ("10.0.0.0/9", "192.0.2.1"),
    ("10.128.0.0/9", "192.0.2.1"),
    ("10.1.0.0/16", "BLACKHOLE"),
    ("198.51.100.0/24", "DROP"),      # Redundant with default="DROP" -> eliminated
    ("2001:db8::/33", "fe80::1"),
    ("2001:db8:8000::/33", "fe80::1"),
]

res = compress_dual_stack(rules, default_v4="DROP", default_v6="DROP")
print(res.ipv4_rules)
# [('10.0.0.0/8', '192.0.2.1'), ('10.1.0.0/16', 'BLACKHOLE')]
print(res.ipv6_rules)
# [('2001:db8::/32', 'fe80::1')]
print(f"Saved {res.total_stats.saved_count} prefixes ({res.total_stats.reduction_percent:.1f}%)")
```

### 4. CLI Usage

```bash
python -m verified_ortc routes.txt -d DROP --verify --stats -o ip-route
python -m verified_ortc acl.json -f json -o ebpf -d DENY --verify --stats
```
