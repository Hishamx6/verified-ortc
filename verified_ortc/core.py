"""
Core generic binary-prefix ORTC engine (`verified_ortc.core`).

Implements the exact three-pass Optimal Routing Table Constructor formalized in
`VerifiedORTC/{Spec,Trie,ORTC,Optimality}.lean`:
  - Iterative (explicit-stack) execution: safe for arbitrary prefix bit-widths (IPv6 /128 and beyond)
    with zero recursion-depth limits.
  - Supports arbitrary `Hashable` action values without requiring `<` ordering.
  - Uses the exact same deterministic order-preserving intersection/union and head choice as
    `VerifiedORTC/ORTC.lean`, producing rule-for-rule identical output to the Lean 4 oracle.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Generic, Hashable, Iterable, List, Optional, Sequence, Tuple, TypeVar

A = TypeVar("A", bound=Hashable)


@dataclass(slots=True)
class RawTrieNode(Generic[A]):
    """Binary prefix trie node storing an optional action and 0/1 child pointers."""

    action_present: bool = False
    action: Optional[A] = None
    left: Optional[RawTrieNode[A]] = None
    right: Optional[RawTrieNode[A]] = None


@dataclass(slots=True)
class _NormNode(Generic[A]):
    """Full binary tree node produced by Pass 1 and annotated in Pass 2."""

    is_leaf: bool
    leaf_action: Optional[A] = None
    left: Optional[_NormNode[A]] = None
    right: Optional[_NormNode[A]] = None
    opt_set: Tuple[A, ...] = ()


def validate_bit_prefix(bits: str, max_width: Optional[int] = None) -> None:
    """Validate that `bits` consists solely of `'0'`/`'1'` and has length `<= max_width`."""
    for ch in bits:
        if ch not in ("0", "1"):
            raise ValueError(f"Invalid binary prefix character {ch!r} in {bits!r}")
    if max_width is not None and len(bits) > max_width:
        raise ValueError(
            f"Prefix {bits!r} has length {len(bits)}, exceeding max_width={max_width}"
        )


def build_raw_trie(
    rules: Iterable[Tuple[str, A]],
    *,
    max_width: Optional[int] = None,
) -> RawTrieNode[A]:
    """Build a binary prefix trie (last-rule-wins on identical prefix `bits`)."""
    root: RawTrieNode[A] = RawTrieNode()
    for bits, act in rules:
        validate_bit_prefix(bits, max_width=max_width)
        cur = root
        for ch in bits:
            if ch == "0":
                if cur.left is None:
                    cur.left = RawTrieNode()
                cur = cur.left
            else:
                if cur.right is None:
                    cur.right = RawTrieNode()
                cur = cur.right
        cur.action_present = True
        cur.action = act
    return root


def lpm_lookup_trie(root: RawTrieNode[A], default: A, addr_bits: str) -> A:
    """Longest-Prefix Match lookup on a `RawTrieNode` in O(|addr_bits|) time."""
    cur: Optional[RawTrieNode[A]] = root
    best: A = cur.action if cur.action_present else default  # type: ignore[assignment]
    for ch in addr_bits:
        if ch == "0":
            cur = cur.left
        elif ch == "1":
            cur = cur.right
        else:
            raise ValueError(f"Invalid bit character {ch!r} in address {addr_bits!r}")
        if cur is None:
            break
        if cur.action_present:
            best = cur.action  # type: ignore[assignment]
    return best


def lpm_lookup_linear(
    rules: Sequence[Tuple[str, A]],
    default: A,
    addr_bits: str,
) -> A:
    """Reference flat-list LPM lookup matching `VerifiedORTC.Spec.lpmFoldl` directly."""
    best_len = 0
    best_act = default
    for pfx, act in rules:
        if addr_bits.startswith(pfx) and best_len <= len(pfx):
            best_len = len(pfx)
            best_act = act
    return best_act


def _inter_preserving(xs: Tuple[A, ...], ys: Tuple[A, ...]) -> Tuple[A, ...]:
    ys_set = set(ys)
    return tuple(x for x in xs if x in ys_set)


def _union_preserving(xs: Tuple[A, ...], ys: Tuple[A, ...]) -> Tuple[A, ...]:
    xs_set = set(xs)
    return xs + tuple(y for y in ys if y not in xs_set)


def _pass1_and_pass2_iterative(raw_root: RawTrieNode[A], default: A) -> _NormNode[A]:
    """Iterative Pass 1 (Normalization) + Pass 2 (Bottom-up optimal action sets).

    Matches `VerifiedORTC.Trie.normalize` and `VerifiedORTC.ORTC.optSet` identically
    without Python call-stack recursion.
    """
    # Explicit post-order traversal stack over RawTrieNode:
    # Frame: [raw_node_or_None, inherited_action, state (0=enter, 1=combine)]
    results: List[_NormNode[A]] = []
    stack: List[Tuple[Optional[RawTrieNode[A]], A, int]] = [(raw_root, default, 0)]

    while stack:
        node, inherited, state = stack.pop()
        if node is None:
            results.append(_NormNode(is_leaf=True, leaf_action=inherited, opt_set=(inherited,)))
            continue

        cur: A = node.action if node.action_present else inherited  # type: ignore[assignment]
        if node.left is None and node.right is None:
            results.append(_NormNode(is_leaf=True, leaf_action=cur, opt_set=(cur,)))
            continue

        if state == 0:
            stack.append((node, cur, 1))
            # Push right first so left is processed first
            stack.append((node.right, cur, 0))
            stack.append((node.left, cur, 0))
        else:
            right_norm = results.pop()
            left_norm = results.pop()
            inter = _inter_preserving(left_norm.opt_set, right_norm.opt_set)
            opt = inter if inter else _union_preserving(left_norm.opt_set, right_norm.opt_set)
            results.append(
                _NormNode(
                    is_leaf=False,
                    left=left_norm,
                    right=right_norm,
                    opt_set=opt,
                )
            )

    assert len(results) == 1
    return results[0]


def _pass3_emit_iterative(norm_root: _NormNode[A], default: A) -> List[Tuple[str, A]]:
    """Iterative Pass 3 (Top-down minimal prefix emission).

    Emits rules in exact pre-order (`root`, `0`-subtree, `1`-subtree) matching `VerifiedORTC.ORTC.emit`.
    """
    out: List[Tuple[str, A]] = []
    # Pre-order stack: (norm_node, prefix_bits, inherited_action)
    stack: List[Tuple[_NormNode[A], str, A]] = [(norm_root, "", default)]

    while stack:
        u, prefix, inherited = stack.pop()
        if inherited in u.opt_set:
            cur = inherited
        else:
            cur = u.opt_set[0]
            out.append((prefix, cur))

        if not u.is_leaf:
            assert u.left is not None and u.right is not None
            # Push right first so left is popped and emitted first
            stack.append((u.right, prefix + "1", cur))
            stack.append((u.left, prefix + "0", cur))

    return out


def ortc_compress_bits(
    rules: Iterable[Tuple[str, A]],
    default: A,
    *,
    max_width: Optional[int] = None,
) -> List[Tuple[str, A]]:
    """Compress binary `(prefix_bits, action)` rules to the globally minimal prefix set via ORTC.

    Parameters
    ----------
    rules:
        Iterable of `(bitstring, action)` pairs. Identical prefixes obey last-rule-wins.
    default:
        Fallback action when no prefix matches (e.g., `0`, `"DROP"`, `"BLACKHOLE"`).
        Must be permitted as an explicit rule action in the target FIB/ACL.
    max_width:
        Optional maximum prefix bit-length (`32` for IPv4, `128` for IPv6). Raises `ValueError`
        if any input rule exceeds `max_width`.

    Returns
    -------
    List[Tuple[str, A]]
        Globally minimal list of `(prefix_bits, action)` pairs with unique prefixes and
        identical LPM semantics on all addresses of width `>= max_prefix_len`.
    """
    raw = build_raw_trie(rules, max_width=max_width)
    norm = _pass1_and_pass2_iterative(raw, default)
    return _pass3_emit_iterative(norm, default)
