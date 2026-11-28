"""
Exhaustive global-optimality tests for `verified_ortc`.

1. Enumerates ALL 4^7 = 16,384 distinct prefix tables of width W = 2 over 3 actions {0, 1, 2}
   (covering all 3^4 = 81 forwarding functions on 2-bit addresses) and verifies that
   `ortc_compress_bits` achieves the exact global minimum prefix count on 100% of functions.
2. Verifies width W = 1 (even against deeper W = 2 candidate tables!) and width W = 0 edge cases.
3. Verifies Cost Dichotomy empirically: changing the default action changes optimal size by at most 1.
"""

from __future__ import annotations

import itertools
import unittest
from typing import Dict, Tuple

from verified_ortc import (
    build_raw_trie,
    lpm_lookup_linear,
    lpm_lookup_trie,
    ortc_compress_bits,
)


class TestExhaustiveGlobalOptimality(unittest.TestCase):
    def test_exhaustive_w2_all_16384_tables(self) -> None:
        prefixes = ["", "0", "1", "00", "01", "10", "11"]
        addrs = ["00", "01", "10", "11"]
        default = 0
        best_size: Dict[Tuple[int, ...], int] = {}

        for assignment in itertools.product([None, 0, 1, 2], repeat=len(prefixes)):
            rules = [(p, a) for p, a in zip(prefixes, assignment) if a is not None]
            raw = build_raw_trie(rules, max_width=2)
            func = tuple(lpm_lookup_trie(raw, default, addr) for addr in addrs)
            sz = len(rules)
            if func not in best_size or sz < best_size[func]:
                best_size[func] = sz

        self.assertEqual(len(best_size), 81)

        for func, opt_sz in best_size.items():
            naive = list(zip(addrs, func))
            comp = ortc_compress_bits(naive, default=default, max_width=2)
            raw_comp = build_raw_trie(comp, max_width=2)
            comp_func = tuple(lpm_lookup_trie(raw_comp, default, addr) for addr in addrs)
            flat_func = tuple(lpm_lookup_linear(comp, default, addr) for addr in addrs)

            self.assertEqual(comp_func, func)
            self.assertEqual(flat_func, func)
            self.assertEqual(len(comp), opt_sz)
            # Idempotence
            self.assertEqual(len(ortc_compress_bits(comp, default=default, max_width=2)), opt_sz)
            # Unique emitted prefixes
            self.assertEqual(len({p for p, _ in comp}), len(comp))
            # Cost dichotomy check across root default actions {0, 1, 2, 99}
            sizes = [len(ortc_compress_bits(naive, default=d, max_width=2)) for d in (0, 1, 2, 99)]
            self.assertLessEqual(max(sizes) - min(sizes), 1)

    def test_deeper_competitors_cannot_beat_ortc(self) -> None:
        """Verify Theorem 3: a W=1 table compressed by ORTC cannot be beaten even by W=2 tables."""
        w1_rules = [("0", 1), ("1", 1)]
        comp = ortc_compress_bits(w1_rules, default=0, max_width=1)
        self.assertEqual(comp, [("", 1)])

        # Check all 16,384 candidate tables of depth <= 2 agreeing with ("0"->1, "1"->1) on 2-bit addrs
        prefixes = ["", "0", "1", "00", "01", "10", "11"]
        addrs = ["00", "01", "10", "11"]
        for assignment in itertools.product([None, 0, 1, 2], repeat=len(prefixes)):
            cand = [(p, a) for p, a in zip(prefixes, assignment) if a is not None]
            raw = build_raw_trie(cand)
            if all(lpm_lookup_trie(raw, 0, addr) == 1 for addr in addrs):
                self.assertGreaterEqual(len(cand), len(comp))

    def test_w0_and_none_action_edge_cases(self) -> None:
        self.assertEqual(ortc_compress_bits([], default="DROP", max_width=0), [])
        self.assertEqual(ortc_compress_bits([("", "DROP")], default="DROP", max_width=0), [])
        self.assertEqual(
            ortc_compress_bits([("", "ALLOW")], default="DROP", max_width=0),
            [("", "ALLOW")],
        )
        # None as a valid Hashable action value (verifies action_present flag)
        self.assertEqual(
            ortc_compress_bits([("0", None), ("1", None)], default="ALLOW", max_width=1),
            [("", None)],
        )


if __name__ == "__main__":
    unittest.main()
