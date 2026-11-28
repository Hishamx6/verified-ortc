"""
Live Differential Fuzzing Suite: Python `verified_ortc` vs Compiled Lean 4 `verified-ortc-oracle`.

Invokes the native executable compiled by Lake from `Main.lean` + `VerifiedORTC/` and verifies
100% rule-for-rule and semantic agreement across:
  - Corner-case tables (empty, root `/0` overrides, duplicate prefixes, deep `/128` chains)
  - 200 randomized routing tables spanning widths W in {1, 2, 4, 8, 16, 32, 128} and up to 7 actions.
"""

from __future__ import annotations

import os
import random
import subprocess
import unittest
from pathlib import Path
from typing import List, Sequence, Tuple

from verified_ortc import build_raw_trie, lpm_lookup_trie, ortc_compress_bits

REPO_ROOT = Path(__file__).resolve().parent.parent


def _find_lean_oracle() -> Path:
    candidates = [
        REPO_ROOT / ".lake" / "build" / "bin" / "verified-ortc-oracle.exe",
        REPO_ROOT / ".lake" / "build" / "bin" / "verified-ortc-oracle",
    ]
    for path in candidates:
        if path.is_file():
            return path
    raise FileNotFoundError(
        f"Compiled Lean 4 oracle not found in {candidates}. Run `lake build` first."
    )


def run_lean_oracle(
    oracle_bin: Path,
    rules: Sequence[Tuple[str, int]],
    default: int,
) -> List[Tuple[str, int]]:
    lines = [str(default)]
    for pfx, act in rules:
        p_tok = "-" if pfx == "" else pfx
        lines.append(f"{p_tok} {act}")
    payload = "\n".join(lines) + "\n"

    proc = subprocess.run(
        [os.fspath(oracle_bin)],
        input=payload,
        text=True,
        capture_output=True,
        check=True,
        timeout=30,
    )
    out: List[Tuple[str, int]] = []
    for raw_line in proc.stdout.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        p_tok, a_tok = line.split()
        out.append(("" if p_tok == "-" else p_tok, int(a_tok)))
    return out


class TestDifferentialLeanOracle(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.oracle_bin = _find_lean_oracle()

    def test_oracle_self_test(self) -> None:
        proc = subprocess.run(
            [os.fspath(self.oracle_bin), "--self-test"],
            text=True,
            capture_output=True,
            check=True,
            timeout=15,
        )
        self.assertIn("OK verified-ortc-oracle self-test passed", proc.stdout)

    def test_corner_cases_exact_match(self) -> None:
        cases: List[Tuple[int, int, List[Tuple[str, int]]]] = [
            (32, 0, []),
            (32, 0, [("", 0)]),
            (32, 0, [("", 3)]),
            (32, 0, [("0", 1), ("1", 1)]),
            (32, 0, [("0", 1), ("0", 2), ("1", 2)]),  # duplicate prefix overwrite
            (128, 0, [("0" * 127 + "0", 4), ("0" * 127 + "1", 4)]),  # /128 sibling merge
            (8, 2, [("00", 1), ("01", 3), ("10", 1), ("11", 1)]),
        ]
        for width, default, rules in cases:
            py_out = ortc_compress_bits(rules, default=default, max_width=width)
            lean_out = run_lean_oracle(self.oracle_bin, rules, default=default)
            self.assertEqual(py_out, lean_out, f"Mismatch on corner case {rules!r}")

    def test_200_random_tables_including_ipv4_and_ipv6_widths(self) -> None:
        rng = random.Random(20261128)
        widths = [1, 2, 4, 8, 16, 32, 128]

        for trial in range(200):
            width = widths[trial % len(widths)]
            num_actions = rng.randint(2, 7)
            default = rng.randint(0, num_actions - 1)
            n_rules = rng.randint(0, 80 if width <= 32 else 40)

            rules: List[Tuple[str, int]] = []
            for _ in range(n_rules):
                plen = rng.randint(0, width)
                bits = "".join(rng.choice("01") for _ in range(plen))
                rules.append((bits, rng.randint(0, num_actions - 1)))

            py_out = ortc_compress_bits(rules, default=default, max_width=width)
            lean_out = run_lean_oracle(self.oracle_bin, rules, default=default)

            # 1. Exact bit-for-bit & rule-order isomorphism between Python and Lean 4
            self.assertEqual(
                py_out,
                lean_out,
                f"Trial {trial} (W={width}) Python vs Lean mismatch",
            )

            # 2. Semantic equivalence check on random W-bit addresses
            orig_trie = build_raw_trie(rules, max_width=width)
            comp_trie = build_raw_trie(py_out, max_width=width)
            for _ in range(25):
                addr = "".join(rng.choice("01") for _ in range(width))
                self.assertEqual(
                    lpm_lookup_trie(orig_trie, default, addr),
                    lpm_lookup_trie(comp_trie, default, addr),
                )


if __name__ == "__main__":
    unittest.main()
