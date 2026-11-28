/-
  scripts/check_axioms.lean
  =========================
  Prints the exact kernel axioms depended upon by every exported theorem in `VerifiedORTC`.
  Executed in CI via `lake env lean scripts/check_axioms.lean` to guarantee zero `sorryAx`
  and zero custom axioms.
-/
import VerifiedORTC

#print axioms VerifiedORTC.lpmFoldl_eq_lpm
#print axioms VerifiedORTC.lpm_cons
#print axioms VerifiedORTC.ortc_lpm_equiv
#print axioms VerifiedORTC.ortc_cost_dichotomy
#print axioms VerifiedORTC.ortc_globally_optimal
#print axioms VerifiedORTC.ortc_valid_width
#print axioms VerifiedORTC.ortc_le_input_length
#print axioms VerifiedORTC.ortc_idempotent_size
#print axioms VerifiedORTC.ortc_nodup_prefixes
#print axioms VerifiedORTC.ortc_order_independent
