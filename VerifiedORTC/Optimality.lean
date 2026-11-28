/-
  VerifiedORTC.Optimality
  =======================
  Complete Pure Lean 4 Proofs of ORTC:
    1. Theorem 1 (`ortc_lpm_equiv`): Exact semantic preservation across all W-bit addresses.
    2. Theorem 2 (`ortc_cost_dichotomy`): Cost Dichotomy characterization `f(u, h) ∈ {m(u), m(u)+1}`.
    3. Theorem 3 (`ortc_globally_optimal`): Sharp global optimality over ALL equivalent finite tables
       (even with deeper prefixes, omitted `/0`, duplicate prefixes, or arbitrary rule order).
    4. Corollaries: Width preservation, compression bound `|ortc(T,d)| ≤ |T|`, size idempotence,
       unique emitted prefixes, and rule-order independence (for unordered FIBs / eBPF `LPM_TRIE`).
-/
import VerifiedORTC.ORTC

namespace VerifiedORTC

/-! ### Part 1: Achievability — Exact Size and Semantic Correctness of `emit` -/

/-- Exact rule count of Pass 3: `|emit u h|` equals `m(u)` if `h ∈ S(u)`, else `m(u) + 1`. -/
theorem emit_length [DecidableEq α] (u : NormTree α) (h : α) :
    (emit u h).length = targetCost u h := by
  induction u generalizing h with
  | leaf a =>
    simp only [emit, targetCost, minCost, optSet]
    by_cases hk : h ∈ [a]
    · simp [hk]
    · simp [hk]
  | node l r ihl ihr =>
    simp only [emit]
    let keep := decide (h ∈ optSet (.node l r))
    let cur := if keep then h else chooseOpt (.node l r)
    have hcur_mem : cur ∈ optSet (.node l r) := by
      dsimp [cur, keep]
      by_cases hk : h ∈ optSet (.node l r)
      · simp [hk]
      · simp [hk, chooseOpt_mem]
    have hchildren :
        (emit l cur).length + (emit r cur).length = minCost (.node l r) := by
      rw [ihl cur, ihr cur]
      simp only [optSet] at hcur_mem
      simp only [minCost, targetCost]
      by_cases hemp : (interList (optSet l) (optSet r)).isEmpty = true
      · simp only [hemp, ↓reduceIte, mem_unionList] at hcur_mem ⊢
        have hdisj := interList_isEmpty_true hemp cur
        by_cases hcl : cur ∈ optSet l
        · have hcr : cur ∉ optSet r := fun hcr => hdisj ⟨hcl, hcr⟩
          simp [hcl, hcr]; omega
        · rcases hcur_mem with hcl' | hcr
          · exact absurd hcl' hcl
          · simp [hcl, hcr]; omega
      · have hempf : (interList (optSet l) (optSet r)).isEmpty = false := by
          cases h0 : (interList (optSet l) (optSet r)).isEmpty <;> simp_all
        simp only [hempf, Bool.false_eq_true, ↓reduceIte, mem_interList] at hcur_mem ⊢
        simp [hcur_mem.1, hcur_mem.2]
    dsimp [cur, keep] at hchildren
    simp only [List.length_append, prependBit_length, targetCost]
    by_cases hk : h ∈ optSet (.node l r)
    · simp only [hk, decide_true, ↓reduceIte, List.length_nil, Nat.zero_add] at hchildren ⊢
      exact hchildren
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_singleton] at hchildren ⊢
      omega

/-- Exact semantic preservation of Pass 3 on all addresses of length `≥ u.depth`. -/
theorem emit_lpm_eq [DecidableEq α] (u : NormTree α) (h : α) (x : Addr)
    (hx : u.depth ≤ x.length) :
    lpm (emit u h) h x = evalNorm u x := by
  induction u generalizing h x with
  | leaf a =>
    simp only [emit, evalNorm, optSet]
    by_cases hk : h ∈ [a]
    · simp only [List.mem_singleton] at hk
      subst hk
      simp [lpm, longestMatch]
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, chooseOpt, optSet, List.head]
      simp [lpm, longestMatch, List.isPrefixOf]
  | node l r ihl ihr =>
    simp only [NormTree.depth] at hx
    cases x with
    | nil =>
      simp only [List.length_nil] at hx
      omega
    | cons b xs =>
      simp only [List.length_cons] at hx
      have hlx : l.depth ≤ xs.length := by omega
      have hrx : r.depth ≤ xs.length := by omega
      rw [lpm_cons]
      let keep := decide (h ∈ optSet (.node l r))
      let cur := if keep then h else chooseOpt (.node l r)
      let rootRule : Table α := if keep then [] else [([], cur)]
      have hEmitEq :
          emit (.node l r) h =
            rootRule ++ prependBit false (emit l cur) ++ prependBit true (emit r cur) := rfl
      rw [hEmitEq]
      have hRootAct :
          rootAction (rootRule ++ prependBit false (emit l cur) ++ prependBit true (emit r cur)) h = cur := by
        unfold rootAction
        rw [lastRoot_append, lastRoot_prependBit, lastRoot_append, lastRoot_prependBit]
        dsimp [rootRule, keep, cur]
        by_cases hk : h ∈ optSet (.node l r)
        · simp [hk, lastRoot]
        · simp [hk, lastRoot]
      rw [hRootAct]
      have hRootBranch : ∀ dir : Bool, branchRules dir rootRule = [] := by
        intro dir
        dsimp [rootRule, keep]
        by_cases hk : h ∈ optSet (.node l r) <;> simp [hk, branchRules]
      cases b
      · rw [branchRules_append, branchRules_append, hRootBranch false, List.nil_append,
            branchRules_prependBit_same,
            branchRules_prependBit_diff (by decide : false ≠ true), List.append_nil]
        simp only [evalNorm]
        exact ihl cur xs hlx
      · rw [branchRules_append, branchRules_append, hRootBranch true, List.nil_append,
            branchRules_prependBit_diff (by decide : true ≠ false), List.nil_append,
            branchRules_prependBit_same]
        simp only [evalNorm]
        exact ihr cur xs hrx

/-! ### Part 2: Universal Lower Bound — Cost Dichotomy Proof -/

/-- Arithmetic Cost Dichotomy bound when `T'` emits no root rule (`h' = h`). -/
private theorem targetCost_node_le_sum [DecidableEq α] (l r : NormTree α) (h : α) :
    targetCost (.node l r) h ≤ targetCost l h + targetCost r h := by
  simp only [targetCost, optSet, minCost]
  by_cases hemp : (interList (optSet l) (optSet r)).isEmpty = true
  · simp only [hemp, ↓reduceIte, mem_unionList]
    have hdisj := interList_isEmpty_true hemp h
    by_cases hl : h ∈ optSet l <;> by_cases hr : h ∈ optSet r
    · exact absurd ⟨hl, hr⟩ hdisj
    · simp [hl, hr]; omega
    · simp [hl, hr]; omega
    · simp [hl, hr]; omega
  · have hempf : (interList (optSet l) (optSet r)).isEmpty = false := by
      cases h0 : (interList (optSet l) (optSet r)).isEmpty <;> simp_all
    simp only [hempf, Bool.false_eq_true, ↓reduceIte, mem_interList]
    by_cases hl : h ∈ optSet l <;> by_cases hr : h ∈ optSet r <;> simp [hl, hr] <;> omega

/-- Arithmetic Cost Dichotomy bound when `T'` emits at least one root rule with action `h'`. -/
private theorem targetCost_node_le_succ_sum [DecidableEq α] (l r : NormTree α) (h h' : α) :
    targetCost (.node l r) h ≤ targetCost l h' + targetCost r h' + 1 := by
  have htop : targetCost (.node l r) h ≤ minCost (.node l r) + 1 := by
    simp only [targetCost]
    by_cases hk : h ∈ optSet (.node l r) <;> simp [hk]
  suffices hmin : minCost (.node l r) ≤ targetCost l h' + targetCost r h' by omega
  simp only [minCost, targetCost]
  by_cases hemp : (interList (optSet l) (optSet r)).isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hdisj := interList_isEmpty_true hemp h'
    by_cases hl : h' ∈ optSet l <;> by_cases hr : h' ∈ optSet r
    · exact absurd ⟨hl, hr⟩ hdisj
    · simp [hl, hr]; omega
    · simp [hl, hr]; omega
    · simp [hl, hr]; omega
  · have hempf : (interList (optSet l) (optSet r)).isEmpty = false := by
      cases h0 : (interList (optSet l) (optSet r)).isEmpty <;> simp_all
    simp only [hempf, Bool.false_eq_true, ↓reduceIte]
    by_cases hl : h' ∈ optSet l <;> by_cases hr : h' ∈ optSet r <;> simp [hl, hr] <;> omega

/-- Universal Cost Dichotomy Lower Bound: ANY finite prefix table `T'` (of arbitrary depth,
    with or without duplicate prefixes, in any rule order) agreeing with `u` under `h` on
    all `k`-bit addresses (`k ≥ u.depth`) has size at least `targetCost u h`. -/
theorem cost_dichotomy_lower [DecidableEq α] (u : NormTree α) (k : Nat)
    (hk : u.depth ≤ k) (h : α) (T' : Table α)
    (heq : ∀ x : Addr, x.length = k → lpm T' h x = evalNorm u x) :
    targetCost u h ≤ T'.length := by
  induction u generalizing k h T' with
  | leaf a =>
    simp only [targetCost, optSet, minCost, List.mem_singleton]
    by_cases hha : h = a
    · simp [hha]
    · simp only [hha, ↓reduceIte, Nat.zero_add]
      cases T' with
      | nil =>
        have h0 := heq (List.replicate k false) List.length_replicate
        simp only [lpm, longestMatch, evalNorm] at h0
        exact absurd h0 hha
      | cons _ _ =>
        simp only [List.length_cons]
        omega
  | node l r ihl ihr =>
    simp only [NormTree.depth] at hk
    cases k with
    | zero => omega
    | succ k' =>
      have hlk : l.depth ≤ k' := by omega
      have hrk : r.depth ≤ k' := by omega
      let T0 := branchRules false T'
      let T1 := branchRules true T'
      let h' := rootAction T' h
      have heq0 : ∀ xs : Addr, xs.length = k' → lpm T0 h' xs = evalNorm l xs := by
        intro xs hxs
        have hcons : (false :: xs).length = k' + 1 := by simp [hxs]
        have h1 := heq (false :: xs) hcons
        rw [lpm_cons] at h1
        exact h1
      have heq1 : ∀ xs : Addr, xs.length = k' → lpm T1 h' xs = evalNorm r xs := by
        intro xs hxs
        have hcons : (true :: xs).length = k' + 1 := by simp [hxs]
        have h1 := heq (true :: xs) hcons
        rw [lpm_cons] at h1
        exact h1
      have ih0 := ihl k' hlk h' T0 heq0
      have ih1 := ihr k' hrk h' T1 heq1
      dsimp only [T0, T1] at ih0 ih1
      have hsplit := table_split_length T'
      by_cases hlr : (lastRoot T').isSome = true
      · simp only [hlr, ↓reduceIte] at hsplit
        have hstep := targetCost_node_le_succ_sum l r h h'
        omega
      · have hnone : lastRoot T' = none := by
          cases h0 : lastRoot T' <;> simp_all
        have hh' : h' = h := by simp [h', rootAction, hnone]
        rw [hh'] at ih0 ih1
        simp only [hlr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsplit
        have hstep := targetCost_node_le_sum l r h
        omega

/-! ### Main Theorems (Theorems 1, 2, 3) & Production Corollaries -/

/-- **Theorem 1 (Exact Semantic Equivalence):**
    For every address bit-width `W` (e.g., `32` for IPv4, `128` for IPv6), every table `T`
    whose prefixes have length `≤ W`, every default action `d`, and every `W`-bit address `x`:
    `lpm (ortc T d) d x = lpm T d x`. -/
theorem ortc_lpm_equiv [DecidableEq α] (W : Nat) (T : Table α) (d : α)
    (hW : ValidWidth W T) (x : Addr) (hx : x.length = W) :
    lpm (ortc T d) d x = lpm T d x := by
  unfold ortc
  have hRawDepth : (buildTrie T).depth ≤ W := buildTrie_depth_le hW
  have hNormDepth : (normalize (buildTrie T) d).depth ≤ W :=
    Nat.le_trans (normalize_depth_le (buildTrie T) d) hRawDepth
  rw [emit_lpm_eq _ d x (hx ▸ hNormDepth)]
  rw [evalNorm_normalize _ d x (hx ▸ hRawDepth)]
  exact buildTrie_lookup_eq_lpm T d x

/-- **Theorem 2 (Cost Dichotomy):**
    For every normalized subtree `u`, remaining bit-width `k ≥ u.depth`, and inherited action `h`:
    1. `emit u h` achieves exact size `targetCost u h` (`m(u)` if `h ∈ S(u)`, else `m(u) + 1`)
       while preserving semantics on all `k`-bit suffixes.
    2. Every finite table `T'` (of any depth) semantically equivalent to `u` under `h` on `k`-bit
       suffixes has size at least `targetCost u h`. -/
theorem ortc_cost_dichotomy [DecidableEq α] (u : NormTree α) (k : Nat)
    (hk : u.depth ≤ k) (h : α) :
    ((emit u h).length = (if h ∈ optSet u then minCost u else minCost u + 1) ∧
      ∀ x : Addr, x.length = k → lpm (emit u h) h x = evalNorm u x) ∧
    (∀ T' : Table α,
      (∀ x : Addr, x.length = k → lpm T' h x = evalNorm u x) →
      (if h ∈ optSet u then minCost u else minCost u + 1) ≤ T'.length) := by
  refine ⟨⟨emit_length u h, ?_⟩, ?_⟩
  · intro x hx
    exact emit_lpm_eq u h x (hx ▸ hk)
  · intro T' heq
    exact cost_dichotomy_lower u k hk h T' heq

/-- **Theorem 3 (Sharp Global Optimality):**
    For every width `W`, table `T` with `ValidWidth W T`, default action `d`, and ANY finite
    table `T'` (even using deeper prefixes, omitting `/0`, containing duplicates, or reordered)
    that agrees with `T` on all `W`-bit addresses:
    `(ortc T d).length ≤ T'.length`. -/
theorem ortc_globally_optimal [DecidableEq α] (W : Nat) (T T' : Table α) (d : α)
    (hW : ValidWidth W T)
    (heq : ∀ x : Addr, x.length = W → lpm T' d x = lpm T d x) :
    (ortc T d).length ≤ T'.length := by
  unfold ortc
  let u := normalize (buildTrie T) d
  have hRawDepth : (buildTrie T).depth ≤ W := buildTrie_depth_le hW
  have huDepth : u.depth ≤ W :=
    Nat.le_trans (normalize_depth_le (buildTrie T) d) hRawDepth
  rw [emit_length u d]
  apply cost_dichotomy_lower u W huDepth d T'
  intro x hx
  rw [heq x hx, ← buildTrie_lookup_eq_lpm T d x]
  exact (evalNorm_normalize (buildTrie T) d x (hx ▸ hRawDepth)).symm

/-- **Corollary 1 (Width Preservation):**
    Every prefix emitted by `ortc T d` has length `≤ W`. -/
theorem ortc_valid_width [DecidableEq α] {W : Nat} {T : Table α} (d : α)
    (hW : ValidWidth W T) : ValidWidth W (ortc T d) := by
  unfold ortc
  apply emit_validWidth
  exact Nat.le_trans (normalize_depth_le (buildTrie T) d) (buildTrie_depth_le hW)

/-- **Corollary 2 (Non-Expansion / Compression Bound):**
    `ortc T d` never has more rules than the original table `T`. -/
theorem ortc_le_input_length [DecidableEq α] {W : Nat} {T : Table α} (d : α)
    (hW : ValidWidth W T) : (ortc T d).length ≤ T.length :=
  ortc_globally_optimal W T T d hW (fun _ _ => rfl)

/-- **Corollary 3 (Exact Size Idempotence):**
    Re-running ORTC on an already compressed table preserves its exact rule count. -/
theorem ortc_idempotent_size [DecidableEq α] {W : Nat} {T : Table α} (d : α)
    (hW : ValidWidth W T) :
    (ortc (ortc T d) d).length = (ortc T d).length := by
  have hW1 : ValidWidth W (ortc T d) := ortc_valid_width d hW
  apply Nat.le_antisymm
  · exact ortc_le_input_length d hW1
  · apply ortc_globally_optimal W T (ortc (ortc T d) d) d hW
    intro x hx
    rw [ortc_lpm_equiv W (ortc T d) d hW1 x hx]
    exact ortc_lpm_equiv W T d hW x hx

/-- **Corollary 4 (Unique Emitted Prefixes):**
    `ortc T d` never emits duplicate prefixes (valid for keyed maps like Linux `BPF_MAP_TYPE_LPM_TRIE`). -/
theorem ortc_nodup_prefixes [DecidableEq α] (T : Table α) (d : α) :
    (ortc T d).Pairwise (fun r1 r2 => r1.1 ≠ r2.1) :=
  emit_nodup_prefixes (normalize (buildTrie T) d) d

/-! ### Order-Independence of Prefix-Distinct Tables (Unordered Hardware FIB / eBPF Map Guarantee) -/

private theorem mem_eq_of_pairwise_prefix_distinct {T : Table α}
    (hpw : T.Pairwise (fun r1 r2 => r1.1 ≠ r2.1))
    {r1 r2 : Rule α} (h1 : r1 ∈ T) (h2 : r2 ∈ T) (hp : r1.1 = r2.1) :
    r1 = r2 := by
  induction T with
  | nil => cases h1
  | cons hd tl ih =>
    cases hpw with
    | cons hrel htl =>
      cases h1 with
      | head _ =>
        cases h2 with
        | head _ => rfl
        | tail _ h2tl => exact absurd hp (hrel r2 h2tl)
      | tail _ h1tl =>
        cases h2 with
        | head _ => exact absurd hp.symm (hrel r1 h1tl)
        | tail _ h2tl => exact ih htl h1tl h2tl

/-- Any two tables `T1` and `T2` containing the exact same set of rules where `T1` has
    pairwise-distinct prefixes produce identical `lpm` lookups on ALL addresses, regardless of
    insertion/iteration order. -/
theorem lpm_eq_of_perm_prefix_distinct {T1 T2 : Table α}
    (hpw : T1.Pairwise (fun r1 r2 => r1.1 ≠ r2.1))
    (hset : ∀ r, r ∈ T1 ↔ r ∈ T2)
    (d : α) (x : Addr) :
    lpm T1 d x = lpm T2 d x := by
  unfold lpm
  cases hm1 : longestMatch T1 x with
  | none =>
    cases hm2 : longestMatch T2 x with
    | none => rfl
    | some r2 =>
      have ⟨hr2T2, hpx2⟩ := longestMatch_mem hm2
      have hr2T1 : r2 ∈ T1 := (hset r2).mpr hr2T2
      obtain ⟨r1, hr1, _⟩ := longestMatch_isSome_of_mem hr2T1 hpx2
      rw [hm1] at hr1
      cases hr1
  | some r1 =>
    have ⟨hr1T1, hpx1⟩ := longestMatch_mem hm1
    have hr1T2 : r1 ∈ T2 := (hset r1).mp hr1T1
    obtain ⟨r2, hm2, hlen12⟩ := longestMatch_isSome_of_mem hr1T2 hpx1
    rw [hm2]
    have ⟨hr2T2, hpx2⟩ := longestMatch_mem hm2
    have hr2T1 : r2 ∈ T1 := (hset r2).mpr hr2T2
    obtain ⟨r1', hm1', hlen21⟩ := longestMatch_isSome_of_mem hr2T1 hpx2
    rw [hm1, Option.some.injEq] at hm1'
    subst hm1'
    have hlenEq : r1.1.length = r2.1.length := Nat.le_antisymm hlen12 hlen21
    have hpEq : r1.1 = r2.1 := prefix_eq_of_isPrefixOf_eq_length hpx1 hpx2 hlenEq
    have hrEq : r1 = r2 := mem_eq_of_pairwise_prefix_distinct hpw hr1T1 hr2T1 hpEq
    subst hrEq
    rfl

/-- **Corollary 5 (Order-Independence of Compressed ORTC Output):**
    Loading `ortc T d` into an unordered FIB or eBPF `LPM_TRIE` map in ANY permutation `T_perm`
    is guaranteed to preserve exact LPM forwarding for every `W`-bit address. -/
theorem ortc_order_independent [DecidableEq α] (W : Nat) (T T_perm : Table α) (d : α)
    (hW : ValidWidth W T)
    (hset : ∀ r, r ∈ ortc T d ↔ r ∈ T_perm)
    (x : Addr) (hx : x.length = W) :
    lpm T_perm d x = lpm T d x := by
  rw [← lpm_eq_of_perm_prefix_distinct (ortc_nodup_prefixes T d) hset d x]
  exact ortc_lpm_equiv W T d hW x hx

end VerifiedORTC
