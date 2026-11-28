/-
  VerifiedORTC.Spec
  =================
  Minimal Trusted Computing Base (TCB) for Longest-Prefix Match (LPM) routing tables.

  Literature attribution:
  The Optimal Routing Table Constructor (ORTC) algorithm is due to
  Richard P. Draves, Christopher King, Srinivasan Venkatachary, and Brian N. Zill,
  "Constructing Optimal IP Routing Tables", Proceedings of IEEE INFOCOM '99
  (also MSR-TR-98-59, 1998).

  This module defines binary prefixes, fixed-width addresses, flat routing tables,
  and Longest-Prefix Match (LPM) semantics directly on flat rule lists without
  referencing any trie data structure.
-/

namespace VerifiedORTC

/-- A binary CIDR prefix represented as a list of bits (`false` = 0, `true` = 1). -/
abbrev Prefix := List Bool

/-- A binary network address represented as a list of bits. -/
abbrev Addr := List Bool

/-- A single routing or ACL rule pairing a prefix with a forwarding/verdict action. -/
abbrev Rule (α : Type) := Prefix × α

/-- A routing table is a finite list of `(prefix, action)` rules.
    Among matching prefixes, strictly longer prefixes always win; ties among
    identical prefixes are broken by last-rule-wins (standard route-update order). -/
abbrev Table (α : Type) := List (Rule α)

/-- Every prefix in `T` has bit-length at most `W` (e.g., `W = 32` for IPv4, `W = 128` for IPv6). -/
def ValidWidth (W : Nat) (T : Table α) : Prop :=
  ∀ r ∈ T, r.1.length ≤ W

/-- Select the longer matching rule; on equal length (same prefix), later rule `cand2` wins. -/
def pickBetter (cand1 cand2 : Option (Rule α)) : Option (Rule α) :=
  match cand1, cand2 with
  | none, c2 => c2
  | c1, none => c1
  | some (p1, a1), some (p2, a2) =>
    if p1.length ≤ p2.length then some (p2, a2) else some (p1, a1)

/-- Longest matching rule in `T` for address `x`, or `none` if no prefix matches. -/
def longestMatch (T : Table α) (x : Addr) : Option (Rule α) :=
  match T with
  | [] => none
  | (p, a) :: rest =>
    let mHead := if p.isPrefixOf x then some (p, a) else none
    pickBetter mHead (longestMatch rest x)

/-- Longest-Prefix Match (LPM) lookup on a flat routing table `T` with fallback `default`. -/
def lpm (T : Table α) (default : α) (x : Addr) : α :=
  match longestMatch T x with
  | none => default
  | some (_, a) => a

/-- Imperative left-to-right `foldl` formulation of LPM (proven identical to `lpm` below). -/
def lpmFoldl (T : Table α) (default : α) (x : Addr) : α :=
  (T.foldl
    (fun (bestLen, bestAct) (p, a) =>
      if p.isPrefixOf x && decide (bestLen ≤ p.length) then
        (p.length, a)
      else
        (bestLen, bestAct))
    (0, default)).2

/-! ### Monoid & Structural Lemmas for `pickBetter` and `longestMatch` -/

@[simp] theorem pickBetter_none_left (c : Option (Rule α)) :
    pickBetter none c = c := rfl

@[simp] theorem pickBetter_none_right (c : Option (Rule α)) :
    pickBetter c none = c := by
  cases c <;> rfl

theorem pickBetter_assoc (c1 c2 c3 : Option (Rule α)) :
    pickBetter (pickBetter c1 c2) c3 = pickBetter c1 (pickBetter c2 c3) := by
  cases c1 with
  | none => rfl
  | some r1 =>
    cases c2 with
    | none => rfl
    | some r2 =>
      cases c3 with
      | none => simp [pickBetter_none_right]
      | some r3 =>
        rcases r1 with ⟨p1, a1⟩
        rcases r2 with ⟨p2, a2⟩
        rcases r3 with ⟨p3, a3⟩
        simp only [pickBetter]
        by_cases h12 : p1.length ≤ p2.length <;> by_cases h23 : p2.length ≤ p3.length
        · have h13 : p1.length ≤ p3.length := Nat.le_trans h12 h23
          simp [h12, h23, h13]
        · simp [h12, h23]
        · simp [h12, h23]
        · have h13 : ¬ (p1.length ≤ p3.length) := by omega
          simp [h12, h23, h13]

theorem longestMatch_append (T1 T2 : Table α) (x : Addr) :
    longestMatch (T1 ++ T2) x = pickBetter (longestMatch T1 x) (longestMatch T2 x) := by
  induction T1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, a⟩
    simp only [List.cons_append, longestMatch, ih, pickBetter_assoc]

/-- Auxiliary generalization connecting `foldl` scan with `pickBetter`. -/
private theorem foldl_eq_pickBetter (T : Table α) (x : Addr) (len : Nat) (act : α) :
    (T.foldl
      (fun (bestLen, bestAct) (p, a) =>
        if p.isPrefixOf x && decide (bestLen ≤ p.length) then
          (p.length, a)
        else
          (bestLen, bestAct))
      (len, act)).2 =
    match longestMatch T x with
    | none => act
    | some (p, a) => if len ≤ p.length then a else act := by
  induction T generalizing len act with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, a⟩
    simp only [List.foldl_cons, longestMatch]
    by_cases hp : p.isPrefixOf x = true
    · by_cases hle : len ≤ p.length
      · simp only [hp, hle, decide_true, Bool.and_self, ↓reduceIte]
        rw [ih]
        cases hlm : longestMatch tl x with
        | none =>
          simp [hle]
        | some r =>
          rcases r with ⟨p2, a2⟩
          simp only [pickBetter]
          by_cases h12 : p.length ≤ p2.length
          · have hle2 : len ≤ p2.length := Nat.le_trans hle h12
            simp [h12, hle2]
          · simp [h12, hle]
      · simp only [hp, hle, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        cases hlm : longestMatch tl x with
        | none =>
          simp [hle]
        | some r =>
          rcases r with ⟨p2, a2⟩
          simp only [pickBetter]
          by_cases h12 : p.length ≤ p2.length
          · simp [h12]
          · have hle2 : ¬ (len ≤ p2.length) := by omega
            simp [h12, hle, hle2]
    · have hpf : p.isPrefixOf x = false := by cases h : p.isPrefixOf x <;> simp_all
      simp only [hpf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pickBetter_none_left]
      exact ih len act

/-- `lpm` and `lpmFoldl` compute the exact same forwarding decision on all inputs. -/
theorem lpmFoldl_eq_lpm (T : Table α) (default : α) (x : Addr) :
    lpmFoldl T default x = lpm T default x := by
  unfold lpmFoldl lpm
  rw [foldl_eq_pickBetter]
  cases longestMatch T x with
  | none => rfl
  | some r =>
    rcases r with ⟨p, a⟩
    simp [Nat.zero_le]

/-- Every match returned by `longestMatch` is an element of `T` whose prefix matches `x`. -/
theorem longestMatch_mem {T : Table α} {x : Addr} {r : Rule α}
    (h : longestMatch T x = some r) :
    r ∈ T ∧ r.1.isPrefixOf x = true := by
  induction T generalizing r with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨p, a⟩
    simp only [longestMatch] at h
    by_cases hp : p.isPrefixOf x = true
    · simp only [hp, ↓reduceIte] at h
      cases htl : longestMatch tl x with
      | none =>
        rw [htl] at h
        cases h
        exact ⟨List.Mem.head _, hp⟩
      | some r2 =>
        rw [htl] at h
        rcases r2 with ⟨p2, a2⟩
        simp only [pickBetter] at h
        by_cases hle : p.length ≤ p2.length
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          subst h
          have ⟨hm, hpx⟩ := ih htl
          exact ⟨List.Mem.tail _ hm, hpx⟩
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨List.Mem.head _, hp⟩
    · have hpf : p.isPrefixOf x = false := by cases h0 : p.isPrefixOf x <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, pickBetter_none_left] at h
      have ⟨hm, hpx⟩ := ih h
      exact ⟨List.Mem.tail _ hm, hpx⟩

/-- Conversely, if `T` contains at least one matching prefix for `x`, `longestMatch` is `some`. -/
theorem longestMatch_isSome_of_mem {T : Table α} {x : Addr} {p : Prefix} {a : α}
    (hmem : (p, a) ∈ T) (hp : p.isPrefixOf x = true) :
    ∃ r, longestMatch T x = some r ∧ p.length ≤ r.1.length := by
  induction T with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, a0⟩
    simp only [longestMatch]
    cases hmem with
    | head _ =>
      simp only [hp, ↓reduceIte]
      cases htl : longestMatch tl x with
      | none => exact ⟨(p, a), rfl, Nat.le_refl _⟩
      | some r2 =>
        rcases r2 with ⟨p2, a2⟩
        simp only [pickBetter]
        by_cases hle : p.length ≤ p2.length
        · exact ⟨(p2, a2), by simp [hle], hle⟩
        · exact ⟨(p, a), by simp [hle], Nat.le_refl _⟩
    | tail _ htlMem =>
      obtain ⟨r2, hr2, hlen2⟩ := ih htlMem
      rw [hr2]
      rcases r2 with ⟨p2, a2⟩
      by_cases hp0 : p0.isPrefixOf x = true
      · simp only [hp0, ↓reduceIte, pickBetter]
        dsimp only at hlen2
        by_cases hle : p0.length ≤ p2.length
        · exact ⟨(p2, a2), by simp [hle], hlen2⟩
        · exact ⟨(p0, a0), by simp [hle], by dsimp only; omega⟩
      · have hp0f : p0.isPrefixOf x = false := by cases h0 : p0.isPrefixOf x <;> simp_all
        simp [hp0f]
        exact hlen2

/-- Two prefixes of the same address `x` with equal bit-length are identical. -/
theorem prefix_eq_of_isPrefixOf_eq_length {p1 p2 x : List Bool}
    (h1 : p1.isPrefixOf x = true) (h2 : p2.isPrefixOf x = true)
    (hlen : p1.length = p2.length) : p1 = p2 := by
  induction p1 generalizing p2 x with
  | nil =>
    cases p2 with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons b1 ps1 ih =>
    cases p2 with
    | nil => cases hlen
    | cons b2 ps2 =>
      cases x with
      | nil => cases h1
      | cons bx xs =>
        simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h1 h2
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hb : b1 = b2 := h1.1.trans h2.1.symm
        have hps : ps1 = ps2 := ih h1.2 h2.2 hlen
        rw [hb, hps]

/-! ### Root / Branch Decomposition of Arbitrary Tables -/

/-- Last root rule `([], a)` in `T`, if any. -/
def lastRoot (T : Table α) : Option α :=
  match T with
  | [] => none
  | ([], a) :: rest =>
    match lastRoot rest with
    | none => some a
    | some a' => some a'
  | (_ :: _, _) :: rest => lastRoot rest

/-- Effective inherited action at the root after applying any `[]` rules in `T`. -/
def rootAction (T : Table α) (h : α) : α :=
  (lastRoot T).getD h

/-- Sub-table of rules in `T` starting with bit `b`, with the leading `b` stripped. -/
def branchRules (b : Bool) (T : Table α) : Table α :=
  match T with
  | [] => []
  | (b' :: p', a) :: rest =>
    if b' == b then (p', a) :: branchRules b rest
    else branchRules b rest
  | ([], _) :: rest => branchRules b rest

/-- Exact structural decomposition of `longestMatch` on a non-empty address `b :: xs`. -/
theorem longestMatch_cons (T : Table α) (b : Bool) (xs : Addr) :
    longestMatch T (b :: xs) =
      match longestMatch (branchRules b T) xs with
      | some (p', a) => some (b :: p', a)
      | none =>
        match lastRoot T with
        | some a => some ([], a)
        | none => none := by
  induction T with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, a0⟩
    cases p with
    | nil =>
      simp only [longestMatch, List.isPrefixOf, ↓reduceIte, branchRules, lastRoot, ih]
      cases longestMatch (branchRules b tl) xs with
      | some r =>
        rcases r with ⟨p', a⟩
        simp [pickBetter]
      | none =>
        cases lastRoot tl with
        | some a => simp [pickBetter]
        | none => rfl
    | cons b' p0 =>
      simp only [longestMatch, List.isPrefixOf, branchRules, lastRoot]
      by_cases hbb : (b' == b) = true
      · have hbeq : b' = b := beq_iff_eq.mp hbb
        subst hbeq
        simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte, longestMatch, ih]
        by_cases hp0 : p0.isPrefixOf xs = true
        · simp only [hp0, ↓reduceIte]
          cases longestMatch (branchRules b' tl) xs with
          | some r =>
            rcases r with ⟨p', a⟩
            simp only [pickBetter, List.length_cons]
            by_cases hle : p0.length ≤ p'.length
            · have hle' : p0.length + 1 ≤ p'.length + 1 := by omega
              simp [hle, hle']
            · have hle' : ¬ (p0.length + 1 ≤ p'.length + 1) := by omega
              simp [hle, hle']
          | none =>
            cases lastRoot tl with
            | none => rfl
            | some a =>
              simp only [pickBetter, List.length_cons, List.length_nil]
              have hgt : ¬ (p0.length + 1 ≤ 0) := by omega
              simp [hgt]
        · have hp0f : p0.isPrefixOf xs = false := by cases h0 : p0.isPrefixOf xs <;> simp_all
          simp [hp0f]
      · have hbbf : (b' == b) = false := by cases h0 : (b' == b) <;> simp_all
        simp [hbbf, ih]

/-- Fundamental LPM decomposition identity: lookup on `b :: xs` equals lookup in the `b`-branch
    under the updated root action `rootAction T h`, regardless of rule order or duplicates in `T`. -/
theorem lpm_cons (T : Table α) (h : α) (b : Bool) (xs : Addr) :
    lpm T h (b :: xs) = lpm (branchRules b T) (rootAction T h) xs := by
  unfold lpm rootAction
  rw [longestMatch_cons]
  cases longestMatch (branchRules b T) xs with
  | some r =>
    rcases r with ⟨p', a⟩
    rfl
  | none =>
    cases lastRoot T <;> rfl

/-- Partition bound on rule counts when splitting `T` into left branch, right branch, and root. -/
theorem table_split_length (T : Table α) :
    (branchRules false T).length + (branchRules true T).length +
      (if (lastRoot T).isSome then 1 else 0) ≤ T.length := by
  induction T with
  | nil => simp [branchRules, lastRoot]
  | cons hd tl ih =>
    rcases hd with ⟨p, a⟩
    cases p with
    | nil =>
      have hbf : branchRules false (([], a) :: tl) = branchRules false tl := rfl
      have hbt : branchRules true (([], a) :: tl) = branchRules true tl := rfl
      have his : (lastRoot (([], a) :: tl)).isSome = true := by
        simp only [lastRoot]
        cases lastRoot tl <;> rfl
      rw [hbf, hbt, his]
      simp only [↓reduceIte, List.length_cons]
      omega
    | cons b p0 =>
      cases b
      · have hbf : branchRules false ((false :: p0, a) :: tl) = (p0, a) :: branchRules false tl := rfl
        have hbt : branchRules true ((false :: p0, a) :: tl) = branchRules true tl := rfl
        have hlr : lastRoot ((false :: p0, a) :: tl) = lastRoot tl := rfl
        rw [hbf, hbt, hlr]
        simp only [List.length_cons]
        omega
      · have hbf : branchRules false ((true :: p0, a) :: tl) = branchRules false tl := rfl
        have hbt : branchRules true ((true :: p0, a) :: tl) = (p0, a) :: branchRules true tl := rfl
        have hlr : lastRoot ((true :: p0, a) :: tl) = lastRoot tl := rfl
        rw [hbf, hbt, hlr]
        simp only [List.length_cons]
        omega

end VerifiedORTC
