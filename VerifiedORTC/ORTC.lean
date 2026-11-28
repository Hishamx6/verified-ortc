/-
  VerifiedORTC.ORTC
  =================
  Pass 2 (Bottom-Up Optimal Action Sets) and Pass 3 (Top-Down Prefix Emission)
  of the ORTC algorithm, parameterized over any action type `α` with `[DecidableEq α]`.
-/
import VerifiedORTC.Trie

namespace VerifiedORTC

/-! ### Finite Set Operations over Duplicate-Free Lists -/

/-- Order-preserving intersection of `xs` and `ys`. -/
def interList [DecidableEq α] (xs ys : List α) : List α :=
  xs.filter (fun x => decide (x ∈ ys))

/-- Order-preserving union of `xs` and `ys`. -/
def unionList [DecidableEq α] (xs ys : List α) : List α :=
  xs ++ ys.filter (fun y => decide (y ∉ xs))

@[simp] theorem mem_interList [DecidableEq α] {x : α} {xs ys : List α} :
    x ∈ interList xs ys ↔ x ∈ xs ∧ x ∈ ys := by
  simp [interList]

@[simp] theorem mem_unionList [DecidableEq α] {x : α} {xs ys : List α} :
    x ∈ unionList xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  unfold unionList
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with hx | ⟨hy, _⟩
    · exact Or.inl hx
    · exact Or.inr hy
  · intro h
    by_cases hx : x ∈ xs
    · exact Or.inl hx
    · rcases h with hx' | hy
      · exact absurd hx' hx
      · exact Or.inr ⟨hy, hx⟩

theorem interList_isEmpty_true [DecidableEq α] {xs ys : List α}
    (h : (interList xs ys).isEmpty = true) :
    ∀ z, ¬ (z ∈ xs ∧ z ∈ ys) := by
  intro z hz
  have hmem : z ∈ interList xs ys := mem_interList.mpr hz
  cases hl : interList xs ys with
  | nil => rw [hl] at hmem; cases hmem
  | cons _ _ => rw [hl] at h; cases h

theorem interList_isEmpty_false [DecidableEq α] {xs ys : List α}
    (h : (interList xs ys).isEmpty = false) :
    interList xs ys ≠ [] := by
  intro hnil
  rw [hnil] at h
  cases h

/-! ### Pass 2: Optimal Root Action Set `optSet` and Minimum Cost `minCost` -/

/-- Pass 2 of ORTC: bottom-up set `S(u)` of optimal actions at subtree `u`.
    - Leaf `a`: `[a]`
    - Internal `(l, r)`: `S(l) ∩ S(r)` if non-empty, else `S(l) ∪ S(r)`. -/
def optSet [DecidableEq α] : NormTree α → List α
  | .leaf a => [a]
  | .node l r =>
    let sl := optSet l
    let sr := optSet r
    let inter := interList sl sr
    if inter.isEmpty then unionList sl sr else inter

/-- `optSet u` is always non-empty (no `[Inhabited α]` or `[Fintype α]` needed). -/
theorem optSet_ne_nil [DecidableEq α] (u : NormTree α) : optSet u ≠ [] := by
  induction u with
  | leaf a => simp [optSet]
  | node l r ihl _ =>
    simp only [optSet]
    by_cases hemp : (interList (optSet l) (optSet r)).isEmpty = true
    · simp only [hemp, ↓reduceIte, unionList]
      intro hnil
      cases hsl : optSet l with
      | nil => exact ihl hsl
      | cons _ _ => rw [hsl] at hnil; cases hnil
    · have hempf : (interList (optSet l) (optSet r)).isEmpty = false := by
        cases h0 : (interList (optSet l) (optSet r)).isEmpty <;> simp_all
      simp only [hempf, Bool.false_eq_true, ↓reduceIte]
      exact interList_isEmpty_false hempf

/-- Canonical deterministic choice of an optimal action from `optSet u`. -/
def chooseOpt [DecidableEq α] (u : NormTree α) : α :=
  (optSet u).head (optSet_ne_nil u)

theorem chooseOpt_mem [DecidableEq α] (u : NormTree α) :
    chooseOpt u ∈ optSet u :=
  List.head_mem (optSet_ne_nil u)

/-- Base cost `m(u)` in the Cost Dichotomy theorem. -/
def minCost [DecidableEq α] : NormTree α → Nat
  | .leaf _ => 0
  | .node l r =>
    if (interList (optSet l) (optSet r)).isEmpty then
      minCost l + minCost r + 1
    else
      minCost l + minCost r

/-- Exact minimum prefix count `f(u, h)` required for `u` under inherited action `h`. -/
def targetCost [DecidableEq α] (u : NormTree α) (h : α) : Nat :=
  if h ∈ optSet u then minCost u else minCost u + 1

/-! ### Pass 3: Top-Down Prefix Emission (`emit` & `ortc`) -/

/-- Prepend bit `b` to every prefix in a table `T`. -/
def prependBit (b : Bool) (T : Table α) : Table α :=
  T.map (fun (p, a) => (b :: p, a))

/-- Pass 3 of ORTC: emit minimal prefix rules for normalized subtree `u` under `h`. -/
def emit [DecidableEq α] (u : NormTree α) (h : α) : Table α :=
  let keep := decide (h ∈ optSet u)
  let cur := if keep then h else chooseOpt u
  let rootRule : Table α := if keep then [] else [([], cur)]
  match u with
  | .leaf _ => rootRule
  | .node l r =>
    rootRule ++ prependBit false (emit l cur) ++ prependBit true (emit r cur)

/-- Complete ORTC algorithm: Pass 1 (`buildTrie` + `normalize`) → Pass 2 (`optSet`) → Pass 3 (`emit`). -/
def ortc [DecidableEq α] (T : Table α) (default : α) : Table α :=
  emit (normalize (buildTrie T) default) default

/-! ### Structural Helper Lemmas for `prependBit`, `branchRules`, and `lastRoot` -/

@[simp] theorem prependBit_length (b : Bool) (T : Table α) :
    (prependBit b T).length = T.length := by
  simp [prependBit]

@[simp] theorem lastRoot_prependBit (b : Bool) (T : Table α) :
    lastRoot (prependBit b T) = none := by
  induction T with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, a⟩
    have hcons : prependBit b ((p, a) :: tl) = (b :: p, a) :: prependBit b tl := rfl
    rw [hcons]
    simp only [lastRoot]
    exact ih

theorem lastRoot_append (T1 T2 : Table α) :
    lastRoot (T1 ++ T2) =
      match lastRoot T2 with
      | some a => some a
      | none => lastRoot T1 := by
  induction T1 with
  | nil =>
    simp only [List.nil_append, lastRoot]
    cases lastRoot T2 <;> rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, a⟩
    cases p with
    | nil =>
      simp only [List.cons_append, lastRoot, ih]
      cases lastRoot T2 with
      | some a2 => rfl
      | none => cases lastRoot tl <;> rfl
    | cons _ _ =>
      simp [List.cons_append, lastRoot, ih]

theorem branchRules_append (b : Bool) (T1 T2 : Table α) :
    branchRules b (T1 ++ T2) = branchRules b T1 ++ branchRules b T2 := by
  induction T1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, a⟩
    cases p with
    | nil => simp [List.cons_append, branchRules, ih]
    | cons b' p' =>
      simp only [List.cons_append, branchRules, ih]
      by_cases hbb : (b' == b) = true
      · simp [hbb]
      · have hbbf : (b' == b) = false := by cases h0 : (b' == b) <;> simp_all
        simp [hbbf]

@[simp] theorem branchRules_prependBit_same (b : Bool) (T : Table α) :
    branchRules b (prependBit b T) = T := by
  induction T with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, a⟩
    have hcons : prependBit b ((p, a) :: tl) = (b :: p, a) :: prependBit b tl := rfl
    rw [hcons]
    simp only [branchRules, beq_self_eq_true, ↓reduceIte]
    rw [ih]

theorem branchRules_prependBit_diff {b1 b2 : Bool} (hne : b1 ≠ b2) (T : Table α) :
    branchRules b1 (prependBit b2 T) = [] := by
  induction T with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, a⟩
    have hbf : (b2 == b1) = false := by cases b1 <;> cases b2 <;> simp_all
    have hcons : prependBit b2 ((p, a) :: tl) = (b2 :: p, a) :: prependBit b2 tl := rfl
    rw [hcons]
    simp only [branchRules, hbf, Bool.false_eq_true, ↓reduceIte]
    exact ih

/-! ### Width Preservation & Prefix Distinctness of `emit` -/

theorem emit_validWidth [DecidableEq α] (u : NormTree α) (h : α) (W : Nat)
    (hW : u.depth ≤ W) : ValidWidth W (emit u h) := by
  induction u generalizing h W with
  | leaf a =>
    intro r hr
    simp only [emit] at hr
    by_cases hk : h ∈ optSet (.leaf a)
    · simp [hk] at hr
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hr
      subst hr
      exact Nat.zero_le W
  | node l r ihl ihr =>
    simp only [NormTree.depth] at hW
    cases W with
    | zero => omega
    | succ W' =>
      have hlW : l.depth ≤ W' := by omega
      have hrW : r.depth ≤ W' := by omega
      intro rule hmem
      simp only [emit, List.mem_append] at hmem
      let keep := decide (h ∈ optSet (.node l r))
      let cur := if keep then h else chooseOpt (.node l r)
      rcases hmem with (hroot | hleft) | hright
      · by_cases hk : h ∈ optSet (.node l r)
        · simp [hk] at hroot
        · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hroot
          subst hroot
          exact Nat.zero_le _
      · simp only [prependBit, List.mem_map] at hleft
        rcases hleft with ⟨⟨p', a'⟩, hm', rfl⟩
        have hp' : p'.length ≤ W' := ihl cur W' hlW (p', a') hm'
        simp only [List.length_cons]
        omega
      · simp only [prependBit, List.mem_map] at hright
        rcases hright with ⟨⟨p', a'⟩, hm', rfl⟩
        have hp' : p'.length ≤ W' := ihr cur W' hrW (p', a') hm'
        simp only [List.length_cons]
        omega

private theorem pairwise_append_of_disjoint {R : β → β → Prop} {xs ys : List β}
    (hxs : xs.Pairwise R) (hys : ys.Pairwise R)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, R x y) :
    (xs ++ ys).Pairwise R := by
  induction xs with
  | nil => exact hys
  | cons x tl ih =>
    cases hxs with
    | cons hrel htl =>
      simp only [List.cons_append]
      apply List.Pairwise.cons
      · intro z hz
        rcases List.mem_append.mp hz with hztl | hzys
        · exact hrel z hztl
        · exact hdisj x (List.Mem.head _) z hzys
      · exact ih htl (fun x' hx' y hy => hdisj x' (List.Mem.tail _ hx') y hy)

private theorem pairwise_prependBit (b : Bool) {T : Table α}
    (hT : T.Pairwise (fun r1 r2 => r1.1 ≠ r2.1)) :
    (prependBit b T).Pairwise (fun r1 r2 => r1.1 ≠ r2.1) := by
  induction T with
  | nil => exact List.Pairwise.nil
  | cons hd tl ih =>
    rcases hd with ⟨p, a⟩
    cases hT with
    | cons hrel htl =>
      simp only [prependBit, List.map_cons]
      apply List.Pairwise.cons
      · intro r2 hr2
        simp only [List.mem_map] at hr2
        rcases hr2 with ⟨⟨p2, a2⟩, hm2, heq2⟩
        subst heq2
        intro hc
        injection hc with _ hpEq
        exact hrel (p2, a2) hm2 hpEq
      · exact ih htl

/-- `emit u h` never emits two rules for the same prefix. -/
theorem emit_nodup_prefixes [DecidableEq α] (u : NormTree α) (h : α) :
    (emit u h).Pairwise (fun r1 r2 => r1.1 ≠ r2.1) := by
  induction u generalizing h with
  | leaf a =>
    simp only [emit]
    by_cases hk : h ∈ optSet (.leaf a)
    · simp [hk]
    · simp [hk]
  | node l r ihl ihr =>
    simp only [emit]
    let keep := decide (h ∈ optSet (.node l r))
    let cur := if keep then h else chooseOpt (.node l r)
    let rootRule : Table α := if keep then [] else [([], cur)]
    have hRootPw : rootRule.Pairwise (fun r1 r2 => r1.1 ≠ r2.1) := by
      dsimp [rootRule, keep]
      by_cases hk : h ∈ optSet (.node l r) <;> simp [hk]
    have hLPw := pairwise_prependBit false (ihl cur)
    have hRPw := pairwise_prependBit true (ihr cur)
    have hRootL : (rootRule ++ prependBit false (emit l cur)).Pairwise (fun r1 r2 => r1.1 ≠ r2.1) := by
      apply pairwise_append_of_disjoint hRootPw hLPw
      intro x hx y hy
      simp only [prependBit, List.mem_map] at hy
      rcases hy with ⟨⟨py, ay⟩, _, rfl⟩
      dsimp [rootRule, keep] at hx
      by_cases hk : h ∈ optSet (.node l r)
      · simp [hk] at hx
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hx
        subst hx
        intro hc; cases hc
    apply pairwise_append_of_disjoint hRootL hRPw
    intro x hx y hy
    simp only [prependBit, List.mem_map] at hy
    rcases hy with ⟨⟨py, ay⟩, _, rfl⟩
    simp only [List.mem_append] at hx
    rcases hx with hxRoot | hxL
    · dsimp [rootRule, keep] at hxRoot
      by_cases hk : h ∈ optSet (.node l r)
      · simp [hk] at hxRoot
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hxRoot
        subst hxRoot
        intro hc; cases hc
    · simp only [prependBit, List.mem_map] at hxL
      rcases hxL with ⟨⟨px, ax⟩, _, rfl⟩
      intro hc; cases hc

end VerifiedORTC
