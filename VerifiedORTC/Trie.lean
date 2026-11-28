/-
  VerifiedORTC.Trie
  =================
  Pass 1 of ORTC: Building a binary prefix trie from a flat routing table and
  normalizing it into a full binary tree (`NormTree`) whose leaves carry inherited actions.
-/
import VerifiedORTC.Spec

namespace VerifiedORTC

/-- Uncompressed binary prefix trie built from raw routing rules. -/
inductive RawTrie (α : Type) where
  | empty : RawTrie α
  | node  : Option α → RawTrie α → RawTrie α → RawTrie α
  deriving Repr, DecidableEq

/-- Whether a `RawTrie` node is `.empty`. -/
def RawTrie.isEmpty : RawTrie α → Bool
  | .empty => true
  | .node _ _ _ => false

/-- Effective prefix depth of a `RawTrie` (a leaf-only root node has depth `0`). -/
def RawTrie.depth : RawTrie α → Nat
  | .empty => 0
  | .node _ l r =>
    if l.isEmpty && r.isEmpty then 0
    else max l.depth r.depth + 1

/-- Insert rule `(p, a)` into a `RawTrie` (last-rule-wins on identical prefix `p`). -/
def RawTrie.insert : RawTrie α → Prefix → α → RawTrie α
  | .empty, [], a => .node (some a) .empty .empty
  | .empty, false :: ps, a => .node none (RawTrie.insert .empty ps a) .empty
  | .empty, true :: ps, a => .node none .empty (RawTrie.insert .empty ps a)
  | .node _ l r, [], a => .node (some a) l r
  | .node act l r, false :: ps, a => .node act (l.insert ps a) r
  | .node act l r, true :: ps, a => .node act l (r.insert ps a)

/-- Build a `RawTrie` by inserting rules of `T` left-to-right. -/
def buildTrie (T : Table α) : RawTrie α :=
  T.foldl (fun tr (p, a) => tr.insert p a) .empty

/-- Top-down LPM lookup on `RawTrie`. -/
def RawTrie.lookup : RawTrie α → α → Addr → α
  | .empty, inherited, _ => inherited
  | .node act _ _, inherited, [] => act.getD inherited
  | .node act l _, inherited, false :: xs => l.lookup (act.getD inherited) xs
  | .node act _ r, inherited, true :: xs => r.lookup (act.getD inherited) xs

/-- Auxiliary deepest matching `(depth, action)` in `tr` starting at `d0`. -/
def RawTrie.bestMatch : RawTrie α → Nat → Addr → Option (Nat × α)
  | .empty, _, _ => none
  | .node act _ _, d0, [] => act.map (fun a => (d0, a))
  | .node act l _, d0, false :: xs =>
    match l.bestMatch (d0 + 1) xs with
    | some res => some res
    | none => act.map (fun a => (d0, a))
  | .node act _ r, d0, true :: xs =>
    match r.bestMatch (d0 + 1) xs with
    | some res => some res
    | none => act.map (fun a => (d0, a))

/-! ### Equivalence of `RawTrie.lookup` and Flat `lpm` -/

theorem RawTrie.insert_ne_empty (tr : RawTrie α) (p : Prefix) (a : α) :
    (tr.insert p a).isEmpty = false := by
  cases tr <;> cases p with
  | nil => rfl
  | cons b _ => cases b <;> rfl

theorem RawTrie.lookup_eq_bestMatch (tr : RawTrie α) (inherited : α) (x : Addr) (d0 : Nat) :
    tr.lookup inherited x =
      match tr.bestMatch d0 x with
      | none => inherited
      | some (_, a) => a := by
  induction tr generalizing inherited x d0 with
  | empty => rfl
  | node act l r ihl ihr =>
    cases x with
    | nil =>
      cases act <;> rfl
    | cons b xs =>
      cases b
      · simp only [RawTrie.lookup, RawTrie.bestMatch]
        rw [ihl (act.getD inherited) xs (d0 + 1)]
        cases l.bestMatch (d0 + 1) xs with
        | some res => rfl
        | none => cases act <;> rfl
      · simp only [RawTrie.lookup, RawTrie.bestMatch]
        rw [ihr (act.getD inherited) xs (d0 + 1)]
        cases r.bestMatch (d0 + 1) xs with
        | some res => rfl
        | none => cases act <;> rfl

theorem RawTrie.bestMatch_empty_insert (p : Prefix) (a : α) (d0 : Nat) (x : Addr) :
    (RawTrie.empty.insert p a).bestMatch d0 x =
      if p.isPrefixOf x then some (d0 + p.length, a) else none := by
  induction p generalizing d0 x with
  | nil =>
    cases x with
    | nil => rfl
    | cons b xs => cases b <;> rfl
  | cons b ps ih =>
    cases b
    · cases x with
      | nil => simp [RawTrie.insert, RawTrie.bestMatch, List.isPrefixOf]
      | cons bx xs =>
        cases bx
        · simp only [RawTrie.insert, RawTrie.bestMatch, List.isPrefixOf, beq_self_eq_true,
            Bool.true_and, ih (d0 + 1) xs, List.length_cons]
          by_cases hps : ps.isPrefixOf xs = true
          · have heq : d0 + 1 + ps.length = d0 + (ps.length + 1) := by omega
            simp [hps, heq]
          · have hpsf : ps.isPrefixOf xs = false := by cases h0 : ps.isPrefixOf xs <;> simp_all
            simp [hpsf]
        · simp [RawTrie.insert, RawTrie.bestMatch, List.isPrefixOf]
    · cases x with
      | nil => simp [RawTrie.insert, RawTrie.bestMatch, List.isPrefixOf]
      | cons bx xs =>
        cases bx
        · simp [RawTrie.insert, RawTrie.bestMatch, List.isPrefixOf]
        · simp only [RawTrie.insert, RawTrie.bestMatch, List.isPrefixOf, beq_self_eq_true,
            Bool.true_and, ih (d0 + 1) xs, List.length_cons]
          by_cases hps : ps.isPrefixOf xs = true
          · have heq : d0 + 1 + ps.length = d0 + (ps.length + 1) := by omega
            simp [hps, heq]
          · have hpsf : ps.isPrefixOf xs = false := by cases h0 : ps.isPrefixOf xs <;> simp_all
            simp [hpsf]

theorem RawTrie.bestMatch_ge_d0 {tr : RawTrie α} {d0 : Nat} {x : Addr} {len : Nat} {a : α}
    (h : tr.bestMatch d0 x = some (len, a)) : d0 ≤ len := by
  induction tr generalizing d0 x with
  | empty => cases h
  | node act l r ihl ihr =>
    cases x with
    | nil =>
      cases act with
      | none => cases h
      | some a0 =>
        simp only [RawTrie.bestMatch, Option.map, Option.some.injEq, Prod.mk.injEq] at h
        omega
    | cons b xs =>
      cases b
      · simp only [RawTrie.bestMatch] at h
        cases hl : l.bestMatch (d0 + 1) xs with
        | some res =>
          rw [hl] at h
          rcases res with ⟨len', a'⟩
          cases h
          have h1 := ihl hl
          omega
        | none =>
          rw [hl] at h
          cases act with
          | none => cases h
          | some a0 =>
            simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
            omega
      · simp only [RawTrie.bestMatch] at h
        cases hr : r.bestMatch (d0 + 1) xs with
        | some res =>
          rw [hr] at h
          rcases res with ⟨len', a'⟩
          cases h
          have h1 := ihr hr
          omega
        | none =>
          rw [hr] at h
          cases act with
          | none => cases h
          | some a0 =>
            simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
            omega

theorem RawTrie.bestMatch_insert (tr : RawTrie α) (p : Prefix) (a : α) (d0 : Nat) (x : Addr) :
    (tr.insert p a).bestMatch d0 x =
      if p.isPrefixOf x then
        match tr.bestMatch d0 x with
        | none => some (d0 + p.length, a)
        | some (len, a0) =>
          if len ≤ d0 + p.length then some (d0 + p.length, a) else some (len, a0)
      else
        tr.bestMatch d0 x := by
  induction tr generalizing p d0 x with
  | empty =>
    rw [RawTrie.bestMatch_empty_insert]
    simp [RawTrie.bestMatch]
  | node act l r ihl ihr =>
    cases p with
    | nil =>
      simp only [RawTrie.insert, List.isPrefixOf, ↓reduceIte, List.length_nil, Nat.add_zero]
      cases x with
      | nil =>
        cases act <;> simp [RawTrie.bestMatch]
      | cons b xs =>
        cases b
        · simp only [RawTrie.bestMatch]
          cases hl : l.bestMatch (d0 + 1) xs with
          | none =>
            cases act <;> simp
          | some res =>
            rcases res with ⟨len, a0⟩
            have hge : d0 + 1 ≤ len := RawTrie.bestMatch_ge_d0 hl
            have hnot : ¬ (len ≤ d0) := by omega
            simp [hnot]
        · simp only [RawTrie.bestMatch]
          cases hr : r.bestMatch (d0 + 1) xs with
          | none =>
            cases act <;> simp
          | some res =>
            rcases res with ⟨len, a0⟩
            have hge : d0 + 1 ≤ len := RawTrie.bestMatch_ge_d0 hr
            have hnot : ¬ (len ≤ d0) := by omega
            simp [hnot]
    | cons bp ps =>
      cases bp
      · cases x with
        | nil =>
          simp [RawTrie.insert, RawTrie.bestMatch, List.isPrefixOf]
        | cons bx xs =>
          cases bx
          · simp only [RawTrie.insert, RawTrie.bestMatch, List.isPrefixOf, beq_self_eq_true,
              Bool.true_and, ihl ps (d0 + 1) xs, List.length_cons]
            have heq : d0 + 1 + ps.length = d0 + (ps.length + 1) := by omega
            rw [heq]
            by_cases hps : ps.isPrefixOf xs = true
            · simp only [hps, ↓reduceIte]
              cases hl : l.bestMatch (d0 + 1) xs with
              | none =>
                cases act with
                | none => rfl
                | some a0 =>
                  have hle : d0 ≤ d0 + (ps.length + 1) := by omega
                  simp [hle]
              | some res =>
                rcases res with ⟨len, a0⟩
                by_cases hle : len ≤ d0 + (ps.length + 1) <;> simp [hle]
            · have hpsf : ps.isPrefixOf xs = false := by cases h0 : ps.isPrefixOf xs <;> simp_all
              simp [hpsf]
          · simp [RawTrie.insert, RawTrie.bestMatch, List.isPrefixOf]
      · cases x with
        | nil =>
          simp [RawTrie.insert, RawTrie.bestMatch, List.isPrefixOf]
        | cons bx xs =>
          cases bx
          · simp [RawTrie.insert, RawTrie.bestMatch, List.isPrefixOf]
          · simp only [RawTrie.insert, RawTrie.bestMatch, List.isPrefixOf, beq_self_eq_true,
              Bool.true_and, ihr ps (d0 + 1) xs, List.length_cons]
            have heq : d0 + 1 + ps.length = d0 + (ps.length + 1) := by omega
            rw [heq]
            by_cases hps : ps.isPrefixOf xs = true
            · simp only [hps, ↓reduceIte]
              cases hr : r.bestMatch (d0 + 1) xs with
              | none =>
                cases act with
                | none => rfl
                | some a0 =>
                  have hle : d0 ≤ d0 + (ps.length + 1) := by omega
                  simp [hle]
              | some res =>
                rcases res with ⟨len, a0⟩
                by_cases hle : len ≤ d0 + (ps.length + 1) <;> simp [hle]
            · have hpsf : ps.isPrefixOf xs = false := by cases h0 : ps.isPrefixOf xs <;> simp_all
              simp [hpsf]

private theorem foldl_insert_bestMatch (T : Table α) (tr : RawTrie α) (x : Addr) :
    (T.foldl (fun t (p, a) => t.insert p a) tr).bestMatch 0 x =
      match tr.bestMatch 0 x, longestMatch T x with
      | none, none => none
      | none, some (p, a) => some (p.length, a)
      | some (len, a0), none => some (len, a0)
      | some (len, a0), some (p, a) =>
        if len ≤ p.length then some (p.length, a) else some (len, a0) := by
  induction T generalizing tr with
  | nil =>
    simp only [List.foldl_nil, longestMatch]
    cases h : tr.bestMatch 0 x with
    | none => rfl
    | some res =>
      rcases res with ⟨len, a0⟩
      rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, a⟩
    simp only [List.foldl_cons, longestMatch]
    rw [ih (tr.insert p a), RawTrie.bestMatch_insert]
    simp only [Nat.zero_add]
    by_cases hp : p.isPrefixOf x = true
    · simp only [hp, ↓reduceIte]
      cases htr : tr.bestMatch 0 x with
      | none =>
        cases htl : longestMatch tl x with
        | none => rfl
        | some r2 =>
          rcases r2 with ⟨p2, a2⟩
          simp only [pickBetter]
          by_cases h12 : p.length ≤ p2.length <;> simp [h12]
      | some res0 =>
        rcases res0 with ⟨len, a0⟩
        cases htl : longestMatch tl x with
        | none =>
          by_cases hle : len ≤ p.length <;> simp [hle]
        | some r2 =>
          rcases r2 with ⟨p2, a2⟩
          simp only [pickBetter]
          by_cases hle : len ≤ p.length <;> by_cases h12 : p.length ≤ p2.length
          · have hle2 : len ≤ p2.length := Nat.le_trans hle h12
            simp [hle, h12, hle2]
          · simp [hle, h12]
          · simp [hle, h12]
          · have hle2 : ¬ (len ≤ p2.length) := by omega
            simp [hle, h12, hle2]
    · have hpf : p.isPrefixOf x = false := by cases h0 : p.isPrefixOf x <;> simp_all
      simp [hpf]

/-- `buildTrie T` implements the exact `lpm` semantics of `T` on all addresses. -/
theorem buildTrie_lookup_eq_lpm (T : Table α) (default : α) (x : Addr) :
    (buildTrie T).lookup default x = lpm T default x := by
  unfold buildTrie lpm
  rw [RawTrie.lookup_eq_bestMatch _ default x 0, foldl_insert_bestMatch]
  simp only [RawTrie.bestMatch]
  cases longestMatch T x <;> rfl

/-! ### Depth Bounds on `RawTrie` -/

private theorem RawTrie.insert_empty_depth_le (p : Prefix) (a : α) :
    (RawTrie.empty.insert p a).depth ≤ p.length := by
  induction p with
  | nil => simp [RawTrie.insert, RawTrie.depth, RawTrie.isEmpty]
  | cons b ps ih =>
    cases b
    · have hne := RawTrie.insert_ne_empty (.empty : RawTrie α) ps a
      simp only [RawTrie.insert, RawTrie.depth, hne, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hemp0 : (RawTrie.empty : RawTrie α).depth = 0 := rfl
      omega
    · have hne := RawTrie.insert_ne_empty (.empty : RawTrie α) ps a
      have hempIs : (RawTrie.empty : RawTrie α).isEmpty = true := rfl
      simp only [RawTrie.insert, RawTrie.depth, hempIs, hne, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hemp0 : (RawTrie.empty : RawTrie α).depth = 0 := rfl
      omega

theorem RawTrie.insert_depth_le (tr : RawTrie α) (p : Prefix) (a : α) :
    (tr.insert p a).depth ≤ max tr.depth p.length := by
  induction tr generalizing p with
  | empty =>
    have h := RawTrie.insert_empty_depth_le p a
    have hemp0 : (RawTrie.empty : RawTrie α).depth = 0 := rfl
    rw [hemp0]
    omega
  | node act l r ihl ihr =>
    cases p with
    | nil =>
      simp [RawTrie.insert, RawTrie.depth]
    | cons b ps =>
      cases b
      · have hne := RawTrie.insert_ne_empty l ps a
        have hsub := ihl ps
        simp only [RawTrie.insert, RawTrie.depth, hne, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, List.length_cons]
        by_cases hemp : (l.isEmpty && r.isEmpty) = true
        · simp only [hemp, ↓reduceIte]
          simp only [Bool.and_eq_true] at hemp
          have hl0 : l.depth = 0 := by cases l <;> simp_all [RawTrie.isEmpty, RawTrie.depth]
          have hr0 : r.depth = 0 := by cases r <;> simp_all [RawTrie.isEmpty, RawTrie.depth]
          omega
        · have hempf : (l.isEmpty && r.isEmpty) = false := by
            cases h0 : (l.isEmpty && r.isEmpty) <;> simp_all
          simp only [hempf, Bool.false_eq_true, ↓reduceIte]
          omega
      · have hne := RawTrie.insert_ne_empty r ps a
        have hsub := ihr ps
        simp only [RawTrie.insert, RawTrie.depth, hne, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, List.length_cons]
        by_cases hemp : (l.isEmpty && r.isEmpty) = true
        · simp only [hemp, ↓reduceIte]
          simp only [Bool.and_eq_true] at hemp
          have hl0 : l.depth = 0 := by cases l <;> simp_all [RawTrie.isEmpty, RawTrie.depth]
          have hr0 : r.depth = 0 := by cases r <;> simp_all [RawTrie.isEmpty, RawTrie.depth]
          omega
        · have hempf : (l.isEmpty && r.isEmpty) = false := by
            cases h0 : (l.isEmpty && r.isEmpty) <;> simp_all
          simp only [hempf, Bool.false_eq_true, ↓reduceIte]
          omega

private theorem foldl_insert_depth_le (T : Table α) (tr : RawTrie α) (W : Nat)
    (htr : tr.depth ≤ W) (hT : ValidWidth W T) :
    (T.foldl (fun t (p, a) => t.insert p a) tr).depth ≤ W := by
  induction T generalizing tr with
  | nil => exact htr
  | cons hd tl ih =>
    rcases hd with ⟨p, a⟩
    simp only [List.foldl_cons]
    apply ih
    · have hp : p.length ≤ W := hT (p, a) (List.Mem.head _)
      have hins := RawTrie.insert_depth_le tr p a
      omega
    · intro r hr
      exact hT r (List.Mem.tail _ hr)

theorem buildTrie_depth_le {W : Nat} {T : Table α} (hW : ValidWidth W T) :
    (buildTrie T).depth ≤ W :=
  foldl_insert_depth_le T .empty W (Nat.zero_le W) hW

/-! ### Full Normalized Binary Tree (`NormTree`) — Pass 1 Output -/

/-- A full binary tree where every node is either a `.leaf action` (covering an entire
    subtree of addresses) or an internal `.node left right` with two children. -/
inductive NormTree (α : Type) where
  | leaf : α → NormTree α
  | node : NormTree α → NormTree α → NormTree α
  deriving Repr, DecidableEq

/-- Depth of a `NormTree`. -/
def NormTree.depth : NormTree α → Nat
  | .leaf _ => 0
  | .node l r => max l.depth r.depth + 1

/-- Pass 1 (Normalization): expand missing child pointers into `.leaf inherited` without
    increasing tree depth beyond the populated prefixes. -/
def normalize (tr : RawTrie α) (inherited : α) : NormTree α :=
  match tr with
  | .empty => .leaf inherited
  | .node act l r =>
    let cur := act.getD inherited
    if l.isEmpty && r.isEmpty then
      .leaf cur
    else
      .node (normalize l cur) (normalize r cur)

/-- Evaluate a normalized tree `u` on address `x` (total; exact whenever `u.depth ≤ x.length`). -/
def evalNorm (u : NormTree α) (x : Addr) : α :=
  match u, x with
  | .leaf a, _ => a
  | .node l _, [] => evalNorm l []
  | .node l _, false :: xs => evalNorm l xs
  | .node _ r, true :: xs => evalNorm r xs

theorem normalize_depth_le (tr : RawTrie α) (inherited : α) :
    (normalize tr inherited).depth ≤ tr.depth := by
  induction tr generalizing inherited with
  | empty => simp [normalize, NormTree.depth, RawTrie.depth]
  | node act l r ihl ihr =>
    simp only [normalize, RawTrie.depth]
    by_cases hemp : (l.isEmpty && r.isEmpty) = true
    · simp [hemp, NormTree.depth]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte, NormTree.depth]
      have hl := ihl (act.getD inherited)
      have hr := ihr (act.getD inherited)
      omega

/-- Pass 1 preserves exact lookup semantics on every address `x` of length `≥ tr.depth`. -/
theorem evalNorm_normalize (tr : RawTrie α) (inherited : α) (x : Addr)
    (hx : tr.depth ≤ x.length) :
    evalNorm (normalize tr inherited) x = tr.lookup inherited x := by
  induction tr generalizing inherited x with
  | empty => rfl
  | node act l r ihl ihr =>
    simp only [normalize]
    by_cases hemp : (l.isEmpty && r.isEmpty) = true
    · simp only [hemp, ↓reduceIte, evalNorm]
      simp only [Bool.and_eq_true] at hemp
      have hlE : l = .empty := by cases l <;> simp_all [RawTrie.isEmpty]
      have hrE : r = .empty := by cases r <;> simp_all [RawTrie.isEmpty]
      subst hlE hrE
      cases x with
      | nil => rfl
      | cons b xs => cases b <;> rfl
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      simp only [RawTrie.depth, hemp, Bool.false_eq_true, ↓reduceIte] at hx
      cases x with
      | nil =>
        simp only [List.length_nil] at hx
        omega
      | cons b xs =>
        simp only [List.length_cons] at hx
        cases b
        · simp only [evalNorm, RawTrie.lookup]
          apply ihl
          omega
        · simp only [evalNorm, RawTrie.lookup]
          apply ihr
          omega

end VerifiedORTC
