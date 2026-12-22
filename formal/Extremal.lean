import Board

namespace R104.Extremal

/-- Pascal's recurrence for binom(k+l,k), with the two monochromatic boundaries. -/
def routes : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | k+1, l+1 => routes k (l+1) + routes (k+1) l

/-- Standard row/column indexing of Pascal's triangle, with zero above the diagonal. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

private theorem binom_above : ∀ n k, n < k → binom n k = 0
  | _, 0, h => by omega
  | 0, _+1, _ => by simp [binom]
  | n+1, k+1, h => by
    simp only [binom, binom_above n k (by omega), binom_above n (k+1) (by omega),
      Nat.zero_add]

private theorem binom_self : ∀ n, binom n n = 1
  | 0 => by simp [binom]
  | n+1 => by simp [binom, binom_self n, binom_above n (n+1) (by omega)]

theorem routes_eq_binom : ∀ k l, routes k l = binom (k+l) k
  | 0, l => by simp [routes, binom]
  | k+1, 0 => by simp [routes, binom_self]
  | k+1, l+1 => by
    rw [routes, routes_eq_binom k (l+1), routes_eq_binom (k+1) l]
    rw [show k+1+(l+1) = (k+1+l)+1 by omega, binom]
    rw [show k+(l+1) = k+1+l by omega]

abbrev Matrix := Nat → Nat → Prop
def tailA (s : Matrix) : Matrix := fun i j => s (i+1) j
def tailB (s : Matrix) : Matrix := fun i j => s i (j+1)

structure Ordered (k l : Nat) (s : Matrix) : Prop where
  rows : ∀ {i i' j}, i ≤ i' → i' < k → j < l → s i j → s i' j
  cols : ∀ {i j j'}, j ≤ j' → j' < l → i < k → s i j' → s i j

def Agree (k l : Nat) (s t : Matrix) : Prop :=
  ∀ i j, i < k → j < l → (s i j ↔ t i j)

private theorem shiftA {s : Matrix} (h : Ordered (k+1) l s) :
    Ordered k l (tailA s) :=
  ⟨fun h₁ h₂ h₃ => h.rows (Nat.succ_le_succ h₁) (Nat.succ_lt_succ h₂) h₃,
   fun h₁ h₂ h₃ => h.cols h₁ h₂ (Nat.succ_lt_succ h₃)⟩

private theorem shiftB {s : Matrix} (h : Ordered k (l+1) s) :
    Ordered k l (tailB s) :=
  ⟨fun h₁ h₂ h₃ => h.rows h₁ h₂ (Nat.succ_lt_succ h₃),
   fun h₁ h₂ h₃ => h.cols (Nat.succ_le_succ h₁) (Nat.succ_lt_succ h₂) h₃⟩

noncomputable section
open Classical
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- False at (0,0) removes the first A; true removes the first B. -/
def pack : Nat → Nat → Matrix → Nat
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | k+1, l+1, s => if s 0 0 then routes k (l+1) + pack (k+1) l (tailB s)
                     else pack k (l+1) (tailA s)

theorem pack_lt : ∀ k l s, pack k l s < routes k l
  | 0, _, _ => by simp [pack, routes]
  | _+1, 0, _ => by simp [pack, routes]
  | k+1, l+1, s => by
    have ha := pack_lt k (l+1) (tailA s)
    have hb := pack_lt (k+1) l (tailB s)
    simp only [pack, routes]
    split <;> omega

theorem pack_congr : ∀ k l s t, Agree k l s t → pack k l s = pack k l t
  | 0, _, _, _, _ => by simp [pack]
  | _+1, 0, _, _, _ => by simp [pack]
  | k+1, l+1, s, t, h => by
    have h₀ := h 0 0 (by omega) (by omega)
    by_cases c : s 0 0
    · have ht := h₀.mp c
      simp only [pack, ite_eq_left c, ite_eq_left ht]
      have h' := pack_congr (k+1) l (tailB s) (tailB t)
        (fun i j hi hj => h i (j+1) hi (by omega))
      omega
    · have ht : ¬ t 0 0 := fun hc => c (h₀.mpr hc)
      simp only [pack, ite_eq_right c, ite_eq_right ht]
      exact pack_congr k (l+1) (tailA s) (tailA t)
        (fun i j hi hj => h (i+1) j (by omega) hj)

theorem agree_of_pack : ∀ k l s t, Ordered k l s → Ordered k l t →
    pack k l s = pack k l t → Agree k l s t
  | 0, _, _, _, _, _, _ => by intro i j hi; omega
  | _+1, 0, _, _, _, _, _ => by intro i j hi hj; omega
  | k+1, l+1, s, t, hs, ht, he => by
    have ha := pack_lt k (l+1) (tailA s)
    have hb := pack_lt k (l+1) (tailA t)
    by_cases c : s 0 0 <;> by_cases d : t 0 0
    · simp only [pack, ite_eq_left c, ite_eq_left d] at he
      have rem := agree_of_pack (k+1) l (tailB s) (tailB t)
        (shiftB hs) (shiftB ht) (by omega)
      intro i j hi hj
      cases j with
      | zero => exact ⟨fun _ => ht.rows (Nat.zero_le _) hi (by omega) d,
                        fun _ => hs.rows (Nat.zero_le _) hi (by omega) c⟩
      | succ j => exact rem i j hi (by omega)
    · simp only [pack, ite_eq_left c, ite_eq_right d] at he
      omega
    · simp only [pack, ite_eq_right c, ite_eq_left d] at he
      omega
    · simp only [pack, ite_eq_right c, ite_eq_right d] at he
      have rem := agree_of_pack k (l+1) (tailA s) (tailA t) (shiftA hs) (shiftA ht) he
      intro i j hi hj
      cases i with
      | zero =>
        exact ⟨fun h => False.elim (c (hs.cols (Nat.zero_le _) hj hi h)),
               fun h => False.elim (d (ht.cols (Nat.zero_le _) hj hi h))⟩
      | succ i => exact rem i j (by omega) hj

/-- Build a monotone comparison table of every possible rank. -/
theorem pack_onto : ∀ k l r, r < routes k l →
    ∃ s, Ordered k l s ∧ pack k l s = r
  | 0, l, r, hr => by
    refine ⟨fun _ _ => False, ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩, ?_⟩
    simp only [routes] at hr
    simp only [pack]
    omega
  | k+1, 0, r, hr => by
    refine ⟨fun _ _ => False, ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩, ?_⟩
    simp only [routes] at hr
    simp only [pack]
    omega
  | k+1, l+1, r, hr => by
    simp only [routes] at hr
    by_cases under : r < routes k (l+1)
    · obtain ⟨s, hs, he⟩ := pack_onto k (l+1) r under
      let u : Matrix := fun i j => 0 < i ∧ s (i-1) j
      refine ⟨u, ?_, ?_⟩
      · constructor
        · intro i i' j h₁ h₂ h₃ h
          exact ⟨by have := h.1; omega, hs.rows (by omega) (by omega) h₃ h.2⟩
        · intro i j j' h₁ h₂ h₃ h
          exact ⟨h.1, hs.cols h₁ h₂ (by have := h.1; omega) h.2⟩
      · have h₀ : ¬ u 0 0 := fun h => by have := h.1; omega
        have hShift : tailA u = s := by funext i j; simp [tailA, u]
        simp only [pack, ite_eq_right h₀, hShift, he]
    · obtain ⟨s, hs, he⟩ := pack_onto (k+1) l (r - routes k (l+1)) (by omega)
      let u : Matrix := fun i j => j = 0 ∨ s i (j-1)
      refine ⟨u, ?_, ?_⟩
      · constructor
        · intro i i' j h₁ h₂ h₃ h
          by_cases z : j = 0
          · exact Or.inl z
          · exact Or.inr (hs.rows h₁ h₂ (by omega) (h.resolve_left z))
        · intro i j j' h₁ h₂ h₃ h
          by_cases z : j = 0
          · exact Or.inl z
          · have z' : j' ≠ 0 := by omega
            exact Or.inr (hs.cols (by omega) (by omega) h₃ (h.resolve_left z'))
      · have h₀ : u 0 0 := Or.inl rfl
        have hShift : tailB u = s := by funext i j; simp [tailB, u]
        simp only [pack, ite_eq_left h₀, hShift, he]
        omega

/-- Increasing zero-based representatives of the positive-position tight interior vertices. -/
structure Axes (B : Board) (k l : Nat) where
  bot : Fin k → Fin B.m
  top : Fin l → Fin B.n
  botStrict : ∀ {i j}, i.val < j.val → (bot i).val < (bot j).val
  topStrict : ∀ {i j}, i.val < j.val → (top i).val < (top j).val
  botRange : ∀ p : Fin B.m, (∃ i, bot i = p) ↔ p.val + 1 < B.m ∧ B.b (p.val+1) = 1
  topRange : ∀ p : Fin B.n, (∃ j, top j = p) ↔ p.val + 1 < B.n ∧ B.a (p.val+1) = 1

def projection (A : Axes B k l) (x : Cell B → Prop) : Matrix := fun i j =>
  if hi : i < k then
    if hj : j < l then x (A.bot ⟨i,hi⟩, A.top ⟨j,hj⟩) else False
  else False

def BoardOrder (B : Board) : Prop :=
  ∀ x, Legal B x →
  (∀ (u v : Fin B.m) (j : Fin B.n), u.val ≤ v.val → x (u,j) → x (v,j)) ∧
  (∀ (i : Fin B.m) (u v : Fin B.n), u.val ≤ v.val → x (i,v) → x (i,u))

theorem board_order (B : Board) : BoardOrder B := by
  intro x hx
  constructor
  · intro u v j huv
    have go : ∀ (d : Nat) (a b : Fin B.m),
        b.val = a.val + d → x (a,j) → x (b,j) := by
      intro d
      induction d with
      | zero =>
        intro a b eq ha
        have h : b = a := Fin.ext (by omega)
        simpa [h] using ha
      | succ d ih =>
        intro a b eq ha
        let c : Fin B.m := ⟨a.val+d, by have := b.isLt; omega⟩
        have hc := ih a c rfl ha
        exact hx.1 (c,j) (b,j) (Or.inl ⟨by change b.val = a.val+d+1; omega, rfl⟩) hc
    exact go (v.val-u.val) u v (by omega)
  · intro i u v huv
    have go : ∀ (d : Nat) (a b : Fin B.n),
        b.val = a.val + d → x (i,b) → x (i,a) := by
      intro d
      induction d with
      | zero =>
        intro a b eq hb
        have h : b = a := Fin.ext (by omega)
        simpa [h] using hb
      | succ d ih =>
        intro a b eq hb
        let c : Fin B.n := ⟨a.val+d, by have := b.isLt; omega⟩
        have hc := hx.1 (i,b) (i,c) (Or.inr (Or.inl
          ⟨rfl, by change b.val = a.val+d+1; omega⟩)) hb
        exact ih a c rfl hc
    exact go (v.val-u.val) u v (by omega)

theorem projection_ordered (A : Axes B k l) (mon : BoardOrder B)
    (hx : Legal B x) : Ordered k l (projection A x) := by
  constructor
  · intro i i' j h₁ h₂ h₃
    have hi : i < k := by omega
    simp only [projection, dite_eq_left hi, dite_eq_left h₂, dite_eq_left h₃]
    apply (mon x hx).1
    by_cases he : i = i'
    · subst i'; exact Nat.le_refl _
    · exact Nat.le_of_lt (A.botStrict (show i < i' by omega))
  · intro i j j' h₁ h₂ h₃
    have hj : j < l := by omega
    simp only [projection, dite_eq_left hj, dite_eq_left h₂, dite_eq_left h₃]
    apply (mon x hx).2
    by_cases he : j = j'
    · subst j'; exact Nat.le_refl _
    · exact Nat.le_of_lt (A.topStrict (show j < j' by omega))

def Classifies (B : Board) : Prop := ∀ x y, Legal B x → Legal B y →
  (Connected B x y ↔ ∀ p, Marked B p → (x p ↔ y p))

theorem projected_agreement (A : Axes B k l) (x y : Cell B → Prop) :
    Agree k l (projection A x) (projection A y) ↔
    ∀ p, Marked B p → (x p ↔ y p) := by
  constructor
  · intro h p hp
    obtain ⟨hi,hj,hb,ha⟩ := hp
    obtain ⟨i,ei⟩ := (A.botRange p.1).mpr ⟨hi,hb⟩
    obtain ⟨j,ej⟩ := (A.topRange p.2).mpr ⟨hj,ha⟩
    simpa [projection, i.isLt, j.isLt, ei, ej] using h i.val j.val i.isLt j.isLt
  · intro h i j hi hj
    let I : Fin k := ⟨i,hi⟩
    let J : Fin l := ⟨j,hj⟩
    have hb := (A.botRange (A.bot I)).mp ⟨I,rfl⟩
    have ha := (A.topRange (A.top J)).mp ⟨J,rfl⟩
    have hp : Marked B (A.bot I, A.top J) := ⟨hb.1, ha.1, hb.2, ha.2⟩
    simpa [projection,hi,hj,I,J] using h _ hp

abbrev State (B : Board) := {x : Cell B → Prop // Legal B x}

/-- A bounded complete component label is an injection of components into Fin N. -/
def Complete (B : Board) {N : Nat} (f : State B → Fin N) : Prop :=
  ∀ x y, Connected B x.val y.val ↔ f x = f y

def label (A : Axes B k l) (x : State B) : Fin (routes k l) :=
  ⟨pack k l (projection A x.val), pack_lt ..⟩

theorem upper_bound (A : Axes B k l) (cl : Classifies B) (mon : BoardOrder B) :
    Complete B (label A) := by
  intro x y
  rw [cl x.val y.val x.property y.property, ← projected_agreement A x.val y.val]
  constructor
  · intro h
    exact Fin.ext (pack_congr k l _ _ h)
  · intro h
    exact agree_of_pack k l _ _ (projection_ordered A mon x.property)
      (projection_ordered A mon y.property) (congrArg Fin.val h)

def BlockRealizes (k l : Nat) (B : Board) : Prop :=
  ∀ s : Matrix, Ordered k l s → ∃ x, Legal B x ∧
    ∀ (i : Fin k) (j : Fin l) (p : Cell B),
      p.1.val = 2*i.val → p.2.val = 2*j.val → (x p ↔ s i.val j.val)

/-- For axes at 0,2,... the lift realizes every rank, including the empty-axis case. -/
theorem sharp (A : Axes B k l)
    (hb : ∀ i, (A.bot i).val = 2*i.val) (ha : ∀ j, (A.top j).val = 2*j.val)
    (cl : Classifies B) (mon : BoardOrder B) (lift : BlockRealizes k l B) :
    Complete B (label A) ∧ ∀ t, ∃ x, label A x = t := by
  refine ⟨upper_bound A cl mon, ?_⟩
  intro t
  obtain ⟨s,hs,e⟩ := pack_onto k l t.val t.isLt
  obtain ⟨x,hx,matchBits⟩ := lift s hs
  refine ⟨⟨x,hx⟩, Fin.ext ?_⟩
  change pack k l (projection A x) = t.val
  rw [← e]
  apply pack_congr
  intro i j hi hj
  let I : Fin k := ⟨i,hi⟩
  let J : Fin l := ⟨j,hj⟩
  simpa [projection,hi,hj,I,J] using matchBits I J (A.bot I, A.top J) (hb I) (ha J)


/-- Any family with at most one representative in each component has the numeric upper bound. -/
theorem representative_bound {N r : Nat} {f : State B → Fin N}
    (hf : Complete B f) (reps : Fin r → State B)
    (separated : ∀ i j, Connected B (reps i).val (reps j).val → i = j) : r ≤ N := by
  let labels := List.ofFn (fun i => f (reps i))
  have distinct : labels.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj h
    have ii : i < r := by simpa [labels] using hi
    have jj : j < r := by simpa [labels] using hj
    have hlabel : f (reps ⟨i,ii⟩) = f (reps ⟨j,jj⟩) := by
      simpa only [labels, List.getElem_ofFn] using h
    exact congrArg Fin.val (separated ⟨i,ii⟩ ⟨j,jj⟩ ((hf _ _).mpr hlabel))
  have sub : labels ⊆ List.finRange N := fun _ _ => List.mem_finRange _
  simpa [labels] using distinct.length_le_of_subset sub

theorem component_bound (A : Axes B k l) (cl : Classifies B) (reps : Fin r → State B)
    (separated : ∀ i j, Connected B (reps i).val (reps j).val → i = j) :
    r ≤ routes k l :=
  representative_bound (upper_bound A cl (board_order B)) reps separated

/-- Surjectivity of complete labels supplies a transversal on the attaining board. -/
theorem representatives_of_onto {N : Nat} {f : State B → Fin N} (hf : Complete B f)
    (onto : ∀ t, ∃ x, f x = t) :
    ∃ reps : Fin N → State B,
      (∀ i j, Connected B (reps i).val (reps j).val → i = j) ∧
      ∀ x : State B, ∃ i, Connected B x.val (reps i).val := by
  let reps := fun t => Classical.choose (onto t)
  have eqn (t : Fin N) : f (reps t) = t := Classical.choose_spec (onto t)
  refine ⟨reps, ?_, ?_⟩
  · intro i j h
    simpa only [eqn] using (hf _ _).mp h
  · intro x
    exact ⟨f x, (hf _ _).mpr (eqn (f x)).symm⟩

#print axioms routes_eq_binom
#print axioms board_order
#print axioms representative_bound
#print axioms component_bound
#print axioms representatives_of_onto
#print axioms pack_lt
#print axioms pack_congr
#print axioms agree_of_pack
#print axioms pack_onto
#print axioms projection_ordered
#print axioms projected_agreement
#print axioms upper_bound
#print axioms sharp

end
end R104.Extremal
