import Board

namespace R104

variable {α : Type} {r : α → α → Prop} {pins : α → Prop → Prop}
variable {x y : α → Prop}

/-- The coordinate shared by any two distinct mutually reachable vertices is frozen. -/
def FrozenAgree (r : α → α → Prop) (x y : α → Prop) : Prop :=
  ∀ u v, u ≠ v → Mutual r u v → (x u ↔ y u)

private theorem joinWalk {E : α → α → Prop} {a b c : α}
    (h : Walk E a b) (k : Walk E b c) : Walk E a c := by
  induction k with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

private theorem propagates (hx : Model r pins x) {a b : α}
    (h : Walk r a b) : x a → x b := by
  induction h with
  | refl => exact id
  | tail _ e ih => exact fun hxa => hx.1 _ _ e (ih hxa)

private theorem mutualValue (hx : Model r pins x) {a b : α}
    (h : Mutual r a b) : x a ↔ x b :=
  ⟨propagates hx h.1, propagates hx h.2⟩

theorem step_frozen (h : Step r pins x y) : FrozenAgree r x y := by
  obtain ⟨hx, hy, k, _, unchanged⟩ := h
  intro u v huv hm
  by_cases hk : u = k
  · have hvk : v ≠ k := fun e => huv (hk.trans e.symm)
    exact (mutualValue hx hm).trans ((unchanged v hvk).trans (mutualValue hy hm).symm)
  · exact unchanged u hk

theorem walk_frozen (h : Walk (Step r pins) x y) : FrozenAgree r x y := by
  induction h with
  | refl => exact fun _ _ _ _ => Iff.rfl
  | tail _ e ih => exact fun u v hn hm => (ih u v hn hm).trans (step_frozen e u v hn hm)

/-- Clearing a predecessor-closed set preserves implications. Unary constraints are
preserved when the second legal endpoint witnesses false on every cleared vertex. -/
private def clearOn (x : α → Prop) (d : α → Prop) (p : α) : Prop := x p ∧ ¬ d p

private theorem clearModel {d : α → Prop}
    (hx : Model r pins x) (hy : Model r pins y)
    (down : ∀ p q, r p q → d q → d p) (off : ∀ p, d p → ¬ y p) :
    Model r pins (clearOn x d) := by
  constructor
  · intro p q e h
    exact ⟨hx.1 p q e h.1, fun hd => h.2 (down p q e hd)⟩
  · intro p
    by_cases h : d p
    · have heq : clearOn x d p ↔ y p :=
        ⟨fun z => False.elim (z.2 h), fun z => False.elim (off p h z)⟩
      rw [propext heq]
      exact hy.2 p
    · have heq : clearOn x d p ↔ x p := ⟨And.left, fun z => ⟨z, h⟩⟩
      rw [propext heq]
      exact hx.2 p

/-- Intermediate legal endpoints that let the induction discard vertex v. -/
private def SplitAt (r : α → α → Prop) (pins : α → Prop → Prop)
    (x y : α → Prop) (v : α) : Prop :=
  ∃ s t, Step r pins s t ∧ (x v ↔ s v) ∧ (t v ↔ y v) ∧
    ∀ p, (x p ↔ y p) → (x p ↔ s p) ∧ (t p ↔ y p)

private theorem splitTrue (hx : Model r pins x) (hy : Model r pins y)
    (agree : FrozenAgree r x y) {v : α} (hv : x v) (hn : ¬ y v) :
    SplitAt r pins x y v := by
  let pred := fun p => Walk r p v
  let strict := fun p => pred p ∧ p ≠ v
  have predDown : ∀ p q, r p q → pred q → pred p :=
    fun _ _ e h => joinWalk (.tail (.refl _) e) h
  have strictDown : ∀ p q, r p q → strict q → strict p := by
    intro p q e h
    refine ⟨predDown p q e h.1, ?_⟩
    intro he
    subst p
    exact hn ((agree v q (Ne.symm h.2) ⟨.tail (.refl _) e, h.1⟩).mp hv)
  have off : ∀ p, pred p → ¬ y p := fun _ h z => hn (propagates hy h z)
  have noStrict : ¬ strict v := fun h => h.2 rfl
  have predSelf : pred v := .refl v
  let s := clearOn x strict
  let t := clearOn x pred
  have hsv : s v := ⟨hv, noStrict⟩
  have htv : ¬ t v := fun h => h.2 predSelf
  refine ⟨s, t, ⟨clearModel hx hy strictDown (fun p h => off p h.1),
    clearModel hx hy predDown off, v, fun h => htv (h.mp hsv), ?_⟩,
    ⟨fun _ => hsv, And.left⟩, ⟨fun h => False.elim (htv h), fun h => False.elim (hn h)⟩, ?_⟩
  · intro p hp
    exact ⟨fun h => ⟨h.1, fun z => h.2 ⟨z, hp⟩⟩, fun h => ⟨h.1, fun z => h.2 z.1⟩⟩
  · intro p he
    exact ⟨⟨fun h => ⟨h, fun z => off p z.1 (he.mp h)⟩, And.left⟩,
      ⟨fun h => he.mp h.1, fun h => ⟨he.mpr h, fun z => off p z h⟩⟩⟩

private theorem reverseStep {s t : α → Prop} (h : Step r pins s t) :
    Step r pins t s := by
  obtain ⟨hs, ht, p, hp, he⟩ := h
  exact ⟨ht, hs, p, fun e => hp e.symm, fun q hq => (he q hq).symm⟩

private theorem splitDifferent (hx : Model r pins x) (hy : Model r pins y)
    (agree : FrozenAgree r x y) {v : α} (hne : ¬ (x v ↔ y v)) :
    SplitAt r pins x y v := by
  classical
  by_cases hv : x v
  · exact splitTrue hx hy agree hv (fun h => hne ⟨fun _ => h, fun _ => hv⟩)
  · have hyv : y v := Classical.byContradiction fun hn =>
      hne ⟨fun h => False.elim (hv h), fun h => False.elim (hn h)⟩
    obtain ⟨s,t,he,hs,ht,keep⟩ := splitTrue hy hx (fun u w h m => (agree u w h m).symm) hyv hv
    exact ⟨t,s,reverseStep he,ht.symm,hs.symm, fun p h =>
      ⟨(keep p h.symm).2.symm, (keep p h.symm).1.symm⟩⟩

private theorem walkOfCover (vertices : List α) (hx : Model r pins x)
    (hy : Model r pins y) (agree : FrozenAgree r x y)
    (cover : ∀ p, ¬ (x p ↔ y p) → p ∈ vertices) : Walk (Step r pins) x y := by
  classical
  induction vertices generalizing x y with
  | nil =>
    have eq : x = y := funext fun p => propext (Classical.byContradiction fun h =>
      List.not_mem_nil (cover p h))
    subst y
    exact .refl _
  | cons v rest ih =>
    have subpath {a b : α → Prop} (ha : Model r pins a) (hb : Model r pins b)
        (same : a v ↔ b v) (keep : ∀ p, (x p ↔ y p) → (a p ↔ b p)) :
        Walk (Step r pins) a b := by
      apply ih ha hb (fun p q hn hm => keep p (agree p q hn hm))
      intro p hd
      rcases List.mem_cons.mp (cover p (fun h => hd (keep p h))) with h | h
      · subst p
        exact False.elim (hd same)
      · exact h
    by_cases hv : x v ↔ y v
    · exact subpath hx hy hv (fun _ h => h)
    · obtain ⟨s,t,h,hs,ht,keep⟩ := splitDifferent hx hy agree hv
      have left := subpath hx h.1 hs (fun p he => (keep p he).1)
      have right := subpath h.2.1 hy ht (fun p he => (keep p he).2)
      exact joinWalk (.tail left h) right

/-- On a finite set of Boolean variables with implications and arbitrary unary
constraints, the values on nonsingleton SCCs classify the reconfiguration components. -/
theorem connected_iff_frozen (vertices : List α) (covers : ∀ u, u ∈ vertices)
    (hx : Model r pins x) (hy : Model r pins y) :
    Walk (Step r pins) x y ↔ FrozenAgree r x y :=
  ⟨walk_frozen, fun h => walkOfCover vertices hx hy h (fun p _ => covers p)⟩

#print axioms step_frozen
#print axioms walk_frozen
#print axioms connected_iff_frozen

end R104
