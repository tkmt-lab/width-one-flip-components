import Chains
import Connectivity

namespace R104

private theorem edge_iff_on_link {B : Board} {x : Cell B → Prop} (hx : Legal B x)
    {p q : Cell B} (hpq : UnitStep B p q) : x p ↔ x q := by
  obtain ⟨hi, hj, hb, ha⟩ := hpq
  exact ⟨hx.1 p q (Or.inr (Or.inr (Or.inr ⟨by omega, hj⟩))),
         hx.1 q p (Or.inr (Or.inr (Or.inl ⟨hi, by omega⟩)))⟩

private theorem marked_of_unit {B : Board} {p q : Cell B} (h : UnitStep B p q) :
    Marked B p := by
  have h₁ := q.1.isLt
  have h₂ := q.2.isLt
  obtain ⟨hi, hj, hb, ha⟩ := h
  exact ⟨by omega, by omega, hb, ha⟩

private theorem agree_on_link {B : Board} {x y : Cell B → Prop}
    (hx : Legal B x) (hy : Legal B y) (hm : ∀ p, Marked B p → (x p ↔ y p))
    {p q : Cell B} (h : Link B p q) : x p ↔ y p := by
  rcases h with h | h
  · exact hm p (marked_of_unit h)
  · exact (edge_iff_on_link hx h).symm.trans
      ((hm q (marked_of_unit h)).trans (edge_iff_on_link hy h))

private theorem agree_on_chain {B : Board} {x y : Cell B → Prop}
    (hx : Legal B x) (hy : Legal B y) (hm : ∀ p, Marked B p → (x p ↔ y p))
    {p q : Cell B} (h : Chain B p q) : p = q ∨ (x p ↔ y p) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail path link ih =>
    rcases ih with rfl | ha
    · exact Or.inr (agree_on_link hx hy hm link)
    · exact Or.inr ha

private def cellList (B : Board) : List (Cell B) :=
  (List.finRange B.m).flatMap fun i => (List.finRange B.n).map (fun j => (i,j))

private theorem coversCell (B : Board) (p : Cell B) : p ∈ cellList B := by
  obtain ⟨i,j⟩ := p
  simp [cellList]

/-- For two legal states, just the lower-left bits of the capacity-one links
determine whether legal single-cell updates connect them. -/
theorem connected_iff_marked {B : Board} (pos : Positive B) {x y : Cell B → Prop}
    (hx : Legal B x) (hy : Legal B y) :
    Connected B x y ↔ ∀ p, Marked B p → (x p ↔ y p) := by
  rw [Connected, connected_iff_frozen (cellList B) (coversCell B) hx hy]
  constructor
  · intro hf p hp
    obtain ⟨hi, hj, hb, ha⟩ := hp
    let q : Cell B := (⟨p.1.val+1,hi⟩, ⟨p.2.val+1,hj⟩)
    have link : UnitStep B p q := ⟨rfl, rfl, hb, ha⟩
    have diff : p ≠ q := by
      intro eq
      have := congrArg (fun z : Cell B => z.1.val) eq
      change p.1.val = p.1.val + 1 at this
      omega
    exact hf p q diff ((mutual_iff_chain pos).mpr (.tail (.refl _) (Or.inl link)))
  · intro hm p q diff hmut
    exact (agree_on_chain hx hy hm ((mutual_iff_chain pos).mp hmut)).resolve_left diff

#print axioms connected_iff_marked

end R104
