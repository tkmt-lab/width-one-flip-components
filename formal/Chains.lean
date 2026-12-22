import Board

namespace R104

/-- Zero-based coordinates give the same signed difference as the paper's (i,j). -/
def rank {B : Board} (u : Cell B) : Int := (u.1.val : Int) - (u.2.val : Int)

/-- The forward orientation of an adjacent pair with both interior capacities one. -/
def UnitStep (B : Board) (u v : Cell B) : Prop :=
  v.1.val = u.1.val + 1 ∧ v.2.val = u.2.val + 1 ∧
  B.b (u.1.val + 1) = 1 ∧ B.a (u.2.val + 1) = 1

def Link (B : Board) (u v : Cell B) : Prop := UnitStep B u v ∨ UnitStep B v u

abbrev Chain (B : Board) := Walk (Link B)

theorem edge_rank_le {B : Board} (pos : Positive B) {u v : Cell B}
    (e : Edge B u v) : rank u ≤ rank v := by
  have hb := pos.1 (v.1.val + 1) (by have := v.1.isLt; omega)
  have ha := pos.2 (u.2.val + 1) (by have := u.2.isLt; omega)
  unfold rank
  rcases e with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ <;> omega

/-- Equality in the rank inequality singles out the capacity of the actual edge. -/
theorem equal_rank_edge {B : Board} {u v : Cell B}
    (e : Edge B u v) (hr : rank u = rank v) :
    (v.1.val = u.1.val + 1 ∧ v.2.val = u.2.val + 1 ∧ B.a (u.2.val + 1) = 1) ∨
    (u.1.val = v.1.val + 1 ∧ u.2.val = v.2.val + 1 ∧ B.b (v.1.val + 1) = 1) := by
  unfold rank at hr
  rcases e with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr ⟨h, by omega, by omega⟩
  · exact Or.inl ⟨by omega, k, by omega⟩

theorem walk_rank_le {B : Board} (pos : Positive B) {u v : Cell B}
    (w : Walk (Edge B) u v) : rank u ≤ rank v := by
  induction w with
  | refl => exact Int.le_refl _
  | tail _ e ih => exact Int.le_trans ih (edge_rank_le pos e)

theorem mutual_rank_eq {B : Board} (pos : Positive B) {u v : Cell B}
    (h : Mutual (Edge B) u v) : rank u = rank v :=
  Int.le_antisymm (walk_rank_le pos h.1) (walk_rank_le pos h.2)

theorem link_iff_edges {B : Board} (pos : Positive B) {u v : Cell B} :
    Link B u v ↔ Edge B u v ∧ Edge B v u := by
  constructor
  · intro h
    rcases h with ⟨p,q,b,a⟩ | ⟨p,q,b,a⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨by omega,q⟩)),
             Or.inr (Or.inr (Or.inl ⟨p,by omega⟩))⟩
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨p,by omega⟩)),
             Or.inr (Or.inr (Or.inr ⟨by omega,q⟩))⟩
  · rintro ⟨e,f⟩
    have h := Int.le_antisymm (edge_rank_le pos e) (edge_rank_le pos f)
    have he := equal_rank_edge e h
    have hf := equal_rank_edge f h.symm
    rcases he with ⟨p,q,a⟩ | ⟨p,q,b⟩ <;> rcases hf with ⟨p',q',a'⟩ | ⟨p',q',b'⟩
    · exfalso; omega
    · exact Or.inl ⟨p,q,b',a⟩
    · exact Or.inr ⟨p,q,b,a'⟩
    · exfalso; omega

private theorem walk_join {α : Type} {r : α → α → Prop} {x y z : α}
    (h : Walk r x y) (k : Walk r y z) : Walk r x z := by
  induction k with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

/-- A walk between opposite sides of a cut contains a directed crossing of it. -/
private theorem find_crossing {α : Type} {r : α → α → Prop} {s t : α}
    (w : Walk r s t) (P : α → Prop) : P s → ¬ P t →
    ∃ a b, Walk r s a ∧ r a b ∧ Walk r b t ∧ P a ∧ ¬ P b := by
  induction w with
  | refl => intro hs ht; exact False.elim (ht hs)
  | @tail y z path e ih =>
    intro hs ht
    classical
    by_cases hy : P y
    · exact ⟨y,z,path,e,.refl z,hy,ht⟩
    · obtain ⟨a,b,hx,hab,hy',ha,hb⟩ := ih hs hy
      exact ⟨a,b,hx,hab,.tail hy' e,ha,hb⟩

private theorem cell_of_rank_col {B : Board} {x y : Cell B}
    (hr : rank x = rank y) (hc : x.1.val = y.1.val) : x = y := by
  unfold rank at hr
  exact Prod.ext (Fin.ext hc) (Fin.ext (by omega))

/-- On a closed walk every edge has its reverse in the original graph.
    A return walk must cross the cut between the two adjacent columns on the same diagonal. -/
theorem reverse_edge_of_return {B : Board} (pos : Positive B) {p q : Cell B}
    (e : Edge B p q) (ret : Walk (Edge B) q p) : Edge B q p := by
  have hpq := Int.le_antisymm (edge_rank_le pos e) (walk_rank_le pos ret)
  have hpqStep := equal_rank_edge e hpq
  let side := fun z : Cell B =>
    if p.1.val < q.1.val then q.1.val ≤ z.1.val else z.1.val ≤ q.1.val
  have hq : side q := by dsimp [side]; split <;> omega
  have hp : ¬ side p := by dsimp [side]; split <;> omega
  obtain ⟨a,b,hqa,ab,hbp,ha,hb⟩ := find_crossing ret side hq hp
  have h₁ := walk_rank_le pos hqa
  have h₂ := edge_rank_le pos ab
  have h₃ := walk_rank_le pos hbp
  have habStep := equal_rank_edge ab (by omega)
  have hcols : a.1.val = q.1.val ∧ b.1.val = p.1.val := by
    dsimp [side] at ha hb
    by_cases order : p.1.val < q.1.val <;> simp [order] at ha hb <;> omega
  have ea : a = q := cell_of_rank_col (by omega) hcols.1
  have eb : b = p := cell_of_rank_col (by omega) hcols.2
  simpa [ea, eb] using ab

/-- The maximal diagonal chains (including isolated cells) are exactly the SCCs. -/
theorem mutual_iff_chain {B : Board} (pos : Positive B) {u v : Cell B} :
    Mutual (Edge B) u v ↔ Chain B u v := by
  constructor
  · rintro ⟨w,ret⟩
    induction w with
    | refl => exact .refl _
    | @tail y z prev e ih =>
      have zy := walk_join ret prev
      have yx := walk_join (.tail (.refl y) e) ret
      exact .tail (ih yx) ((link_iff_edges pos).2 ⟨e,reverse_edge_of_return pos e zy⟩)
  · intro w
    induction w with
    | refl => exact ⟨.refl _,.refl _⟩
    | @tail y z prev link ih =>
      obtain ⟨e,f⟩ := (link_iff_edges pos).1 link
      exact ⟨.tail ih.1 e,walk_join (.tail (.refl z) f) ih.2⟩

theorem nontrivial_mutual_has_link {B : Board} {p q : Cell B}
    (pos : Positive B) (h : Mutual (Edge B) p q) (hne : p ≠ q) : ∃ v, Link B p v := by
  have ret : Chain B q p := (mutual_iff_chain pos).1 ⟨h.2,h.1⟩
  cases ret with
  | refl => exact False.elim (hne rfl)
  | tail _ step =>
    rcases step with f | b
    · exact ⟨_, Or.inr f⟩
    · exact ⟨_, Or.inl b⟩

#print axioms nontrivial_mutual_has_link
#print axioms edge_rank_le
#print axioms equal_rank_edge
#print axioms mutual_rank_eq
#print axioms link_iff_edges
#print axioms reverse_edge_of_return
#print axioms mutual_iff_chain

end R104
