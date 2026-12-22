import Classification
import Extremal

namespace R104.Extremal

/-- Use pairs of consecutive steps, retaining a side of length two even
when it has no marked internal vertex. -/
def side (k : Nat) : Nat := max 2 (2*k)

def blockCap (k other i : Nat) : Nat :=
  if i % 2 = 1 ∧ i < 2*k then 1 else other

def blockBoard (k l : Nat) : Board :=
  ⟨side k, side l, blockCap k (side l), blockCap l (side k)⟩

private theorem two_le_side (k : Nat) : 2 ≤ side k := Nat.le_max_left _ _
private theorem pairs_le_side (k : Nat) : 2*k ≤ side k := Nat.le_max_right _ _

theorem block_positive (k l : Nat) : Positive (blockBoard k l) := by
  have hk := two_le_side k
  have hl := two_le_side l
  constructor <;> intro i _ <;> simp only [blockBoard, blockCap] <;> split <;> omega

private def evenIndex {k : Nat} (i : Fin k) : Fin (side k) :=
  ⟨2*i.val, by have := i.isLt; have := pairs_le_side k; omega⟩

private theorem even_range (k l : Nat) (p : Fin (side k)) :
    (∃ i : Fin k, evenIndex i = p) ↔
    p.val+1 < side k ∧ blockCap k (side l) (p.val+1) = 1 := by
  have hk := pairs_le_side k
  have hl := two_le_side l
  constructor
  · rintro ⟨i, rfl⟩
    have hi := i.isLt
    change 2*i.val+1 < side k ∧ blockCap k (side l) (2*i.val+1) = 1
    refine ⟨by omega, ?_⟩
    unfold blockCap
    split <;> omega
  · rintro ⟨_, hc⟩
    unfold blockCap at hc
    split at hc
    · rename_i h
      refine ⟨⟨p.val/2, by omega⟩, Fin.ext ?_⟩
      change 2*(p.val/2) = p.val
      omega
    · omega

def blockAxes (k l : Nat) : Axes (blockBoard k l) k l where
  bot := evenIndex
  top := evenIndex
  botStrict := by intros; dsimp [evenIndex]; omega
  topStrict := by intros; dsimp [evenIndex]; omega
  botRange := even_range k l
  topRange := even_range l k

private theorem cap_left (k l : Nat) : blockCap k (side l) 0 = side l := by
  simp [blockCap]

private theorem cap_right (k l : Nat) : blockCap k (side l) (side k) = side l := by
  have hk := pairs_le_side k
  simp [blockCap, Nat.not_lt.mpr hk]

private theorem block_pins {k l : Nat} (p : Cell (blockBoard k l)) (v : Prop) :
    Pins (blockBoard k l) p v := by
  have hi : p.1.val < side k := p.1.isLt
  have hj : p.2.val < side l := p.2.isLt
  simp only [Pins, blockBoard, cap_left, cap_right]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem lift_edges {k l : Nat} {s : Matrix} (hs : Ordered k l s)
    (hk : 0 < k) (hl : 0 < l) {u v : Cell (blockBoard k l)} (e : Edge (blockBoard k l) u v)
    (hu : s (u.1.val/2) (u.2.val/2)) : s (v.1.val/2) (v.2.val/2) := by
  have dm : side k = 2*k := Nat.max_eq_right (by omega)
  have dn : side l = 2*l := Nat.max_eq_right (by omega)
  have ui : u.1.val < 2*k := dm ▸ u.1.isLt
  have uj : u.2.val < 2*l := dn ▸ u.2.isLt
  have vi : v.1.val < 2*k := dm ▸ v.1.isLt
  have vj : v.2.val < 2*l := dn ▸ v.2.isLt
  rcases e with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
  · rw [hj]
    exact hs.rows (by omega) (by omega) (by omega) hu
  · rw [hi]
    exact hs.cols (by omega) (by omega) (by omega) hu
  · change u.2.val = v.2.val + blockCap k (side l) (v.1.val+1) at hj
    unfold blockCap at hj
    split at hj
    · rename_i cond
      have same : v.1.val/2 = u.1.val/2 := by omega
      rw [same]
      exact hs.cols (by omega) (by omega) (by omega) hu
    · omega
  · change v.1.val = u.1.val + blockCap l (side k) (u.2.val+1) at hi
    unfold blockCap at hi
    split at hi
    · rename_i cond
      have same : v.2.val/2 = u.2.val/2 := by omega
      rw [same]
      exact hs.rows (by omega) (by omega) (by omega) hu
    · omega

/-- Duplicating each selected step realizes its whole comparison table.
In either zero case the empty table is realized by the constant false model. -/
theorem block_realizes (k l : Nat) : BlockRealizes k l (blockBoard k l) := by
  intro s hs
  by_cases h : 0 < k ∧ 0 < l
  · refine ⟨fun p => s (p.1.val/2) (p.2.val/2), ⟨?_, fun p => block_pins p _⟩, ?_⟩
    · intro u v e hu
      exact lift_edges hs h.1 h.2 e hu
    · intro i j p pi pj
      dsimp
      have e₁ : p.1.val/2 = i.val := by omega
      have e₂ : p.2.val/2 = j.val := by omega
      rw [e₁, e₂]
  · refine ⟨fun _ => False, ⟨fun _ _ _ hf => hf, fun p => block_pins p _⟩, ?_⟩
    intro i j
    have := i.isLt
    have := j.isLt
    omega

/-- Exactly one representative per connected component, indexed by the
binomial coefficient choose(k+l,k), on the explicit positive-capacity doubled board. -/
theorem block_component_count (k l : Nat) :
    ∃ reps : Fin (binom (k+l) k) → State (blockBoard k l),
      (∀ i j, Connected (blockBoard k l) (reps i).val (reps j).val → i = j) ∧
      ∀ x : State (blockBoard k l), ∃ i, Connected (blockBoard k l) x.val (reps i).val := by
  rw [← routes_eq_binom k l]
  have cl : Classifies (blockBoard k l) := by
    intro x y hx hy
    exact connected_iff_marked (block_positive k l) hx hy
  have hc := sharp (blockAxes k l) (fun _ => rfl) (fun _ => rfl) cl
    (board_order _) (block_realizes k l)
  exact representatives_of_onto hc.1 hc.2

#print axioms block_component_count

/-- On a 2×2 board the all-true table encodes BBAA. Tightening only the
left bottom endpoint from two to one excludes this witness while all binary implications still hold. -/
private def endpointBoard (leftCap : Nat) : Board :=
  ⟨2, 2, fun i => if i = 0 then leftCap else 2, fun _ => 2⟩

theorem endpoint_control :
    Legal (endpointBoard 2) (fun _ => True) ∧
    (∀ p q, Edge (endpointBoard 1) p q → True → True) ∧
    ¬Legal (endpointBoard 1) (fun _ => True) := by
  refine ⟨⟨fun _ _ _ _ => trivial, ?_⟩, fun _ _ _ _ => trivial, ?_⟩
  · intro p
    have hi : p.1.val < 2 := p.1.isLt
    have hj : p.2.val < 2 := p.2.isLt
    simp [Pins, endpointBoard]
  · intro legal
    let p : Cell (endpointBoard 1) := (⟨0, by decide⟩, ⟨1, by decide⟩)
    exact (legal.2 p).1 ⟨rfl, by decide⟩ trivial

#print axioms endpoint_control

#print axioms block_positive
#print axioms blockAxes
#print axioms block_realizes

end R104.Extremal
