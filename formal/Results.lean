import Blocks
import Classification

namespace R104.Extremal

def positions (n : Nat) (cap : Nat → Nat) : List (Fin n) :=
  (List.finRange n).filter fun p => decide (p.val + 1 < n ∧ cap (p.val + 1) = 1)

private theorem positions_sorted (n : Nat) (cap : Nat → Nat) :
    (positions n cap).Pairwise (fun p q => p.val < q.val) := by
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa using hij

private theorem positions_range (n : Nat) (cap : Nat → Nat) (p : Fin n) :
    (∃ i, (positions n cap).get i = p) ↔ p.val + 1 < n ∧ cap (p.val + 1) = 1 := by
  rw [← List.mem_iff_get]
  simp [positions]

def boardAxes (B : Board) :
    Axes B (positions B.m B.b).length (positions B.n B.a).length where
  bot := (positions B.m B.b).get
  top := (positions B.n B.a).get
  botStrict := fun {i j} => List.pairwise_iff_getElem.mp (positions_sorted B.m B.b)
    i.val j.val i.isLt j.isLt
  topStrict := fun {i j} => List.pairwise_iff_getElem.mp (positions_sorted B.n B.a)
    i.val j.val i.isLt j.isLt
  botRange := positions_range B.m B.b
  topRange := positions_range B.n B.a

/-- The number of pairwise disconnected legal representatives on this board is
bounded by the Pascal number indexed by the actual two lists of marked positions. -/
theorem board_component_bound {B : Board} (pos : Positive B) {r : Nat}
    (reps : Fin r → State B)
    (sep : ∀ i j, Connected B (reps i).val (reps j).val → i = j) :
    r ≤ binom ((positions B.m B.b).length + (positions B.n B.a).length)
      (positions B.m B.b).length := by
  rw [← routes_eq_binom]
  apply component_bound (boardAxes B) _ reps sep
  intro x y hx hy
  exact connected_iff_marked pos hx hy

/-- For every pair of cardinalities this particular positive board has exactly
those marked axes and a full, separated family of the predicted size. -/
theorem sharp_for_all (k l : Nat) :
    ∃ B : Board, 2 ≤ B.m ∧ 2 ≤ B.n ∧ Positive B ∧ Nonempty (Axes B k l) ∧
      ∃ reps : Fin (binom (k+l) k) → State B,
        (∀ i j, Connected B (reps i).val (reps j).val → i = j) ∧
        ∀ x : State B, ∃ i, Connected B x.val (reps i).val :=
  ⟨blockBoard k l, Nat.le_max_left _ _, Nat.le_max_left _ _, block_positive k l,
   ⟨blockAxes k l⟩, block_component_count k l⟩

#print axioms board_component_bound
#print axioms sharp_for_all

end R104.Extremal
