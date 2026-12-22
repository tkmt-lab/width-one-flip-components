import Std

/-! Width-one strip. A cell (i,j) uses zero-based indices: it records
whether the (j+1)-st upper step precedes the (i+1)-st lower step.
Only capacities at indices 0 through the corresponding side length are read. -/
namespace R104

structure Board where
  m : Nat
  n : Nat
  b : Nat → Nat
  a : Nat → Nat

abbrev Cell (B : Board) := Fin B.m × Fin B.n

def Positive (B : Board) : Prop :=
  (∀ i, i ≤ B.m → 0 < B.b i) ∧ (∀ j, j ≤ B.n → 0 < B.a j)

def Edge (B : Board) (u v : Cell B) : Prop :=
  (v.1.val = u.1.val + 1 ∧ v.2.val = u.2.val) ∨
  (v.1.val = u.1.val ∧ u.2.val = v.2.val + 1) ∨
  (u.1.val = v.1.val + 1 ∧ u.2.val = v.2.val + B.b (v.1.val + 1)) ∨
  (v.1.val = u.1.val + B.a (u.2.val + 1) ∧ v.2.val = u.2.val + 1)

/-- The four terminal run limits, propagated along their boundary row or column. -/
def Pins (B : Board) (p : Cell B) (v : Prop) : Prop :=
  ((p.1.val = 0 ∧ B.b 0 ≤ p.2.val) → ¬v) ∧
  ((p.1.val + 1 = B.m ∧ p.2.val + B.b B.m < B.n) → v) ∧
  ((p.2.val = 0 ∧ B.a 0 ≤ p.1.val) → v) ∧
  ((p.2.val + 1 = B.n ∧ p.1.val + B.a B.n < B.m) → ¬v)

inductive Walk {α : Type} (r : α → α → Prop) : α → α → Prop where
  | refl (u) : Walk r u u
  | tail {u v w} : Walk r u v → r v w → Walk r u w

def Mutual {α : Type} (r : α → α → Prop) (u v : α) : Prop := Walk r u v ∧ Walk r v u

def Model {α : Type} (r : α → α → Prop) (pins : α → Prop → Prop) (x : α → Prop) : Prop :=
  (∀ u v, r u v → x u → x v) ∧ ∀ p, pins p (x p)

def OneBit {α : Type} (x y : α → Prop) : Prop :=
  ∃ u, ¬(x u ↔ y u) ∧ ∀ v, v ≠ u → (x v ↔ y v)

def Step {α : Type} (r : α → α → Prop) (pins : α → Prop → Prop) (x y : α → Prop) : Prop :=
  Model r pins x ∧ Model r pins y ∧ OneBit x y

abbrev Legal (B : Board) := Model (Edge B) (Pins B)

def Connected (B : Board) (x y : Cell B → Prop) : Prop := Walk (Step (Edge B) (Pins B)) x y

/-- Lower-left ends of the unit-capacity diagonal links. -/
def Marked (B : Board) (p : Cell B) : Prop :=
  p.1.val + 1 < B.m ∧ p.2.val + 1 < B.n ∧ B.b (p.1.val + 1) = 1 ∧ B.a (p.2.val + 1) = 1

end R104
