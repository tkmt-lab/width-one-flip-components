import Board

namespace R104

/-- h i counts the B's before A number i+1. A cell's row j tests threshold j+1. -/
def threshold (B : Board) (h : Fin B.m → Nat) (p : Cell B) : Prop :=
  p.2.val < h p.1

/-- Intrinsic conditions on a height sequence. At an upper interior vertex j+1,
    a constant run of a(j+1)+1 consecutive A's is forbidden. Monotonicity
    lets us test constancy at the two ends of that run. -/
structure HeightRules (B : Board) (h : Fin B.m → Nat) : Prop where
  ordered : ∀ i k : Fin B.m, i.val ≤ k.val → h i ≤ h k
  bottom : ∀ i k : Fin B.m, k.val = i.val + 1 → h k ≤ h i + B.b (i.val+1)
  top : ∀ (i k : Fin B.m) (j : Fin B.n), j.val+1 < B.n →
    k.val = i.val + B.a (j.val+1) → ¬(h i = j.val+1 ∧ h k = j.val+1)
  bottomLeft : ∀ i : Fin B.m, i.val = 0 → h i ≤ B.b 0
  bottomRight : ∀ i : Fin B.m, i.val+1 = B.m → B.n ≤ h i + B.b B.m
  topLeft : ∀ i : Fin B.m, h i = 0 → i.val < B.a 0
  topRight : ∀ i : Fin B.m, h i = B.n → B.m ≤ i.val + B.a B.n

/-- The upper window in HeightRules is equivalent to the direct bound on the
    number of A's in any interval of a single interior height. -/
theorem window_iff_run_span {m level cap : Nat} (h : Fin m → Nat)
    (ordered : ∀ i k : Fin m, i.val ≤ k.val → h i ≤ h k) :
    (∀ i k : Fin m, k.val = i.val+cap → ¬ (h i=level ∧ h k=level)) ↔
    (∀ i k : Fin m, i.val ≤ k.val → h i=level → h k=level →
      k.val+1 ≤ i.val+cap) := by
  constructor
  · intro window i k hik hi hk
    apply Classical.byContradiction
    intro wide
    let t : Fin m := ⟨i.val+cap, by have := k.isLt; omega⟩
    have lower := ordered i t (show i.val ≤ i.val+cap by omega)
    have upper := ordered t k (show i.val+cap ≤ k.val by omega)
    exact window i t rfl ⟨hi,by omega⟩
  · intro span i k width
    rintro ⟨hi,hk⟩
    have := span i k (by omega) hi hk
    omega

private theorem ordered_of_adjacent {m : Nat} (h : Fin m → Nat)
    (step : ∀ i k : Fin m, k.val = i.val+1 → h i ≤ h k)
    (i k : Fin m) (hik : i.val ≤ k.val) : h i ≤ h k := by
  have along : ∀ d (t : Fin m), t.val = i.val+d → h i ≤ h t := by
    intro d
    induction d with
    | zero =>
      intro t e
      have eq : t = i := Fin.ext (by omega)
      simpa only [eq] using Nat.le_refl (h i)
    | succ d ih =>
      intro t e
      let r : Fin m := ⟨i.val+d, by have := t.isLt; omega⟩
      exact Nat.le_trans (ih r rfl) (step r t (by dsimp [r]; omega))
  exact along (k.val-i.val) k (by omega)

theorem heightRules_imply_legal {B : Board} {h : Fin B.m → Nat}
    (bounded : ∀ i, h i ≤ B.n) (H : HeightRules B h) : Legal B (threshold B h) := by
  constructor
  · intro u v edge xu
    change u.2.val < h u.1 at xu
    change v.2.val < h v.1
    rcases edge with ⟨ei, ej⟩ | ⟨ei, ej⟩ | ⟨ei, ej⟩ | ⟨ei, ej⟩
    · have := H.ordered u.1 v.1 (by omega)
      omega
    · have eq : v.1 = u.1 := Fin.ext ei
      rw [eq]
      omega
    · have := H.bottom v.1 u.1 ei
      omega
    · have := H.ordered u.1 v.1 (by omega)
      have neg := H.top u.1 v.1 u.2 (by have := v.2.isLt; omega) ei
      omega
  · intro p
    unfold Pins
    change ((p.1.val=0 ∧ B.b 0 ≤ p.2.val) → ¬(p.2.val < h p.1)) ∧
      ((p.1.val+1=B.m ∧ p.2.val+B.b B.m < B.n) → p.2.val < h p.1) ∧
      ((p.2.val=0 ∧ B.a 0 ≤ p.1.val) → p.2.val < h p.1) ∧
      ((p.2.val+1=B.n ∧ p.1.val+B.a B.n < B.m) → ¬(p.2.val < h p.1))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨e, cap⟩
      have := H.bottomLeft p.1 e
      omega
    · rintro ⟨e, cap⟩
      have := H.bottomRight p.1 e
      omega
    · rintro ⟨e, cap⟩
      have := H.topLeft p.1
      omega
    · rintro ⟨e, cap⟩
      have := H.topRight p.1
      have := bounded p.1
      omega

theorem legal_implies_heightRules {B : Board} (hn : 0 < B.n) {h : Fin B.m → Nat}
    (bounded : ∀ i, h i ≤ B.n) (L : Legal B (threshold B h)) : HeightRules B h := by
  obtain ⟨closed, pins⟩ := L
  constructor
  · apply ordered_of_adjacent
    intro i k e
    apply Classical.byContradiction
    intro bad
    let j : Fin B.n := ⟨h k, by have := bounded i; omega⟩
    have sense := closed (i,j) (k,j) (Or.inl ⟨e,rfl⟩) (show h k < h i by omega)
    exact (Nat.lt_irrefl (h k)) sense
  · intro i k e
    apply Classical.byContradiction
    intro bad
    let j : Fin B.n := ⟨h i, by have := bounded k; omega⟩
    let t : Fin B.n := ⟨h i + B.b (i.val+1), by have := bounded k; omega⟩
    have sense := closed (k,t) (i,j) (Or.inr (Or.inr (Or.inl ⟨e,rfl⟩)))
      (show h i + B.b (i.val+1) < h k by omega)
    exact (Nat.lt_irrefl (h i)) sense
  · intro i k j hj e const
    let t : Fin B.n := ⟨j.val+1,hj⟩
    have sense := closed (i,j) (k,t) (Or.inr (Or.inr (Or.inr ⟨e,rfl⟩)))
      (show j.val < h i by omega)
    change j.val+1 < h k at sense
    omega
  · intro i e
    apply Classical.byContradiction
    intro bad
    let j : Fin B.n := ⟨B.b 0, by have := bounded i; omega⟩
    exact (pins (i,j)).1 ⟨e,Nat.le_refl _⟩ (show B.b 0 < h i by omega)
  · intro i e
    apply Classical.byContradiction
    intro bad
    let j : Fin B.n := ⟨h i, by omega⟩
    have sense := (pins (i,j)).2.1 ⟨e, show h i + B.b B.m < B.n by omega⟩
    exact (Nat.lt_irrefl (h i)) sense
  · intro i hi
    apply Classical.byContradiction
    intro bad
    let j : Fin B.n := ⟨0,hn⟩
    have sense := (pins (i,j)).2.2.1 ⟨rfl, show B.a 0 ≤ i.val by omega⟩
    change 0 < h i at sense
    omega
  · intro i hi
    apply Classical.byContradiction
    intro bad
    let j : Fin B.n := ⟨B.n-1, by omega⟩
    apply (pins (i,j)).2.2.2
      ⟨show B.n-1+1=B.n by omega, show i.val+B.a B.n < B.m by omega⟩
    change B.n-1 < h i
    omega

theorem height_encoding_iff {B : Board} (hn : 0 < B.n) (h : Fin B.m → Nat)
    (bounded : ∀ i, h i ≤ B.n) : HeightRules B h ↔ Legal B (threshold B h) :=
  ⟨heightRules_imply_legal bounded, legal_implies_heightRules hn bounded⟩

/-- A finite initial segment has a cutoff, including the empty and full columns. -/
private theorem column_cutoff (P : Nat → Prop) (n : Nat)
    (down : ∀ j, j+1<n → P (j+1) → P j) :
    ∃ h, h ≤ n ∧ ∀ j, j<n → (P j ↔ j<h) := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,by intro j hj; omega⟩
  | succ n ih =>
    obtain ⟨h, hle, cut⟩ := ih (by intro j hj; exact down j (by omega))
    by_cases last : P n
    · have eq : h = n := by
        cases n with
        | zero => omega
        | succ r =>
          have pr : P r := down r (by omega) last
          have := (cut r (by omega)).mp pr
          omega
      refine ⟨n+1, Nat.le_refl _, ?_⟩
      intro j hj
      by_cases e : j=n
      · subst j
        exact ⟨fun _ => by omega, fun _ => last⟩
      · have := cut j (by omega)
        exact ⟨fun _ => by omega, fun _ => this.mpr (by omega)⟩
    · refine ⟨h, by omega, ?_⟩
      intro j hj
      by_cases e : j=n
      · subst j
        exact ⟨fun pn => False.elim (last pn), fun hjh => by omega⟩
      · exact cut j (by omega)

/-- Every legal bit table decodes to a legal height sequence, uniquely within the
    natural range 0,...,n. The geometric word/path correspondence is a separate step. -/
theorem model_decodes {B : Board} (hn : 0 < B.n) {x : Cell B → Prop} (L : Legal B x) :
    ∃ h : Fin B.m → Nat, (∀ i, h i ≤ B.n) ∧ HeightRules B h ∧
      (∀ p, x p ↔ threshold B h p) ∧
      (∀ g : Fin B.m → Nat, (∀ i, g i ≤ B.n) → (∀ p, x p ↔ threshold B g p) → g=h) := by
  classical
  have each (i : Fin B.m) : ∃ c, c ≤ B.n ∧ ∀ j : Fin B.n, x (i,j) ↔ j.val < c := by
    let P (j : Nat) := ∃ hj : j<B.n, x (i,⟨j,hj⟩)
    have down : ∀ j, j+1<B.n → P (j+1) → P j := by
      intro j hj
      rintro ⟨_, xu⟩
      have hj' : j<B.n := by omega
      exact ⟨hj', L.1 (i,⟨j+1,hj⟩) (i,⟨j,hj'⟩) (Or.inr (Or.inl ⟨rfl,rfl⟩)) xu⟩
    obtain ⟨c,small,cut⟩ := column_cutoff P B.n down
    refine ⟨c,small,?_⟩
    intro j
    exact ⟨fun xj => (cut j.val j.isLt).mp ⟨j.isLt,xj⟩,
      fun hj => ((cut j.val j.isLt).mpr hj).elim (fun _ xj => xj)⟩
  let h (i : Fin B.m) := Classical.choose (each i)
  have bd (i : Fin B.m) : h i ≤ B.n := (Classical.choose_spec (each i)).1
  have enc (p : Cell B) : x p ↔ threshold B h p := (Classical.choose_spec (each p.1)).2 p.2
  have eq : x = threshold B h := funext (fun p => propext (enc p))
  refine ⟨h,bd,legal_implies_heightRules hn bd (eq ▸ L),enc,?_⟩
  intro g gb ge
  funext i
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro bad
    let j : Fin B.n := ⟨h i, by have := gb i; omega⟩
    have self := (enc (i,j)).mp ((ge (i,j)).mpr (show h i < g i by omega))
    exact (Nat.lt_irrefl (h i)) self
  · apply Classical.byContradiction
    intro bad
    let j : Fin B.n := ⟨g i, by have := bd i; omega⟩
    have self := (ge (i,j)).mp ((enc (i,j)).mpr (show g i < h i by omega))
    exact (Nat.lt_irrefl (g i)) self

/-- Two bounded heights with identical column thresholds agree. -/
private theorem column_separates {n a b : Nat} (ha : a ≤ n) (hb : b ≤ n)
    (same : ∀ j : Fin n, j.val<a ↔ j.val<b) : a=b := by
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro bad
    let j : Fin n := ⟨b, by omega⟩
    exact Nat.lt_irrefl b ((same j).mp (show b<a by omega))
  · apply Classical.byContradiction
    intro bad
    let j : Fin n := ⟨a, by omega⟩
    exact Nat.lt_irrefl a ((same j).mpr (show a<b by omega))

private theorem one_cell_gap {n a b q : Nat} (hb : b ≤ n) (ab : a < b)
    (unique : ∀ j, j<n → a≤j → j<b → j=q) : b=a+1 := by
  have := unique a (by omega) (Nat.le_refl _) ab
  apply Classical.byContradiction
  intro bad
  have := unique (a+1) (by omega) (by omega) (by omega)
  omega

private theorem oneBit_of_rise {B : Board} {h g : Fin B.m → Nat} (i : Fin B.m)
    (bounded : g i ≤ B.n) (rise : g i=h i+1) (rest : ∀ k, k≠i → h k=g k) :
    OneBit (threshold B h) (threshold B g) := by
  let j : Fin B.n := ⟨h i, by omega⟩
  refine ⟨(i,j),?_,?_⟩
  · intro same
    exact Nat.lt_irrefl _ (same.mpr (show h i<g i by omega))
  · intro p neq
    change p.2.val<h p.1 ↔ p.2.val<g p.1
    by_cases ei : p.1=i
    · have ej : p.2.val ≠ h i := fun e => neq (Prod.ext ei (Fin.ext e))
      rw [ei]
      omega
    · rw [rest p.1 ei]

/-- Changing one threshold means moving just one A across just one B. With
    both height sequences ordered, that crossing is an adjacent swap. -/
theorem threshold_oneBit_iff {B : Board} (h g : Fin B.m → Nat)
    (hb : ∀ i, h i ≤ B.n) (gb : ∀ i, g i ≤ B.n) :
    OneBit (threshold B h) (threshold B g) ↔
    ∃ i : Fin B.m, (g i=h i+1 ∨ h i=g i+1) ∧ ∀ k, k≠i → h k=g k := by
  constructor
  · rintro ⟨p,diff,agree⟩
    have needle (j : Nat) (hj : j<B.n) (bad : ¬(j<h p.1 ↔ j<g p.1)) : j=p.2.val := by
      let t : Cell B := (p.1,⟨j,hj⟩)
      by_cases e : t=p
      · exact congrArg (fun v : Cell B => v.2.val) e
      · exact False.elim (bad (agree t e))
    refine ⟨p.1,?_,?_⟩
    · change ¬(p.2.val<h p.1 ↔ p.2.val<g p.1) at diff
      by_cases rise : h p.1 < g p.1
      · exact Or.inl (one_cell_gap (q := p.2.val) (gb p.1) rise
          (fun j hj lo hi => needle j hj (fun s => Nat.not_lt.mpr lo (s.mpr hi))))
      · have fall : g p.1 < h p.1 := by
          apply Classical.byContradiction
          intro hf
          have eq : h p.1=g p.1 := by omega
          exact diff (by rw [eq])
        exact Or.inr (one_cell_gap (q := p.2.val) (hb p.1) fall
          (fun j hj lo hi => needle j hj (fun s => Nat.not_lt.mpr lo (s.mp hi))))
    · intro k nk
      apply column_separates (hb k) (gb k)
      intro j
      exact agree (k,j) (fun e => nk (congrArg Prod.fst e))
  · rintro ⟨i,delta,rest⟩
    rcases delta with rise | fall
    · exact oneBit_of_rise i (gb i) rise rest
    · obtain ⟨u,diff,agree⟩ := oneBit_of_rise i (hb i) fall (fun k nk => (rest k nk).symm)
      exact ⟨u,fun eq => diff eq.symm,fun v nv => (agree v nv).symm⟩

#print axioms threshold_oneBit_iff
#print axioms window_iff_run_span
#print axioms height_encoding_iff
#print axioms model_decodes

end R104
