import G41ClassicalCertificate

/-! A single allocation works on every tuple in the same coordinate
box of marked and late primes. The auxiliary split and the short
product are both chosen afterwards. -/
noncomputable section
namespace Gap287.G41.Slot
open Real Finset Rosser
open scoped Classical
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false

variable {m l : ℕ} {p q q' : Pos m l → ℕ} {V w b ν ρ : ℝ}
  {C : Cut m l} {D : Deal m l}

def Same (p q : Pos m l → ℕ) := ∀ i ∈ slots m l, p i = q i

theorem Same.refl (p : Pos m l → ℕ) : Same p p := fun _ _ => rfl

theorem Same.nominals (e : ∀ i ∈ slots m l, bin (p i) = bin (q i)) :
    Same (nominal p) (nominal q) := fun i hi => congrArg base (e i hi)

theorem Same.mass (h : Same q q') {xs : List (Pos m l)} (sub : xs ⊆ slots m l) :
    Slot.mass q xs = Slot.mass q' xs := by
  have eq : xs.map q = xs.map q' := List.map_congr_left fun i hi => h i (sub hi)
  rw [Slot.mass,Slot.mass,eq]

def Cut.other (C : Cut m l) := (slots m l).filter (fun i => !C.flag i)

structure Cut.Placed (C : Cut m l) (w : ℝ) (q : Pos m l → ℕ) : Prop where
  row : mass q C.rows ≤ 0.185*w
  column : mass q C.other ≤ 0.405*w
  total : mass q (slots m l) ≤ 0.57158*w

def Deal.Placed (D : Deal m l) (w ν ρ : ℝ) (q : Pos m l → ℕ) :=
  ∃ (L : List ℝ) (b s r d : ℝ), (0.45 ≤ b ∧ b ≤ 0.57158) ∧
    Cells.Fits L (ν-0.025-0.000002) b ρ s r d ∧
    mass q D.common ≤ s*w ∧ mass q D.other ≤ r*w ∧
    mass q D.left + mass q D.right ≤ d*w ∧
    2*mass q D.other - (mass q D.left + mass q D.right) ≤ (2*r-d)*w

theorem Cut.Placed.exchange (h : C.Placed w q) (e : Same q q') : C.Placed w q' := by
  constructor
  · exact (e.mass (show C.rows ⊆ slots m l from fun _ hi => (List.mem_filter.mp hi).1)).symm.le.trans h.row
  · exact (e.mass (show C.other ⊆ slots m l from fun _ hi => (List.mem_filter.mp hi).1)).symm.le.trans h.column
  exact (e.mass (List.Subset.refl _)).symm.le.trans h.total

theorem Deal.Placed.exchange (h : D.Placed w ν ρ q) (e : Same q q') :
    D.Placed w ν ρ q' := by
  obtain ⟨L,b,s,r,d,hb,a,g⟩ := h
  refine ⟨L,b,s,r,d,hb,a,?_⟩
  have ec : mass q D.common = mass q' D.common := e.mass (fun _ hi => (List.mem_filter.mp hi).1)
  have eo : mass q D.other = mass q' D.other := e.mass (fun _ hi => (List.mem_filter.mp hi).1)
  have el : mass q D.left = mass q' D.left := e.mass (fun _ hi => (List.mem_filter.mp hi).1)
  have er : mass q D.right = mass q' D.right := e.mass (fun _ hi => (List.mem_filter.mp hi).1)
  rw [← ec,← eo,← el,← er]
  exact g

theorem Deal.Placed.shift (h : D.Placed w ν ρ q) : 0 ≤ ρ ∧ ρ ≤ 0.02499 := by
  obtain ⟨_,_,_,_,_,_,a,_⟩ := h
  exact ⟨a.lower,a.upper⟩

theorem Budget.dom (h : Budget V b p) (e : V ≤ w)
    (le : ∀ i ∈ slots m l, Near (q i) (p i)) :
    ∀ i ∈ slots m l, lg (q i) ≤ index V p i * w := by
  intro i hi
  have vp := h.vp
  have t : lg (q i) ≤ lg (p i) :=
    log_le_log (Nat.cast_pos.mpr (le i hi).pos) (Nat.cast_le.mpr (le i hi).le)
  apply t.trans
  rw [index]
  exact le_trans (div_mul_cancel₀ _ vp.ne').symm.le
    (mul_le_mul_of_nonneg_left e (div_nonneg (log_natCast_nonneg _) vp.le))

theorem dominate {ι : Type} {f : ι → ℝ} {q : ι → ℕ} (xs : List ι)
    (le : ∀ i ∈ xs, lg (q i) ≤ f i * w) : mass q xs ≤ (xs.map f).sum * w := by
  induction xs with
  | nil => simp [mass]
  | cons i xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp le
    rw [mass_cons,List.map_cons,List.sum_cons,add_mul]
    exact add_le_add a (ih b)

theorem Budget.divide (h : Budget V b p) (e : V ≤ w)
    (le : ∀ i ∈ slots m l, Near (q i) (p i))
    (sp : Cells.Split (costs V p) 0.185 0.405) :
    ∃ C : Cut m l, C.Placed w q := by
  have wp := h.vp.le.trans e
  have sub := h.dom e le
  obtain ⟨g,a,c⟩ := ordinary (slots_nodup _ _) sub wp sp
  exact ⟨⟨g⟩,a,c,(dominate _ sub).trans
    (mul_le_mul_of_nonneg_right (h.total.trans h.level.2) wp)⟩

theorem Budget.allocate (h : Budget V b p) (e : V ≤ w)
    (le : ∀ i ∈ slots m l, Near (q i) (p i)) (fit : Fits V b ν p) :
    ∃ (ρ : ℝ) (D : Deal m l), D.Placed w ν ρ q := by
  obtain ⟨ρ,s,r,d,a⟩ := fit
  obtain ⟨g,v⟩ := signed (slots_nodup _ _) (h.dom e le) a.assignment
  exact ⟨ρ,⟨g⟩,_,_,s,r,d,h.level,a,v⟩

#print axioms Cut.Placed.exchange
#print axioms Deal.Placed.exchange
#print axioms Budget.divide
#print axioms Budget.allocate
end Gap287.G41.Slot
end
