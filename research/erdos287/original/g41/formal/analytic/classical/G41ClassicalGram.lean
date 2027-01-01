import G41ClassicalGrid

/-! Merge all classes in a nonnegative completion of the first square.
The first two generic lemmas are from Galuisss/erdos-287-lean at 5c8d4de,
ModerateTypeI/FirstMellin/GramCompletion.lean lines 10–33. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287 Erdos287.PairPrimeMoment Gap287.Signed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
attribute [local irreducible] DICutoff.order

 theorem finite_nonnegative_gram_norm {ι : Type*} (E : Finset ι) (w : ι → ℝ) (z : ι → ℂ)
    (hw : ∀ i ∈ E, 0 ≤ w i) :
    ‖∑ i ∈ E, (w i : ℂ) * (z i * star (z i))‖ = ∑ i ∈ E, w i * ‖z i‖ ^ 2 := by
  have hs (x : ℂ) : x * star x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.mul_conj' x
  have he : (∑ i ∈ E, (w i : ℂ) * (z i * star (z i))) =
      ((∑ i ∈ E, w i * ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply sum_congr rfl
    intro i hi
    rw [hs, Complex.ofReal_pow]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)

 theorem finite_nonnegative_square_completion {ι : Type*} (E S : Finset ι) (hSE : S ⊆ E)
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i ∈ E, 0 ≤ w i) (h1 : ∀ i ∈ S, w i = 1) :
    (∑ i ∈ S, ‖z i‖ ^ 2) ≤ ‖∑ i ∈ E, (w i : ℂ) * (z i * star (z i))‖ := by
  rw [finite_nonnegative_gram_norm E w z hw]
  calc
    _ = ∑ i ∈ S, w i * ‖z i‖ ^ 2 := by
      apply sum_congr rfl
      intro i hi
      rw [h1 i hi, one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSE (fun i hi _ ↦ mul_nonneg (hw i hi) (sq_nonneg _))

variable {R H : Finset ℕ} {A : ℤ} {r h : ℕ} {K M ε X U D C F : ℝ} {J : Type}
  {u : ℕ+} {S : Finset Cell}

/-- The outer support is arbitrary inside the intervals where both
cutoffs equal one. It need not be a product. -/
def Inside (D C : ℝ) (S : Finset Cell) : Prop :=
  ∀ p ∈ S, (p.1:ℝ) / C ∈ Set.Icc (1:ℝ) 4 ∧ (p.2:ℝ) / D ∈ Set.Icc (1:ℝ) 4

theorem Inside.sub (a : Inside D C S) (dp : 0 < D) (cp : 0 < C) : S ⊆ cells D C := by
  intro p hp
  obtain ⟨⟨_,hc⟩,⟨_,hd⟩⟩ := a p hp
  have c : (p.1:ℝ) ≤ ⌈5*C⌉₊ :=
    ((div_le_iff₀ cp).mp hc).trans ((by linarith : (4:ℝ)*C ≤ 5*C).trans (Nat.le_ceil _))
  have d : (p.2:ℝ) ≤ ⌈5*D⌉₊ :=
    ((div_le_iff₀ dp).mp hd).trans ((by linarith : (4:ℝ)*D ≤ 5*D).trans (Nat.le_ceil _))
  exact mem_product.mpr ⟨mem_subtype.mpr (mem_Icc.mpr ⟨p.1.pos, by exact_mod_cast c⟩),
    mem_Icc.mpr ⟨Nat.zero_le _,by exact_mod_cast d⟩⟩

def phase (A : ℤ) (u : ℕ+) (p : Cell) (t : Row) : ℂ :=
  typeIFirstPrincipalPhase 1 p.1 A (u*p.2) t.1 t.2

def row (R H : Finset ℕ) (A : ℤ) (u : ℕ+) (label : Row → J)
    (a : Row → ℂ) (p : Cell) (j : J) : ℂ :=
  ∑ t ∈ R ×ˢ H, if j = label t then a t * phase A u p t else 0

def paired (R H : Finset ℕ) (A : ℤ) (u : ℕ+) (label : Row → J)
    (a : Row → ℂ) (D C : ℝ) : ℂ :=
  ∑ t ∈ rect R H, pairWeight label a t * kernel D C u (key A t)

variable [Fintype J]

theorem row_square (b : Box R H A r h K) (u : ℕ+) (label : Row → J) (a : Row → ℂ)
    (p : Cell) :
    ∑ j : J, row R H A u label a p j * star (row R H A u label a p j) =
      ∑ t ∈ rect R H, pairWeight label a t *
        typeIFirstNativeKernel p.1 (u*p.2) (key A t).1 (key A t).2 := by
  let y (j : J) (t : Row) := if j = label t then a t * phase A u p t else 0
  have eq (j : J) : row R H A u label a p j * star (row R H A u label a p j) =
      ∑ t ∈ rect R H, y j t.1 * star (y j t.2) := by
    change (∑ t ∈ R ×ˢ H, y j t) * star (∑ t ∈ R ×ˢ H, y j t) = _
    rw [star_sum,sum_mul_sum]
    exact (sum_product (R ×ˢ H) (R ×ˢ H) (fun t => y j t.1 * star (y j t.2))).symm
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [sum_eq_single_of_mem (label t.1) (mem_univ _)]
  · simp only [y, ite_true, pairWeight]
    by_cases h : label t.1 = label t.2
    · rw [ite_eq_left h,ite_eq_left h,star_mul]
      have l := (mem_product.mp (mem_product.mp ht).1).1
      have v := (mem_product.mp (mem_product.mp ht).2).1
      have e : phase A u p t.1 * star (phase A u p t.2) =
          typeIFirstNativeKernel p.1 (u*p.2) (key A t).1 (key A t).2 :=
        typeIFirstPrincipalPhase_square 1 p.1 (by decide) p.1.pos A (u*p.2)
          t.1.1 t.2.1 t.1.2 t.2.2 (b.row_pos _ l) (b.row_pos _ v)
      rw [← e]
      ring
    simp [h]
  · intro i _ hi
    simp [y,hi]

theorem paired_eq (b : Box R H A r h K) (u : ℕ+) (label : Row → J) (a : Row → ℂ)
    (D C : ℝ) :
    (∑ z ∈ cells D C ×ˢ (univ : Finset J), (weight D C z.1 : ℂ) *
      (row R H A u label a z.1 z.2 * star (row R H A u label a z.1 z.2))) =
      paired R H A u label a D C := by
  rw [sum_product]
  simp_rw [← mul_sum, row_square b u label a, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [kernel,mul_sum]
  apply sum_congr rfl
  intro p _
  ring

theorem majorant (b : Box R H A r h K) (u : ℕ+) (label : Row → J) (a : Row → ℂ)
    (dp : 0 < D) (cp : 0 < C) (sub : Inside D C S) :
    (∑ p ∈ S, ∑ j : J, ‖row R H A u label a p j‖ ^ 2) ≤
      ‖paired R H A u label a D C‖ := by
  rw [← paired_eq b]
  have sup := product_subset_product (sub.sub dp cp) (Subset.refl (univ : Finset J))
  have bound := finite_nonnegative_square_completion _ _ sup (fun z => weight D C z.1)
    (fun z => row R H A u label a z.1 z.2) (fun z _ => (weight_bounds D C z.1).1)
    (by
      intro z hz
      obtain ⟨cl,dl⟩ := sub _ (mem_product.mp hz).1
      rw [weight,DICutoff.phi_eq_one cl,DICutoff.phi_eq_one dl,mul_one])
  simpa only [sum_product] using bound

#print axioms Inside.sub
#print axioms row_square
#print axioms paired_eq
#print axioms majorant
end Gap287.G41.Smooth
end
