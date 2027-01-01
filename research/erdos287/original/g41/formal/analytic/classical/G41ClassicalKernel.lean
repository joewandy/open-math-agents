import G41ClassicalMoment

/-! Integration of the two actual CProfile densities after one power
for Abel summation and two powers for the determinant twist. -/

noncomputable section
namespace Gap287.G41.ClassicalTransfer

open Erdos287 Erdos287.ClassicalDI Erdos287.PairPrimeMoment
open MeasureTheory BesselTransform DIMellin
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local irreducible] DICutoff.order fixedSourceConstant

def stretch (ξ : ℂ) := (1 + |ξ.re|) * (1 + |ξ.im|)

lemma stretch_one (ξ : ℂ) : 1 ≤ stretch ξ :=
  one_le_mul_of_one_le_of_one_le (by simp) (by simp)

lemma stretch_pos (ξ : ℂ) : 0 < stretch ξ := zero_lt_one.trans_le (stretch_one ξ)

lemma first_ninth (a : ℝ) :
    let f := typeIFirstFourierSchwartz DICutoff.order 0 a
    Integrable (ninth f) ∧ (∫ t : ℝ, ninth f t) ≤ 4096 * (fixedSourceConstant ^ 6 / (1 + |a|) ^ 2) := by
  have hC0 := zero_lt_one.trans_le fixedSourceConstant_one_le
  apply ninth_moment _ (by positivity)
  · intro j hj u
    have hh := typeIFirstFourierProfile_derivative_fixed 0 a u hj
    simp only [abs_zero, add_zero, one_pow, mul_one] at hh
    exact hh.trans (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ fixedSourceConstant_one_le (by norm_num : (5 : ℕ) ≤ 6)) (by positivity))
  · intro j hj
    simpa only [abs_zero, add_zero, one_pow, mul_one] using
      typeIFirstFourierSchwartz_derivative_l1_fixed 0 a hj

lemma second_ninth :
    let g := typeISecondLogPhiSchwartz DICutoff.order
    Integrable (ninth g) ∧ (∫ t : ℝ, ninth g t) ≤ 4096 * fixedSourceConstant ^ 2 := by
  have hC0 := zero_lt_one.trans_le fixedSourceConstant_one_le
  apply ninth_moment _ (by positivity)
  · intro j hj u
    exact (MellinBudget.logPhi_derivative_fixed hj u).trans
      (le_self_pow₀ fixedSourceConstant_one_le (by norm_num))
  · intro j hj
    exact MellinBudget.logPhi_derivative_l1_fixed hj

def planeFactor : ℝ := 4 * (448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2)

def majorant (a : ℝ) (ξ : ℂ) : ℝ :=
  planeFactor * (ninth (typeIFirstFourierSchwartz DICutoff.order 0 a) ξ.re *
    ninth (typeISecondLogPhiSchwartz DICutoff.order) ξ.im)

lemma majorant_integrable (a : ℝ) : Integrable (majorant a) := by
  have hp := (first_ninth a).1.mul_prod second_ninth.1
  rw [← Measure.volume_eq_prod] at hp
  exact (Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hp).const_mul _

lemma majorant_integral (a : ℝ) :
    (∫ ξ : ℂ, majorant a ξ) ≤ fixedSourceConstant ^ 11 / (1 + |a|) ^ 2 := by
  let f := ninth (typeIFirstFourierSchwartz DICutoff.order 0 a)
  let g := ninth (typeISecondLogPhiSchwartz DICutoff.order)
  have he : (∫ ξ : ℂ, f ξ.re * g ξ.im) = (∫ s : ℝ, f s) * (∫ t : ℝ, g t) := by
    have hh := Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => f p.1 * g p.2)
    have hp : (∫ p : ℝ × ℝ, f p.1 * g p.2) = (∫ s : ℝ, f s) * (∫ t : ℝ, g t) := by
      rw [Measure.volume_eq_prod, integral_prod_mul f g]
    exact hh.trans hp
  have hC0 := zero_lt_one.trans_le fixedSourceConstant_one_le
  have hc : 4 * (448 * 8 ^ (6 : ℕ)) * 4096 * 4096 ≤ fixedSourceConstant := by
    norm_num [fixedSourceConstant]
  change (∫ ξ : ℂ, planeFactor * (f ξ.re * g ξ.im)) ≤ _
  rw [integral_const_mul, he]
  calc
    _ ≤ planeFactor * ((4096 * (fixedSourceConstant ^ 6 / (1 + |a|) ^ 2)) *
        (4096 * fixedSourceConstant ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (first_ninth a).2 second_ninth.2
        (integral_nonneg fun t => by change (0 : ℝ) ≤ ninth _ t; unfold ninth; positivity) (by positivity))
        (by unfold planeFactor; positivity)
    _ = (4 * (448 * 8 ^ (6 : ℕ)) * 4096 * 4096) * fixedSourceConstant ^ 10 / (1 + |a|) ^ 2 := by
      unfold planeFactor
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hC0.le 10)).trans_eq (by ring)

lemma majorant_fixed {P P₀ : ℝ} (hP : 0 < P) (hP₀ : 0 < P₀) (negative : Bool) :
    (∫ ξ : ℂ, majorant (signedSourceFrequency negative P P₀) ξ) ≤ fixedSourceCost 0 P₀ P := by
  have hC : fixedSourceConstant ^ (11 : ℕ) ≤ Real.exp 1000000 :=
    (pow_le_pow_right₀ fixedSourceConstant_one_le (by norm_num : (11 : ℕ) ≤ 15)).trans
      fixedSourceConstant_pow_fifteen
  have hg := natural_frequency_gain_le hP₀ hP
  rw [abs_of_pos (div_pos hP hP₀)] at hg
  apply (majorant_integral _).trans
  rw [signedSourceFrequency_abs hP hP₀ negative, div_eq_mul_inv]
  simpa only [fixedSourceCost, naturalSourceGain, abs_zero, add_zero, one_pow, one_mul]
    using mul_le_mul hC hg (by positivity) (Real.exp_pos _).le

lemma weighted_derivative (a : ℝ) {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y) (ξ : ℂ) :
    4 * stretch ξ ^ 3 * derivativeBudget (typeISecondCSourceTest a Y hY ξ.re ξ.im) ≤
      majorant a ξ := by
  have hp : 1 + |-2 * Real.pi * (ξ.re - ξ.im)| ≤ 8 * stretch ξ := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg Real.pi_nonneg]
    norm_num only [show |(2 : ℝ)| = 2 by norm_num]
    have hsub := abs_sub ξ.re ξ.im
    have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (ξ.re - ξ.im))
    unfold stretch
    nlinarith [abs_nonneg ξ.re, abs_nonneg ξ.im, mul_nonneg (abs_nonneg ξ.re) (abs_nonneg ξ.im)]
  have htw := derivativeBudget_mellinTwist
    (typeISecondWideBump DICutoff.order Y hY) (-2 * Real.pi * (ξ.re - ξ.im))
  have htw' := htw.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 6) (by norm_num : (0 : ℝ) ≤ 448))
    (typeISecondWideBump_budget hY) (derivativeBudget_nonneg _) (by unfold stretch; positivity))
  rw [typeISecondCSourceTest, scaledSourceLogTest_derivativeBudget]
  simp only [norm_mul, geometricMellinPhase_norm, mul_one]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htw' (by positivity))
    (by unfold stretch; positivity)).trans_eq
  unfold majorant planeFactor stretch ninth typeIFirstMellinDensity typeISecondLogPhiDensity
  ring

theorem weighted_integral {P P₀ Y A : ℝ} (hP : 0 < P) (hP₀ : 0 < P₀)
    (hY : 100 * Real.exp 6 ≤ Y) (hA : 0 ≤ A) (negative : Bool)
    {f : ℂ → ℂ} (hf : Continuous f)
    (hbound : ∀ ξ : ℂ, ‖f ξ‖ ≤ 4 * stretch ξ ^ 3 *
      derivativeBudget (typeISecondCSourceTest (signedSourceFrequency negative P P₀)
        Y hY ξ.re ξ.im) * A) :
    Integrable f ∧ ‖∫ ξ : ℂ, f ξ‖ ≤ fixedSourceCost 0 P₀ P * A := by
  let a := signedSourceFrequency negative P P₀
  have hb (ξ) : ‖f ξ‖ ≤ majorant a ξ * A :=
    (hbound ξ).trans (mul_le_mul_of_nonneg_right (weighted_derivative a hY ξ) hA)
  have hi := (majorant_integrable a).mul_const A
  have hh : Integrable f := hi.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  refine ⟨hh, ?_⟩
  calc
    _ ≤ ∫ ξ : ℂ, ‖f ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℂ, majorant a ξ * A := integral_mono hh.norm hi hb
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (majorant_fixed hP hP₀ negative) hA

#print axioms weighted_integral
end Gap287.G41.ClassicalTransfer
