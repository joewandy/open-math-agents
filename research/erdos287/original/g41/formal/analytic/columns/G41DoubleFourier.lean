import G41DoubleAngles
import Erdos287.DICutoff.Fourier

/-! Uniform control of all backward differences through order eight.
The increment is taken in the first Poisson scale, keeping its argument
linear in the signed frequency. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

open Erdos287 MeasureTheory
open scoped SchwartzMap FourierTransform
namespace Stages
variable {s t x W U : ℝ}

def integrand (r j : ℕ) (s : ℝ) (h : ℤ) (x : ℝ) :=
  kernel j h s x * DICutoff.schwartzPhi r x

def transform (r : ℕ) (s : ℝ) (h : ℤ) :=
  (𝓕 (DICutoff.schwartzPhi r)) (s*(h:ℝ))

theorem integrable (r j : ℕ) (s : ℝ) (h : ℤ) : Integrable (integrand r j s h) := by
  have c : Continuous (integrand r j s h) := by
    unfold integrand kernel waveAt rotor angle
    apply Continuous.mul _ (DICutoff.schwartzPhi r).continuous
    fun_prop
  apply ((DICutoff.schwartzPhi r).integrable.norm.const_mul
    ((2:ℝ)^j)).mono' c.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [integrand,norm_mul,kernel,norm_mul,unitNorm,one_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (rotorSmall s x) _) (norm_nonneg _)

theorem formula (r : ℕ) (s : ℝ) (j : ℕ) (h : ℤ) :
    (back^[j]) (transform r s) h = ∫ x, integrand r j s h x := by
  induction j generalizing h with
  | zero =>
    change transform r s h = _
    rw [transform,SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    simp only [smul_eq_mul,integrand,kernel,pow_zero,mul_one,waveAt,angle]
    congr 2
    push_cast
    ring
  | succ j ih =>
    rw [Function.iterate_succ_apply',back,ih,ih,← integral_sub (integrable r j s _)
      (integrable r j s h)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    simp only [integrand,← sub_mul,kernelStep]

theorem mass (r : ℕ) : (∫ x : ℝ, ‖DICutoff.schwartzPhi r x‖) ≤ 5 := by
  simpa only [iteratedDeriv_zero,pow_zero,mul_one] using
    DICutoff.schwartzPhi_derivative_l1_bound r 0 (Nat.zero_le _)

theorem vanishes (r : ℕ) (hx : ¬ |x| ≤ 5) : DICutoff.schwartzPhi r x = 0 := by
  change (DICutoff.phi r x:ℂ) = 0
  rw [Complex.ofReal_eq_zero]
  by_cases h : x ≤ 5
  · apply DICutoff.phi_eq_zero_left
    have t : x < -5 := lt_of_not_ge fun e => hx (abs_le.mpr ⟨e,h⟩)
    linarith
  exact DICutoff.phi_eq_zero_right (lt_of_not_ge h).le


theorem difference (r : ℕ) (tp : 0 ≤ t) (st : t ≤ s)
    (wp : 0 < W) (up : 40 ≤ U) (su : 40*s ≤ U/W)
    (j : ℕ) (hj : j ≤ 8) (h : ℤ) (hh : |(h:ℝ)| ≤ 10*W) :
    ‖(back^[j]) (transform r s) h - (back^[j]) (transform r t) h‖ ≤
      2048*W*(s-t)*(U/W)^j := by
  have u : 0 < U := (by norm_num : (0:ℝ)<40).trans_le up
  have d := sub_nonneg.mpr st
  let C := (400+(j:ℝ))*W*(s-t)*(U/W)^j
  have cp : 0 ≤ C := by unfold C; positivity
  rw [formula,formula,← integral_sub (integrable r j s h) (integrable r j t h)]
  apply (norm_integral_le_of_norm_le
    ((DICutoff.schwartzPhi r).integrable.norm.const_mul C) _).trans
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (mass r) cp).trans
    have q : (400+(j:ℝ))*5 ≤ 2048 := by
      have : (j:ℝ) ≤ 8 := by exact_mod_cast hj
      linarith
    calc
      C*5 = (400+(j:ℝ))*5*W*(s-t)*(U/W)^j := by unfold C; ring
      _ ≤ _ := by gcongr
  apply Filter.Eventually.of_forall
  intro x
  rw [integrand,integrand,← sub_mul,norm_mul]
  by_cases hx : |x| ≤ 5
  · exact mul_le_mul_of_nonneg_right (kernelGap hx tp st wp up su hh j) (norm_nonneg _)
  rw [vanishes r hx,norm_zero,mul_zero,mul_zero]

def increment (r : ℕ) (W s t : ℝ) (h : ℤ) :=
  (transform r s h - transform r t h)/((2048*W*(s-t):ℝ):ℂ)

theorem incrementSmooth (r : ℕ) (tp : 0 ≤ t) (st : t < s)
    (wp : 0 < W) (up : 40 ≤ U) (su : 40*s ≤ U/W) :
    SmoothFactor W U (increment r W s t) := by
  have d := sub_pos.mpr st
  intro j hj h hh
  unfold increment
  rw [back_div,back_sub,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ) < 2048*W*(s-t)),div_le_iff₀ (by positivity),mul_comm]
  exact difference r tp st.le wp up su j hj h hh

theorem zeroCost (r : ℕ) : ‖(𝓕 (DICutoff.schwartzPhi r)) 0‖ ≤ 5 := by
  simpa only [pow_zero,one_mul,mul_one] using
    DICutoff.schwartzPhi_fourier_weighted_bound r 0 (Nat.zero_le _) 0

#print axioms formula
#print axioms incrementSmooth
#print axioms zeroCost
end Stages
end Gap287.G41.Double
