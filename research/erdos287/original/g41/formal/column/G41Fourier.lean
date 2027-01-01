import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Gap287.G41.Fourier
open MeasureTheory Set Filter Topology

set_option maxHeartbeats 2500000

/-- On annulus j the representative guard increases like 2^j L.
The divisor cost has exponent 2t₀ per factor. We allow 2t₀ ≤ 1/32. -/
theorem loss {L : ℝ} (hl : 1 ≤ L) (j : ℕ) :
    ((L*2^j) ^ (1/32 : ℝ))^4 * (L * 2^j)^4 / (2^j : ℝ)^8 ≤
      L^(33/8 : ℝ) * (1/8 : ℝ)^j := by
  have lp : 0 < L := by linarith
  have tw : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have eq (x : ℝ) (xp : 0 < x) :
      (x^(1/32 : ℝ))^4 * x^4 = x^(33/8 : ℝ) := by
    rw [← Real.rpow_mul_natCast xp.le,← Real.rpow_natCast x 4,← Real.rpow_add xp]
    norm_num
  rw [eq _ (by positivity),Real.mul_rpow lp.le (by positivity)]
  have small := Real.rpow_le_rpow_of_exponent_le tw (show (33/8 : ℝ) ≤ 5 by norm_num)
  rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at small
  calc
    _ ≤ L^(33/8:ℝ) * (2^j:ℝ)^5 / (2^j:ℝ)^8 := by gcongr
    _ = _ := by
      rw [one_div, inv_pow, show (8:ℝ) ^ j = (2 ^ j : ℝ)^3 by
        rw [← pow_mul,Nat.mul_comm,pow_mul];norm_num]
      field_simp

theorem series {L W : ℝ} {z : ℕ → ℂ}
    (hl : 1 ≤ L) (wp : 0 ≤ W)
    (bound : ∀ j : ℕ, ‖z j‖ ≤ W * (((L*2^j) ^ (1/32 : ℝ))^4 * (L * 2^j)^4 / (2^j : ℝ)^8)) :
    Summable z ∧ ∑' j, ‖z j‖ ≤ 8/7 * W * L^(33/8 : ℝ) ∧
      ‖∑' j, z j‖ ≤ 8/7 * W * L^(33/8 : ℝ) := by
  let g (j : ℕ) := W * L^(33/8 : ℝ) * (1/8 : ℝ)^j
  have each (j : ℕ) : ‖z j‖ ≤ g j := by
    apply le_trans (bound j)
    unfold g
    rw [mul_assoc W]
    exact mul_le_mul_of_nonneg_left (loss hl j) wp
  have geom := hasSum_geometric_of_lt_one
    (show (0:ℝ) ≤ 1/8 by norm_num) (by norm_num : (1/8:ℝ) < 1)
  have sum : HasSum g (8/7 * W * L^(33/8 : ℝ)) := by
    convert! geom.mul_left (W*L^(33/8:ℝ)) using 1
    ring
  have hs := sum.summable.of_norm_bounded each
  have total := hs.norm.tsum_le_tsum each sum.summable
  rw [sum.tsum_eq] at total
  exact ⟨hs,total,(norm_tsum_le_tsum_norm hs.norm).trans total⟩

def decay (x : ℝ) := (1 + |x|) ^ (-(31/16 : ℝ))

theorem finite : Integrable decay := by
  unfold decay
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (r := 31/16) (μ := volume) (by norm_num))

theorem integralDecay : ∫ x, decay x = (32/15 : ℝ) := by
  let f (x : ℝ) := (1+x)^(-(31/16:ℝ))
  let F (x : ℝ) := (1+x)^(-(15/16:ℝ))/(-(15/16:ℝ))
  have h1 (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : HasDerivAt F (f x) x := by
    have px : 0 < 1+x := by have : 0 ≤ x := hx;linarith
    have hd : HasDerivAt (fun y : ℝ => 1+y) 1 x := (hasDerivAt_id' x).const_add 1
    have d := (hd.rpow_const (p := -(15/16:ℝ)) (Or.inl px.ne')).div_const (-(15/16:ℝ))
    rw [show -(15/16:ℝ) - 1 = -(31/16:ℝ) by norm_num] at d
    convert! d using 1
    unfold f;ring
  have h2 : IntegrableOn f (Ioi (0:ℝ)) := by
    apply finite.integrableOn.congr_fun _ measurableSet_Ioi
    intro x hx
    have : 0 < x := hx
    simp [decay,f,abs_of_pos this]
  have h3 : Tendsto F atTop (𝓝 0) := by
    have ds := tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id
    have dy := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 15/16)).comp ds
    simpa only [Function.comp_def,id_eq,zero_div,F] using (dy.div_const (-(15/16:ℝ)))
  change (∫ x, f |x|) = _
  rw [integral_comp_abs,integral_Ioi_of_hasDerivAt_of_tendsto' h1 h2 h3]
  norm_num [F]

def window (u v : ℝ) := 1 + |u| + |v|

theorem product (u v : ℝ) :
    window u v ^ (33/16:ℝ) / (1+|u|)^4 / (1+|v|)^4 ≤ decay u * decay v := by
  have up : 0 < 1+|u| := by positivity
  have vp : 0 < 1+|v| := by positivity
  have l : window u v ≤ (1+|u|)*(1+|v|) := by
    unfold window
    nlinarith [mul_nonneg (abs_nonneg u) (abs_nonneg v)]
  have pl : 0 ≤ window u v := by unfold window;positivity
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  apply le_trans (Real.rpow_le_rpow pl l (show (0:ℝ) ≤ 33/16 by norm_num))
  rw [Real.mul_rpow up.le vp.le]
  have sep (x : ℝ) (xp : 0 < 1+|x|) :
      (1+|x|)^(33/16:ℝ) = decay x * (1+|x|)^4 := by
    unfold decay
    rw [← Real.rpow_natCast (1+|x|) 4,← Real.rpow_add xp]
    norm_num
  rw [sep u up,sep v vp]
  exact le_of_eq (by ring)

/-- Both integrations, without dropping a power of either frequency.
Require actual measurability before using Bochner integration. -/
theorem integrate {z : ℝ → ℝ → ℂ} {K : ℝ}
    (meas : ∀ u, AEStronglyMeasurable (z u) volume)
    (meas' : AEStronglyMeasurable (fun u => ∫ v, z u v) volume)
    (kp : 0 ≤ K)
    (bd : ∀ u v, ‖z u v‖ ≤ K * (window u v ^ (33/16:ℝ) / (1+|u|)^4 / (1+|v|)^4)) :
    (∀ u, Integrable (z u)) ∧ Integrable (fun u => ∫ v, z u v) ∧
      ‖∫ u, ∫ v, z u v‖ ≤ K * (32/15)^2 := by
  have hi (u : ℝ) : Integrable (z u) ∧ ‖∫ v, z u v‖ ≤ K * decay u * (32/15) := by
    have h (v : ℝ) : ‖z u v‖ ≤ K * decay u * decay v := by
      rw [mul_assoc]
      exact le_trans (bd u v) (mul_le_mul_of_nonneg_left (product u v) kp)
    have m := finite.const_mul (K * decay u)
    refine ⟨m.mono' (meas u) (Eventually.of_forall h),?_⟩
    apply le_trans (norm_integral_le_of_norm_le m (Eventually.of_forall h))
    rw [integral_const_mul,integralDecay]
  have m := (finite.const_mul K).mul_const (32/15)
  have h := Eventually.of_forall (f := ae (volume : Measure ℝ)) fun u => (hi u).2
  refine ⟨fun u => (hi u).1,m.mono' meas' h,?_⟩
  apply le_trans (norm_integral_le_of_norm_le m h)
  rw [integral_mul_const,integral_const_mul,integralDecay]
  exact le_of_eq (by ring)

#print axioms loss
#print axioms series
#print axioms finite
#print axioms integralDecay
#print axioms product
#print axioms integrate
end Gap287.G41.Fourier
