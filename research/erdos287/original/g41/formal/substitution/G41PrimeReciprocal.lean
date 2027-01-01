import G41PrimeSwap
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The same reciprocal budget applies to the discrete and continuous
coordinates. No distribution estimate is used in these bounds. -/
noncomputable section
namespace Gap287.G41.Substitution
open Finset Real Reverse MeasureTheory
open scoped ENNReal Classical
set_option maxHeartbeats 3000000

variable {V ε r : ℝ} {a : ℕ} {x : List ℕ}

theorem reciprocalBin (hv : 1 ≤ V) (ha : a ≤ 64) :
    ∑ p ∈ bin V a, 1/(p:ℝ) ≤ 2*V := by
  have vp := zero_lt_one.trans_le hv
  have sub : bin V a ⊆ Icc 1 ⌊exp V⌋₊ := by
    intro p hp
    obtain ⟨pp,b⟩ := (memBin vp).mp hp
    rw [physicalInterval vp] at b
    have u : (a:ℝ) ≤ 64 := by exact_mod_cast ha
    exact mem_Icc.mpr ⟨pp.pos,Nat.le_floor (b.2.le.trans
      (exp_le_exp.mpr (mul_le_of_le_one_right vp.le (by linarith only [u]))))⟩
  have rhs := harmonic_floor_le_one_add_log (exp V) (one_le_exp_iff.mpr vp.le)
  rw [log_exp,harmonic_eq_sum_Icc] at rhs
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at rhs
  simp only [one_div]
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => by positivity).trans
    (rhs.trans (by linarith only [hv]))

theorem reciprocalLists (hv : 1 ≤ V) (good : ∀ a ∈ x, a ≤ 64) :
    ∑ y ∈ lists V x, 1/(y.prod:ℝ) ≤ (2*V)^x.length := by
  have vp := zero_lt_one.trans_le hv
  induction x with
  | nil => simp [lists]
  | cons a x ih =>
    have e (p : ℕ) (y : List ℕ) :
        1/((p::y).prod:ℝ) = 1/(p:ℝ) * (1/(y.prod:ℝ)) := by
      rw [List.prod_cons,Nat.cast_mul,div_mul_div_comm,one_mul]
    rw [sumLists,List.length_cons,pow_succ']
    simp only [e,← mul_sum,← sum_mul]
    exact mul_le_mul (reciprocalBin hv (good a (.head _)))
      (ih fun b hb => good b (.tail _ hb)) (sum_nonneg fun _ _ => by positivity) (by positivity)

/-- Error from replacing the first coordinate after fixing the discrete tail. -/
theorem firstCost (hv : 1 ≤ V) (ep : 0 ≤ ε) (rp : 0 ≤ r) (good : ∀ a ∈ x, a ≤ 64) :
    ∑ y ∈ lists V x, ENNReal.ofReal (ε*(r/y.prod)) ≤
      ENNReal.ofReal (ε*r*(2*V)^x.length) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left (reciprocalLists hv good) (mul_nonneg ep rp)
  rw [mul_sum] at h
  simpa only [div_eq_mul_inv,one_mul,mul_assoc] using h

/-- In exponent coordinates the integrand reduces to 1/v. -/
theorem reciprocalIntegral (hv : 1 ≤ V) (ha : 4 ≤ a) :
    (∫⁻ p in physicalBin V a, ENNReal.ofReal (1/log p) * ENNReal.ofReal (1/p)) ≤
      ENNReal.ofReal (2*V) := by
  have vp := zero_lt_one.trans_le hv
  rw [logMeasure vp a (fun p => ENNReal.ofReal (1/p))]
  apply le_trans (b := ∫⁻ _v in exponentBin a, ENNReal.ofReal 68)
  · apply setLIntegral_mono' (show MeasurableSet (exponentBin a) from measurableSet_Ico)
    intro v h
    have a4 : (4:ℝ) ≤ a := by exact_mod_cast ha
    have lower : (a:ℝ)/68 ≤ v := h.1
    have pos : 0 < v := by linarith only [a4,lower]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div,mul_one_div_cancel (exp_pos _).ne',div_le_iff₀ pos]
    linarith only [a4,lower]
  rw [setLIntegral_const,exponentBin,Real.volume_Ico,← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hv])

/-- Cost of integrating the inductive error through one more bin. -/
theorem nextCost (hv : 1 ≤ V) (ha : 4 ≤ a) {c : ℝ} (cp : 0 ≤ c) (rp : 0 ≤ r) :
    (∫⁻ p in physicalBin V a, ENNReal.ofReal (1/log p) * ENNReal.ofReal (c*(r/p))) ≤
      ENNReal.ofReal (c*r*(2*V)) := by
  have h := mul_le_mul_right (reciprocalIntegral hv ha) (ENNReal.ofReal (c*r))
  rw [← ENNReal.ofReal_mul (mul_nonneg cp rp),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  apply le_trans _ h
  apply lintegral_mono
  intro p
  dsimp only
  rw [mul_left_comm (ENNReal.ofReal (c*r)),← ENNReal.ofReal_mul (mul_nonneg cp rp),
    show c*r*(1/p) = c*(r/p) by ring]

#print axioms reciprocalBin
#print axioms reciprocalLists
#print axioms firstCost
#print axioms reciprocalIntegral
#print axioms nextCost
end Gap287.G41.Substitution
