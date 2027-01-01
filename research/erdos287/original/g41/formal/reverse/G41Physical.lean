import G41ProfileRate
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Change of variables for the continuum product count. This part
starts with the measure dp/log p in a specified half-open bin. -/
open MeasureTheory
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 6000000

noncomputable def physicalBin (V : ℝ) (a : ℕ) :=
  (fun v : ℝ => Real.exp (V*v)) '' exponentBin a

theorem physicalIff {V p : ℝ} (vp : 0 < V) (hp : 0 < p) (a : ℕ) :
    p ∈ physicalBin V a ↔ Real.log p / V ∈ exponentBin a := by
  constructor
  · rintro ⟨v,m,rfl⟩
    rw [Real.log_exp,mul_div_cancel_left₀ _ vp.ne']
    exact m
  · intro m
    exact ⟨_,m,by dsimp only; rw [mul_div_cancel₀ _ vp.ne',Real.exp_log hp]⟩

theorem physicalInterval {V : ℝ} (vp : 0 < V) (a : ℕ) :
    physicalBin V a =
      Set.Ico (Real.exp (V*((a:ℝ)/68))) (Real.exp (V*((a+1:ℝ)/68))) := by
  ext p
  constructor
  · rintro ⟨v,m,rfl⟩
    exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left m.1 vp.le),
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left m.2 vp)⟩
  · rintro ⟨l,h⟩
    have b := (Real.exp_pos _).trans_le l
    rw [physicalIff vp b,exponentBin,Set.mem_Ico]
    rw [← Real.exp_log b] at l h
    rw [Real.exp_le_exp,mul_comm V] at l
    rw [Real.exp_lt_exp,mul_comm V] at h
    exact ⟨(le_div_iff₀ vp).mpr l,(div_lt_iff₀ vp).mpr h⟩

theorem logMeasure {V : ℝ} (vp : 0 < V) (a : ℕ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ p in physicalBin V a, ENNReal.ofReal (1/Real.log p) * F p) =
    ∫⁻ v in exponentBin a, ENNReal.ofReal (Real.exp (V*v)/v) * F (Real.exp (V*v)) := by
  have d : ∀ v ∈ exponentBin a, HasDerivWithinAt
      (fun u : ℝ => Real.exp (V*u)) (Real.exp (V*v)*V) (exponentBin a) v := by
    intro v _
    simpa only [mul_one] using (((hasDerivAt_id' v).const_mul V).exp.hasDerivWithinAt
      (s := exponentBin a))
  have j : Set.InjOn (fun u : ℝ => Real.exp (V*u)) (exponentBin a) := by
    intro u _ v _ h
    exact mul_left_cancel₀ vp.ne' (Real.exp_injective h)
  have m : MeasurableSet (exponentBin a) := measurableSet_Ico
  rw [physicalBin,lintegral_image_eq_lintegral_abs_deriv_mul m d j]
  apply setLIntegral_congr_fun m
  intro v _
  dsimp only
  rw [Real.log_exp,abs_of_pos (mul_pos (Real.exp_pos _) vp),← mul_assoc,
    ← ENNReal.ofReal_mul (mul_pos (Real.exp_pos _) vp).le]
  have e : Real.exp (V*v)*V * (1/(V*v)) = Real.exp (V*v)/v := by
    rw [mul_one_div,mul_comm _ V,mul_div_mul_left _ _ vp.ne']
  rw [e]

theorem divideInterval {p : ℝ} (hp : 0 < p) (l r : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ w in Set.Ioc (l/p) (r/p), F w) =
      ∫⁻ y in Set.Ioc l r, ENNReal.ofReal (1/p) * F (y/p) := by
  have d : ∀ y ∈ Set.Ioc l r, HasDerivWithinAt
      (fun z : ℝ => z/p) (1/p) (Set.Ioc l r) y :=
    fun y _ => ((hasDerivAt_id' y).div_const p).hasDerivWithinAt
  have j : Set.InjOn (fun z : ℝ => z/p) (Set.Ioc l r) := by
    intro a _ b _ h
    exact (div_left_inj' hp.ne').mp h
  have e : Set.Ioc (l/p) (r/p) = (fun y : ℝ => y/p) '' Set.Ioc l r := by
    ext w
    constructor
    · rintro ⟨a,b⟩
      exact ⟨w*p,⟨(div_lt_iff₀ hp).mp a,(le_div_iff₀ hp).mp b⟩,mul_div_cancel_right₀ _ hp.ne'⟩
    · rintro ⟨y,⟨a,b⟩,rfl⟩
      exact ⟨div_lt_div_of_pos_right a hp,div_le_div_of_nonneg_right b hp.le⟩
  rw [e,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc d j,
    abs_of_pos (one_div_pos.mpr hp)]

#print axioms physicalIff
#print axioms physicalInterval
#print axioms logMeasure
#print axioms divideInterval
end Gap287.G41.Reverse
