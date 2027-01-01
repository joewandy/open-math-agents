import G41DoubleSmooth

/-! Difference of the jth discrete Fourier kernels at adjacent scales.
The estimate depends linearly on the width of the scale interval. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

namespace Stages

def angle (x : ℝ) := Complex.exp (Complex.I * ((2*Real.pi*x:ℝ):ℂ))

theorem angleAdd (x y : ℝ) : angle (x+y) = angle x * angle y := by
  rw [angle,angle,angle,mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem angleNorm (x : ℝ) : ‖angle x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem angleDrop (x : ℝ) : ‖angle x - 1‖ ≤ 2*Real.pi*|x| := by
  unfold angle
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]

theorem angleGap (x y : ℝ) : ‖angle x - angle y‖ ≤ 2*Real.pi*|x-y| := by
  calc
    _ = ‖(angle (x-y)-1)*angle y‖ := by
      rw [sub_mul,one_mul,← angleAdd,sub_add_cancel]
    _ = ‖angle (x-y)-1‖ := by rw [norm_mul,angleNorm,mul_one]
    _ ≤ _ := angleDrop _

def rotor (s x : ℝ) := angle (x*s)-1
def waveAt (h : ℤ) (s x : ℝ) := angle (x*(-(h:ℝ)*s))
def kernel (j : ℕ) (h : ℤ) (s x : ℝ) := waveAt h s x * rotor s x ^ j

theorem unitNorm (h : ℤ) (s x : ℝ) : ‖waveAt h s x‖ = 1 := angleNorm _

theorem rotorSmall (s x : ℝ) : ‖rotor s x‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans (by rw [angleNorm,norm_one]; norm_num)

theorem backward (h : ℤ) (s x : ℝ) :
    waveAt (h-1) s x = waveAt h s x * angle (x*s) := by
  unfold waveAt
  rw [← angleAdd]
  congr 1
  push_cast
  ring

theorem kernelStep (j : ℕ) (h : ℤ) (s x : ℝ) :
    kernel j (h-1) s x - kernel j h s x = kernel (j+1) h s x := by
  unfold kernel
  rw [backward,pow_succ]
  unfold rotor
  ring

variable {s t x U W : ℝ} {h : ℤ}
theorem rotorBound (xp : |x| ≤ 5) (sp : 0 ≤ s) : ‖rotor s x‖ ≤ 40*s := by
  apply (angleDrop _).trans
  rw [abs_mul,abs_of_nonneg sp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (show 2*Real.pi*|x| ≤ 40 by
      calc
        _ ≤ (2:ℝ)*4*5 := by gcongr; exact Real.pi_le_four
        _ = _ := by norm_num) sp

theorem rotorGap (xp : |x| ≤ 5) (st : t ≤ s) :
    ‖rotor s x-rotor t x‖ ≤ 40*(s-t) := by
  rw [rotor,rotor,sub_sub_sub_cancel_right]
  apply (angleGap _ _).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr st),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr st)
  calc
    _ ≤ (2:ℝ)*4*5 := by gcongr; exact Real.pi_le_four
    _ = _ := by norm_num

theorem waveGap (xp : |x| ≤ 5) (st : t ≤ s) (hh : |(h:ℝ)| ≤ 10*W) :
    ‖waveAt h s x-waveAt h t x‖ ≤ 400*W*(s-t) := by
  have wp := ((abs_nonneg _).trans hh)
  apply (angleGap _ _).trans
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr st)]
  calc
    _ ≤ 2*4*(5*(10*W*(s-t))) := by gcongr; exact Real.pi_le_four
    _ = _ := by ring


theorem kernelGap (xp : |x| ≤ 5) (tp : 0 ≤ t) (st : t ≤ s)
    (wp : 0 < W) (up : 40 ≤ U) (su : 40*s ≤ U/W) (hh : |(h:ℝ)| ≤ 10*W)
    (j : ℕ) :
    ‖kernel j h s x - kernel j h t x‖ ≤
      (400+(j:ℝ))*W*(s-t)*(U/W)^j := by
  have u : 0 < U := (by norm_num : (0:ℝ)<40).trans_le up
  have d := sub_nonneg.mpr st
  have as_ := (rotorBound xp (tp.trans st)).trans su
  have at_ := (rotorBound xp tp).trans ((mul_le_mul_of_nonneg_left st
    (by norm_num : (0:ℝ) ≤ 40)).trans su)
  induction j with
  | zero =>
    simp only [kernel,pow_zero,mul_one,Nat.cast_zero,add_zero]
    exact waveGap xp st hh
  | succ j ih =>
    have b : ‖kernel j h t x‖ ≤ (U/W)^j := by
      rw [kernel,norm_mul,unitNorm,one_mul,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) at_ _
    have e : kernel (j+1) h s x - kernel (j+1) h t x =
        (kernel j h s x-kernel j h t x) * rotor s x +
        kernel j h t x * (rotor s x-rotor t x) := by
      unfold kernel
      rw [pow_succ,pow_succ]
      ring
    rw [e]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul ih as_ (norm_nonneg _) (by positivity))
      (mul_le_mul b (rotorGap xp st) (norm_nonneg _) (by positivity))).trans
    calc
      _ ≤ (400+(j:ℝ))*W*(s-t)*(U/W)^j*(U/W) + (U/W)^j*(U*(s-t)) := by gcongr
      _ = _ := by
        rw [Nat.cast_succ,pow_succ]
        field_simp
        ring

#print axioms kernelStep
#print axioms kernelGap
end Stages
end Gap287.G41.Double
