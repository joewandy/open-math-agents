import Mathlib

/-!
Fourier bounds for uniform random subsets of a finite indexed family
in a prime field. A cell contributes the average of one and the
standard additive character. Its norm decays with the squared distance
of the centered representative from zero.
-/

open Finset Real
namespace Gap287.G23.Rect

/-- Jordan's inequality on the centered interval, followed by the
tangent-line inequality for the exponential. -/
theorem cosine_bound {x : ℝ} (small : |x| ≤ 1/2) :
    |cos (π*x)| ≤ exp (-2*x^2) := by
  have angle : |π*x| ≤ π/2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    linarith only [mul_le_mul_of_nonneg_left small pi_pos.le]
  have nn := cos_nonneg_of_mem_Icc (abs_le.mp angle)
  rw [abs_of_nonneg nn]
  calc
    _ ≤ 1 - 2/π^2 * (π*x)^2 :=
      cos_le_one_sub_mul_cos_sq (angle.trans (by linarith [pi_pos]))
    _ = -2*x^2 + 1 := by field_simp; ring
    _ ≤ _ := add_one_le_exp _

variable {p : ℕ} [NeZero p]

/-- The signed lift used by the arithmetic overlap estimate really is
centered, including the tie at p/2. -/
theorem normalized_small (z : ZMod p) :
    |(z.valMinAbs:ℝ)/p| ≤ 1/2 := by
  have pos : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have bound : 2*z.valMinAbs.natAbs ≤ p := by
    have := z.natAbs_valMinAbs_le
    omega
  have b : 2*(z.valMinAbs.natAbs:ℝ) ≤ p := by exact_mod_cast bound
  rw [Nat.cast_natAbs, Int.cast_abs] at b
  rw [abs_div, abs_of_pos pos]
  exact (div_le_iff₀ pos).mpr (by linarith only [b])

/-- Half-angle identity for the standard additive character. -/
theorem average_norm (z : ZMod p) :
    ‖(1 + ZMod.stdAddChar z) / 2‖ = |cos (π*((z.valMinAbs:ℝ)/p))| := by
  let θ := π*((z.valMinAbs:ℝ)/p)
  have e : ZMod.stdAddChar z =
      Complex.exp ((θ:ℂ)*Complex.I + (θ:ℂ)*Complex.I) := by
    calc
      _ = ZMod.stdAddChar (z.valMinAbs : ZMod p) := by rw [z.coe_valMinAbs]
      _ = _ := by
        rw [ZMod.stdAddChar_coe]
        unfold θ
        push_cast
        congr 1
        ring
  have factor : (1 + ZMod.stdAddChar z) / 2 =
      Complex.exp ((θ:ℂ)*Complex.I) * (cos θ : ℂ) := by
    rw [e, Complex.ofReal_cos, Complex.cos, ← mul_div_assoc, mul_add,
      ← Complex.exp_add, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, add_comm]
  rw [factor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem average_bound (z : ZMod p) :
    ‖(1 + ZMod.stdAddChar z) / 2‖ ≤ exp (-2*((z.valMinAbs:ℝ)/p)^2) := by
  rw [average_norm]
  exact cosine_bound (normalized_small z)

variable {ι : Type*}

/-- Fourier energy of the indexed summands at frequency h. -/
noncomputable def phaseEnergy (C : Finset ι) (f : ι → ZMod p) (h : ZMod p) : ℝ :=
  ∑ j ∈ C, (((h*f j).valMinAbs:ℝ)/p)^2

/-- Contribution of frequency h to the inversion formula at target t. -/
noncomputable def mode (C : Finset ι) (f : ι → ZMod p) (t h : ZMod p) : ℂ :=
  ZMod.stdAddChar (h*(-t)) * ∏ j ∈ C, ((1 + ZMod.stdAddChar (h*f j)) / 2)

theorem mode_zero (C : Finset ι) (f : ι → ZMod p) (t : ZMod p) :
    mode C f t 0 = 1 := by
  simp [mode, AddChar.map_zero_eq_one, show (1+1:ℂ)/2 = 1 by norm_num]

theorem mode_bound (C : Finset ι) (f : ι → ZMod p) (t h : ZMod p) :
    ‖mode C f t h‖ ≤ exp (-2 * phaseEnergy C f h) := by
  have unit : ‖ZMod.stdAddChar (h*(-t))‖ = 1 := by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [mode, norm_mul, unit, one_mul, norm_prod, phaseEnergy, mul_sum, Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => average_bound _

#print axioms cosine_bound
#print axioms normalized_small
#print axioms average_norm
#print axioms average_bound
#print axioms mode_zero
#print axioms mode_bound
end Gap287.G23.Rect
