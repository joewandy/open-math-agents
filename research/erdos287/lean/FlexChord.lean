import Mathlib

/-!
Compare a fair Bernoulli factor at a point on the unit circle with a
biased factor at a bounded integer multiple of its argument. Chord
lengths let us avoid choosing a lift of the phase modulo one.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real
open scoped Classical

structure Bias (α : ℝ) (D : ℕ) : Prop where
  lo : 0 ≤ α
  hi : α ≤ 1
  small : 4*α*(1-α)*(D:ℝ)^2 ≤ 1

def factor (α : ℝ) (z : ℂ) := (α:ℂ)*z + ((1-α:ℝ):ℂ)

variable {α : ℝ} {D m : ℕ} {z : ℂ}

theorem factor_sq (α : ℝ) (unit : ‖z‖ = 1) :
    ‖factor α z‖^2 = 1 - α*(1-α)*‖1-z‖^2 := by
  have id : ‖factor α z‖^2 = (1-α) + α*‖z‖^2 - α*(1-α)*‖1-z‖^2 := by
    simp only [factor,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  rw [id,unit]
  ring

theorem fair_sq (unit : ‖z‖ = 1) :
    ‖(1+z)/2‖^2 = 1 - (1/4)*‖1-z‖^2 := by
  have eq : (1+z)/2 = factor (1/2) z := by
    unfold factor
    push_cast
    ring
  rw [eq,factor_sq _ unit]
  ring

/-- The chord form of the inequality |sin(m x)| ≤ m |sin x|. -/
theorem chord (unit : ‖z‖ = 1) (m : ℕ) : ‖1-z^m‖ ≤ m*‖1-z‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : ‖z^m-z^(m+1)‖ = ‖1-z‖ := by
      rw [pow_succ,← mul_one_sub,norm_mul,norm_pow,unit,one_pow,one_mul]
    have h := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (z^m) (z^(m+1))
    rw [step] at h
    push_cast
    linarith only [h,ih]

theorem factor_compare (bias : Bias α D) (cap : m ≤ D) (unit : ‖z‖ = 1) :
    ‖(1+z)/2‖ ≤ ‖factor α (z^m)‖ := by
  have unit' : ‖z^m‖ = 1 := by rw [norm_pow,unit,one_pow]
  have bound : ‖1-z^m‖ ≤ D*‖1-z‖ :=
    (chord unit m).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (norm_nonneg _))
  have nn := mul_nonneg bias.lo (sub_nonneg.mpr bias.hi)
  have sq := pow_le_pow_left₀ (norm_nonneg _) bound 2
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [fair_sq unit,factor_sq _ unit']
  linarith only [mul_le_mul_of_nonneg_left sq nn,
    mul_le_mul_of_nonneg_right bias.small (sq_nonneg ‖1-z‖)]

theorem bias_twelve_million : Bias (1/10^15) 12000000 := by
  constructor <;> norm_num

#print axioms factor_sq
#print axioms fair_sq
#print axioms chord
#print axioms factor_compare
#print axioms bias_twelve_million
end Gap287.G23.Flex
end
