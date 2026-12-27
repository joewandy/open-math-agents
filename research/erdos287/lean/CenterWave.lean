import CenterGrid

/-!
At a centered frequency, use the real cosine at each denominator and
collect all half-angles into one exponential involving the total mass.
-/

noncomputable section
namespace Gap287.G23.Center

open Finset Real
open scoped Classical


def unitWave (θ : ℝ) := Complex.exp ((θ:ℂ)*Complex.I)

theorem unit_add (x y : ℝ) : unitWave (x+y) = unitWave x * unitWave y := by
  rw [unitWave,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem unit_sum (A : Finset ℕ) (f : ℕ → ℝ) :
    unitWave (∑ n ∈ A, f n) = ∏ n ∈ A, unitWave (f n) := by
  simp only [unitWave,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem split_wave (θ : ℝ) :
    (1+unitWave (2*θ))/2 = unitWave θ * (cos θ:ℂ) := by
  rw [two_mul,unitWave,Complex.ofReal_add,add_mul,unitWave,Complex.ofReal_cos,
    Complex.cos,← mul_div_assoc,mul_add,← Complex.exp_add,← Complex.exp_add,
    neg_mul,add_neg_cancel,Complex.exp_zero,add_comm]

theorem sum_angles (A : Finset ℕ) (z : ℤ) :
    (∑ n ∈ A, π*(z:ℝ)/n) = π*(z:ℝ)*(mass A:ℝ) := by
  rw [mass,Rat.cast_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [Rat.cast_inv,Rat.cast_natCast,div_eq_mul_inv]

variable {Q n : ℕ} [NeZero Q] {k : ℤ} {x : ℚ} {A : Finset ℕ}

theorem character (z : ZMod Q) {y : ℝ} (grid : (Q:ℝ)*y = k) :
    ZMod.stdAddChar (z * (k:ZMod Q)) = unitWave (2*π*(z.valMinAbs:ℝ)*y) := by
  have e : z * (k:ZMod Q) = ((z.valMinAbs*k:ℤ):ZMod Q) := by
    rw [Int.cast_mul,z.coe_valMinAbs]
  have hc : (Q:ℂ)*(y:ℂ) = k := by exact_mod_cast grid
  have qp : (Q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  rw [e,ZMod.stdAddChar_coe,unitWave]
  push_cast
  rw [← hc]
  congr 1
  field_simp

theorem target_wave (z : ZMod Q) (grid : (Q:ℚ)*x = k) :
    ZMod.stdAddChar (z * -(k:ZMod Q)) = unitWave (2*π*(z.valMinAbs:ℝ)* -(x:ℝ)) := by
  have gr : (Q:ℝ)*(x:ℝ) = k := by exact_mod_cast grid
  rw [← Int.cast_neg]
  exact character z (by rw [mul_neg,gr,Int.cast_neg])

theorem site_wave (z : ZMod Q) (dvd : n ∣ Q) :
    (1+ZMod.stdAddChar (z * residue Q n))/2 =
      unitWave (π*(z.valMinAbs:ℝ)/n) * (cos (π*(z.valMinAbs:ℝ)/n):ℂ) := by
  have grid : (Q:ℝ)*(n:ℝ)⁻¹ = (((Q/n:ℕ):ℤ):ℝ) := by
    rw [Int.cast_natCast,Nat.cast_div_charZero dvd,div_eq_mul_inv]
  rw [residue,← Int.cast_natCast,character z grid,← split_wave]
  rw [show 2*π*(z.valMinAbs:ℝ)*(n:ℝ)⁻¹ = 2*(π*(z.valMinAbs:ℝ)/n) by ring]

theorem mode_wave (z : ZMod Q) (dvd : ∀ n ∈ A, n ∣ Q) (grid : (Q:ℚ)*x = k) :
    Rect.mode A (residue Q) (k:ZMod Q) z =
      unitWave (2*π*(z.valMinAbs:ℝ)*((mass A:ℝ)/2-(x:ℝ))) *
      ((∏ n ∈ A, cos (π*(z.valMinAbs:ℝ)/n):ℝ):ℂ) := by
  rw [Rect.mode,target_wave z grid,
    prod_congr rfl (fun n h => site_wave z (dvd n h)),prod_mul_distrib,
    ← unit_sum,← Complex.ofReal_prod,← mul_assoc,← unit_add,sum_angles]
  congr 2
  ring

theorem mode_real (z : ZMod Q) (dvd : ∀ n ∈ A, n ∣ Q) (grid : (Q:ℚ)*x = k) :
    (Rect.mode A (residue Q) (k:ZMod Q) z).re =
      cos (2*π*(z.valMinAbs:ℝ)*((mass A:ℝ)/2-(x:ℝ))) *
      ∏ n ∈ A, cos (π*(z.valMinAbs:ℝ)/n) := by
  rw [mode_wave z dvd grid,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,unitWave,Complex.exp_ofReal_mul_I_re]

theorem mode_abs (z : ZMod Q) (dvd : ∀ n ∈ A, n ∣ Q) (grid : (Q:ℚ)*x = k) :
    ‖Rect.mode A (residue Q) (k:ZMod Q) z‖ = ∏ n ∈ A, factor z.valMinAbs n := by
  rw [mode_wave z dvd grid,norm_mul,unitWave,Complex.norm_exp_ofReal_mul_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,Finset.abs_prod]
  rfl

#print axioms unit_add
#print axioms unit_sum
#print axioms split_wave
#print axioms sum_angles
#print axioms character
#print axioms target_wave
#print axioms site_wave
#print axioms mode_wave
#print axioms mode_real
#print axioms mode_abs
end Gap287.G23.Center
end
