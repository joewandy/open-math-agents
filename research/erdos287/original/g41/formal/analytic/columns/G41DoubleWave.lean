import G41DoubleFreeze

/-! Rational phases in Projection become the same complex additive
character as in the first Poisson formula, with positive sign. -/
noncomputable section
namespace Gap287.G41.Double
open Gap287.G41.Projection
open scoped Classical
set_option maxHeartbeats 2400000

def wave (t : ℚ) := Complex.exp (Complex.I * ((2*Real.pi*(t:ℝ):ℝ):ℂ))

theorem waveAdd (t u : ℚ) : wave (t+u) = wave t * wave u := by
  unfold wave
  rw [Rat.cast_add,mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem waveInt (k : ℤ) : wave (k:ℚ) = 1 := by
  apply Eq.trans _ (Complex.exp_int_mul_two_pi_mul_I k)
  unfold wave
  congr 1
  push_cast
  ring

theorem waveSame {t u : ℚ} (h : Same t u) : wave t = wave u := by
  obtain ⟨k,hk⟩ := h
  rw [show t = u + (k:ℚ) by linarith,waveAdd,waveInt,mul_one]

theorem waveNorm (t : ℚ) : ‖wave t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem waveDrop (t : ℚ) : ‖1-wave (-t)‖ ≤ 2*Real.pi*|(t:ℝ)| := by
  rw [norm_sub_rev,wave]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi),
    Rat.cast_neg,abs_neg]

theorem waveChar (q : ℕ) [NeZero q] (h : ℤ) (x : ℕ) :
    ZMod.stdAddChar ((h:ZMod q)*(x:ZMod q)) = wave (((h*(x:ℤ):ℤ):ℚ)/(q:ℚ)) := by
  rw [← Int.cast_natCast x,← Int.cast_mul,ZMod.stdAddChar_coe,wave]
  congr 1
  push_cast
  ring

def tiny (L m : ℕ) (h α : ℤ) : ℚ := ((h*α:ℤ):ℚ)/((L*m:ℕ):ℚ)

theorem tinyBound (L : ℕ) {m : ℕ} (mp : 0 < m)
    (h α : ℤ) {W : ℝ} (hw : |(h:ℝ)| ≤ W) :
    |(tiny L m h α:ℝ)| ≤ W * |(α:ℝ)| * (L:ℝ)⁻¹ := by
  unfold tiny
  push_cast
  rw [abs_div,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ L*m),← div_eq_mul_inv]
  by_cases l : L=0
  · simp [l]
  exact div_le_div₀ (mul_nonneg ((abs_nonneg _).trans hw) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) (by positivity)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast
      (show 1 ≤ m from mp)))

#print axioms waveSame
#print axioms waveDrop
#print axioms waveChar
#print axioms tinyBound
end Gap287.G41.Double
