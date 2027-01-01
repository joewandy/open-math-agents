import G41Result

/-! At the G41 scale the pinned nonvanishing theorem removes the need
for an exceptional-prime reservation in the small conductor argument.
This is a check on the analytic domain, separate from the two tail bounds. -/
noncomputable section
namespace Gap287.G41.Unreserved
open Real
set_option maxHeartbeats 2500000

def width (M : ℕ) : ℝ := 1/(100*(log (M:ℝ))^(0.4:ℝ))

variable {M : ℕ} (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem small : 0 < width M ∧ width M ≤ 1/100 := by
  have h : 1 < log (M:ℝ) := lt_trans (by norm_num) ((PairReturn.sample M).b.logLarge big)
  have b : 1 ≤ (log (M:ℝ))^(0.4:ℝ) := Real.one_le_rpow h.le (by norm_num)
  unfold width
  exact ⟨one_div_pos.mpr (by linarith only [b]),
    one_div_le_one_div_of_le (by norm_num) (by linarith only [b])⟩

theorem strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (non : χ ≠ 1)
    {s : ℂ} (z : 1 - 5*width M ≤ s.re) : DirichletCharacter.LFunction χ s ≠ 0 :=
  Erdos287.LFunction_ne_zero_of_seven_eighths_lt_re χ
    (by linarith only [z,(small big).2]) (Or.inl non)

theorem disk {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (non : χ ≠ 1)
    {t : ℝ} {s : ℂ} (d : ‖s - (((1+2*width M:ℝ):ℂ) + (t:ℂ)*Complex.I)‖ ≤ 3*width M) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  apply strip big χ non
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans d)).1
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] at h
  linarith only [h,(small big).1]

#print axioms small
#print axioms strip
#print axioms disk
end Gap287.G41.Unreserved
