import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional local bound for G26

For a fixed block of size k and width w, each t > 0 can have its own
normalised local value U. The same H, C and c must work for all t.
The comparison and continuity estimates in the hypothesis are inputs.
This file proves the scalar implications without a tensor library.
-/

namespace Gap287.G26.LocalBound

variable {k : ℕ} {C c H w : ℝ}

/-- Two estimates at every positive parameter, with a common global bound.
For a local price P at t, the intended witness U is exp (P / w). -/
def Estimates (k : ℕ) (C c H w : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ U : ℝ, U ≤ Real.exp (H / w) ∧
    (k : ℝ) ≤ U + C * Real.exp (-(c * t))

/-- Choose one large parameter to contradict any strictly positive gap. -/
theorem count_le (hC : 0 ≤ C) (hc : 0 < c) (h : Estimates k C c H w) :
    (k : ℝ) ≤ Real.exp (H / w) := by
  by_contra! bad
  let d := (k : ℝ) - Real.exp (H / w)
  have hd : 0 < d := sub_pos.mpr bad
  let t := (C / d + 1) / c
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨U, hu, hk⟩ := h t ht
  have hdv : C / d < Real.exp (c * t) := by
    have eq : c * t = C / d + 1 := mul_div_cancel₀ _ hc.ne'
    rw [eq]
    linarith [Real.add_one_le_exp (C / d + 1)]
  have herr : C * Real.exp (-(c * t)) < d := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), mul_comm d]
    exact (div_lt_iff₀ hd).mp hdv
  exact (not_lt_of_ge hk) (by unfold d at herr; linarith)

/-- A positive number of labels forces the corresponding price. -/
theorem price_ge (hk : 0 < k) (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 < c)
    (h : Estimates k C c H w) : w * Real.log (k : ℝ) ≤ H := by
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hk) (count_le hC hc h)
  rw [Real.log_exp, le_div_iff₀ hw, mul_comm] at hlog
  exact hlog

/-- A price saving δ per copy bounds the number of surviving words.
The count form also covers zero words. For δ > 0 and n > 0 the
multiplicative loss relative to r ^ n is strictly positive. -/
theorem power_bound {r n : ℕ} {δ : ℝ} (hr : 0 < r) (hw : 0 < w)
    (hC : 0 ≤ C) (hc : 0 < c) (h : Estimates k C c H w)
    (cheap : H ≤ (n : ℝ) * (w * Real.log (r : ℝ) - δ)) :
    (k : ℝ) ≤ (r : ℝ)^n * Real.exp (-(n : ℝ) * δ / w) := by
  refine (count_le hC hc h).trans ?_
  rw [← Real.exp_log (Nat.cast_pos.mpr hr : (0 : ℝ) < (r : ℝ)),
    ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hw]
  calc
    _ ≤ _ := cheap
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ hw.ne']; ring

#print axioms count_le
#print axioms price_ge
#print axioms power_bound

end Gap287.G26.LocalBound
