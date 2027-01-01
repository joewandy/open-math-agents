import G41Walk
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The cardinal spline of n+1 unit intervals. The right end of the
one-factor interval is excluded. All large-bin drift is one-sided. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 3000000

noncomputable def slice : ℕ → ℝ → ℝ
  | 0, s => if 0 ≤ s ∧ s < 1 then 1 else 0
  | n+1, s => (s * slice n s + (n+2-s)*slice n (s-1))/(n+1)

def scale (n : ℕ) := Nat.factorial n * D^n

theorem scalePos (n : ℕ) : 0 < scale n := Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (by decide))

theorem sliceOutside (n : ℕ) (s : ℝ) (e : s < 0 ∨ (n:ℝ)+1 ≤ s) : slice n s = 0 := by
  induction n generalizing s with
  | zero =>
    rw [slice,if_neg]
    rintro ⟨l,h⟩
    rcases e with a|a <;> linarith
  | succ n ih =>
    push_cast at e
    have u : slice n s = 0 := ih s (by rcases e with a|a <;> first | left; linarith | right; linarith)
    have v : slice n (s-1) = 0 := ih (s-1) (by rcases e with a|a <;> first | left; linarith | right; linarith)
    rw [slice,u,v]
    ring

theorem sliceNonneg (n : ℕ) (s : ℝ) : 0 ≤ slice n s := by
  induction n generalizing s with
  | zero => unfold slice; split <;> norm_num
  | succ n ih =>
    by_cases e : s < 0 ∨ ((n+1 : ℕ) : ℝ)+1 ≤ s
    · rw [sliceOutside _ _ e]
    push_cast at e
    rw [slice]
    have p : 0 ≤ s := le_of_not_gt (fun h => e (.inl h))
    have u : s < (n:ℝ)+1+1 := lt_of_not_ge (fun h => e (.inr h))
    exact div_nonneg (add_nonneg (mul_nonneg p (ih _)) (mul_nonneg (by linarith) (ih _)))
      (by positivity)

private lemma scaled (n : ℕ) (s : ℝ) :
    slice (n+1) s * scale (n+1) =
      (s*D)*(slice n s * scale n) + (((n:ℝ)+2-s)*D)*(slice n (s-1)*scale n) := by
  rw [slice,scale,scale,Nat.factorial_succ,pow_succ]
  push_cast
  have h : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp

private lemma weightNonneg (n : ℕ) (s : ℝ) : 0 ≤ slice n s * scale n :=
  mul_nonneg (sliceNonneg _ _) (Nat.cast_nonneg _)

/-- The recurrence bounds the entire shifted interval. One positive
coefficient grows by at most 1 after scaling by D. The other decreases. -/
theorem sliceUpper (n j : ℕ) {δ : ℝ} (lo : 0 ≤ δ) (hi : δ*D ≤ 1) :
    slice n (j+δ) * scale n ≤ (upper n j : ℝ) := by
  have small : δ < 1 := by unfold D at hi; norm_num at hi; linarith
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [slice,upper,scale,lo,small]
    | succ j =>
      rw [sliceOutside _ _ (.inr (by push_cast; linarith)),zero_mul]
      exact Nat.cast_nonneg _
  | succ n ih =>
    cases j with
    | zero =>
      rw [upper,scaled,Nat.cast_zero,zero_add,sliceOutside n (δ-1) (.inl (by linarith))]
      simp only [zero_mul,mul_zero,add_zero]
      have h := ih 0
      rw [Nat.cast_zero,zero_add] at h
      exact (mul_le_of_le_one_left (weightNonneg _ _) hi).trans h
    | succ i =>
      by_cases bad : i+1 > n+1
      · have b : (n:ℝ)+1 ≤ i := by exact_mod_cast (show n+1 ≤ i by omega)
        rw [sliceOutside _ _ (.inr (by push_cast; linarith)),zero_mul]
        exact Nat.cast_nonneg _
      have h : i ≤ n+1 := by omega
      rw [upper,if_neg bad,scaled]
      push_cast [Nat.cast_sub h]
      rw [show (i:ℝ)+1+δ-1 = i+δ by ring]
      have h₁ := ih (i+1)
      push_cast at h₁
      have h₂ := ih i
      refine add_le_add ?_ ?_
      · apply mul_le_mul _ h₁ (weightNonneg _ _) (by positivity)
        norm_num [D] at hi
        linarith
      · have h' : (i:ℝ) ≤ n+1 := by exact_mod_cast h
        apply mul_le_mul _ h₂ (weightNonneg _ _)
          (mul_nonneg (sub_nonneg.mpr h') (Nat.cast_nonneg _))
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        linarith

#print axioms scalePos
#print axioms sliceOutside
#print axioms sliceNonneg
#print axioms sliceUpper
end Gap287.G41.Reverse
