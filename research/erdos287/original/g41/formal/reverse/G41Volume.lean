import G41Slice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! From positive powers and finite differences to unit-cube slices.
The auxiliary functions use the value one for the zeroth power at zero. -/
open MeasureTheory
namespace Gap287.G41.Reverse
set_option maxHeartbeats 4000000

private noncomputable def posPow (n : ℕ) (s : ℝ) : ℝ := if 0 ≤ s then s^n else 0
private noncomputable def diff : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, s => f s
  | k+1, f, s => diff k f s - diff k f (s-1)
private lemma difSucc (k : ℕ) (f : ℝ → ℝ) (s : ℝ) :
    diff k f s - diff k f (s-1) = diff (k+1) f s := rfl


private lemma posStep (n : ℕ) : posPow (n+1) = fun s => s * posPow n s := by
  funext s
  unfold posPow
  split <;> simp [pow_succ']

private lemma diffStep (f : ℝ → ℝ) (k : ℕ) (s : ℝ) :
    diff (k+1) (fun z => z*f z) s =
      s * diff (k+1) f s + (k+1)*diff k f (s-1) := by
  induction k generalizing s with
  | zero => simp [diff]; ring
  | succ k ih =>
    rw [diff,ih,ih,← difSucc (k+1)]
    push_cast
    rw [← difSucc k f (s-1)]
    ring

private lemma density (n : ℕ) (s : ℝ) :
    diff (n+1) (posPow n) s = n.factorial * slice n s := by
  induction n generalizing s with
  | zero =>
    rw [slice]
    by_cases l : 0 ≤ s
    · by_cases h : s < 1
      · simp [diff,posPow,l,h,show ¬0 ≤ s-1 by linarith]
      · simp [diff,posPow,l,h,show 0 ≤ s-1 by linarith]
    · simp [diff,posPow,l,show ¬0 ≤ s-1 by linarith]
  | succ n ih =>
    rw [posStep,diffStep,← difSucc (n+1),ih,ih,Nat.factorial_succ,slice]
    push_cast
    have h : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

private lemma monoPower (n : ℕ) : Monotone (posPow n) := by
  intro x y h
  by_cases a : 0 ≤ x
  · rw [posPow,posPow,if_pos a,if_pos (a.trans h)]
    exact pow_le_pow_left₀ a h _
  · rw [posPow,posPow,if_neg a]
    split <;> positivity

private lemma fromZero (n : ℕ) (s : ℝ) :
    (∫ u in (0:ℝ)..s, posPow n u) = posPow (n+1) s/(n+1) := by
  rcases le_or_gt 0 s with h|h
  · have e : (∫ u in (0:ℝ)..s, posPow n u) = ∫ u in (0:ℝ)..s, u^n := by
      exact intervalIntegral.integral_congr_Ioo_of_le h
        (fun u hu => if_pos hu.1.le)
    rw [e,integral_pow,posPow,if_pos h,zero_pow (by omega : n+1 ≠ 0),sub_zero]
  · rw [intervalIntegral.integral_symm]
    have e : (∫ u in s..(0:ℝ), posPow n u) = ∫ _ in s..(0:ℝ), (0:ℝ) := by
      exact intervalIntegral.integral_congr_Ioo_of_le h.le
        (fun u hu => if_neg (not_le.mpr hu.2))
    rw [e]
    simp [posPow,not_le.mpr h]

private lemma powerPanel (n : ℕ) (s : ℝ) :
    (∫ u in (0:ℝ)..1, posPow n (s-u)) = diff 1 (posPow (n+1)) s / (n+1) := by
  rw [intervalIntegral.integral_comp_sub_left,sub_zero,
    ← intervalIntegral.integral_interval_sub_left ((monoPower n).intervalIntegrable (a := 0))
      (monoPower n).intervalIntegrable,fromZero,fromZero,← sub_div]
  rfl

private lemma panelIntegrable (k n : ℕ) (s : ℝ) :
    IntervalIntegrable (fun u => diff k (posPow n) (s-u)) volume 0 1 := by
  induction k generalizing s with
  | zero =>
    have a : Antitone (fun u => posPow n (s-u)) :=
      fun _ _ h => monoPower n (sub_le_sub_left h _)
    exact a.intervalIntegrable
  | succ k ih =>
    simpa only [← difSucc k,sub_right_comm s _ (1:ℝ)] using (ih s).sub (ih (s-1))

private lemma panel (k n : ℕ) (s : ℝ) :
    (∫ u in (0:ℝ)..1, diff k (posPow n) (s-u)) =
      diff (k+1) (posPow (n+1)) s / (n+1) := by
  induction k generalizing s with
  | zero => exact powerPanel n s
  | succ k ih =>
    have e : ∀ u : ℝ, s-u-1 = s-1-u := fun _ => by ring
    simp only [← difSucc k (posPow n),e]
    rw [intervalIntegral.integral_sub (panelIntegrable k n s) (panelIntegrable k n (s-1)),
      ih,ih,← sub_div,← difSucc (k+1)]

theorem sliceIntegrable (n : ℕ) (s : ℝ) :
    IntervalIntegrable (fun u => slice n (s-u)) volume 0 1 := by
  have hp : (n.factorial : ℝ) ≠ 0 := by positivity
  have e : (fun u => slice n (s-u)) =
      fun u => diff (n+1) (posPow n) (s-u) / n.factorial := by
    ext u
    rw [density,mul_div_cancel_left₀ _ hp]
  rw [e]
  exact (panelIntegrable _ _ _).div_const _

/-- Volume in the first n+1 coordinates with the final coordinate
fixed by the slice sum. This also covers integer slice locations. -/
theorem slicePanel (n : ℕ) (s : ℝ) :
    (∫ u in (0:ℝ)..1, slice n (s-u)) = slice (n+1) s := by
  have a := panel (n+1) n s
  simp only [density,intervalIntegral.integral_const_mul,Nat.factorial_succ] at a
  push_cast at a
  have hp : (n:ℝ)+1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  rw [a]
  field_simp

#print axioms sliceIntegrable
#print axioms slicePanel
end Gap287.G41.Reverse
