import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A discrete solution with lag n+1. The zero extension allows the
recurrence to hold on all of ℤ, including the jump at zero. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset Real Filter
open scoped Topology
set_option maxHeartbeats 1800000

def discrete (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | m+1 => discrete n m +
      if n ≤ m then discrete n (m-n)/((m:ℝ)+1) else 0
termination_by m => m

def extended (n : ℕ) (m : ℤ) := if 0 ≤ m then discrete n m.toNat else 0

theorem discretePos (n m : ℕ) : 0 < discrete n m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [discrete];norm_num
    | succ m =>
      rw [discrete]
      apply add_pos_of_pos_of_nonneg (ih m (by omega))
      split
      · exact div_nonneg (ih (m-n) (by omega)).le (by positivity)
      exact le_rfl

theorem discreteMono (n : ℕ) : Monotone (discrete n) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [discrete]
  apply le_add_of_nonneg_right
  split
  · exact div_nonneg (discretePos n (m-n)).le (by positivity)
  exact le_rfl

theorem noDelay (m : ℕ) : discrete 0 m = (m:ℝ)+1 := by
  induction m with
  | zero => rw [discrete];norm_num
  | succ m ih =>
    rw [discrete,if_pos (Nat.zero_le m),Nat.sub_zero,ih,div_self (by positivity),Nat.cast_succ]

theorem extendedNat (n m : ℕ) : extended n m = discrete n m := by simp [extended]

theorem extendedNonneg (n : ℕ) (m : ℤ) : 0 ≤ extended n m := by
  unfold extended
  split
  · exact (discretePos ..).le
  exact le_rfl

theorem extendedMono (n : ℕ) : Monotone (extended n) := by
  intro x y le
  by_cases h : 0 ≤ x
  · rw [extended,extended,if_pos h,if_pos (h.trans le)]
    exact discreteMono n (Int.toNat_le_toNat le)
  rw [extended,if_neg h]
  exact extendedNonneg n y

theorem delayed (n : ℕ) (m : ℤ) :
    (m:ℝ) * (extended n m - extended n (m-1)) = extended n (m-((n:ℤ)+1)) := by
  rcases lt_trichotomy m 0 with neg|rfl|pos
  · rw [extended,if_neg (by omega),extended,if_neg (by omega),extended,if_neg (by omega)]
    ring
  · rw [Int.cast_zero,zero_mul,extended,if_neg (by omega)]
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = ((k+1:ℕ):ℤ) := ⟨(m-1).toNat,by omega⟩
  rw [extendedNat,discrete,show ((k+1:ℕ):ℤ)-1=k by omega,extendedNat,add_sub_cancel_left]
  by_cases h : n ≤ k
  · rw [if_pos h,show ((k+1:ℕ):ℤ)-((n:ℤ)+1) = ((k-n:ℕ):ℤ) by omega,extendedNat]
    push_cast
    exact mul_div_cancel₀ _ (by positivity)
  rw [if_neg h,mul_zero,extended,if_neg (by omega)]

def term (n j : ℕ) : ℝ := ((n:ℝ)+1)⁻¹ ^ j / j.factorial

theorem termPos (n j : ℕ) : 0 ≤ term n j := by unfold term;positivity

theorem termStep (n j : ℕ) :
    ((j:ℝ)+1) * ((n:ℝ)+1) * term n (j+1) = term n j := by
  unfold term
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

theorem termLimit (n : ℕ) :
    Tendsto (fun m => ∑ j ∈ range m, term n j) atTop (𝓝 (exp ((n:ℝ)+1)⁻¹)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (((n:ℝ)+1)⁻¹)).tendsto_sum_nat

theorem termBound (n m : ℕ) :
    (∑ j ∈ range m, term n j) ≤ exp ((n:ℝ)+1)⁻¹ := by
  apply ge_of_tendsto (termLimit n)
  filter_upwards [eventually_ge_atTop m] with k hk
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => termPos .. 

#print axioms discretePos
#print axioms discreteMono
#print axioms noDelay
#print axioms extendedNat
#print axioms extendedNonneg
#print axioms extendedMono
#print axioms delayed
#print axioms termPos
#print axioms termStep
#print axioms termLimit
#print axioms termBound
end Gap287.G41.Rosser
