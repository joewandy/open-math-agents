import LossScale
import Interval

/-!
Uniform harmonic bounds over the entire admissible range of lower
endpoints. The endpoints of the interval are both included.
-/

noncomputable section
namespace Gap287.G23.DivisorLoss

open Finset Real
open scoped Classical


def mass (S : Finset ℕ) : ℝ := ∑ n ∈ S, 1/(n:ℝ)

structure Window (N m : ℕ) : Prop where
  large : 10^18 ≤ log N
  left : 0.32*(N:ℝ) ≤ m
  right : (m:ℝ) ≤ (N:ℝ)/3

variable {N m : ℕ} {S U : Finset ℕ}

theorem window_size (h : Window N m) : (1000:ℝ) ≤ m := by
  linarith only [huge h.large,h.left]

theorem window_pos (h : Window N m) : 0 < m :=
  Nat.cast_pos.mp (show (0:ℝ) < m by linarith only [window_size h])

theorem window_order (h : Window N m) : m ≤ N := by
  exact Nat.cast_le.mp (show (m:ℝ) ≤ N by linarith only [h.right,huge h.large])

theorem window_logs (h : Window N m) :
    1.09 ≤ log ((N:ℝ)/m) ∧ log ((N:ℝ)/m) ≤ 1.141 := by
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr (window_pos h)
  have np : (0:ℝ) < N := by linarith only [huge h.large]
  have a : 3 ≤ (N:ℝ)/m := (le_div_iff₀ mp).mpr (by linarith only [h.right])
  have b : (N:ℝ)/m ≤ 3*(25/24) := (div_le_iff₀ mp).mpr (by linarith only [h.left])
  refine ⟨le_trans ?_ (log_le_log (by norm_num) a),
    le_trans (log_le_log (div_pos np mp) b) ?_⟩
  · linarith only [log_three_gt_d9]
  · rw [log_mul (by norm_num) (by norm_num)]
    linarith only [log_three_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<25/24)]

theorem full_window (h : Window N m) :
    1.09 ≤ mass (Icc m N) ∧ mass (Icc m N) ≤ 1.15 := by
  obtain ⟨a,b⟩ := Gibbs.harmonic (window_pos h) (window_order h)
  obtain ⟨lo,hi⟩ := window_logs h
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr (window_pos h)
  have inv : 1/(m:ℝ) ≤ 0.001 := (div_le_iff₀ mp).mpr (by linarith only [window_size h])
  exact ⟨lo.trans a,b.trans (by linarith only [inv,hi])⟩

theorem interval_mass (big : 10^18 ≤ log N) (left : 0.32*(N:ℝ) ≤ m) (right : (m:ℝ) ≤ (N:ℝ)/3) :
    1.09 ≤ ∑ n ∈ Icc m N, 1/(n:ℝ) ∧ (∑ n ∈ Icc m N, 1/(n:ℝ)) ≤ 1.15 :=
  full_window ⟨big,left,right⟩

theorem mass_mono (sub : S ⊆ U) : mass S ≤ mass U :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

theorem mass_upper (mp : 0 < m) (sub : S ⊆ Icc m N) :
    mass S ≤ (#S:ℝ)/m := by
  have mpos : (0:ℝ) < m := Nat.cast_pos.mpr mp
  calc
    _ ≤ ∑ _n ∈ S, 1/(m:ℝ) := by
      refine sum_le_sum fun i h => div_le_div_of_nonneg_left zero_le_one mpos ?_
      exact Nat.cast_le.mpr (mem_Icc.mp (sub h)).1
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]

#print axioms window_size
#print axioms window_pos
#print axioms window_order
#print axioms window_logs
#print axioms full_window
#print axioms interval_mass
#print axioms mass_mono
#print axioms mass_upper
end Gap287.G23.DivisorLoss
end
