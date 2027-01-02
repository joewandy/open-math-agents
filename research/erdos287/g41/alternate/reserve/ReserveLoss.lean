import PairKernel
import Mathlib.Analysis.Real.Sqrt

/-! Cauchy for the ordered signed pairs of the score argument.
Group all labels at one node before using Cauchy. This preserves the gain
from the disjoint support of the errors at the reserved prime. -/
noncomputable section
namespace Gap287.G41.Reservation
open Finset Real Moment Pairs
set_option maxHeartbeats 1800000

variable (b : Sample) (u e : ℕ → ℕ → ℝ)

def normSq := ∑ n ∈ b.nodes, short b n * (∑ i ∈ b.labels, |u i n|)^2

def crossAt (n : ℕ) :=
  ∑ i ∈ b.labels, ∑ j ∈ b.labels.erase i, kernel (b.g i) (b.g j) * u i n * e j n

def mixed := ∑ n ∈ b.nodes, short b n * crossAt b u e n

theorem nodeBound (n : ℕ) :
    |crossAt b u e n| ≤ (∑ i ∈ b.labels, |u i n|) * (∑ j ∈ b.labels, |e j n|) := by
  rw [sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i b.labels)
    (fun _ _ _ => mul_nonneg (abs_nonneg (u i n)) (abs_nonneg _)))
  refine sum_le_sum fun j hj => ?_
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _)
    (bound (b.group i hi) (b.group j (mem_erase.mp hj).2))) (abs_nonneg _)

theorem norm_nonneg : 0 ≤ normSq b u :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg b.wp (sq_nonneg _)) (sq_nonneg _)

theorem mixedBound : |mixed b u e| ≤ √(normSq b u * normSq b e) := by
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  unfold mixed normSq
  have pos (n : ℕ) : 0 ≤ short b n := mul_nonneg b.wp (sq_nonneg _)
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul b.nodes
    (fun n _ => mul_nonneg (pos n) (sq_nonneg _))
    (fun n _ => mul_nonneg (pos n) (sq_nonneg _)) ?_
  intro n _
  have z := pow_le_pow_left₀ (abs_nonneg _) (nodeBound b u e n) 2
  rw [sq_abs,mul_pow] at z
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left z (sq_nonneg (short b n))).trans_eq (by ring)

theorem perturb (C : ℝ) (lim : normSq b e ≤ C) :
    |mixed b (fun i n => u i n + e i n) (fun i n => u i n + e i n) - mixed b u u| ≤
      2 * √(normSq b u * C) + C := by
  have eq : mixed b (fun i n => u i n + e i n) (fun i n => u i n + e i n) -
      mixed b u u = mixed b u e + mixed b e u + mixed b e e := by
    unfold mixed crossAt
    simp only [mul_add,add_mul,sum_add_distrib]
    ring
  have l := (mixedBound b u e).trans
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left lim (norm_nonneg b u)))
  have r := mixedBound b e u
  rw [mul_comm (normSq b e)] at r
  have u' := r.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left lim (norm_nonneg b u)))
  have d := mixedBound b e e
  rw [sqrt_mul_self (norm_nonneg b e)] at d
  rw [eq,two_mul]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add l u')) (d.trans lim))

#print axioms perturb
end Gap287.G41.Reservation
