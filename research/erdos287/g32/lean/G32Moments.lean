import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Gap287.G32
open Finset

/-- One finite sample, with seven sets of labels per sample point. -/
abbrev Hits := ℕ → Fin 7 → Finset ℕ

noncomputable def total (H : Hits) (n : ℕ) : ℝ :=
  ∑ i : Fin 7, ((H n i).card : ℝ)

noncomputable def squares (H : Hits) (n : ℕ) : ℝ :=
  ∑ i : Fin 7, ((H n i).card : ℝ)^2

structure Moments (X : Finset ℕ) (w : ℕ → ℝ) (H : Hits) (T : ℝ) : Prop where
  size : 3.94 ≤ T
  nonneg : ∀ n ∈ X, 0 ≤ w n
  weight : ∑ n ∈ X, w n ≤ 1.002
  lower : 0.997 * T ≤ ∑ n ∈ X, w n * total H n
  upper : ∑ n ∈ X, w n * squares H n ≤ 1.002 * T + 5.03 * T^2 / 7

variable {X : Finset ℕ} {w : ℕ → ℝ} {H : Hits} {T : ℝ}

theorem singleGroup (n : ℕ) (alone : ∀ i j : Fin 7, i < j →
    (H n i).Nonempty → ¬ (H n j).Nonempty) :
    squares H n = (total H n)^2 := by
  unfold squares total
  by_cases h : ∃ i, (H n i).Nonempty
  · obtain ⟨i,hi⟩ := h
    have zero (j : Fin 7) (ne : j ≠ i) : H n j = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro hj
      rcases lt_or_gt_of_ne ne with hji|hij
      · exact alone j i hji hj hi
      · exact alone i j hij hi hj
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => by simp [zero j ne]),
        sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => by simp [zero j ne])]
  · have zero (j : Fin 7) : H n j = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (fun hj => h ⟨j,hj⟩)
    simp [zero]

/-- Two hits in distinct groups at one positive-weight n.
    On one-group samples the square of the total is the sum of squares.
    Sum the tangent inequality 2*T*x ≤ x²+T² with the actual weights. -/
theorem twoGroups (m : Moments X w H T) :
    ∃ n ∈ X, 0 < w n ∧ ∃ i j : Fin 7, i < j ∧ (H n i).Nonempty ∧ (H n j).Nonempty := by
  by_contra no
  have ht := m.size
  have pos : 0 < T := by linarith
  have bound :
      2*T*(∑ n ∈ X, w n * total H n) ≤
        (∑ n ∈ X, w n * squares H n) + (∑ n ∈ X, w n) * T^2 := by
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    by_cases positive : 0 < w n
    · have single : squares H n = (total H n)^2 := singleGroup n
        (fun i j hij hi hj => no ⟨n,hn,positive,i,j,hij,hi,hj⟩)
      rw [single]
      nlinarith only [mul_nonneg positive.le (sq_nonneg (total H n - T))]
    · have zero := le_antisymm (le_of_not_gt positive) (m.nonneg n hn)
      simp [zero]
  have le := (mul_le_mul_of_nonneg_left m.lower (show 0 ≤ 2*T by positivity)).trans
    (bound.trans (add_le_add m.upper (mul_le_mul_of_nonneg_right m.weight (sq_nonneg T))))
  nlinarith only [le,pos,mul_nonneg (sub_nonneg.mpr ht) pos.le]

#print axioms singleGroup
#print axioms twoGroups
end Gap287.G32
