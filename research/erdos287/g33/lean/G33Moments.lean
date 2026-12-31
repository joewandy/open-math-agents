import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Gap287.G33
open Finset

/-- One finite sample, with six sets of labels per sample point. -/
abbrev Hits := ℕ → Fin 6 → Finset ℕ

noncomputable def total (H : Hits) (n : ℕ) : ℝ :=
  ∑ i : Fin 6, ((H n i).card : ℝ)

noncomputable def squares (H : Hits) (n : ℕ) : ℝ :=
∑ i : Fin 6, ((H n i).card : ℝ)^2

/-- P and Q both absorb the same positive square root of the normalizing factor.
There is no pointwise sign restriction on them. -/
structure Moments (X : Finset ℕ) (P Q : ℕ → ℝ) (H : Hits) (T : ℝ) : Prop where
  size : 3.94 ≤ T
  weight : ∑ n ∈ X, (P n)^2 ≤ 1.002
  lower : 0.997 * T ≤ ∑ n ∈ X, (P n)^2 * total H n
  upper : ∑ n ∈ X, (P n)^2 * squares H n ≤ 1.002*T + 5.03*T^2/6
  shortLong : ∑ n ∈ X, P n * Q n ≤ 0.00001*T
  long : ∑ n ∈ X, (Q n)^2 ≤ 0.4001*T
  marked : 0.399*T ≤ ∑ n ∈ X, P n * Q n * total H n

variable {X : Finset ℕ} {P Q : ℕ → ℝ} {H : Hits} {T : ℝ}
theorem singleGroup (n : ℕ) (alone : ∀ i j : Fin 6, i < j →
    (H n i).Nonempty → ¬ (H n j).Nonempty) :
    squares H n = (total H n)^2 := by
  unfold squares total
  by_cases h : ∃ i, (H n i).Nonempty
  · obtain ⟨i,hi⟩ := h
    have zero (j : Fin 6) (ne : j ≠ i) : H n j = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro hj
      rcases lt_or_gt_of_ne ne with hji|hij
      · exact alone j i hji hj hi
      · exact alone i j hij hi hj
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => by simp [zero j ne]),
        sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => by simp [zero j ne])]
  · have zero (j : Fin 6) : H n j = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (fun hj => h ⟨j,hj⟩)
    simp [zero]
/-- All six moments refer to the same counts. A crossing occurs at one
sample point, even though we never estimated the frequency of any given edge. -/
theorem twoGroups (m : Moments X P Q H T) :
    ∃ n ∈ X, ∃ i j : Fin 6, i < j ∧ (H n i).Nonempty ∧ (H n j).Nonempty := by
  by_contra no
  have pos : 0 < T := by linarith only [m.size]
  have two : 0 ≤ 2*T := by positivity
  have bound :
      2*T*(∑ n ∈ X, (P n)^2 * total H n) + 2*(∑ n ∈ X, P n * Q n * total H n)
      ≤ (∑ n ∈ X, (P n)^2 * squares H n) + T^2*(∑ n ∈ X, (P n)^2) +
        (∑ n ∈ X, (Q n)^2) + 2*T*(∑ n ∈ X, P n * Q n) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    have single := singleGroup (H := H) n
        (fun i j hij hi hj => no ⟨n,hn,i,j,hij,hi,hj⟩)
    rw [single]
    linarith only [sq_nonneg (P n * total H n - T * P n - Q n)]
  linarith only [bound, pos, m.long, m.marked, m.upper,
    mul_le_mul_of_nonneg_left m.lower two,
    mul_le_mul_of_nonneg_left m.weight (sq_nonneg T),
    mul_le_mul_of_nonneg_left m.shortLong two,
    mul_nonneg (sub_nonneg.mpr m.size) pos.le]

#print axioms singleGroup
#print axioms twoGroups
end Gap287.G33
