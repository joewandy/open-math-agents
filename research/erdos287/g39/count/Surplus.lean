import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

/- Keep the surplus at each argument instead of concluding only existence. -/
namespace Gap287.Count
open Finset
set_option maxHeartbeats 1400000

theorem four {s : Finset ℕ} {w c a : ℕ → ℝ} {t : ℝ}
    (ht : 15 ≤ t) (hn : ∀ n ∈ s, 0 ≤ w n)
    (hm : ∑ n ∈ s, w n ≤ 1.001)
    (hl : 0.999*t ≤ ∑ n ∈ s, w n*c n)
    (hu : ∑ n ∈ s, w n*a n ≤ 1.001*t+0.930*t^2) :
    1/20 ≤ ∑ n ∈ s, w n * (c n ^ 2 - a n) := by
  have point (n : ℕ) (h : n ∈ s) :
      2*t*(w n*c n) ≤ w n*(c n^2-a n) + w n*a n + t^2*w n := by
    linarith only [mul_nonneg (hn n h) (sq_nonneg (c n-t))]
  have hs := sum_le_sum (s := s) point
  simp only [sum_add_distrib, ← mul_sum] at hs
  have hp : 0 ≤ t := by linarith
  linarith only [hs,hu,ht,mul_le_mul_of_nonneg_left hl hp,
    mul_le_mul_of_nonneg_left hm (sq_nonneg t),mul_le_mul_of_nonneg_left ht hp]

theorem eleven {s : Finset ℕ} {w P Q c a : ℕ → ℝ} {t : ℝ}
    (ht : 36.7 ≤ t) (hn : ∀ n ∈ s, 0 ≤ w n)
    (hm : ∑ n ∈ s, w n * P n ^ 2 ≤ 1.00001)
    (hl : 0.99999*t ≤ ∑ n ∈ s, w n * P n ^ 2 * c n)
    (hu : ∑ n ∈ s, w n * P n ^ 2 * a n ≤ 1.00001*t + 3.4141*t^2/11)
    (hx : ∑ n ∈ s, w n * P n * Q n ≤ 0.00001*t)
    (hq : ∑ n ∈ s, w n * Q n ^ 2 ≤ 0.48001*t + 0.00001*t^2)
    (hc : 0.47999*t - 0.00001*t^2 ≤ ∑ n ∈ s, w n * P n * Q n * c n) :
    1/20 ≤ ∑ n ∈ s, w n * P n ^ 2 * (c n ^ 2 - 3 * a n) := by
  have point (n : ℕ) (h : n ∈ s) :
      2*t*(w n * P n ^ 2 * c n) + 2*(w n * P n * Q n * c n) ≤
      w n * P n ^ 2 * (c n ^ 2 - 3*a n) + 3*(w n * P n ^ 2 * a n) +
      t^2*(w n * P n ^ 2) + 2*t*(w n * P n * Q n) + w n * Q n ^ 2 := by
    linarith only [mul_nonneg (hn n h) (sq_nonneg (P n * c n-t*P n-Q n))]
  have hs := sum_le_sum (s := s) point
  simp only [sum_add_distrib, ← mul_sum] at hs
  have hp : 0 ≤ t := by linarith
  linarith only [hs,hu,ht,hq,hc,mul_le_mul_of_nonneg_left hl hp,
    mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_left hm (sq_nonneg t),
    mul_le_mul_of_nonneg_left ht hp]

theorem moreGroups (g a : ℕ) (f : ℕ → ℝ)
    (hp : 0 < (∑ i ∈ range g, f i) ^ 2 - (a : ℝ)*(∑ i ∈ range g, f i ^ 2)) :
    a < ((range g).filter (fun i => f i ≠ 0)).card := by
  let s := (range g).filter (fun i => f i ≠ 0)
  have c := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at c
  have hsum : (∑ i ∈ s, f i) = ∑ i ∈ range g, f i :=
    sum_subset (filter_subset ..) (fun i hi hn => by
      by_contra h
      exact hn (mem_filter.mpr ⟨hi,h⟩))
  rw [hsum] at c
  by_contra! h
  have hn : (s.card : ℝ) ≤ a := Nat.cast_le.mpr h
  have he : (∑ i ∈ s, f i ^ 2) ≤ ∑ i ∈ range g, f i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  exact (not_le.mpr (sub_pos.mp hp)) (c.trans
    (mul_le_mul hn he (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)))

/-- Separation is in the original order, so the difference is in 3,...,8. -/
theorem apart (s : Finset ℕ) (hs : s ⊆ range 11) (hc : 3 < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, i+3 ≤ j ∧ j ≤ i+8 := by
  by_contra! bad
  have ne : s.Nonempty := card_pos.mp (by omega)
  let u := s.min' ne
  have hu : u ∈ s := min'_mem _ _
  let low := s.filter (fun i => i ≤ u+2)
  have nl : low.Nonempty := ⟨u,mem_filter.mpr ⟨hu,by omega⟩⟩
  let a := low.max' nl
  have ha : a ∈ s ∧ a ≤ u+2 := mem_filter.mp (max'_mem _ _)
  have sub : s ⊆ Icc u a ∪ Icc (a+9) 10 := by
    intro j hj
    have hj0 : u ≤ j := min'_le _ _ hj
    have hj1 := mem_range.mp (hs hj)
    by_cases b : j ≤ u+2
    · exact mem_union.mpr (Or.inl (mem_Icc.mpr
        ⟨hj0,le_max' low j (mem_filter.mpr ⟨hj,b⟩)⟩))
    · have bj := bad u hu j hj (by omega)
      have aj := bad a ha.1 j hj (by omega)
      exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨by omega,by omega⟩))
  have bound := (card_le_card sub).trans (card_union_le ..)
  rw [Nat.card_Icc, Nat.card_Icc] at bound
  omega

#print axioms four
#print axioms eleven
#print axioms moreGroups
#print axioms apart
end Gap287.Count
