import FlexCondition

/-!
Prime average on a fixed original collection. The multiplier choices
never enter the average and can be made later at each individual prime.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {C P V W : Finset ℕ} {x n : ℕ} {a α : ℝ}

theorem count_pair (α : ℝ) (C V W P : Finset ℕ) :
    ∑ p ∈ P, pairMass α C (invMod p) V W =
      (#(P.filter (fun p => (∑ j ∈ V, invMod p j) = ∑ j ∈ W, invMod p j)):ℝ) *
        (weight α C V * weight α C W) := by
  unfold pairMass
  rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem average_pair (lo : 0 ≤ α) (hi : α ≤ 1)
    (band : ∀ j ∈ C, j.Prime ∧ j ≤ x) (xp : 0 < x)
    (tests : ∀ p ∈ P, p.Prime ∧ x < p ∧ 2*a/3 ≤ log p) (ap : 0 < a)
    (cap : #P ≤ n) (vs : V ⊆ C) (ws : W ⊆ C) :
    ∑ p ∈ P, pairMass α C (invMod p) V W ≤
      (if V = W then (n:ℝ)*weight α C V^2 else 0) + (3*x/a)*weight α C V*weight α C W := by
  have nn := weight_nonneg lo hi C
  rw [count_pair]
  by_cases eq : V = W
  · subst W
    rw [if_pos rfl,sq]
    refine le_trans ?_ (le_add_of_nonneg_right ?_)
    · exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_le_card (filter_subset _ _)).trans cap) (mul_nonneg (nn V) (nn V))
    · exact mul_nonneg (mul_nonneg (by positivity) (nn V)) (nn V)
  · rw [if_neg eq,zero_add,mul_assoc]
    exact mul_le_mul_of_nonneg_right (off_diagonal band xp tests ap vs ws eq)
      (mul_nonneg (nn V) (nn W))

theorem average_row (lo : 0 ≤ α) (hi : α ≤ 1)
    (band : ∀ j ∈ C, j.Prime ∧ j ≤ x) (xp : 0 < x)
    (tests : ∀ p ∈ P, p.Prime ∧ x < p ∧ 2*a/3 ≤ log p) (ap : 0 < a)
    (cap : #P ≤ n) (hv : V ∈ C.powerset) :
    ∑ p ∈ P, ∑ W ∈ C.powerset, pairMass α C (invMod p) V W ≤
      (n:ℝ)*weight α C V^2 + (3*x/a)*weight α C V := by
  rw [sum_comm]
  refine (sum_le_sum (fun W hw => average_pair lo hi band xp tests ap cap
    (mem_powerset.mp hv) (mem_powerset.mp hw))).trans ?_
  rw [sum_add_distrib,sum_ite_eq,if_pos hv,← mul_sum,weight_total,mul_one]

theorem prime_average (lo : 0 ≤ α) (hi : α ≤ 1)
    (band : ∀ j ∈ C, j.Prime ∧ j ≤ x) (xp : 0 < x)
    (tests : ∀ p ∈ P, p.Prime ∧ x < p ∧ 2*a/3 ≤ log p) (ap : 0 < a)
    (cap : ∀ p ∈ P, p ≤ n) :
    ∑ p ∈ P, biasedScore α C (invMod p) ≤ (n:ℝ)^2*diagonal α #C + 3*n*x/a := by
  have card : #P ≤ n := prime_card fun p hp => ⟨(tests p hp).1,cap p hp⟩
  let F (p : ℕ) := ∑ V ∈ C.powerset, ∑ W ∈ C.powerset, pairMass α C (invMod p) V W
  have nn (p) : 0 ≤ F p :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_nonneg lo hi _ _ _ _
  have bound : ∑ p ∈ P, F p ≤ (n:ℝ)*diagonal α #C + 3*x/a := by
    unfold F
    rw [sum_comm]
    refine (sum_le_sum (fun V hv => average_row lo hi band xp tests ap card hv)).trans ?_
    rw [sum_add_distrib,← mul_sum,diagonal_exact,← mul_sum,weight_total,mul_one]
  calc
    _ ≤ ∑ p ∈ P, (n:ℝ)*F p :=
      sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (by exact_mod_cast cap p hp) (nn p)
    _ ≤ (n:ℝ)*((n:ℝ)*diagonal α #C + 3*x/a) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

theorem enough_mass (lo : 0 ≤ α) (half : α ≤ 1/2) (np : 0 < n)
    (size : 2*log n ≤ (#C:ℝ)*α) :
    (n:ℝ)^2*diagonal α #C ≤ 1 := by
  have rp : 0 < (n:ℝ) := by exact_mod_cast np
  refine (mul_le_mul_of_nonneg_left (diagonal_bound C lo half) (sq_nonneg (n:ℝ))).trans ?_
  apply (log_le_log_iff (by positivity) zero_lt_one).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp,log_one]
  norm_num
  linarith

theorem score_budget (lo : 0 ≤ α) (half : α ≤ 1/2) (np : 0 < n)
    (band : ∀ j ∈ C, j.Prime ∧ j ≤ x) (xp : 0 < x)
    (tests : ∀ p ∈ P, p.Prime ∧ x < p ∧ 2*a/3 ≤ log p) (ap : 0 < a)
    (cap : ∀ p ∈ P, p ≤ n) (size : 2*log n ≤ (#C:ℝ)*α) :
    ∑ p ∈ P, biasedScore α C (invMod p) ≤ 1 + 3*n*x/a :=
  (prime_average lo (by linarith) band xp tests ap cap).trans
    (add_le_add_left (enough_mass lo half np size) _)

#print axioms count_pair
#print axioms average_pair
#print axioms average_row
#print axioms prime_average
#print axioms enough_mass
#print axioms score_budget
end Gap287.G23.Flex
end
