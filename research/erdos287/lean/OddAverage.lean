import OddInteger
import OddCollision

/-!
Count modular collisions of ordered pairs of subsets, averaging over a
fixed set of tested primes. Mark exceptional primes using the two
original collections only, before any erasures.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real Rect
open scoped Classical

variable {C A B P : Finset ℕ} {n x : ℕ} {a Z : ℝ}

/-- Interchange the choice of prime and that of the second subset. -/
theorem count_swap (C V P : Finset ℕ) :
    (∑ p ∈ P, (#(witnesses C (invMod p) (∑ j ∈ V, invMod p j)):ℝ)) =
      ∑ W ∈ C.powerset, (#(P.filter (fun p =>
        (∑ j ∈ W, invMod p j) = ∑ j ∈ V, invMod p j)):ℝ) := by
  simp only [witnesses, card_filter, Nat.cast_sum]
  rw [sum_comm]

theorem count_against (band : ∀ j ∈ C, j.Prime ∧ j ≤ x) (xp : 0 < x)
    (tests : ∀ p ∈ P, p.Prime ∧ x < p ∧ 2*a/3 ≤ log p) (ap : 0 < a)
    (cap : #P ≤ n) {V : Finset ℕ} (hv : V ∈ C.powerset) :
    (∑ p ∈ P, (#(witnesses C (invMod p) (∑ j ∈ V, invMod p j)):ℝ)) ≤
      n + 2^#C * (3*x/a) := by
  rw [count_swap]
  calc
    _ ≤ ∑ W ∈ C.powerset, ((if W = V then (n:ℝ) else 0) + 3*x/a) := by
      refine sum_le_sum fun W hw => ?_
      by_cases eq : W = V
      · rw [if_pos eq]
        refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        exact_mod_cast (card_le_card (filter_subset _ _)).trans cap
      · rw [if_neg eq,zero_add]
        exact off_diagonal band xp tests ap (mem_powerset.mp hw) (mem_powerset.mp hv) eq
    _ = _ := by simp [sum_add_distrib, hv, sum_const, nsmul_eq_mul, card_powerset]

theorem pair_total (band : ∀ j ∈ C, j.Prime ∧ j ≤ x) (xp : 0 < x)
    (tests : ∀ p ∈ P, p.Prime ∧ x < p ∧ 2*a/3 ≤ log p) (ap : 0 < a)
    (cap : #P ≤ n) :
    ∑ p ∈ P, (pairs C (invMod p):ℝ) ≤ 2^#C * (n + 2^#C * (3*x/a)) := by
  simp only [pairs, Nat.cast_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _V ∈ C.powerset, ((n:ℝ) + 2^#C * (3*x/a)) :=
      sum_le_sum fun _ hv => count_against band xp tests ap cap hv
    _ = _ := by simp [sum_const, nsmul_eq_mul, card_powerset, mul_add]

/-- Uniformly over tested prime sets, without an input on their density. -/
theorem score_total (band : ∀ j ∈ C, j.Prime ∧ j ≤ x) (xp : 0 < x)
    (tests : ∀ p ∈ P, p.Prime ∧ x < p ∧ 2*a/3 ≤ log p) (ap : 0 < a)
    (cap : ∀ p ∈ P, p ≤ n) (many : (n:ℝ)^2 ≤ 2^#C) :
    ∑ p ∈ P, score C (invMod p) ≤ 1 + 3*n*x/a := by
  have card : #P ≤ n := prime_card fun p hp => ⟨(tests p hp).1,cap p hp⟩
  unfold score
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ p ∈ P, (n:ℝ) * pairs C (invMod p) :=
      sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
        (by exact_mod_cast cap p hp) (by positivity)
    _ ≤ (n:ℝ) * (2^#C * (n + 2^#C * (3*x/a))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (pair_total band xp tests ap card) (by positivity)
    _ ≤ _ := by
      simp only [div_eq_mul_inv]
      linarith only [mul_le_mul_of_nonneg_right many (show 0 ≤ (2:ℝ)^#C by positivity)]

/-- This set depends only on the two original collections and tested primes. -/
def exceptions (P A B : Finset ℕ) (Z : ℝ) : Finset ℕ :=
  P.filter fun p => exp (Z/2) < score A (invMod p) ∨ exp (Z/2) < score B (invMod p)

theorem exceptions_bound
    (avgA : ∑ p ∈ P, score A (invMod p) ≤ 1 + 3*n*x/a)
    (avgB : ∑ p ∈ P, score B (invMod p) ≤ 1 + 3*n*x/a) (Z : ℝ) :
    (#(exceptions P A B Z):ℝ) * exp (Z/2) ≤ 2*(1 + 3*n*x/a) := by
  let F (p : ℕ) := score A (invMod p) + score B (invMod p)
  calc
    _ = ∑ _p ∈ exceptions P A B Z, exp (Z/2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ exceptions P A B Z, F p := by
      refine sum_le_sum fun p hp => ?_
      rcases (mem_filter.mp hp).2 with hi | hi
      · exact hi.le.trans (le_add_of_nonneg_right (score_nonneg _ _))
      · exact hi.le.trans (le_add_of_nonneg_left (score_nonneg _ _))
    _ ≤ ∑ p ∈ P, F p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        add_nonneg (score_nonneg _ _) (score_nonneg _ _)
    _ ≤ _ := by
      unfold F
      rw [sum_add_distrib]
      linarith only [avgA,avgB]

theorem good_scores {p : ℕ} (hp : p ∈ P) (ok : p ∉ exceptions P A B Z) :
    score A (invMod p) ≤ exp (Z/2) ∧ score B (invMod p) ≤ exp (Z/2) := by
  simpa only [exceptions, mem_filter, hp, true_and, not_or, not_lt] using ok

#print axioms count_swap
#print axioms count_against
#print axioms pair_total
#print axioms score_total
#print axioms exceptions_bound
#print axioms good_scores
end Gap287.G23.OddSupport
end
