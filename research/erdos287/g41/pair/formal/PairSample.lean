import PairBounds
import DirectGap

/-! Return from the two-price alternatives to the original G41 forms.
All test functions are evaluated on those forms and their common argument. -/
noncomputable section
namespace Gap287.G41.Direct.Pair
open Finset Moment Credit Signed
open scoped Classical
set_option maxHeartbeats 3000000

variable {x : Main.Data} {A : ℕ → ℝ}

/-- Each summand keeps the same progression point, including the two
endpoint inequalities. Addition avoids any natural-number truncation. -/
theorem common {n i j g : ℕ} (hn : n ∈ x.test.nodes) (hi : i ∈ labelSet x.test g)
    (hj : j ∈ (labelSet x.test g).erase i) :
    i ≠ j ∧ x.b.g i = x.b.g j ∧ n % x.b.W = x.b.r ∧
    2997*(x.b.S*x.M) < 1000*(x.b.D*n) ∧ 1000*(x.b.D*n) ≤ 2999*(x.b.S*x.M) ∧
    x.b.c i * x.test.T i n + x.b.h j = x.b.c j * x.test.T j n + x.b.h i := by
  obtain ⟨ne, hj⟩ := mem_erase.mp hj
  obtain ⟨li, gi⟩ := mem_filter.mp hi
  obtain ⟨lj, gj⟩ := mem_filter.mp hj
  obtain ⟨modulus, lo, up⟩ := (x.b.mem (M := x.M)).mp hn
  refine ⟨ne.symm, gi.trans gj.symm, modulus, lo, up, ?_⟩
  change x.b.c i * x.b.T i n + x.b.h j = x.b.c j * x.b.T j n + x.b.h i
  rw [x.b.eqn i li, x.b.eqn j lj]
  omega

theorem support {v : ℝ} {t : ℕ} (h : F23 v A t ≠ 0) :
    Squarefree t ∧ (∀ p ∈ t.primeFactors, (4:ℝ)/65 * v < Real.log (p : ℝ)) ∧
      (t.primeFactors.card = 2 ∨ t.primeFactors.card = 3) ∧ 0 < A t := by
  rw [value] at h
  split at h
  · next he =>
      exact ⟨he.1.1, he.1.2, he.2, lt_of_not_ge fun le => h (max_eq_right le)⟩
  · contradiction

/-- The upper bound on H for the ratio conversion follows by summing the
one-label upper bounds. The weaker rate criterion can skip this conversion. -/
theorem hit_upper (big : Receipt.cut ≤ x.M) (s : Main.Single x) :
    primeMass x.test ≤ 1.00001 * Moment.rate x.test x.d := by
  rw [primeMass, poolHit]
  have each (i : ℕ) (hi : i ∈ x.test.labels) :
      hit x.test i ≤ 1.00001 * x.d := by
    apply le_trans _ (s.single i hi).2
    refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
      (Main.logBound big i hi n hn).1 (mul_nonneg x.test.wp (sq_nonneg _))
  apply (sum_le_sum each).trans_eq
  rw [sum_const, nsmul_eq_mul, Moment.rate]
  ring

/-- The analytic estimates remain separate from the target. -/
structure Inputs23 (x : Main.Data) (A : ℕ → ℝ) : Prop where
  prime : ∀ t : ℕ, t.Prime → A t = 1
  signed : off x.test A ≤ 3.95103 * (Moment.rate x.test x.d)^2 / 11
  negative : off x.test (Signed.neg A) ≤ 0.179023 * (Moment.rate x.test x.d)^2 / 11
  floor : 2.44073 * primeMass x.test ≤ mass x.test (F23 x.v A)
  diag : diagonal x.test (F23 x.v A) ≤ 1.89512 * primeMass x.test

theorem estimates (big : Receipt.cut ≤ x.M) (h : Main.H x) (s : Main.Single x)
    (w : Inputs23 x A) :
    Estimates x.test A (Moment.rate x.test x.d) ∧ Projection x.test (Moment.rate x.test x.d) := by
  obtain ⟨lo, hi⟩ := actual_rate h
  obtain ⟨cap, lower, p⟩ := actual_moments big h s
  exact ⟨⟨lo.le, hi.le, cap, lower, w.signed, w.negative⟩, p⟩


theorem actual_rate_goal (big : Receipt.cut ≤ x.M) (h : Main.H x) (s : Main.Single x)
    (w : Inputs23 x A)
    (cost : RateGoal x.test (F23 x.v A) (Moment.rate x.test x.d)) : Separated x.test := by
  obtain ⟨e, p⟩ := estimates big h s w
  exact separate_rate (test _ _ w.prime) e p w.floor w.diag cost

theorem actual_target (big : Receipt.cut ≤ x.M) (h : Main.H x) (s : Main.Single x)
    (w : Inputs23 x A) (cap : mass x.test (F23 x.v A) ≤ 2.444032 * primeMass x.test)
    (cost : Target x.test (F23 x.v A)) : Separated x.test := by
  obtain ⟨e, p⟩ := estimates big h s w
  exact separate_target (test _ _ w.prime) e p w.floor cap (hit_upper big s) w.diag cost

theorem gap_rate (big : Receipt.cut ≤ x.M) (h : Main.H x) (s : Main.Single x)
    (w : Inputs23 x A)
    (cost : RateGoal x.test (F23 x.v A) (Moment.rate x.test x.d)) :
    (∃ z, 29970*x.M < 80001*z ∧ z+1 ≤ x.M ∧ G33.Omitted x.M z) ∧ G33.Safe x.M :=
  from_separation big (actual_rate_goal big h s w cost)

theorem gap_target (big : Receipt.cut ≤ x.M) (h : Main.H x) (s : Main.Single x)
    (w : Inputs23 x A) (cap : mass x.test (F23 x.v A) ≤ 2.444032 * primeMass x.test)
    (cost : Target x.test (F23 x.v A)) :
    (∃ z, 29970*x.M < 80001*z ∧ z+1 ≤ x.M ∧ G33.Omitted x.M z) ∧ G33.Safe x.M :=
  from_separation big (actual_target big h s w cap cost)

#print axioms common
#print axioms support
#print axioms hit_upper
#print axioms estimates
#print axioms actual_rate_goal
#print axioms actual_target
#print axioms gap_rate
#print axioms gap_target
end Gap287.G41.Direct.Pair
