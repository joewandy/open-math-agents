import G41PartnerSign

/-! One assignment of marks. The multiplier for fixing that assignment
may depend on the argument. It is required only to be nonnegative. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset Real
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 1600000

variable (b : Moment.Sample) (Z v : ℕ) {V : ℝ} (vp : 0 < V)

include vp in
theorem directSample (P : ℕ → ℝ) (i j : ℕ)
    (d a : ℝ) (keep : Bool) (mark : ℕ → ℝ)
    (ready : ∀ n ∈ b.nodes, Ready Z v V (b.T j n))
    (positive : ∀ n ∈ b.nodes, 0 ≤ mark n) :
    ∑ n ∈ b.nodes, Test.base b V P i n * mark n * (a * Test.rough V (b.T j n)) ≤
      (∑ n ∈ b.nodes, Test.base b V P i n * mark n *
        directWeight Z v V d a keep (hit (b.T j n))) +
      ∑ n ∈ b.nodes, Test.base b V P i n * mark n * charge a v (b.T j n) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  rw [← mul_add]
  have h : 0 ≤ Test.base b V P i n :=
    mul_nonneg (mul_nonneg b.wp (sq_nonneg _))
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg vp.le)
  exact mul_le_mul_of_nonneg_left (signed vp (ready _ hn) d a keep)
    (mul_nonneg h (positive _ hn))

include vp in
theorem reverseSample (i : ℕ) (weight : ℕ → ℝ)
    (large : ∀ n ∈ b.nodes, V ≤ lg (b.T i n))
    (positive : ∀ n ∈ b.nodes, 0 ≤ weight n) :
    ∑ n ∈ b.nodes, weight n * Moment.one b i n ≤
      ∑ n ∈ b.nodes, weight n * reverseWeight Z v V (hit (b.T i n)) :=
  sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (reversed Z v vp (large n hn)) (positive n hn)

#print axioms directSample
#print axioms reverseSample
end Gap287.G41.Rosser
