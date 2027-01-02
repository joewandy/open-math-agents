import Composite

/-! An upper bound for the second moment of the composite score alone can
replace the remaining lower bound for its product with a prime count. -/
noncomputable section
namespace Gap287.G41.Direct.Signed
open Finset Moment Credit
open scoped Classical
set_option maxHeartbeats 3000000

def U₂ (b : Sample) (F : ℕ → ℝ) :=
  ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11, (inGroup b F n j)^2

variable {b : Sample} {A F : ℕ → ℝ} {T : ℝ}

/-- Expand the nonnegative square at each node and group. There are
eleven groups including the empty groups, so the offset uses the entire
sample mass eleven times. -/
theorem composite_floor (b : Sample) (w : Test A F) (t l : ℝ) :
    (2*t-t^2) * J b - 2*t*(J b + off b F) + 2*l*t*primeMass b + 2*l*mass b F -
      11*l^2*(∑ n ∈ b.nodes, short b n) ≤ U₂ b F := by
  have const : 11*l^2*(∑ n ∈ b.nodes, short b n) =
      ∑ n ∈ b.nodes, short b n * (∑ _j ∈ range 11, l^2) := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_const, nsmul_eq_mul, card_range]
    push_cast
    ring
  rw [off_grouped b w, const]
  simp only [J, primeMass, total, mass, U₂, mul_sum, mul_add,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  apply sum_le_sum
  intro j _
  have h := mul_nonneg (show 0 ≤ short b n from mul_nonneg b.wp (sq_nonneg _))
    (sq_nonneg (t * Moment.count b n j + inGroup b F n j - l))
  linarith only [h]

private theorem no_pair_lower (e : Estimates b A T) (p : Projection b T) (bad : ¬ Separated b) :
    11.851648 * primeMass b ≤ J b :=
  le_of_not_gt fun lt => bad (tighter p e.low e.cap e.hit lt)

theorem restricted_U₂ (w : Test A F) (e : Estimates b A T) (p : Projection b T)
    (h : 2.44073 * primeMass b ≤ mass b F) (u : U₂ b F ≤ 22.445 * primeMass b) :
    Separated b := by
  by_contra bad
  linarith only [composite_floor b w 0.63 9.79, no_pair_lower e p bad, with_composites w e,
    e.low, e.cap, e.hit, h, u]

theorem all_U₂ (w : Test A F) (e : Estimates b A T) (p : Projection b T)
    (h : 2.66619 * primeMass b ≤ mass b F) (u : U₂ b F ≤ 27.084 * primeMass b) :
    Separated b := by
  by_contra bad
  linarith only [composite_floor b w 0.71 10.77, no_pair_lower e p bad, with_composites w e,
    e.low, e.cap, e.hit, h, u]

#print axioms composite_floor
#print axioms restricted_U₂
#print axioms all_U₂
end Gap287.G41.Direct.Signed
