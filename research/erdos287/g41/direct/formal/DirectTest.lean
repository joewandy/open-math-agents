import Switching

/-! Three sufficient tests for G41. The first two require no estimate on
the second polynomial. The third uses the three projection moments. -/
noncomputable section
namespace Gap287.G41.Direct
open Finset Moment Credit
open scoped Classical
set_option maxHeartbeats 3000000

def Separated (b : Sample) :=
  ∃ n ∈ b.nodes, ∃ i ∈ range 11, Moment.count b n i ≠ 0 ∧
    ∃ j ∈ range 11, Moment.count b n j ≠ 0 ∧ i + 3 ≤ j ∧ j ≤ i + 8

variable {b : Sample} {v a T : ℝ}

theorem payment (h : Inputs b v a T)
    (m : B b v a - spare b v - D b 11 ≤ 2.21 * primeMass b) : Wins b := by
  apply (wins_iff_eleven b).mpr
  linarith only [budget h, h.hit, h.low, m]

/-- An exact sufficient test for more than three occupied groups on average.
It uses the original total sample weight, which need not equal one. -/
theorem surplus_iff (b : Sample) :
    3 * (∑ n ∈ b.nodes, short b n) < occupiedMass b ↔
    J b - D b 11 < 23 * primeMass b - 396 * (∑ n ∈ b.nodes, short b n) := by
  have id := count_identity b 11
  norm_num at id
  constructor <;> intro c <;> linarith only [c, id]

theorem direct (h : Inputs b v a T)
    (m : B b v a - spare b v - D b 11 ≤ 2.25 * primeMass b) : Separated b := by
  apply Credit.surplus b (hitShare_cap b)
  rw [hitShare_income, surplus_iff]
  linarith only [budget h, h.hit, h.low, h.cap, m]

theorem direct_plain (h : Inputs b v a T)
    (m : B b v a - D b 11 ≤ 2.25 * primeMass b) : Separated b :=
  direct h (by linarith only [spare_nonneg b v, m])

theorem payment_plain (h : Inputs b v a T)
    (m : B b v a - D b 11 ≤ 2.21 * primeMass b) : Wins b :=
  payment h (by linarith only [spare_nonneg b v, m])

structure Projection (b : Sample) (T : ℝ) : Prop where
  cross : (∑ n ∈ b.nodes, b.w * b.P n * long b n) ≤ 0.00001 * T
  extra : (∑ n ∈ b.nodes, b.w * (long b n)^2) ≤ 0.47401 * T + 0.00001 * T^2
  mixed : 0.47399 * T - 0.00001 * T^2 ≤
    ∑ n ∈ b.nodes, b.w * b.P n * long b n * total b n

theorem projection_local {d : ℝ} (l : Moment.Local b d)
    (low : 35 ≤ Moment.rate b d) (high : Moment.rate b d ≤ 36) : Projection b (Moment.rate b d) :=
  ⟨Moment.cross l, Moment.longCost l, Moment.markLong l low high⟩

theorem unit_ineq (p t c : ℝ) :
    2 * t * p * c ≤ 3 * p^2 * c^2 + (t^2/3) * present c := by
  unfold present
  split
  · next z => simp [z]
  · linarith only [sq_nonneg (3*p*c-t)]

/-- A common polynomial is applied to the actual occupied groups under
failure of separation. Empty groups contribute no square. -/
private theorem projected_point (n : ℕ) (hn : n ∈ b.nodes) (T : ℝ)
    (bad : ∀ i ∈ range 11, Moment.count b n i ≠ 0 →
      ∀ j ∈ range 11, Moment.count b n j ≠ 0 → i + 3 ≤ j → i + 8 < j) :
    2*T*(short b n * total b n) + 2*(b.w * b.P n * long b n * total b n) ≤
    3*(short b n * ∑ j ∈ range 11, (Moment.count b n j)^2) +
      T^2 * short b n + 2*T*(b.w * b.P n * long b n) + b.w * (long b n)^2 := by
  let u := T*b.P n + long b n
  have z := Credit.atMostThree b (hitShare_cap b) hn bad
  simp only [earned_hitShare] at z
  have h := sum_le_sum (s := range 11) fun j _ =>
    unit_ineq (b.P n) u (Moment.count b n j)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  have e := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left z
    (show 0 ≤ u^2/3 by positivity)) _)
  have w := mul_le_mul_of_nonneg_left e b.wp
  unfold u at w
  unfold short total
  linarith only [w]

/-- The direct second-moment criterion needs no upper estimate for H. -/
theorem flexible {r : ℝ} (p : Projection b T) (low : 35 ≤ T)
    (threshold : 3*0.99999*r ≤ 0.99992*T + 0.47397)
    (cap : (∑ n ∈ b.nodes, short b n) ≤ 1.00001) (hit : 0.99999 * T ≤ primeMass b)
    (j : J b < r * primeMass b) : Separated b := by
  unfold Separated
  by_contra! bad
  have q := sum_le_sum fun n hn => projected_point n hn T (bad n hn)
  simp only [sum_add_distrib, ← mul_sum] at q
  have gt := mul_le_mul_of_nonneg_left hit (show 0 ≤ 2*T - 3*r by linarith only [threshold, low])
  have gx := mul_le_mul_of_nonneg_left p.cross (show 0 ≤ 2*T by linarith only [low])
  have ge := p.extra
  rw [← mul_sum] at ge
  have gc := mul_le_mul_of_nonneg_left cap (sq_nonneg T)
  have gs := mul_le_mul_of_nonneg_left threshold (show 0 ≤ T by linarith only [low])
  unfold J at j
  unfold primeMass at gt j
  linarith only [q, j, gt, gx, gc, gs, p.mixed, ge, low]

theorem projection_sep (p : Projection b T) (low : 35 ≤ T)
    (cap : (∑ n ∈ b.nodes, short b n) ≤ 1.00001) (hit : 0.99999 * T ≤ primeMass b)
    (j : J b < 11.82 * primeMass b) : Separated b :=
  flexible p low (by linarith only [low]) cap hit j

theorem projected (h : Inputs b v a T) (p : Projection b T)
    (m : B b v a - spare b v ≤ 2.38 * primeMass b) : Separated b :=
  projection_sep p h.low h.cap h.hit (by linarith only [budget h, h.low, h.hit, m])

theorem projected_plain (h : Inputs b v a T) (p : Projection b T)
    (m : B b v a ≤ 2.38 * primeMass b) : Separated b :=
  projected h p (by linarith only [spare_nonneg b v, m])

#print axioms payment
#print axioms surplus_iff
#print axioms direct
#print axioms projection_local
#print axioms flexible
#print axioms projection_sep
#print axioms projected
#print axioms payment_plain
#print axioms direct_plain
#print axioms projected_plain
end Gap287.G41.Direct
