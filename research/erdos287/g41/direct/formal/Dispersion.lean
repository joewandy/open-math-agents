import TightTest

/-! Keep both projection corrections. The upper bounds in the corrected
test are required only under failure of separation. -/
noncomputable section
namespace Gap287.G41.Direct
open Finset Moment Credit
open scoped Classical
set_option maxHeartbeats 3000000

def dispersion (b : Sample) :=
  J b - (∑ n ∈ b.nodes, short b n * (total b n)^2) / 3

def loss (b : Sample) (T : ℝ) :=
  ∑ n ∈ b.nodes, b.w * (b.P n * total b n - T * b.P n - long b n)^2

variable {b : Sample} {T v a : ℝ}

theorem loss_nonneg (b : Sample) (T : ℝ) : 0 ≤ loss b T :=
  sum_nonneg fun _ _ => mul_nonneg b.wp (sq_nonneg _)

/-- The count correction is already present in the dispersion. -/
theorem dispersion_identity (b : Sample) :
    dispersion b =
      D b 11 + 132*(3*(∑ n ∈ b.nodes, short b n) - occupiedMass b) -
      (∑ n ∈ b.nodes, short b n * (total b n - 34.5)^2)/3 +
      0.75*(∑ n ∈ b.nodes, short b n) := by
  have id := count_identity b 11
  norm_num at id
  have h : (∑ n ∈ b.nodes, short b n * (total b n - 34.5)^2) =
      (∑ n ∈ b.nodes, short b n * (total b n)^2) - 69 * primeMass b +
      34.5^2 * (∑ n ∈ b.nodes, short b n) := by
    rw [primeMass, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  unfold dispersion
  linarith only [id, h]

theorem dispersion_nonneg (bad : ¬ Separated b) : 0 ≤ dispersion b := by
  unfold Separated at bad
  push Not at bad
  unfold dispersion J
  rw [sub_nonneg, div_le_iff₀ (by norm_num : (0:ℝ) < 3), sum_mul]
  apply sum_le_sum
  intro n hn
  have z := Credit.atMostThree b (hitShare_cap b) hn (bad n hn)
  simp only [earned_hitShare] at z
  have h := sum_le_sum (s := range 11) fun j _ =>
    unit_ineq 1 (total b n) (Moment.count b n j)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  have e := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left z
    (show 0 ≤ (total b n)^2/3 by positivity)) _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg b.wp (sq_nonneg _))
  unfold total at e ⊢
  linarith only [e]

theorem exact_projection (b : Sample) (T : ℝ) :
    3 * (J b - dispersion b) - loss b T =
      2*T*primeMass b + 2*(∑ n ∈ b.nodes, b.w * b.P n * long b n * total b n) -
        T^2 * (∑ n ∈ b.nodes, short b n) -
        2*T*(∑ n ∈ b.nodes, b.w * b.P n * long b n) -
        (∑ n ∈ b.nodes, b.w * (long b n)^2) := by
  unfold dispersion
  rw [sub_sub_cancel, mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  simp only [loss, primeMass, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold short; ring

theorem projected_floor {r : ℝ} (p : Projection b T) (low : 35 ≤ T)
    (threshold : 3*0.99999*r ≤ 0.99992*T + 0.47397)
    (cap : (∑ n ∈ b.nodes, short b n) ≤ 1.00001) (hit : 0.99999 * T ≤ primeMass b) :
    r * primeMass b ≤ J b - dispersion b - loss b T / 3 := by
  have gt := mul_le_mul_of_nonneg_left hit
    (show 0 ≤ 2*T - 3*r by linarith only [threshold, low])
  have gx := mul_le_mul_of_nonneg_left p.cross (show 0 ≤ 2*T by linarith only [low])
  have gc := mul_le_mul_of_nonneg_left cap (sq_nonneg T)
  have gs := mul_le_mul_of_nonneg_left threshold (show 0 ≤ T by linarith only [low])
  linarith only [exact_projection b T, gt, gx, gc, gs, p.mixed, p.extra]

theorem corrected_projected (h : Tight b v a T) (p : Projection b T)
    (m : ¬ Separated b →
      allB b v a - spare b v - dispersion b - loss b T / 3 ≤ 2.90635 * primeMass b) :
    Separated b := by
  by_contra bad
  have f := projected_floor (r := 11.851648) p (by linarith only [h.low])
    (by linarith only [h.low]) h.cap h.hit
  linarith only [full_budget h, m bad, f, h.low, h.hit]

theorem corrected_edge (h : Tight b v a T) (e : EdgeBound b v a T) (p : Projection b T)
    (m : ¬ Separated b →
      B b v a - spare b v - dispersion b - loss b T / 3 ≤ 2.43062 * primeMass b) :
    Separated b := by
  apply corrected_projected h p
  intro bad
  unfold allB
  linarith only [edge_budget h e, m bad, h.low, h.hit]

#print axioms loss_nonneg
#print axioms dispersion_identity
#print axioms dispersion_nonneg
#print axioms exact_projection
#print axioms projected_floor
#print axioms corrected_projected
#print axioms corrected_edge
end Gap287.G41.Direct
