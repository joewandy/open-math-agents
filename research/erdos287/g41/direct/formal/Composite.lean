import SignedTest

/-! Separation from the lower tail of the composite score. The final
occupancy test does not contain prime indicators in its open estimate. -/
noncomputable section
namespace Gap287.G41.Direct.Signed
open Finset Moment Credit
open scoped Classical
set_option maxHeartbeats 3000000

variable {b : Sample} {A F : ℕ → ℝ} {T : ℝ}

theorem with_composites (w : Test A F) (e : Estimates b A T) :
    J b + off b F ≤ 14.17254 * primeMass b := by
  have c := price_to_J (credit := -off b F) (charge := 4.130053)
    (by linarith only [e.low]) e.high e.hit (by linarith only [priced w e]) (by norm_num)
  linarith only [c, e.low, e.hit]

theorem restricted_mass (w : Test A F) (e : Estimates b A T) (p : Projection b T)
    (h : 2.44073 * primeMass b ≤ mass b F) (g : 0.952 * mass b F ≤ off b F) :
    Separated b := by
  apply tighter p e.low e.cap e.hit
  linarith only [with_composites w e, e.low, e.hit, h, g]

theorem all_mass (w : Test A F) (e : Estimates b A T) (p : Projection b T)
    (h : 2.66619 * primeMass b ≤ mass b F) (g : 0.871 * mass b F ≤ off b F) :
    Separated b := by
  apply tighter p e.low e.cap e.hit
  linarith only [with_composites w e, e.low, e.hit, h, g]

theorem off_grouped (b : Sample) (w : Test A F) :
    off b F = ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11,
      Moment.count b n j * inGroup b F n j := by
  unfold off mixed
  refine sum_congr rfl fun n _ => congrArg (short b n * ·) ?_
  refine sum_congr rfl fun j _ => ?_
  rw [inGroup, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold one
  split
  · next h => simp [w.zero _ h]
  · simp

/-- For nonnegative scores, the four possible active integer counts are
10 through 13. The line for 10 is needed even at a score of 5.5. -/
def penalty (f : ℝ) : ℝ :=
  max 0 (max (69-13*f) (max (68-12*f) (max (65-11*f) (60-10*f))))

theorem penalty_upper (f : ℝ) (h : 0 ≤ f) :
    penalty f ≤ 11.5 * max (6-f) 0 := by
  have a := le_max_left (6-f) (0:ℝ)
  have b := le_max_right (6-f) (0:ℝ)
  simp only [penalty, max_le_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem penalty_point (c : ℕ) (f : ℝ) (h : 0 ≤ f) :
    26*c - 100*present c - penalty f ≤ (c:ℝ)^2 + c*f := by
  have r : 0 ≤ penalty f := le_max_left _ _
  have t : 69-13*f ≤ penalty f := le_trans (le_max_left _ _) (le_max_right _ _)
  have u : 68-12*f ≤ penalty f := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have v : 65-11*f ≤ penalty f := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have z : 60-10*f ≤ penalty f := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  by_cases zero : c = 0
  · simpa [zero, present] using r
  rw [present, if_neg (by exact_mod_cast zero)]
  by_cases small : c ≤ 10
  · have cl : (c:ℝ) ≤ 10 := by exact_mod_cast small
    have cp : 0 ≤ (c:ℝ) := by positivity
    by_cases hi : 6 ≤ f
    · linarith only [sq_nonneg ((c:ℝ)-10), r, mul_le_mul_of_nonneg_left hi cp]
    · have m := mul_nonneg (sub_nonneg.mpr cl) (sub_nonneg.mpr (le_of_not_ge hi))
      linarith only [sq_nonneg ((c:ℝ)-10), z, m]
  by_cases large : 13 ≤ c
  · have cu : (13:ℝ) ≤ c := by exact_mod_cast large
    linarith only [sq_nonneg ((c:ℝ)-13), t, mul_le_mul_of_nonneg_right cu h]
  rcases show c = 11 ∨ c = 12 from by omega with rfl | rfl
  · norm_num; linarith only [v]
  · norm_num; linarith only [u]


def deficiency (b : Sample) (F : ℕ → ℝ) :=
  (∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11, max (6 - inGroup b F n j) 0) / 11

def penaltySum (b : Sample) (F : ℕ → ℝ) :=
  ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11, penalty (inGroup b F n j)

theorem domination (b : Sample) (w : Test A F) :
    penaltySum b F ≤ 126.5 * deficiency b F := by
  have h (n j : ℕ) (_ : j ∈ range 11) :=
    penalty_upper (inGroup b F n j) (sum_nonneg fun _ _ => w.nonneg _)
  have u := sum_le_sum (s := b.nodes) fun n _ => mul_le_mul_of_nonneg_left (sum_le_sum (h n))
    (show 0 ≤ short b n from mul_nonneg b.wp (sq_nonneg _))
  simp only [← mul_sum, mul_left_comm (short b _) (11.5:ℝ)] at u
  unfold penaltySum deficiency
  linarith only [u]

theorem lower (b : Sample) (w : Test A F) :
    26 * primeMass b - 100 * occupiedMass b - penaltySum b F ≤ J b + off b F := by
  have h (n j : ℕ) (_ : j ∈ range 11) :
      26 * Moment.count b n j - 100 * present (Moment.count b n j) -
      penalty (inGroup b F n j) ≤
      (Moment.count b n j)^2 + Moment.count b n j * inGroup b F n j := by
    rw [countCard]
    exact penalty_point _ _ (sum_nonneg fun _ _ => w.nonneg _)
  rw [off_grouped b w]
  simp only [primeMass, occupiedMass, total, penaltySum, J, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  apply sum_le_sum
  intro j hj
  linarith only [mul_le_mul_of_nonneg_left (h n j hj)
    (show 0 ≤ short b n from mul_nonneg b.wp (sq_nonneg _))]

theorem lower_simple (b : Sample) (w : Test A F) :
    26 * primeMass b - 100 * occupiedMass b - 126.5 * deficiency b F ≤ J b + off b F := by
  linarith only [lower b w, domination b w]

theorem by_penalty (w : Test A F) (e : Estimates b A T)
    (m : penaltySum b F ≤ 114.94) : Separated b := by
  apply Credit.surplus b (hitShare_cap b)
  rw [hitShare_income]
  linarith only [lower b w, with_composites w e, m, e.low, e.hit, e.cap]

theorem by_deficiency (w : Test A F) (e : Estimates b A T)
    (m : deficiency b F ≤ 0.908) : Separated b :=
  by_penalty w e (by linarith only [domination b w, m])

#print axioms with_composites
#print axioms restricted_mass
#print axioms all_mass
#print axioms off_grouped
#print axioms penalty_upper
#print axioms penalty_point
#print axioms domination
#print axioms lower
#print axioms lower_simple
#print axioms by_penalty
#print axioms by_deficiency
end Gap287.G41.Direct.Signed
