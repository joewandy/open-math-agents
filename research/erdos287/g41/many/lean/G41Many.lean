import Repeated

/-! Keep the quantitative surplus in the eleven-group argument.
The same six estimates as G41Score are assumptions on a single weighted sample. -/
namespace Gap287.G41
open Finset
set_option maxHeartbeats 1800000

noncomputable def score (f : ℕ → ℝ) : ℝ :=
  (∑ g ∈ range 11, f g)^2 - 3*(∑ g ∈ range 11, f g^2)

/-- Retain the signed score, eliminating the long polynomial from the weight. -/
theorem surplus {s : Finset ℕ} {w P Q : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {t : ℝ}
    (hn : ∀ n ∈ s, 0 ≤ w n) (ht : 35 ≤ t)
    (mass : ∑ n ∈ s, w n * P n ^ 2 ≤ 1.00001)
    (hit : 0.99999*t ≤ ∑ n ∈ s, w n * P n ^ 2 * ∑ g ∈ range 11, f n g)
    (sq : ∑ n ∈ s, w n * P n ^ 2 * (∑ g ∈ range 11, f n g ^ 2) ≤
          1.00001*t + 3.398*t^2/11)
    (cross : ∑ n ∈ s, w n * P n * Q n ≤ 0.00001*t)
    (extra : ∑ n ∈ s, w n * Q n ^ 2 ≤ 0.47401*t + 0.00001*t^2)
    (mixed : 0.47399*t - 0.00001*t^2 ≤
       ∑ n ∈ s, w n * P n * Q n * ∑ g ∈ range 11, f n g) :
    1 < ∑ n ∈ s, w n * P n ^ 2 * score (f n) := by
  have lower (n : ℕ) (h : n ∈ s) :
      2*t*(w n * P n ^ 2 * ∑ g ∈ range 11, f n g) +
      2*(w n * P n * Q n * ∑ g ∈ range 11, f n g) ≤
      w n * P n ^ 2 * score (f n) +
      3*(w n * P n ^ 2 * ∑ g ∈ range 11, f n g ^ 2) +
      t^2*(w n * P n ^ 2) + 2*t*(w n * P n * Q n) + w n * Q n ^ 2 := by
    unfold score
    linarith only [mul_nonneg (hn n h)
      (sq_nonneg (P n * (∑ g ∈ range 11, f n g) - t*P n - Q n))]
  have total := sum_le_sum (s := s) lower
  simp only [sum_add_distrib, ← mul_sum] at total
  have tp : 0 ≤ t := by linarith only [ht]
  have ts := mul_le_mul_of_nonneg_left ht tp
  apply lt_trans (show 1 < 0.001*t^2 by linarith only [ht,ts])
  linarith only [total, ht, sq, mixed, extra, mul_le_mul_of_nonneg_left hit tp,
    mul_le_mul_of_nonneg_left cross tp, mul_le_mul_of_nonneg_left mass (sq_nonneg t), ts]

/-- This applies separately at each positive argument, without preselecting the two groups. -/
theorem occupied {f : ℕ → ℝ} (h : 0 < score f) :
    ∃ i ∈ range 11, f i ≠ 0 ∧ ∃ j ∈ range 11, f j ≠ 0 ∧ i+3 ≤ j ∧ j ≤ i+8 := by
  have size := Count.moreGroups 11 3 f (by simpa only [Nat.cast_ofNat, score] using h)
  obtain ⟨i,hi,j,hj,d⟩ := Count.apart _ (filter_subset ..) size
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨c,e⟩ := mem_filter.mp hj
  exact ⟨i,a,b,j,c,e,d⟩

/-- Use v = w P². Rescaling G39's bound removes the factor 400 in the count. -/
theorem positiveCount {s : Finset ℕ} {v F : ℕ → ℝ} (k : ℝ)
    (hn : ∀ n ∈ s, 0 ≤ v n) (hb : ∀ n ∈ s, F n ≤ k^2)
    (hs : 1 < ∑ n ∈ s, v n * F n) :
    1 < k^4 * ((s.filter (fun n => 0 < F n)).card : ℝ) * ∑ n ∈ s, v n^2 := by
  let a := ∑ n ∈ s, v n * F n
  have ha : 0 < a := lt_trans zero_lt_one hs
  let r : ℝ := 1/20 / a
  have hr : 0 < r := div_pos (by norm_num) ha
  have ra : r*a = 1/20 := div_mul_cancel₀ _ ha.ne'
  have h : 1/20 ≤ ∑ n ∈ s, (r * v n) * F n := by
    simp only [mul_assoc, ← mul_sum]
    exact ra.ge
  have m := Count.many (w := fun n => r * v n) k
    (fun n h' => mul_nonneg hr.le (hn n h')) hb h
  simp only [mul_pow, ← mul_sum] at m
  have large : 1 < a^2 := by linarith only [show 1 < a from hs, sq_nonneg (a-1)]
  apply large.trans_le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  rw [← mul_pow, ra]
  linarith only [m]

/-- Any choice of one eligible label pair per positive argument forces a repeated pair
under the indicated concentration bound. The labels need not be chosen in advance. -/
theorem repeated {s : Finset ℕ} {v F : ℕ → ℝ} {k : ℝ} {b : ℕ} {E : Finset (ℕ × ℕ)}
    (hn : ∀ n ∈ s, 0 ≤ v n) (hb : ∀ n ∈ s, F n ≤ k^2)
    (hs : 1 < ∑ n ∈ s, v n * F n)
    (small : k^4 * ((E.card*b : ℕ) : ℝ) * (∑ n ∈ s, v n^2) ≤ 1)
    (labels : ℕ → ℕ × ℕ) (hl : ∀ n ∈ s, 0 < F n → labels n ∈ E) :
    ∃ e ∈ E, b < ((s.filter (fun n => 0 < F n)).filter (fun n => labels n = e)).card := by
  apply Count.fixedLabels labels (fun n h => hl n (mem_filter.mp h).1 (mem_filter.mp h).2)
  by_contra! h
  have h' : ((s.filter (fun n => 0 < F n)).card : ℝ) ≤ ((E.card*b : ℕ) : ℝ) :=
    Nat.cast_le.mpr h
  have hk : 0 ≤ k^4 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul]
    exact sq_nonneg _
  have u := mul_le_mul_of_nonneg_left h' hk
  exact small.not_gt ((positiveCount k hn hb hs).trans_le
    (mul_le_mul_of_nonneg_right u (sum_nonneg fun _ _ => sq_nonneg _)))

#print axioms surplus
#print axioms occupied
#print axioms positiveCount
#print axioms repeated
end Gap287.G41
