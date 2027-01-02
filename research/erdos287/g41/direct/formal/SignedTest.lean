import Dispersion

/-! A signed test and its explicit negative part on the same argument.
The bounds on the two signed sums, and any lower estimate on the
composite contribution, are hypotheses. -/
noncomputable section
namespace Gap287.G41.Direct.Signed
open Finset Moment Credit
open scoped Classical
set_option maxHeartbeats 3000000

def off (b : Sample) (f : ℕ → ℝ) := mixed b 0 f

def neg (f : ℕ → ℝ) (t : ℕ) := max (-f t) 0

structure Test (A F : ℕ → ℝ) : Prop where
  prime : ∀ t : ℕ, t.Prime → A t = 1
  zero : ∀ t : ℕ, t.Prime → F t = 0
  nonneg : ∀ t, 0 ≤ F t
  minor : ∀ t, F t ≤ max (A t) 0

variable {b : Sample} {A F : ℕ → ℝ} {T : ℝ}

private theorem other (b : Sample) (n j i : ℕ) (hi : i ∈ labelSet b j) :
    0 ≤ Moment.count b n j - one b i n := by
  apply sub_nonneg.mpr
  exact single_le_sum (f := fun k => one b k n)
    (fun k _ => by unfold one; split <;> norm_num) hi

theorem off_nonneg (b : Sample) (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) : 0 ≤ off b f := by
  refine sum_nonneg fun n _ => mul_nonneg (mul_nonneg b.wp (sq_nonneg _)) ?_
  refine sum_nonneg fun j _ => sum_nonneg fun i hi => mul_nonneg ?_ (hf _)
  rw [sub_zero]
  exact other _ _ _ _ hi

private theorem point (b : Sample) (w : Test A F) (n i : ℕ) :
    one b i n + F (b.T i n) ≤ A (b.T i n) + neg A (b.T i n) := by
  unfold one neg
  split
  · next p => simp [w.prime _ p, w.zero _ p]
  · rw [zero_add, add_max, add_neg_cancel, add_zero, max_comm]
    exact w.minor _

private theorem mixed_hit (b : Sample) (n j : ℕ) :
    (∑ i ∈ labelSet b j, (Moment.count b n j - one b i n) * one b i n) =
    (Moment.count b n j)^2 - Moment.count b n j := by
  have h (i : ℕ) : one b i n * one b i n = one b i n := by
    unfold one
    split <;> simp
  simp only [sub_mul, h, sum_sub_distrib, ← mul_sum, sq]
  rfl

theorem switched (b : Sample) (w : Test A F) :
    J b ≤ primeMass b + off b A + off b (neg A) - off b F := by
  have step (n j : ℕ) := sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (point b w n i) (other b n j i hi)
  have row (n : ℕ) (j : ℕ) (_ : j ∈ range 11) := step n j
  have calcStep := sum_le_sum (s := b.nodes) fun n _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum (row n)) (show 0 ≤ short b n from
      mul_nonneg b.wp (sq_nonneg _))
  simp only [mul_add, sum_add_distrib, mixed_hit, sum_sub_distrib, mul_sub] at calcStep
  simp only [J, primeMass, total, off, mixed, sub_zero]
  linarith only [calcStep]

structure Estimates (b : Sample) (A : ℕ → ℝ) (T : ℝ) : Prop where
  low : 35.0834257 ≤ T
  high : T ≤ 35.0834264
  cap : (∑ n ∈ b.nodes, short b n) ≤ 1.00001
  hit : 0.99999 * T ≤ primeMass b
  upper : off b A ≤ 3.95103 * T^2 / 11
  negative : off b (neg A) ≤ 0.179023 * T^2 / 11

theorem priced (w : Test A F) (e : Estimates b A T) :
    J b + off b F ≤ primeMass b + 4.130053 * T^2 / 11 := by
  linarith only [switched b w, e.upper, e.negative]

theorem price_to_J {charge credit : ℝ} (low : 0 ≤ T) (high : T ≤ 35.0834264)
    (hit : 0.99999 * T ≤ primeMass b)
    (price : J b ≤ primeMass b + charge * T^2 / 11 + credit) (pos : 0 ≤ charge) :
    J b - credit ≤ (1 + charge * (35.0834264 / 11 / 0.99999)) * primeMass b := by
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left high low) pos
  have g := mul_le_mul_of_nonneg_left hit pos
  linarith only [h,g,price]


theorem J_upper (w : Test A F) (e : Estimates b A T) :
    J b ≤ 14.17254 * primeMass b := by
  have c := price_to_J (credit := -off b F) (charge := 4.130053)
    (by linarith only [e.low]) e.high e.hit (by linarith only [priced w e]) (by norm_num)
  linarith only [c, off_nonneg b F w.nonneg, e.low, e.hit]

theorem occupancy (w : Test A F) (e : Estimates b A T) :
    0.0706069 * primeMass b ≤ occupiedMass b := by
  have id := count_identity b 14
  norm_num at id
  linarith only [id, D_nonneg b 14, J_upper w e, e.low, e.hit]

theorem projection (w : Test A F) (e : Estimates b A T) (p : Projection b T)
    (lower : off b F ≥ 0.728 * T^2 / 11) : Separated b := by
  have c := price_to_J (credit := 0) (charge := 3.402053)
    (by linarith only [e.low]) e.high e.hit (by linarith only [priced w e, lower]) (by norm_num)
  apply tighter p e.low e.cap e.hit
  linarith only [c, e.low, e.hit]

theorem direct (w : Test A F) (e : Estimates b A T)
    (lower : off b F + D b 11 ≥ 0.772 * T^2 / 11) : Separated b := by
  have c := price_to_J (credit := D b 11) (charge := 3.358053)
    (by linarith only [e.low]) e.high e.hit (by linarith only [priced w e, lower]) (by norm_num)
  apply Credit.surplus b (hitShare_cap b)
  rw [hitShare_income, surplus_iff]
  linarith only [c, e.low, e.hit, e.cap]

theorem direct_780 (w : Test A F) (e : Estimates b A T)
    (lower : off b F + D b 11 ≥ 0.780 * T^2 / 11) : Separated b :=
  direct w e (by linarith only [lower, sq_nonneg T])

/-- Projection can retain both square corrections under failed separation.
There is no further subtraction of D_11 in this bound. -/
theorem projection_with_loss (w : Test A F) (e : Estimates b A T) (p : Projection b T)
    (lower : ¬ Separated b → off b F + dispersion b + loss b T / 3 ≥ 0.728 * T^2 / 11) :
    Separated b := by
  by_contra bad
  have c := price_to_J (credit := dispersion b + loss b T / 3) (charge := 3.402053)
    (by linarith only [e.low]) e.high e.hit (by linarith only [priced w e, lower bad]) (by norm_num)
  have f := projected_floor (r := 11.851648) p (by linarith only [e.low])
    (by linarith only [e.low]) e.cap e.hit
  linarith only [c, f, e.low, e.hit]

#print axioms switched
#print axioms priced
#print axioms price_to_J
#print axioms J_upper
#print axioms occupancy
#print axioms projection
#print axioms direct
#print axioms direct_780
#print axioms projection_with_loss
end Gap287.G41.Direct.Signed
