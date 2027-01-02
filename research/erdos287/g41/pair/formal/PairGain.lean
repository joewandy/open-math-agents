import PairSample

/-! Improve the composite second-moment criterion using a second square
at every node and group. The gain and the pair cost are separate inputs. -/
noncomputable section
namespace Gap287.G41.Direct.Pair
open Finset Moment Credit Signed
open scoped Classical
set_option maxHeartbeats 3000000

/-- G n g denotes the value of the chosen function at node n and group g. -/
def response (b : Sample) (F : ℕ → ℝ) (n g : ℕ) :=
  b.P n * (0.75 * Moment.count b n g + inGroup b F n g - 10.18)

def gain (b : Sample) (F : ℕ → ℝ) (G : ℕ → ℕ → ℝ) :=
  ∑ n ∈ b.nodes, b.w * ∑ g ∈ range 11,
    (2 * response b F n g * G n g - (G n g)^2)

/-- The outer weight is w. The response already contains one P. -/
def marked (b : Sample) (f G : ℕ → ℕ → ℝ) :=
  ∑ n ∈ b.nodes, b.w * ∑ g ∈ range 11, b.P n * f n g * G n g

def norm (b : Sample) (G : ℕ → ℕ → ℝ) :=
  ∑ n ∈ b.nodes, b.w * ∑ g ∈ range 11, (G n g)^2

structure GainMoments (b : Sample) (F : ℕ → ℝ) (G : ℕ → ℕ → ℝ) (T : ℝ) : Prop where
  prime : 0.8860 * T ≤ marked b (Moment.count b) G
  composite : 1.5760 * T ≤ marked b (inGroup b F) G
  offset : marked b (fun _ _ => 1) G ≤ 0.00001 * T
  square : norm b G ≤ 2.2406 * T

variable {b : Sample} {F A : ℕ → ℝ} {G : ℕ → ℕ → ℝ} {T : ℝ}

theorem gain_identity (b : Sample) (F : ℕ → ℝ) (G : ℕ → ℕ → ℝ) :
    gain b F G = 1.5 * marked b (Moment.count b) G + 2 * marked b (inGroup b F) G -
      20.36 * marked b (fun _ _ => 1) G - norm b G := by
  simp only [gain, marked, norm, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun g _ => ?_
  unfold response
  ring

theorem gain_of_moments (m : GainMoments b F G T)
    (upper : primeMass b ≤ 1.00001 * T) (low : 0 ≤ T) :
    2.23 * primeMass b ≤ gain b F G := by
  rw [gain_identity]
  linarith only [m.prime, m.composite, m.offset, m.square, low, upper]

/-- The exact difference from the proposed improvement is a sum of
squares. Empty groups appear in both terms. -/
theorem square_identity (b : Sample) (F : ℕ → ℝ) (G : ℕ → ℕ → ℝ) :
    gain b F G + norm b (fun n g => response b F n g - G n g) =
    norm b (response b F) := by
  simp only [gain, norm, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun g _ => ?_
  ring

theorem strengthened_floor (b : Sample) (w : Signed.Test A F) (G : ℕ → ℕ → ℝ) :
    (2*0.75-0.75^2) * J b - 2*0.75*(J b + off b F) +
      2*10.18*0.75*primeMass b + 2*10.18*mass b F -
      11*10.18^2*(∑ n ∈ b.nodes, short b n) + gain b F G ≤ U₂ b F := by
  have nonneg : 0 ≤ norm b (fun n g => response b F n g - G n g) :=
    sum_nonneg fun _ _ => mul_nonneg b.wp (sum_nonneg fun _ _ => sq_nonneg _)
  have ub := le_trans (le_add_of_nonneg_right nonneg) (square_identity b F G).le
  have const : 11*10.18^2*(∑ n ∈ b.nodes, short b n) =
      ∑ n ∈ b.nodes, short b n * (∑ _g ∈ range 11, (10.18:ℝ)^2) := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_const, nsmul_eq_mul, card_range]
    push_cast
    ring
  apply le_trans (add_le_add_right ub _)
  rw [off_grouped b w, const]
  simp only [J, primeMass, total, mass, U₂, norm, mul_sum, mul_add,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply le_of_eq
  refine sum_congr rfl fun n _ => sum_congr rfl fun g _ => ?_
  unfold short response
  ring

theorem under_failure (w : Signed.Test A F) (e : Estimates b A T)
    (p : Projection b T) (floor : 2.44073 * primeMass b ≤ mass b F)
    (credit : 2.23 * primeMass b ≤ gain b F G) (bad : ¬ Separated b) :
    24.55198948 * primeMass b < U₂ b F := by
  have j : 11.851648 * primeMass b ≤ J b :=
    le_of_not_gt fun lt => bad (tighter p e.low e.cap e.hit lt)
  linarith only [strengthened_floor b w G, with_composites w e, j, floor, credit,
    e.low, e.hit, e.cap]

theorem improved_rate_of_ratio (hp : 0 ≤ mass b F)
    (cap : mass b F ≤ 2.444032 * primeMass b) (upper : primeMass b ≤ 1.00001 * T)
    (ratio : 11 * W b F ≤ 1.188 * (mass b F)^2) : 11 * W b F ≤ 7.1 * T^2 := by
  have m : mass b F ≤ 2.444032 * 1.00001 * T := by linarith only [cap, upper]
  have s := pow_le_pow_left₀ hp m 2
  linarith only [ratio, s, sq_nonneg T]

theorem gain_rate (w : Signed.Test A F) (e : Estimates b A T)
    (p : Projection b T) (floor : 2.44073 * primeMass b ≤ mass b F)
    (d : diagonal b F ≤ 1.89512 * primeMass b)
    (credit : 2.23 * primeMass b ≤ gain b F G) (h : 11 * W b F ≤ 7.1 * T^2) :
    Separated b := by
  by_contra bad
  have low := under_failure w e p floor credit bad
  have s := mul_le_mul_of_nonneg_left e.high (show 0 ≤ T by linarith only [e.low])
  rw [second] at low
  linarith only [s, e.low, e.hit, d, h, low]

theorem gain_ratio (w : Signed.Test A F) (e : Estimates b A T)
    (p : Projection b T) (floor : 2.44073 * primeMass b ≤ mass b F)
    (cap : mass b F ≤ 2.444032 * primeMass b) (upper : primeMass b ≤ 1.00001 * T)
    (d : diagonal b F ≤ 1.89512 * primeMass b)
    (credit : 2.23 * primeMass b ≤ gain b F G) (h : 11 * W b F ≤ 1.188 * (mass b F)^2) :
    Separated b :=
  gain_rate w e p floor d credit
    (improved_rate_of_ratio (by linarith only [e.low, e.hit, floor]) cap upper h)

variable {x : Main.Data}

theorem gap_gain_rate (big : Receipt.cut ≤ x.M) (h : Main.H x) (s : Main.Single x)
    (w : Inputs23 x A)
    (m : GainMoments x.test (F23 x.v A) G (Moment.rate x.test x.d))
    (cost : 11 * W x.test (F23 x.v A) ≤ 7.1 * (Moment.rate x.test x.d)^2) :
    (∃ z, 29970*x.M < 80001*z ∧ z+1 ≤ x.M ∧ G33.Omitted x.M z) ∧ G33.Safe x.M := by
  obtain ⟨e,p⟩ := estimates big h s w
  have c := gain_of_moments m (hit_upper big s) (by linarith only [e.low])
  exact from_separation big (gain_rate (test _ _ w.prime) e p w.floor w.diag c cost)

theorem gap_gain_ratio (big : Receipt.cut ≤ x.M) (h : Main.H x) (s : Main.Single x)
    (w : Inputs23 x A)
    (m : GainMoments x.test (F23 x.v A) G (Moment.rate x.test x.d))
    (cap : mass x.test (F23 x.v A) ≤ 2.444032 * primeMass x.test)
    (cost : 11 * W x.test (F23 x.v A) ≤ 1.188 * (mass x.test (F23 x.v A))^2) :
    (∃ z, 29970*x.M < 80001*z ∧ z+1 ≤ x.M ∧ G33.Omitted x.M z) ∧ G33.Safe x.M := by
  obtain ⟨e,p⟩ := estimates big h s w
  have c := gain_of_moments m (hit_upper big s) (by linarith only [e.low])
  exact from_separation big (gain_ratio (test _ _ w.prime) e p w.floor cap
    (hit_upper big s) w.diag c cost)

#print axioms gain_identity
#print axioms gain_of_moments
#print axioms square_identity
#print axioms strengthened_floor
#print axioms under_failure
#print axioms improved_rate_of_ratio
#print axioms gain_rate
#print axioms gain_ratio
#print axioms gap_gain_rate
#print axioms gap_gain_ratio
end Gap287.G41.Direct.Pair
