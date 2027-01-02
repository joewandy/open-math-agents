import Occupancy

/-! Algebra on one weighted G41 sample. The short score is defined by
subtraction. Its identification with the divisor sum is a paper input. -/
noncomputable section
namespace Gap287.G41.Direct
open Finset Moment Credit
open scoped Classical
set_option maxHeartbeats 3000000

def atEdge (v : ℝ) (t : ℕ) : Prop :=
  t.primeFactors.card = 4 ∧ ∃ p ∈ t.primeFactors, 0.462 * v ≤ Real.log (p : ℝ)

def edge (v : ℝ) (t : ℕ) := if atEdge v t then Grouped.remainder v t else 0

def many (v : ℝ) (t : ℕ) :=
  if 107 ≤ t.primeFactors.card then Grouped.remainder v t else 0

def middle (v : ℝ) (t : ℕ) :=
  if 4 ≤ t.primeFactors.card ∧ t.primeFactors.card < 107 ∧ ¬atEdge v t
  then Grouped.remainder v t else 0

def small (v : ℝ) (t : ℕ) := Grouped.score v t - Grouped.remainder v t

theorem split_score (v : ℝ) (t : ℕ) :
    Grouped.score v t = small v t + edge v t + many v t + middle v t := by
  unfold small edge many middle
  by_cases e : atEdge v t
  · have h := e.1
    simp [e, h]
  by_cases m : 107 ≤ t.primeFactors.card
  · simp [e, m, not_lt.mpr m]
  by_cases l : 4 ≤ t.primeFactors.card
  · simp [e, m, l, lt_of_not_ge m]
  have z : Grouped.remainder v t = 0 := by simp [Grouped.remainder, l]
  simp [e, m, z]

theorem middle_prime (v : ℝ) (t : ℕ) (p : t.Prime) : middle v t = 0 := by
  simp [middle, p.primeFactors]

variable (b : Sample) (v a : ℝ)

def inGroup (f : ℕ → ℝ) (n j : ℕ) := ∑ i ∈ labelSet b j, f (b.T i n)

def mass (f : ℕ → ℝ) :=
  ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11, inGroup b f n j

def mixed (f : ℕ → ℝ) :=
  ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11, ∑ i ∈ labelSet b j,
    (Moment.count b n j - one b i n - a) * f (b.T i n)

/-- Numerator of B, before dividing by the full prime mass. -/
def B := mixed b a (middle v)

/-- The positive composite score charged at the same argument as the hits. -/
def spare :=
  ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11,
    Moment.count b n j * (inGroup b (Grouped.score v) n j - Moment.count b n j)

theorem spare_nonneg : 0 ≤ spare b v := by
  apply sum_nonneg
  intro n _
  apply mul_nonneg (mul_nonneg b.wp (sq_nonneg _))
  apply sum_nonneg
  intro j _
  have z : 0 ≤ Moment.count b n j := by rw [countCard]; positivity
  refine mul_nonneg z (sub_nonneg.mpr ?_)
  refine sum_le_sum fun i _ => ?_
  unfold one
  split
  · next h => simp [Grouped.score, h]
  · exact Grouped.score_nn _ _

theorem grouped_point (n j : ℕ) :
    (∑ i ∈ labelSet b j, (Moment.count b n j - one b i n - a) * middle v (b.T i n)) =
    (Moment.count b n j - a) * inGroup b (middle v) n j := by
  rw [inGroup, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold one
  split
  · next h => simp [middle_prime _ _ h]
  · simp

theorem grouped :
    B b v a = ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11,
      (Moment.count b n j - a) * inGroup b (middle v) n j := by
  simp only [B, mixed, grouped_point]

theorem corrected :
    B b v a - D b 11 = ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11,
      ((Moment.count b n j - a) * inGroup b (middle v) n j - defect 11 (Moment.count b n j)) := by
  simp only [grouped, D, sum_sub_distrib, mul_sub]

private theorem mix_point (n j : ℕ) :
    (∑ i ∈ labelSet b j, (Moment.count b n j - one b i n - a) * Grouped.score v (b.T i n)) =
      (Moment.count b n j - a) * inGroup b (Grouped.score v) n j - Moment.count b n j := by
  have eq (i : ℕ) :
      (Moment.count b n j - one b i n - a) * Grouped.score v (b.T i n) =
      (Moment.count b n j - a) * Grouped.score v (b.T i n) - one b i n := by
    unfold one
    split
    · next h => simp only [Grouped.score, if_pos h]; ring
    · ring
  simp only [eq, sum_sub_distrib, ← mul_sum]
  rfl

theorem expansion :
    J b + spare b v =
    primeMass b + a * mass b (Grouped.score v) + mixed b a (small v) +
      mixed b a (edge v) + mixed b a (many v) + B b v a := by
  have h : J b + spare b v =
      primeMass b + a * mass b (Grouped.score v) + mixed b a (Grouped.score v) := by
    simp only [J, spare, primeMass, total, mass, mixed, mix_point, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => sum_congr rfl fun j _ => ?_
    ring
  have s : mixed b a (Grouped.score v) =
      mixed b a (small v) + mixed b a (edge v) + mixed b a (many v) + B b v a := by
    simp only [mixed, B, split_score, mul_add, sum_add_distrib]
  rw [h, s]
  ring

/-- The remaining estimates are assumptions on this sample. -/
structure Inputs (b : Sample) (v a T : ℝ) : Prop where
  low : 35 ≤ T
  high : T ≤ 35.122
  cap : (∑ n ∈ b.nodes, short b n) ≤ 1.00001
  hit : 0.99999 * T ≤ primeMass b
  center : a ≤ 1.000001 * T / 11
  mean : mass b (Grouped.score v) ≤ 2.491 * T
  shortBound : mixed b a (small v) ≤ 0.000001 * primeMass b
  edgeBound : mixed b a (edge v) ≤ 0.477 * primeMass b
  tailBound : mixed b a (many v) ≤ 0.00041 * primeMass b

variable {b v a} {T : ℝ}

/-- The budget leaves the entire middle contribution on the right. -/
theorem budget (h : Inputs b v a T) :
    J b + spare b v < 9.43141 * primeMass b + B b v a := by
  have nonneg : 0 ≤ mass b (Grouped.score v) := by
    refine sum_nonneg fun n _ => mul_nonneg (mul_nonneg b.wp (sq_nonneg _)) ?_
    exact sum_nonneg fun j _ => sum_nonneg fun i _ => Grouped.score_nn _ _
  have s : a * mass b (Grouped.score v) ≤ (1.000001 * 35.122 / 11) * (2.491 * T) :=
    mul_le_mul (h.center.trans (by linarith only [h.high])) h.mean nonneg (by norm_num)
  linarith only [expansion b v a, h.low, h.hit, s, h.shortBound, h.edgeBound, h.tailBound]

theorem bound (h : Inputs b v a T) :
    J b < 9.43141 * primeMass b + B b v a := by
  linarith only [budget h, spare_nonneg b v]

#print axioms split_score
#print axioms grouped
#print axioms corrected
#print axioms spare_nonneg
#print axioms expansion
#print axioms budget
#print axioms bound
end Gap287.G41.Direct
