import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Keep a common argument for every short, long and marked summand. -/
noncomputable section
namespace Gap287.G41.Moment
open Finset
set_option maxHeartbeats 2000000

/-- A single labelled population. The constant w is the normalising
weight. Each Z retains its own long label, already scaled by J₁/(wV). -/
structure Sample where
  nodes : Finset ℕ
  labels : Finset ℕ
  g : ℕ → ℕ
  T : ℕ → ℕ → ℕ
  P : ℕ → ℝ
  Z : ℕ → ℕ → ℝ
  w : ℝ
  wp : 0 ≤ w
  group : ∀ i ∈ labels, g i ∈ range 11
  equal : ∀ j ∈ range 11, 11*((labels.filter (fun i => g i = j)).card) = labels.card

variable (b : Sample)

def short (n : ℕ) := b.w * b.P n ^ 2
def long (n : ℕ) := ∑ i ∈ b.labels, b.Z i n
def one (i n : ℕ) : ℝ := if (b.T i n).Prime then 1 else 0
def labelSet (j : ℕ) := b.labels.filter (fun i => b.g i = j)
def count (n j : ℕ) := ∑ i ∈ labelSet b j, one b i n
def total (n : ℕ) := ∑ j ∈ range 11, count b n j
def price (i k : ℕ) := ∑ n ∈ b.nodes, short b n * one b i n * one b k n
def hit (i : ℕ) := ∑ n ∈ b.nodes, short b n * one b i n

theorem countCard (n j : ℕ) : count b n j =
    ((b.labels.filter (fun i => b.g i = j ∧ (b.T i n).Prime)).card : ℝ) := by
  simp [count,labelSet,one,filter_filter]

theorem single (n : ℕ) : total b n = ∑ i ∈ b.labels, one b i n := by
  unfold total count labelSet
  exact sum_fiberwise_of_maps_to b.group _

theorem diagonal (i : ℕ) : price b i i = hit b i := by
  unfold price hit
  apply sum_congr rfl
  intro n _
  unfold one
  split <;> simp

theorem squared (j : ℕ) :
    ∑ n ∈ b.nodes, short b n * (count b n j)^2 =
      ∑ i ∈ labelSet b j, ∑ k ∈ labelSet b j, price b i k := by
  unfold count price
  simp only [sq, sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_assoc]

theorem poolHit : ∑ n ∈ b.nodes, short b n * total b n = ∑ i ∈ b.labels, hit b i := by
  simp only [single,hit,mul_sum]
  rw [sum_comm]

theorem poolCross : ∑ n ∈ b.nodes, b.w * b.P n * long b n =
    ∑ i ∈ b.labels, ∑ n ∈ b.nodes, b.w * b.P n * b.Z i n := by
  simp only [long,mul_sum]
  rw [sum_comm]

theorem poolLong : ∑ n ∈ b.nodes, b.w * (long b n)^2 =
    ∑ i ∈ b.labels, ∑ j ∈ b.labels, ∑ n ∈ b.nodes, b.w * b.Z i n * b.Z j n := by
  simp only [long,sq,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_assoc]

theorem poolMixed : ∑ n ∈ b.nodes, b.w * b.P n * long b n * total b n =
    ∑ i ∈ b.labels, ∑ j ∈ b.labels, ∑ n ∈ b.nodes, b.w * b.P n * b.Z i n * one b j n := by
  simp only [long,single,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

/-- Pay one diagonal and all ordered off-diagonal terms without making
an independence assumption. The slack per cell can include the diagonal. -/
theorem collect {s : Finset ℕ} {a : ℕ → ℕ → ℝ} {d e : ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, a i j ≤ (if i = j then d else 0) + e) :
    ∑ i ∈ s, ∑ j ∈ s, a i j ≤ s.card*d + (s.card:ℝ)^2*e := by
  have p (i : ℕ) (hi : i ∈ s) : ∑ j ∈ s, a i j ≤ d + s.card * e := by
    apply le_trans (sum_le_sum (h i hi))
    rw [sum_add_distrib]
    simp [hi]
  apply le_trans (sum_le_sum p)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

def rate (d : ℝ) := b.labels.card*d

/-- The one-prime input, expressed per label with the perturbation in the
long polynomial measured separately on and off its marked coordinate. -/
structure Local (b : Sample) (d : ℝ) where
  mass : ∑ n ∈ b.nodes, short b n ≤ 1.00001
  logHit : ℕ → ℕ → ℝ
  logComparison : ∀ i ∈ b.labels, ∀ n ∈ b.nodes,
    one b i n ≤ logHit i n ∧ logHit i n ≤ one b i n + 0.000001 / (b.labels.card:ℝ)
  single : ∀ i ∈ b.labels, 0.999999*d ≤ ∑ n ∈ b.nodes, short b n * logHit i n ∧
    ∑ n ∈ b.nodes, short b n * logHit i n ≤ 1.00001*d
  cross : ∀ i ∈ b.labels, ∑ n ∈ b.nodes, b.w*b.P n*b.Z i n ≤ 0.00001*d
  extra : ∀ i ∈ b.labels, ∀ j ∈ b.labels,
    ∑ n ∈ b.nodes, b.w*b.Z i n*b.Z j n ≤ (if i=j then 0.47401*d else 0) + 0.00001*d^2
  mixed : ∀ i ∈ b.labels, ∀ j ∈ b.labels,
    (if i=j then 0.473991*d else 0) - 0.00001*d^2 ≤
      ∑ n ∈ b.nodes, b.w*b.P n*b.Z i n*logHit j n

/-- A pair estimate is needed only within one group. -/
def Pairs (d : ℝ) := ∀ i ∈ b.labels, ∀ j ∈ b.labels, b.g i = b.g j → i ≠ j →
    price b i j ≤ 3.398*d^2

variable {b} {d : ℝ}

theorem longCost (l : Local b d) :
    ∑ n ∈ b.nodes, b.w * long b n ^ 2 ≤ 0.47401 * rate b d + 0.00001 * rate b d ^ 2 := by
  rw [poolLong]
  exact (collect l.extra).trans_eq (by unfold rate;ring)

theorem markWeighted (l : Local b d) :
    0.473991 * rate b d - 0.00001 * rate b d ^ 2 ≤
      ∑ n ∈ b.nodes, b.w * b.P n * long b n * (∑ j ∈ b.labels, l.logHit j n) := by
  let a (i j : ℕ) := -(∑ n ∈ b.nodes, b.w*b.P n*b.Z i n*l.logHit j n)
  have h (i : ℕ) (hi : i ∈ b.labels) (j : ℕ) (hj : j ∈ b.labels) :
      a i j ≤ (if i=j then -(0.473991*d) else 0) + 0.00001*d^2 := by
    have h0 := l.mixed i hi j hj
    unfold a
    split <;> split at h0 <;> first | contradiction | linarith
  have p := collect h
  simp only [a,sum_neg_distrib] at p
  have e : ∑ n ∈ b.nodes, b.w * b.P n * long b n * (∑ j ∈ b.labels, l.logHit j n) =
      ∑ i ∈ b.labels, ∑ j ∈ b.labels, ∑ n ∈ b.nodes, b.w*b.P n*b.Z i n*l.logHit j n := by
    simp only [long,mul_sum,sum_mul]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [e]
  unfold rate
  linarith

theorem sameGroup (l : Local b d) (p : Pairs b d) (j : ℕ) (hj : j ∈ range 11) :
    ∑ n ∈ b.nodes, short b n * count b n j ^ 2 ≤
      1.00001 * rate b d / 11 + 3.398 * (rate b d / 11)^2 := by
  have h (i : ℕ) (hi : i ∈ labelSet b j) (k : ℕ) (hk : k ∈ labelSet b j) :
      price b i k ≤ (if i=k then 1.00001*d else 0) + 3.398*d^2 := by
    obtain ⟨il,ij⟩ := mem_filter.mp hi
    obtain ⟨kl,kj⟩ := mem_filter.mp hk
    split
    · subst k
      rw [diagonal]
      have nn (n : ℕ) : 0 ≤ short b n := mul_nonneg b.wp (sq_nonneg _)
      refine le_trans ?_ ((l.single i il).2.trans (le_add_of_nonneg_right (by positivity)))
      exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (l.logComparison i il n hn).1 (nn n)
    · rw [zero_add]
      exact p i il k kl (ij.trans kj.symm) (by assumption)
  rw [squared]
  have size : (b.labels.card:ℝ) = 11 * (labelSet b j).card := by
    exact_mod_cast (b.equal j hj).symm
  refine (collect h).trans_eq ?_
  unfold rate
  rw [size]
  ring

theorem second (l : Local b d) (p : Pairs b d) :
    ∑ n ∈ b.nodes, short b n * (∑ j ∈ range 11, count b n j ^ 2) ≤
        1.00001 * rate b d + 3.398 * rate b d ^ 2 / 11 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply le_trans (sum_le_sum (sameGroup l p))
  rw [sum_const,nsmul_eq_mul,card_range]
  push_cast
  exact le_of_eq (by ring)

theorem cross (l : Local b d) :
    ∑ n ∈ b.nodes, b.w * b.P n * long b n ≤ 0.00001 * rate b d := by
  rw [poolCross]
  apply le_trans (sum_le_sum l.cross)
  rw [sum_const,nsmul_eq_mul,rate]
  exact le_of_eq (by ring)

theorem totalError (l : Local b d) {n : ℕ} (hn : n ∈ b.nodes) :
    total b n ≤ ∑ j ∈ b.labels, l.logHit j n ∧
    ∑ j ∈ b.labels, l.logHit j n ≤ total b n + 0.000001 := by
  rw [single]
  refine ⟨sum_le_sum (fun i hi => (l.logComparison i hi n hn).1),?_⟩
  apply le_trans (sum_le_sum (fun i hi => (l.logComparison i hi n hn).2))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add_right
  rcases b.labels.card.eq_zero_or_pos with h|h
  · norm_num [h]
  · have hp : (0:ℝ) < b.labels.card := by exact_mod_cast h
    field_simp
    exact le_rfl

theorem prime (l : Local b d) (rateLow : 35 ≤ rate b d) :
    0.99999 * rate b d ≤ ∑ n ∈ b.nodes, short b n * total b n := by
  have h (n : ℕ) (hn : n ∈ b.nodes) :
      short b n * (∑ j ∈ b.labels, l.logHit j n) ≤
      short b n * total b n + short b n * 0.000001 := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (totalError l hn).2 (mul_nonneg b.wp (sq_nonneg _))
  have m := sum_le_sum h
  rw [sum_add_distrib,← sum_mul] at m
  have p := sum_le_sum fun i hi => (l.single i hi).1
  rw [sum_comm (s := b.labels),sum_const,nsmul_eq_mul] at p
  simp_rw [← mul_sum] at p
  unfold rate at *
  linarith only [rateLow,m,p,l.mass]

theorem transfer (w p q a c : ℝ) (wp : 0 ≤ w) (l : a ≤ c) (h : c ≤ a+0.000001) :
    w*p*q*c ≤ w*p*q*a + 0.0000005*(w*p^2+w*q^2) := by
  have hz : 0 ≤ w*(c-a)*(p-q)^2 :=
    mul_nonneg (mul_nonneg wp (sub_nonneg.mpr l)) (sq_nonneg _)
  have t := mul_le_mul_of_nonneg_left (show c-a ≤ 0.000001 by linarith)
    (mul_nonneg wp (add_nonneg (sq_nonneg p) (sq_nonneg q)))
  linear_combination hz/2+t/2

theorem markLong (l : Local b d) (rateLow : 35 ≤ rate b d) (rateHigh : rate b d ≤ 36) :
    0.47399 * rate b d - 0.00001 * rate b d ^ 2 ≤
      ∑ n ∈ b.nodes, b.w * b.P n * long b n * total b n := by
  have c := sum_le_sum (s := b.nodes) fun n hn =>
    transfer b.w (b.P n) (long b n) _ _ b.wp (totalError l hn).1 (totalError l hn).2
  rw [sum_add_distrib,← mul_sum,sum_add_distrib] at c
  have g := (markWeighted l).trans c
  have h := pow_le_pow_left₀ (show 0 ≤ rate b d by linarith) rateHigh 2
  have u := l.mass
  unfold short at u
  linarith only [g,h,rateLow,rateHigh,longCost l,u]

#print axioms countCard
#print axioms single
#print axioms diagonal
#print axioms squared
#print axioms poolHit
#print axioms poolCross
#print axioms poolLong
#print axioms poolMixed
#print axioms collect
#print axioms longCost
#print axioms markWeighted
#print axioms sameGroup
#print axioms second
#print axioms cross
#print axioms totalError
#print axioms prime
#print axioms transfer
#print axioms markLong
end Gap287.G41.Moment
