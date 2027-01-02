import TightRate
import DirectTest

/-! Sharper implications using the actual harmonic range. All estimates
on the switched test are for one sample with the same center. -/
noncomputable section
namespace Gap287.G41.Direct
open Finset Moment Credit
open scoped Classical
set_option maxHeartbeats 3000000

/-- The signed contribution of all lengths 4 through 106. -/
def allB (b : Sample) (v a : ℝ) := B b v a + mixed b a (edge v)

structure SwitchBounds (b : Sample) (v a T : ℝ) : Prop where
  center : a ≤ 1.000001 * T / 11
  mean : mass b (Grouped.score v) ≤ 2.491 * T
  shortBound : mixed b a (small v) ≤ 0.000001 * primeMass b
  tailBound : mixed b a (many v) ≤ 5.221 * 0.0000245 * T^2 / 11

def EdgeBound (b : Sample) (v a T : ℝ) : Prop :=
  mixed b a (edge v) ≤ (3.221 * 0.04468 + 1.0002 * 0.00524) * T^2 / 11

structure Tight (b : Sample) (v a T : ℝ) : Prop extends SwitchBounds b v a T where
  low : 35.0834257 ≤ T
  high : T ≤ 35.0834264
  cap : (∑ n ∈ b.nodes, short b n) ≤ 1.00001
  hit : 0.99999 * T ≤ primeMass b

variable {b : Sample} {v a T : ℝ}

theorem tighter (p : Projection b T) (low : 35.0834257 ≤ T)
    (cap : (∑ n ∈ b.nodes, short b n) ≤ 1.00001) (hit : 0.99999 * T ≤ primeMass b)
    (j : J b < 11.851648 * primeMass b) : Separated b :=
  flexible p (by linarith only [low]) (by linarith only [low]) cap hit j

theorem projection_118516 (p : Projection b T) (low : 35.0834 ≤ T)
    (cap : (∑ n ∈ b.nodes, short b n) ≤ 1.00001) (hit : 0.99999 * T ≤ primeMass b)
    (j : J b < 11.8516 * primeMass b) : Separated b :=
  flexible p (by linarith only [low]) (by linarith only [low]) cap hit j

theorem full_budget (h : Tight b v a T) :
    J b + spare b v < 8.9452978 * primeMass b + allB b v a := by
  have nonneg : 0 ≤ mass b (Grouped.score v) := by
    refine sum_nonneg fun n _ => mul_nonneg (mul_nonneg b.wp (sq_nonneg _)) ?_
    exact sum_nonneg fun j _ => sum_nonneg fun i _ => Grouped.score_nn _ _
  have s : a * mass b (Grouped.score v) ≤ (1.000001 * 35.0834264 / 11) * (2.491 * T) :=
    mul_le_mul (h.center.trans (by linarith only [h.high])) h.mean nonneg (by norm_num)
  have sq := mul_le_mul_of_nonneg_left h.high (show 0 ≤ T by linarith only [h.low])
  unfold allB
  linarith only [expansion b v a, h.low, h.hit, s, h.shortBound, h.tailBound, sq]

theorem edge_budget (h : Tight b v a T) (e : EdgeBound b v a T) :
    mixed b a (edge v) < 0.4757212 * primeMass b := by
  have sq := mul_le_mul_of_nonneg_left h.high (show 0 ≤ T by linarith only [h.low])
  unfold EdgeBound at e
  linarith only [sq, h.low, h.hit, e]

theorem full_projected (h : Tight b v a T) (p : Projection b T)
    (m : allB b v a - spare b v ≤ 2.90635 * primeMass b) : Separated b :=
  tighter p h.low h.cap h.hit (by linarith only [full_budget h, h.low, h.hit, m])

theorem full_direct (h : Tight b v a T)
    (m : allB b v a - spare b v - D b 11 ≤ 2.767095 * primeMass b) : Separated b := by
  apply Credit.surplus b (hitShare_cap b)
  rw [hitShare_income, surplus_iff]
  linarith only [full_budget h, h.hit, h.low, h.cap, m]

theorem full_payment (h : Tight b v a T)
    (m : allB b v a - spare b v - D b 11 ≤ 2.702702 * primeMass b) : Wins b := by
  apply (wins_iff_eleven b).mpr
  linarith only [full_budget h, h.hit, h.low, m]

theorem edge_projected (h : Tight b v a T) (e : EdgeBound b v a T) (p : Projection b T)
    (m : B b v a - spare b v ≤ 2.43062 * primeMass b) : Separated b := by
  apply full_projected h p
  unfold allB
  linarith only [edge_budget h e, h.low, h.hit, m]

theorem edge_direct (h : Tight b v a T) (e : EdgeBound b v a T)
    (m : B b v a - spare b v - D b 11 ≤ 2.29137 * primeMass b) : Separated b := by
  apply full_direct h
  unfold allB
  linarith only [edge_budget h e, h.low, h.hit, m]

theorem edge_payment (h : Tight b v a T) (e : EdgeBound b v a T)
    (m : B b v a - spare b v - D b 11 ≤ 2.22698 * primeMass b) : Wins b := by
  apply full_payment h
  unfold allB
  linarith only [edge_budget h e, h.low, h.hit, m]

#print axioms tighter
#print axioms projection_118516
#print axioms full_budget
#print axioms edge_budget
#print axioms full_projected
#print axioms full_direct
#print axioms full_payment
#print axioms edge_projected
#print axioms edge_direct
#print axioms edge_payment
end Gap287.G41.Direct
