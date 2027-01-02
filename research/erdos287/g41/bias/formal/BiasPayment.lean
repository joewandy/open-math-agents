import BiasQuartic

/-! From the quartic average to paid mass. The cells are point/group pairs
with the original point weight in each cell. No joint law of the labels
is assumed. The scores include the primes and are clipped only in W. -/
noncomputable section
namespace Gap287.G41.Bias

open Finset
open scoped Classical

structure Groups (ι α : Type*) where
  cells : Finset ι
  labels : ι → Finset α
  weight : ι → ℝ
  hit : ι → α → Prop
  score : ι → α → ℝ
  wp : ∀ i ∈ cells, 0 ≤ weight i
  pay : ∀ i ∈ cells, ∀ a ∈ labels i, hit i a → 1/3 ≤ score i a

namespace Groups
variable {ι α : Type*} (b : Groups ι α)

def weighted (z : ι → ℝ) := ∑ i ∈ b.cells, b.weight i * z i
def C (i : ι) := ((b.labels i).filter (b.hit i)).card
def U (i : ι) : ℝ := if b.C i = 0 then 0 else 1
def Y (i : ι) := ∑ a ∈ b.labels i, b.score i a
def negative (i : ι) := ∑ a ∈ b.labels i, max (-b.score i a) 0
def clipped (i : ι) :=
  ∑ a ∈ b.labels i, if b.hit i a then 0 else min (b.score i a) 1

def H := b.weighted (fun i => (b.C i : ℝ))
def O := b.weighted b.U
def N := b.weighted b.negative
def mass := (∑ i ∈ b.cells, b.weight i) / 11
def scale := b.H / 11
def W (i : ι) := b.clipped i / b.scale - 0.665720
def mean := b.weighted b.Y / b.H
def excess := b.weighted (fun i => b.U i * (b.Y i - b.scale)) / b.H
def cost :=
  ∑ i ∈ b.cells, b.weight i / 11 * (Q (((b.C i : ℝ)-3)/3) (b.W i) - 1)

/-- Each hit is charged one third. On an occupied cell the charge is
covered by the total score plus the negative parts of the label scores. -/
theorem charge {i : ι} (hi : i ∈ b.cells) :
    (b.C i : ℝ) / 3 ≤ b.U i * b.Y i + b.negative i := by
  by_cases z : b.C i = 0
  · rw [U, if_pos z, z, Nat.cast_zero, zero_div, zero_mul, zero_add]
    exact sum_nonneg fun a _ => le_max_right _ _
  have cnt : (b.C i : ℝ) = ∑ a ∈ b.labels i, if b.hit i a then (1:ℝ) else 0 := by
    simp [C]
  rw [U, if_neg z, one_mul, cnt, div_eq_mul_inv, sum_mul, Y, negative, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  by_cases p : b.hit i a
  · rw [if_pos p, ← div_eq_mul_inv]
    exact (b.pay i hi a ha p).trans (le_add_of_nonneg_right (le_max_right _ _))
  rw [if_neg p, zero_mul]
  linarith only [le_max_left (-b.score i a) (0:ℝ)]

/-- The estimate for the original occupied score. -/
theorem accounting (pos : 0 < b.H) :
    1/3 ≤ b.O / 11 + b.excess + b.N / b.H := by
  let z := fun i => b.U i * (b.Y i - b.scale)
  have paid : b.H / 3 ≤ b.O * b.scale + b.weighted z + b.N := by
    unfold H O N weighted
    rw [div_eq_mul_inv, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    calc
      _ = b.weight i * ((b.C i : ℝ) / 3) := by ring
      _ ≤ b.weight i * (b.U i * b.Y i + b.negative i) :=
        mul_le_mul_of_nonneg_left (b.charge hi) (b.wp i hi)
      _ = _ := by unfold z; ring
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    _ = b.H / 3 := by ring
    _ ≤ _ := paid
    _ = _ := by
      rw [excess, mul_add, mul_add, mul_div_cancel₀ _ pos.ne', mul_div_cancel₀ _ pos.ne']
      unfold z scale
      ring

/-- Dividing each point weight by eleven and each score by H/11 exactly
recovers division of the original weighted numerator by H. -/
theorem normalize (z : ι → ℝ) :
    (∑ i ∈ b.cells, b.weight i / 11 * (z i / b.scale)) = b.weighted z / b.H := by
  conv_rhs => rw [weighted, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [scale, div_div_eq_mul_div]
  ring

theorem theta_eq (pos : 0 < b.H) :
    theta b.cells (fun i => b.weight i / 11) b.Y b.C b.scale = b.excess := by
  rw [excess, ← normalize, theta]
  refine sum_congr rfl fun i _ => ?_
  by_cases z : b.C i = 0
  · rw [if_neg (by omega : ¬0 < b.C i), U, if_pos z, zero_mul, zero_div]
  have sp : 0 < b.scale := div_pos pos (by norm_num)
  rw [if_pos (Nat.pos_of_ne_zero z), U, if_neg z, one_mul, sub_div, div_self sp.ne']

theorem clip_le (pos : 0 < b.H) {i : ι} (hi : i ∈ b.cells) :
    b.W i + 0.665720 ≤ b.Y i / b.scale := by
  rw [W, sub_add_cancel]
  apply div_le_div_of_nonneg_right _ (div_nonneg pos.le (by norm_num))
  refine sum_le_sum fun a ha => ?_
  by_cases hit : b.hit i a
  · rw [if_pos hit]
    exact le_trans (by norm_num) (b.pay i hi a ha hit)
  rw [if_neg hit]
  exact min_le_left _ _

theorem excess_le (pos : 0 < b.H) (mu : b.mean ≤ 0.999132) (q : b.cost ≤ -0.957132) :
    b.excess ≤ 0.042 := by
  rw [← b.theta_eq pos]
  apply theta_bound b.cells (fun i => b.weight i / 11) b.Y b.W b.C b.scale _ _ _ q
  · exact fun i hi => div_nonneg (b.wp i hi) (by norm_num)
  · exact fun i hi _ => b.clip_le pos hi
  · rw [b.normalize]
    exact mu

theorem occupancy (pos : 0 < b.H) (mu : b.mean ≤ 0.999132) (q : b.cost ≤ -0.957132)
    (debt : b.N / b.H ≤ 0.0165) :
    11 * (1/3 - 0.042 - 0.0165) ≤ b.O := by
  linarith only [b.accounting pos, b.excess_le pos mu q, debt]

/-- The upper prime rate is needed for the fraction of H. -/
theorem payment (occ : 11 * (1/3 - 0.042 - 0.0165) ≤ b.O) (top : b.H / 11 ≤ 3.194) :
    0.086 * b.H < b.O := by
  linarith only [occ, top]

/-- The strict surplus uses no bound on H beyond positivity. -/
theorem surplus (occ : 11 * (1/3 - 0.042 - 0.0165) ≤ b.O) (cap : b.mass ≤ 1.00001) :
    3 * b.mass < b.O := by
  linarith only [occ, cap]

#print axioms accounting
#print axioms theta_eq
#print axioms excess_le
#print axioms occupancy
#print axioms payment
#print axioms surplus

end Groups
end Gap287.G41.Bias
