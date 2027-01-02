import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform bound on the deletion residual and a comparison on the
original weighted groups. No probability normalization is used. -/
noncomputable section
namespace Gap287.G41.Deletion
open Finset
set_option maxHeartbeats 2000000

private def num (y : ℝ) := 0.0394*y^2 + 0.1495*y + 0.5387

def h (c : ℕ) := num (c + 1.4) / ((c : ℝ) + 1.4)^3
def k (t : ℝ) (c : ℕ) := (c : ℝ)*h (c-1) - t*h c
def U (c : ℕ) : ℝ := if 0 < c then 1 else 0
def r (t : ℝ) (c : ℕ) := U c - k t c

theorem h_eq (c : ℕ) :
    h c = 0.0394/((c : ℝ)+1.4) + 0.1495/((c : ℝ)+1.4)^2 + 0.5387/((c : ℝ)+1.4)^3 := by
  unfold h num
  norm_num
  field_simp

private def tail (t x : ℝ) :=
  1 - ((x+4)*(num (x+4.4)/(x+4.4)^3) - t*(num (x+5.4)/(x+5.4)^3))

private theorem clear_tail (x t z : ℝ) (hx : 0 ≤ x) :
    ((x+4.4)^3 * (x+5.4)^3) * (tail t x - z) =
    (1-z)*(x+4.4)^3*(x+5.4)^3 -
      (x+4)*num (x+4.4)*(x+5.4)^3 + t*num (x+5.4)*(x+4.4)^3 := by
  unfold tail
  norm_num
  field_simp
  ring

/-- In ordinary powers the lower polynomial still has negative coefficients
at a shift by two. Both have nonnegative coefficients at a shift by four. -/
private theorem tail_bounds (x : ℝ) (hx : 0 ≤ x) :
    0.9584 ≤ tail 3.187 x ∧ tail 3.194 x ≤ 0.9606 := by
  have pos : 0 < (x+4.4)^3 * (x+5.4)^3 := by norm_num; positivity
  constructor
  · rw [← sub_nonneg, ← mul_le_mul_iff_right₀ pos, mul_zero, clear_tail _ _ _ hx]
    calc
      0 ≤ 2443875161/1953125000 + (53497927/31250000)*x +
          (18564601/7812500)*x^2 + (19675103/12500000)*x^3 +
          (4583637/10000000)*x^4 + (282539/5000000)*x^5 + (11/5000)*x^6 := by positivity
      _ = _ := by unfold num; norm_num; ring
  rw [← sub_nonpos, ← mul_le_mul_iff_right₀ pos, mul_zero, clear_tail _ _ _ hx]
  calc
    _ = -(13071564467/488281250 + (1045161019/31250000)*x +
          (124394413/7812500)*x^2 + (21772457/6250000)*x^3 +
          (1623253/5000000)*x^4 + (19741/2500000)*x^5) := by unfold num; norm_num; ring
    _ ≤ 0 := neg_nonpos.mpr (by positivity)

private theorem endpoints (c : ℕ) : 0.9584 ≤ r 3.187 c ∧ r 3.194 c ≤ 0.9606 := by
  match c with
  | 0 | 1 | 2 | 3 => norm_num [r, U, k, h, num]
  | n+4 =>
    have eq (t : ℝ) : r t (n+4) = tail t n := by
      have a : ((n+4-1 : ℕ) : ℝ) + 1.4 = n + 4.4 := by
        rw [show n+4-1 = n+3 by omega]
        norm_num
        ring
      have b : ((n+4 : ℕ) : ℝ) + 1.4 = n + 5.4 := by norm_num; ring
      rw [r, U, if_pos (by omega : 0 < n+4), k, h, h, a, b, Nat.cast_add, Nat.cast_ofNat]
      rfl
    rw [eq, eq]
    exact tail_bounds _ (Nat.cast_nonneg n)

theorem residual {t : ℝ} (lo : 3.187 ≤ t) (hi : t ≤ 3.194) (c : ℕ) :
    0.9584 ≤ r t c ∧ r t c ≤ 0.9606 := by
  have hp : 0 ≤ h c := by unfold h num; norm_num; positivity
  have mono {u v : ℝ} (le : u ≤ v) : r u c ≤ r v c :=
    sub_le_sub_left (sub_le_sub_left (mul_le_mul_of_nonneg_right le hp) _) _
  exact ⟨(endpoints c).1.trans (mono lo), (mono hi).trans (endpoints c).2⟩

private theorem product_bounds {a : ℝ} (ha : 0.9584 ≤ a ∧ a ≤ 0.9606) (z : ℝ) :
    0.9584*z + (0.9584-0.9606)*max (-z) 0 + (-0.9606) ≤ a*(z-1) ∧
    a*(z-1) ≤ 0.9606*z + (0.9606-0.9584)*max (-z) 0 + (-0.9584) := by
  have p : 0 ≤ z + max (-z) 0 := by linarith only [le_max_left (-z) (0:ℝ)]
  have n := le_max_right (-z) (0:ℝ)
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ha.1 p, mul_le_mul_of_nonneg_right ha.2 n, ha.2]
  linarith only [mul_le_mul_of_nonneg_right ha.2 p, mul_le_mul_of_nonneg_right ha.1 n, ha.1]

/-- At a point/group pair the weight includes division by eleven.
Z is the composite score divided by the observed weighted prime count. -/
structure Sample (ι : Type*) where
  cells : Finset ι
  weight : ι → ℝ
  C : ι → ℕ
  Z : ι → ℝ
  wp : ∀ i ∈ cells, 0 ≤ weight i

namespace Sample
variable {ι : Type*} (b : Sample ι)

def E (f : ι → ℝ) := ∑ i ∈ b.cells, b.weight i * f i
def m := b.E (fun _ => 1)
def t := b.E (fun i => (b.C i : ℝ))
def neg := b.E (fun i => max (-b.Z i) 0)
def theta := b.E (fun i => U (b.C i) * ((b.C i : ℝ)/(3*b.t) + b.Z i - 1))
def D := b.E (fun i => k b.t (b.C i) * (b.Z i - 1))
def correction := b.E (fun i => r b.t (b.C i) * (b.Z i - 1))

private theorem affine (a d e : ℝ) :
    b.E (fun i => a*b.Z i + d*max (-b.Z i) 0 + e) =
    a*b.E b.Z + d*b.neg + e*b.m := by
  unfold neg m E
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem identity (pos : 0 < b.t) : b.theta - b.D = 1/3 + b.correction := by
  have cell (c : ℕ) (z : ℝ) :
      U c * ((c:ℝ)/(3*b.t)+z-1) - k b.t c * (z-1) =
      (c:ℝ)/(3*b.t) + r b.t c * (z-1) := by
    unfold r U
    by_cases p : 0 < c
    · rw [if_pos p]
      ring
    rw [if_neg p, show c = 0 by omega, Nat.cast_zero]
    ring
  unfold theta D E
  rw [← sum_sub_distrib]
  calc
    _ = b.t * (3*b.t)⁻¹ + b.correction := by
      change _ = (∑ i ∈ b.cells, b.weight i * (b.C i:ℝ)) * _ + _
      rw [correction, E, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sub, cell]
      ring
    _ = _ := by congr 1; field_simp

variable (lo : 3.187 ≤ b.t) (hi : b.t ≤ 3.194) (n : b.neg ≤ 0.016108)
include lo hi n

theorem upper (mass : 0.99999 ≤ b.m) (mean : b.E b.Z ≤ 0.999132 - 1/3) :
    b.theta ≤ 0.01455 + b.D := by
  have h : b.correction ≤
      b.E (fun i => 0.9606*b.Z i + (0.9606-0.9584)*max (-b.Z i) 0 + (-0.9584)) :=
    sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left
      (product_bounds (residual lo hi (b.C i)) (b.Z i)).2 (b.wp i hi')
  rw [affine] at h
  have pos : 0 < b.t := lt_of_lt_of_le (by norm_num) lo
  linarith only [b.identity pos, h, n, mass, mean]

theorem lower (mass : b.m ≤ 1.00001) (mean : 0.999131 - 1/3 ≤ b.E b.Z) :
    0.01078 + b.D ≤ b.theta := by
  have h : b.E (fun i => 0.9584*b.Z i + (0.9584-0.9606)*max (-b.Z i) 0 + (-0.9606)) ≤
      b.correction :=
    sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left
      (product_bounds (residual lo hi (b.C i)) (b.Z i)).1 (b.wp i hi')
  rw [affine] at h
  have pos : 0 < b.t := lt_of_lt_of_le (by norm_num) lo
  linarith only [b.identity pos, h, n, mass, mean]

theorem sufficient (mass : 0.99999 ≤ b.m) (mean : b.E b.Z ≤ 0.999132 - 1/3)
    (d : b.D ≤ 0.02745) : b.theta ≤ 0.042 := by
  linarith only [b.upper lo hi n mass mean, d]

end Sample

#print axioms h_eq
#print axioms residual
#print axioms Sample.identity
#print axioms Sample.upper
#print axioms Sample.lower
#print axioms Sample.sufficient
end Gap287.G41.Deletion
