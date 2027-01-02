import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A finite upper bound from the proxy moments. All expectations use
the same nonnegative weights and the same observed prime counts. -/
noncomputable section
namespace Gap287.G41.Proxy
open Finset

def U (c : ℕ) : ℝ := if 0 < c then 1 else 0
def V (c : ℕ) : ℝ := 1 - U c

theorem empty_count (c : ℕ) : V c * (c : ℝ) = 0 := by
  by_cases z : c = 0
  · simp [z]
  simp [V, U, Nat.pos_of_ne_zero z]

theorem empty_bound (c : ℕ) (g : ℝ) :
    V c * (1-g) ≤ max (1-g-0.0135*c) 0 := by
  have eq : V c * (1-g) = V c * (1-g-0.0135*c) := by
    rw [mul_sub (V c) (1-g), mul_left_comm (V c) 0.0135, empty_count, mul_zero, sub_zero]
  rw [eq, V, U]
  split
  · rw [sub_self, zero_mul]; exact le_max_right _ _
  rw [sub_zero, one_mul]; exact le_max_left _ _

/-- A rational quadratic majorant for the positive part, tangent at ±0.35. -/
theorem majorant (x : ℝ) :
    max x 0 ≤ x/2 + 5*(x^2 + 0.35^2)/7 := by
  apply max_le
  · linarith only [sq_nonneg (x-0.35)]
  linarith only [sq_nonneg (x+0.35)]

/-- A and G are the actual and proxy sums divided by t. The weight
on a point/group pair includes the factor 1/11. -/
structure Sample (ι : Type*) where
  cells : Finset ι
  weight : ι → ℝ
  C : ι → ℕ
  A : ι → ℝ
  G : ι → ℝ
  wp : ∀ i ∈ cells, 0 ≤ weight i

namespace Sample
variable {ι : Type*} (b : Sample ι)

def E (f : ι → ℝ) := ∑ i ∈ b.cells, b.weight i * f i
def m := b.E (fun _ => 1)
def t := b.E (fun i => (b.C i : ℝ))
def theta := b.E (fun i => U (b.C i) * (b.A i - 1))
def deficit := b.E (fun i => V (b.C i) * (1-b.A i))
def over := b.E (fun i => V (b.C i) * (b.G i-b.A i))
def X (i : ι) := 1 - b.G i - 0.0135*b.C i
def second := b.E (fun i => b.X i ^ 2)

theorem identity : b.theta = b.E b.A - b.m + b.deficit := by
  unfold theta m deficit E
  rw [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold V; ring

theorem deficit_bound :
    b.deficit ≤ b.over + (b.m - b.E b.G - 0.0135*b.t)/2 +
      5*(b.second + 0.35^2*b.m)/7 := by
  calc
    _ ≤ b.E (fun i => V (b.C i) * (b.G i-b.A i) + b.X i/2 +
        5*(b.X i^2 + 0.35^2)/7) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (b.wp i hi)
      have h : V (b.C i) * (1-b.G i) ≤ max (b.X i) 0 := empty_bound _ _
      linarith only [h.trans (majorant (b.X i))]
    _ = _ := by
      simp only [over, m, t, second, E, div_eq_mul_inv, mul_sum, sum_mul,
        ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold X; ring

theorem expansion :
    b.second = b.m - 2*b.E b.G + b.E (fun i => b.G i ^ 2) +
      2*0.0135*(b.E (fun i => b.C i * b.G i) - b.t) +
      0.0135^2*b.E (fun i => (b.C i : ℝ)^2) := by
  simp only [second, m, t, E, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold X; ring

variable (mu : b.E b.A ≤ 0.999132) (pay : b.over ≤ 0.10659)
    (mean : 0.96752 ≤ b.E b.G) (low : 3.187 ≤ b.t)
    (gg : b.E (fun i => b.G i ^ 2) ≤ 0.24136/3.187 + 0.960252856562)
    (cg : b.E (fun i => b.C i * b.G i) ≤ 0.295208 + b.t*1.058761175118)
    (cc : b.E (fun i => (b.C i : ℝ)^2) ≤ 14.475*b.t)

include mean gg cg cc in
theorem second_bound (mass : b.m ≤ 1.00001) (high : b.t ≤ 3.194) :
    b.second ≤ 0.122419574317 := by
  linarith only [b.expansion, mass, mean, high, gg, cg, cc]

include mu pay mean low

theorem from_second (mass : 0.99999 ≤ b.m) (moment : b.second ≤ 0.122419574317) :
    b.theta ≤ 0.275397 := by
  linarith only [b.identity, b.deficit_bound, mu, pay, mean, low, mass, moment]

theorem upper (mass : 0.99999 ≤ b.m) (moment : b.second ≤ 0.122419574316) :
    b.theta ≤ 0.275409 := by
  exact (b.from_second mu pay mean low mass (moment.trans (by norm_num))).trans (by norm_num)

include gg cg cc in
/-- Combining the expansion before bounding m and t uses each variable
only once. The coefficients have signs + for m and − for t. -/
theorem from_components (mass : b.m ≤ 1.00001) : b.theta ≤ 0.275368 := by
  linarith only [b.identity, b.deficit_bound, b.expansion, mu, pay, mean, low, mass, gg, cg, cc]

#check second_bound
#check from_second
#check upper
#check from_components
#print axioms empty_count
#print axioms empty_bound
#print axioms majorant
#print axioms identity
#print axioms deficit_bound
#print axioms expansion
#print axioms second_bound
#print axioms from_second
#print axioms upper
#print axioms from_components

end Sample
end Gap287.G41.Proxy
