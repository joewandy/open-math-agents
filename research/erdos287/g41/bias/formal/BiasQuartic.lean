import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A pointwise quartic bound with a lift of exactly 10⁻⁶(1+x⁴).
The count is a natural number and the other variable can be any real. -/
noncomputable section
namespace Gap287.G41.Bias

set_option maxHeartbeats 2000000

private def quartic (a b c d e w : ℝ) : ℝ :=
  a*w^4 + b*w^3 + c*w^2 + d*w + e

/-- Complete two squares after clearing their positive denominators. -/
private theorem gram (a b c d e w h : ℝ)
    (ha : 0 < a)
    (hu : 0 < 4*a*(c-2*h) - b^2)
    (hd : (4*a*d-4*b*h)^2 ≤ 4*(4*a*(c-2*h) - b^2)*(4*a*e-4*h^2)) :
    0 ≤ quartic a b c d e w := by
  let u := 4*a*(c-2*h) - b^2
  let v := 4*a*d - 4*b*h
  let z := 4*a*e - 4*h^2
  have up : 0 < u := hu
  have det : v^2 ≤ 4*u*z := hd
  have rem : 0 ≤ u*w^2 + v*w + z := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4*u by positivity)).mp
    rw [mul_zero]
    calc
      0 ≤ (2*u*w+v)^2 + (4*u*z-v^2) := add_nonneg (sq_nonneg _) (sub_nonneg.mpr det)
      _ = 4*u*(u*w^2+v*w+z) := by ring
  apply (mul_le_mul_iff_right₀ (show 0 < 4*a by positivity)).mp
  rw [mul_zero]
  calc
    0 ≤ (2*a*w^2+b*w+2*h)^2 + (u*w^2+v*w+z) := add_nonneg (sq_nonneg _) rem
    _ = 4*a*quartic a b c d e w := by unfold quartic u v z; ring

/-- Integer coefficients for 10⁹ Q. A monomial of total degree 3, 2, 1 or 0
is multiplied by u, v, r or s respectively. The parameter k subtracts
10⁹ k (1 − 0.665720 − w). The 1000 term implements the lift. -/
private def raw (x u v r s k w : ℝ) :=
  quartic 92964107
    (87131994*u - 235638958*x)
    (23802204*v - 142154824*u*x + 200493196*x^2)
    (1586680*r + 158583642*v*x - 469037829*u*x^2 + 290630933*x^3 + 1000000000*k)
    (30827*s - 7370568*r*x + 101601978*v*x^2 - 161736396*u*x^3 + 68876029*x^4 +
     1000*(s+x^4) - 334280000*k) w

def Q (x w : ℝ) : ℝ := raw x 1 1 1 1 0 w / 1000000000

/-- Explicit expansion with the lift separated from the fifteen coefficients. -/
theorem Q_eq (x w : ℝ) :
    Q x w =
    (30827 - 7370568*x + 101601978*x^2 - 161736396*x^3 + 68876029*x^4 +
     (1586680 + 158583642*x - 469037829*x^2 + 290630933*x^3)*w +
     (23802204 - 142154824*x + 200493196*x^2)*w^2 +
     (87131994 - 235638958*x)*w^3 + 92964107*w^4) / 1000000000 +
     (1+x^4)/1000000 := by
  unfold Q raw quartic
  ring

private theorem empty (w : ℝ) : 1 - 0.665720 - w ≤ Q (-1) w := by
  have h : 0 ≤ raw (-1) 1 1 1 1 1 w := by
    unfold raw
    apply gram (h := 0.02040468252572 * 1000000000) <;> norm_num
  rw [Q, le_div_iff₀ (by norm_num : (0:ℝ) < 1000000000), ← sub_nonneg]
  calc
    0 ≤ raw (-1) 1 1 1 1 1 w := h
    _ = _ := by
      unfold raw quartic
      norm_num
      ring

private theorem small (c : ℕ) (pos : 0 < c) (lt : c < 10) (w : ℝ) :
    0 ≤ raw (((c:ℝ)-3)/3) 1 1 1 1 0 w := by
  have cases : c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 := by omega
  unfold raw
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply gram (h := -0.07839911094221 * 1000000000) <;> norm_num
  · apply gram (h := -0.03399729275899 * 1000000000) <;> norm_num
  · apply gram (h :=  0.00168608413609 * 1000000000) <;> norm_num
  · apply gram (h := -0.01051722828030 * 1000000000) <;> norm_num
  · apply gram (h := -0.00727648513146 * 1000000000) <;> norm_num
  · apply gram (h :=  0.01140236446444 * 1000000000) <;> norm_num
  · apply gram (h := -0.01779317529479 * 1000000000) <;> norm_num
  · apply gram (h := -0.05571300014212 * 1000000000) <;> norm_num
  · apply gram (h := -0.10701399347949 * 1000000000) <;> norm_num

/- For x ≥ 7/3 use the Bernstein basis at (7/3)/x, multiplied by x⁴.
The five coefficients are quartics in y = w/x. -/
private def t : ℝ := 3/7
private def h0 (y : ℝ) := raw 1 0 0 0 0 0 y
private def h1 (y : ℝ) := raw 1 (t/4) 0 0 0 0 y
private def h2 (y : ℝ) := raw 1 (t/2) (t^2/6) 0 0 0 y
private def h3 (y : ℝ) := raw 1 (3*t/4) (t^2/2) (t^3/4) 0 0 y
private def h4 (y : ℝ) := raw 1 t (t^2) (t^3) (t^4) 0 y

private theorem bernstein (x y : ℝ) :
    raw x 1 1 1 1 0 (x*y) =
      (x-7/3)^4 * h0 y +
      4 * (7/3) * (x-7/3)^3 * h1 y +
      6 * (7/3)^2 * (x-7/3)^2 * h2 y +
      4 * (7/3)^3 * (x-7/3) * h3 y +
      (7/3)^4 * h4 y := by
  unfold h0 h1 h2 h3 h4 t raw quartic
  ring

private theorem large (x : ℝ) (hx : 7/3 ≤ x) (w : ℝ) :
    0 ≤ raw x 1 1 1 1 0 w := by
  let y := w/x
  have eq : w = x*y := (mul_div_cancel₀ w (show x ≠ 0 by linarith only [hx])).symm
  have p0 : 0 ≤ h0 y := by
    unfold h0 raw
    apply gram (h := -0.06123096316151 * 1000000000) <;> norm_num
  have p1 : 0 ≤ h1 y := by
    unfold h1 t raw
    apply gram (h := -0.05328910873682 * 1000000000) <;> norm_num
  have p2 : 0 ≤ h2 y := by
    unfold h2 t raw
    apply gram (h := -0.04564841305959 * 1000000000) <;> norm_num
  have p3 : 0 ≤ h3 y := by
    unfold h3 t raw
    apply gram (h := -0.03837442477073 * 1000000000) <;> norm_num
  have p4 : 0 ≤ h4 y := by
    unfold h4 t raw
    apply gram (h := -0.03156629411204 * 1000000000) <;> norm_num
  have nonneg := sub_nonneg.mpr hx
  rw [eq, bernstein]
  positivity

theorem pointwise (c : ℕ) (w : ℝ) :
    (if c = 0 then 1 - 0.665720 - w else 0) ≤ Q (((c:ℝ)-3)/3) w := by
  by_cases h : c = 0
  · subst c
    rw [if_pos rfl, Nat.cast_zero, show ((0:ℝ)-3)/3 = -1 by norm_num]
    exact empty w
  rw [if_neg h, Q]
  apply div_nonneg _ (by norm_num)
  rcases lt_or_ge c 10 with lt|ge
  · exact small c (Nat.pos_of_ne_zero h) lt w
  have h10 : (10:ℝ) ≤ c := by exact_mod_cast ge
  exact large _ (by linarith only [h10]) w

/-- Finite weighted excess on occupied groups. In the G41 application the
index is a pair (argument, group), the weight includes division by eleven
and scale is H/11. The algebra already holds for any real scale. -/
def theta {ι : Type*} (s : Finset ι) (weight Y : ι → ℝ)
    (c : ι → ℕ) (scale : ℝ) :=
  ∑ i ∈ s, weight i * (if 0 < c i then Y i / scale - 1 else 0)

variable {ι : Type*} (s : Finset ι) (weight Y W : ι → ℝ) (c : ι → ℕ) (scale : ℝ)

/-- Comparison to the clipped total is needed only on empty groups. -/
theorem theta_le (wp : ∀ i ∈ s, 0 ≤ weight i)
    (clip : ∀ i ∈ s, c i = 0 → W i + 0.665720 ≤ Y i / scale) :
    theta s weight Y c scale ≤
      ∑ i ∈ s, weight i * (Y i / scale + Q (((c i:ℝ)-3)/3) (W i) - 1) := by
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (wp i hi)
  have bound := pointwise (c i) (W i)
  by_cases z : c i = 0
  · rw [if_pos z] at bound
    rw [if_neg (by omega : ¬ 0 < c i)]
    linarith only [bound, clip i hi z]
  rw [if_neg z] at bound
  rw [if_pos (Nat.pos_of_ne_zero z)]
  linarith only [bound]

theorem theta_bound (wp : ∀ i ∈ s, 0 ≤ weight i)
    (clip : ∀ i ∈ s, c i = 0 → W i + 0.665720 ≤ Y i / scale)
    (mu : (∑ i ∈ s, weight i * (Y i / scale)) ≤ 0.999132)
    (cost : (∑ i ∈ s, weight i * (Q (((c i:ℝ)-3)/3) (W i) - 1)) ≤ -0.957132) :
    theta s weight Y c scale ≤ 0.042 := by
  apply (theta_le s weight Y W c scale wp clip).trans
  simp only [add_sub_assoc, mul_add, Finset.sum_add_distrib]
  exact (add_le_add mu cost).trans (by norm_num)

#print axioms Q_eq
#print axioms pointwise
#print axioms theta_le
#print axioms theta_bound

end Gap287.G41.Bias
