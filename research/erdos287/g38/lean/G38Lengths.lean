import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Gap287.G38
set_option maxHeartbeats 2200000

/-- The first kind of sum. The five length exponents are
    q, 2*r, r+q+x-m, s, 1-m. They are perturbed only after this check. -/
theorem firstLengths (q x r s m : ℝ)
    (_q0 : 0 ≤ q) (q1 : q ≤ 0.019)
    (x0 : 0.5-q-0.00000000005 ≤ x) (x1 : x ≤ 0.553006)
    (m0 : 0.465 ≤ m) (m1 : m ≤ q+x)
    (r1 : r ≤ 0.185) (s1 : s ≤ 0.406) (split : x = r+s) :
    let H := q+x-m
    let level := q+2*r
    let dual := 2*r+s+m-1
    let Y := s+2*r+q/2-(dual+(r+H))/2
    r > 0.074 ∧ s > 0.295 ∧ H ≥ 0 ∧
    r+H < level-0.05 ∧ dual > 0.02 ∧ dual < level-0.04 ∧
    Y > 0.27 ∧ s+2*r+q/2 < 2 ∧
    2*q+2*r+s < 1 ∧ q+H < r ∧ q+1-x < 2*m ∧
    (3*q+s-m)/2 < -0.0009 ∧
    5*q+4*r+s-1-m < -0.22 ∧
    4*q+3*r+2*s-1-m < -0.02 ∧
    5*q+2*r+s-3*m < -0.52 := by
  dsimp only
  repeat' apply And.intro
  all_goals linarith

/-- q is the exponent of the auxiliary modulus throughout, including the
    zero determinant. W is the first capacity. The tested input bounds
    include all dyadic enlargements and the short sieve divisor. -/
theorem secondLengths (q v W s d f : ℝ)
    (q0 : 0 ≤ q) (q1 : q ≤ 0.019) (v0 : 0.065 ≤ v) (v1 : v ≤ 1/3)
    (cap : W = v-q-0.000002) (_s0 : 0 ≤ s) (s1 : s ≤ W+0.000001)
    (_d0 : 0 ≤ d) (d1 : d ≤ 4*0.553/9+0.000001)
    (_f0 : 0 ≤ f) (f1 : f ≤ 2*0.553/3-W+0.000005)
    (joint : d+f ≤ 0.553-W+0.000005)
    (x0 : 0.5-q-0.00000000005 ≤ s+(d+f)) :
    let x := s+(d+f)
    let b := v-q+d+f
    let H := 2*(d+f)+s+q+v-1
    let t := v-q-s+d+H
    let c := v+d+f
    0 < W ∧ W ≤ 2*0.553/3 ∧ s ≤ v-q-0.000001 ∧
    x ≤ 0.553006 ∧ b ≤ 0.553007 ∧ x+q < 0.573 ∧
    H < 0.22 ∧ H-d < -0.038 ∧ t < 2*d-0.038 ∧
    c-d > 0.157 ∧ c+d-(d+t)/2 > 0.15 ∧ c+d < 2 ∧
    (H ≥ -0.0001 → d > 0.037) ∧
    2*b-d+4*q-1 < -0.0023 ∧
    2*q+1.5*d+(x+b)/2-1 < -0.04 ∧
    2.5*q+d/2+x/2+b-1 < -0.0001005 := by
  dsimp only
  repeat' apply And.intro
  all_goals intros
  all_goals linarith

/-- Insert the nonzero bound for a signed frequency window and the zero
    frequency term separately. Powers are expressed in logarithms. -/
theorem paidTerms (q v s d f : ℝ) :
    let x := s+(d+f)
    let b := v-q+d+f
    let H := 2*(d+f)+s+q+v-1
    let t := v-q-s+d+H
    let c := v+d+f
    let a := v+f
    let factor := q-d-2*(d+f)-2*v+(v-q-s)/2+d+H
    let ordinary := 2*q+1.5*d+(x+b)/2-1
    factor+(c+a+4*d)/2 = ordinary ∧
    factor+(2*c+a+2*d)/2 = 2.5*q+d/2+x/2+b-1 ∧
    factor+(2*a+t+2*d)/2 = ordinary+(t-3*d)/2 ∧
    2*q+v-q-s+H-d = 2*b-d+4*q-1 := by
  dsimp only
  repeat' apply And.intro
  all_goals linarith

#print axioms firstLengths
#print axioms secondLengths
#print axioms paidTerms
end Gap287.G38
