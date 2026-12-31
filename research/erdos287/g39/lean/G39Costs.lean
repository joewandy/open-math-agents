import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Gap287.G39
set_option maxHeartbeats 3600000

/-- The quotient uses one class at the auxiliary modulus. The determinant bound
    permits all the actual smooth-factor lengths of the two investigations. -/
theorem smooth (q r s m : ℝ)
    (_q0 : 0 ≤ q) (q1 : q ≤ 0.019)
    (x0 : 0.5-0.00000000005 ≤ q+r+s) (x1 : r+s ≤ 0.591)
    (m0 : 0.465 ≤ m) (m1 : m ≤ q+r+s+0.000001)
    (r1 : r ≤ 0.185) (s1 : s ≤ 0.406) :
    let H := q+r+s-m
    let P := 2*r+s+m-1
    let L := q+2*r
    let T := r+H
    let outer := 2*q+s+1-m
    let pay := outer + 2*(m-q-r-s)-2+r+H
    let diag := outer + 2*(m-q-r-s)-2+q+r+H+s+1-m
    pay = q-1 ∧ diag = 2*q+s-m ∧ diag < -0.020 ∧ H-r < -0.03 ∧
    P > 0.01 ∧ P < L-0.002 ∧ T < L-0.01 ∧
    s+2*r+q/2-(P+T)/2 > 0.1 ∧
    2*pay+s+(1-m)+2*q+4*r < -0.0001 ∧
    2*pay+2*s+(1-m)+q+3*r < -0.0001 ∧
    2*pay+2*(1-m)+T+q < -0.0001 := by
  dsimp only
  repeat' apply And.intro
  all_goals linarith

/-- The same shared short and long variables occur twice. Pay every q on the diagonal. -/
theorem shared (q n s d f : ℝ)
    (q1 : q ≤ 0.019) (n1 : n ≤ 1/3)
    (sd : s+q ≤ n-0.000001) (d1 : d ≤ 0.270001)
    (x0 : 0.5-0.00000000005 ≤ q+s+d+f)
    (beta : d+f+n-q ≤ 0.540007) (last : f+n-q ≤ 0.380007)
    (_live : -0.000001 ≤ 2*(d+f)+q+s+n-1) :
    let M := 1-n
    let R := d+f
    let S := q+s
    let K := n-S
    let H := 2*R+S-M
    let B := M+2*n-S
    let P := q+2*n+f+R+2*(M-2*R-S)-2*B
    let diag := P+q+K+2*n+R+f+d+H
    let pay := P+K/2+d+H
    let T := K+d+H
    let C := n+R
    let D := n+f
    P = q-d-2*R-2*n ∧ diag = 2*(n-q+R)-d+4*q-1 ∧
    diag < -0.003 ∧ R+S-M < -0.05 ∧ H-d < -0.037 ∧
    d > 0.037 ∧ T < 2*d-0.01 ∧ C+d-(d+T)/2 > 0.10 ∧
    2*pay+C+D+4*d < -0.00019 ∧
    2*pay+2*C+D+2*d < -0.00019 ∧
    2*pay+2*D+T+2*d < -0.00019 := by
  dsimp only
  repeat' apply And.intro
  all_goals linarith

/-- Transfer into the third window of the earlier real packing certificate. -/
theorem rescaleWindow (nu q : ℝ) (lo : 14/68-0.00001 ≤ nu) (hi : nu ≤ 15/68+0.00001)
    (q0 : 0 ≤ q) (q1 : q ≤ 0.019) :
    let W := (nu-q-0.000002)*1400/1399
    0.187 ≤ W ∧ W ≤ 0.241 ∧ (0.5596:ℝ)*1400/1399 = 0.560 := by
  dsimp only
  constructor
  · linarith
  constructor
  · linarith
  · norm_num

/-- The return map includes one enlargement, the short divisor and both aggregate costs. -/
theorem rescaleBack (W s d f : ℝ)
    (a : s ≤ W*1399/1400+0.000001) (b : d ≤ 0.255668*1399/1400+0.000001)
    (c : f ≤ (0.3636-W)*1399/1400+0.000005)
    (g : d+f ≤ (0.560-W)*1399/1400+0.000005) :
    let w := W*1399/1400+0.000002
    let beta := w+d+f
    s ≤ w-0.000001 ∧ d ≤ 0.255668 ∧ s+d+f ≤ 0.591 ∧ beta ≤ 0.59031 ∧
    2*beta-d ≤ 0.92362 ∧ 2*beta+3*d ≤ 1.92362 ∧
    (624*beta+551*d)/256 ≤ 1.91531 := by
  dsimp only
  repeat' apply And.intro
  all_goals linarith

#print axioms smooth
#print axioms shared
#print axioms rescaleWindow
#print axioms rescaleBack
end Gap287.G39
