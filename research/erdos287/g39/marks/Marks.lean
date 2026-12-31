import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Gap287.Marks
set_option maxHeartbeats 4400000

/-- Include dyadic enlargement and the separate small divisor before testing costs. -/
theorem slots (q n b s d f : ℝ) (h : b ≤ 0.590267)
    (first : s ≤ n-q-0.000001)
    (m : d ≤ 0.342) (last : f ≤ 0.9236-b-(n-q-0.000002)+0.000005)
    (both : d+f ≤ b-(n-q-0.000002)+0.000005)
    (ordinary : 3*(d-0.000001)+2*b ≤ 1.9236)
    (av : 624*b+551*(d-0.000001) ≤ 256*1.9152875) :
    let beta := n-q+d+f
    s+d+f < 0.591 ∧ beta ≤ 0.59031 ∧ d ≤ 0.342 ∧
    2*beta-d ≤ 0.92362 ∧ 2*beta+3*d ≤ 1.92362 ∧
    624*beta+551*d ≤ 256*1.91531 := by
  dsimp only
  repeat' apply And.intro
  all_goals linarith

/-- No individual upper bound on f is required. The nonzero estimate
is the average over levels after completing in z. -/
theorem payments (q n s d f : ℝ)
    (_q0 : 0 ≤ q) (q1 : q ≤ 0.019) (n1 : n ≤ 1/3)
    (sd : s+q ≤ n-0.000001)
    (x0 : 0.5-0.00000000005 ≤ q+s+d+f)
    (b1 : n-q+d+f ≤ 0.59031)
    (a : 2*(n-q+d+f)-d ≤ 0.92362)
    (b : 2*(n-q+d+f)+3*d ≤ 1.92362)
    (e : 624*(n-q+d+f)+551*d ≤ 256*1.91531)
    (_live : -0.000001 ≤ 2*(d+f)+q+s+n-1) :
    let M := 1-n
    let R := d+f
    let S := q+s
    let K := n-S
    let H := 2*R+S-M
    let B := M+2*n-S
    let pref := q+2*n+f+R+2*(M-2*R-S)-2*B
    let diag := pref+q+K+2*n+R+f+d+H
    let pay := pref+K/2+d+H
    let T := K+d+H
    let C := n+R
    let D := n+f
    let gain := (7/64)*(2*C-(31/16)*(2*d))
    let main := pay+D+2*d+d/2
    let beta := n-q+R
    pref = q-d-2*R-2*n ∧ diag = 2*beta-d+4*q-1 ∧
    R+S-M < -0.05 ∧ H < 0.22 ∧ H-d < -0.037 ∧ d > 0.037 ∧
    T < 2*d-0.01 ∧ C+d-(d+T)/2 = 1/2 ∧
    d+0.000001 < (375/512)*(2*d) ∧
    diag < -0.0003 ∧
    main = 2*q+1.5*d+(s+R+beta)/2-1 ∧
    main < -0.00018 ∧ main+gain < -0.00018 ∧
    pay+D+T/2+d < -0.00018 := by
  dsimp only
  repeat' apply And.intro
  all_goals linarith

theorem smooth (q r s m : ℝ)
    (_q0 : 0 ≤ q) (q1 : q ≤ 0.019)
    (x0 : 0.5-0.00000000005 ≤ q+r+s) (x1 : r+s ≤ 0.591)
    (m0 : 0.465 ≤ m) (m1 : m ≤ q+r+s+0.000001)
    (r1 : r ≤ 0.185001) (s1 : s ≤ 0.406) :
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

#print axioms slots
#print axioms payments
#print axioms smooth
end Gap287.Marks
