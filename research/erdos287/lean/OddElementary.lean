import OddTheta

/-!
A second construction proves the same existence statement without any
external prime estimate. Elementary Chebyshev bounds supply the upper
primes and a narrow interval of primes at each scale.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real Rect
open scoped Classical

variable {y u x : ℝ}

theorem log_scaled (yp : 0 < y) : log y ≤ y/1024 + 7 := by
  have cmp := log_le_self (show 0 ≤ y/1024 by positivity)
  rw [log_div yp.ne' (by norm_num), show (1024:ℝ) = 2^10 by norm_num, log_pow] at cmp
  norm_num at cmp
  linarith only [cmp,log_two_lt_d9]

theorem theta_elementary (big : 3000000 ≤ y) : 0.65*y ≤ Chebyshev.theta y := by
  have yp : 0 < y := by linarith
  have sq := Real.sq_sqrt yp.le
  have sp : 0 < √y := Real.sqrt_pos.mpr yp
  have size : 1500 ≤ √y := by nlinarith only [sq,sp,big]
  have logy : log y ≤ 0.015*√y := by
    have e := log_pow (√y) 2
    rw [sq] at e
    norm_num at e
    linarith only [e,log_scaled sp,size]
  have err := mul_le_mul_of_nonneg_left logy sp.le
  have main := mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ y-1 by linarith)
  have l := log_scaled (show 0 < y+2 by linarith)
  linarith only [Chebyshev.theta_ge' (x := y) (by linarith), main, err, l, sq, big]

theorem theta_elementary_upper (yn : 0 ≤ y) : Chebyshev.theta y ≤ 1.4*y := by
  have h : log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  exact (Chebyshev.theta_le_log4_mul_x yn).trans (mul_le_mul_of_nonneg_right h yn)

def part (u : ℝ) := band (0.75*u) u

structure Dense (y u : ℝ) : Prop where
  low : 0.4*y ≤ u
  high : u ≤ y
  weight : 0.05*y ≤ ∑ j ∈ part u, log (j:ℝ)

/-- One of four consecutive logarithmic intervals carries enough mass. -/
theorem select_part (big : 3000000 ≤ y) : ∃ u, Dense y u := by
  have yp : 0 < y := by linarith
  by_contra fail
  have no (t : ℝ) (low : 0.4*y ≤ t) (high : t ≤ y) :
      Chebyshev.theta t - Chebyshev.theta (0.75*t) < 0.05*y := by
    by_contra! h
    exact fail ⟨t,low,high,by rw [part,band_weight (by linarith)]; exact h⟩
  have one := no y (by linarith) le_rfl
  have two := no (0.75*y) (by linarith) (by linarith)
  have three := no (0.75*(0.75*y)) (by linarith) (by linarith)
  have four := no (0.75*(0.75*(0.75*y))) (by linarith) (by linarith)
  have upper := theta_elementary_upper (show 0 ≤ 0.75*(0.75*(0.75*(0.75*y))) by positivity)
  linarith only [one,two,three,four,upper,theta_elementary big,yp]

variable {n m j : ℕ} {a b Z : ℝ}

def upper (m : ℕ) := band (0.45*m) m

theorem mem_upper : j ∈ upper m ↔ j.Prime ∧ 0.45*(m:ℝ) < j ∧ j ≤ m := by
  simpa only [upper,Nat.cast_le] using
    (mem_band (j := j) (show 0 ≤ 0.45*(m:ℝ) by positivity) (Nat.cast_nonneg m))

theorem upper_size (s : Scale n m a b Z) : 10*a ≤ #(upper m) := by
  have big : 3000000 ≤ (m:ℝ) := by linarith only [s.xlarge,s.wide,s.large]
  have low := theta_elementary big
  have high := theta_elementary_upper (show 0 ≤ 0.45*(m:ℝ) by positivity)
  have cap := band_upper (l := 0.45*m) (by positivity) (by positivity) s.log_x
  rw [band_weight (by linarith)] at cap
  rw [upper]
  apply le_of_mul_le_mul_right _ s.bp
  linarith only [low, high, cap, s.lower, mul_pos s.ap s.bp]

theorem split_upper (s : Scale n m a b Z) :
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = upper m ∧
      (n:ℝ)^2 ≤ 2^#A ∧ (n:ℝ)^2 ≤ 2^#B := by
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr (Nat.div_le_self (#(upper m)) 2)
  obtain ⟨sub,half⟩ := mem_powersetCard.mp hA
  let B := upper m \ A
  have cb : #B = #(upper m) - #A := card_sdiff_of_subset sub
  have round : #(upper m) ≤ 2*#A+1 := by omega
  have round' : (#(upper m):ℝ) ≤ 2*#A+1 := by exact_mod_cast round
  have enough : 4*a ≤ #A := by linarith only [round',upper_size s,s.ba,s.large]
  refine ⟨A,B,disjoint_sdiff,union_sdiff_of_subset sub,s.subsets enough,s.subsets ?_⟩
  exact enough.trans (by exact_mod_cast (show #A ≤ #B by omega))

#print axioms log_scaled
#print axioms theta_elementary
#print axioms theta_elementary_upper
#print axioms select_part
#print axioms mem_upper
#print axioms upper_size
#print axioms split_upper
end Gap287.G23.OddSupport
end
