import FlexProfile
import OddElementary

/-!
Enough unchanged prime labels for two collections despite a bias that
falls as the inverse square of the multiplier cap.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {n x : ℕ} {a b u Z : ℝ}

theorem log_million {y : ℝ} (yp : 0 < y) : log y ≤ y/1048576 + 14 := by
  have cmp := log_le_self (show 0 ≤ y/1048576 by positivity)
  rw [log_div yp.ne' (by norm_num),show (1048576:ℝ) = 2^20 by norm_num,log_pow] at cmp
  norm_num at cmp
  linarith only [cmp,log_two_lt_d9]

theorem theta_large {y : ℝ} (big : 10^16 ≤ y) : 0.69*y ≤ Chebyshev.theta y := by
  have yp : 0 < y := by linarith
  have sq := Real.sq_sqrt yp.le
  have sp : 0 < √y := Real.sqrt_pos.mpr yp
  have size : 10^8 ≤ √y := by nlinarith only [sq,sp,big]
  have logy : log y ≤ 0.00001*√y := by
    have e := log_pow (√y) 2
    rw [sq] at e
    norm_num at e
    linarith only [e,log_million sp,size]
  have err := mul_le_mul_of_nonneg_left logy sp.le
  have main := mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ y-1 by linarith)
  have l := log_million (show 0 < y+2 by linarith)
  linarith only [Chebyshev.theta_ge' (x := y) (by linarith),main,err,l,sq,big]

theorem Profile.outer_columns (s : Profile n x a b u Z) :
    0.05*x/b < #(OddSupport.upper x) := by
  have big : 10^16 ≤ (x:ℝ) := by
    have ua := mul_le_mul_of_nonneg_right (one_le_pow₀ s.base (n := 2)) s.basic.bp.le
    linarith only [s.xlarge,s.wide,ua,s.basic.large]
  have low := theta_large big
  have high : Chebyshev.theta (0.45*x) ≤ 1.387*(0.45*x) := by
    have h : log 4 ≤ 1.387 := by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
      norm_num
      linarith only [log_two_lt_d9]
    exact (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_right h (by positivity))
  have cap := band_upper (l := 0.45*x) (by positivity) (by positivity) s.log_x.le
  rw [band_weight (by linarith)] at cap
  rw [OddSupport.upper,div_lt_iff₀ s.basic.bp]
  linarith only [low,high,cap,big]

theorem Profile.upper_count (s : Profile n x a b u Z) :
    10^17*u^2*a ≤ #(OddSupport.upper x) := by
  apply le_trans _ s.outer_columns.le
  rw [le_div_iff₀ s.basic.bp]
  linarith only [s.lower,mul_pos (mul_pos (sq_pos_of_pos s.up) s.basic.ap) s.basic.bp]

theorem Profile.split (s : Profile n x a b u Z) :
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = OddSupport.upper x ∧
      2*log n ≤ (#A:ℝ)*alpha u ∧ 2*log n ≤ (#B:ℝ)*alpha u := by
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr (Nat.div_le_self (#(OddSupport.upper x)) 2)
  obtain ⟨sub,half⟩ := mem_powersetCard.mp hA
  let B := OddSupport.upper x \ A
  have cb : #B = #(OddSupport.upper x) - #A := card_sdiff_of_subset sub
  have round : #(OddSupport.upper x) ≤ 2*#A+1 := by omega
  have round' : (#(OddSupport.upper x):ℝ) ≤ 2*#A+1 := by exact_mod_cast round
  have enough : 2*log n ≤ (#A:ℝ)*alpha u := by
    have := s.up
    have ua := mul_le_mul_of_nonneg_right (one_le_pow₀ s.base (n := 2)) s.basic.ap.le
    rw [s.basic.log_n,alpha,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith only [round',s.upper_count,ua,s.basic.ba,s.basic.large]
  have ab : (#A:ℝ) ≤ #B := by exact_mod_cast (show #A ≤ #B by omega)
  exact ⟨A,B,disjoint_sdiff,union_sdiff_of_subset sub,enough,
    enough.trans (mul_le_mul_of_nonneg_right ab (alpha_range s.base).1.le)⟩

#print axioms log_million
#print axioms theta_large
#print axioms Profile.outer_columns
#print axioms Profile.upper_count
#print axioms Profile.split
end Gap287.G23.Flex
end
