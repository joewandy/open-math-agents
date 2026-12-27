import FiveLevel

/-! Numeric parameters for the stated range. Real logarithms are natural logs. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical
open Real

def ell (L : ℝ) := log L
def a (L : ℝ) := log ⌈220*L⌉₊
def b (L : ℝ) := log (a L)
def width (L u : ℝ) : ℝ := ⌈10^23*u^2*a L*b L⌉₊
def cutoff (L u : ℝ) : ℝ := 10^12*u*L*width L u
def loss (L u : ℝ) := ⌊a L/(10^72*u^6*(b L)^3)⌋₊
def tolerance (L u : ℝ) := loss L u * L / ell L

structure Scale (L u : ℝ) : Prop where
  one : 1 ≤ L
  deep : 300 ≤ log (ell L)
  min : 1 ≤ u
  max : u ≤ b L

theorem log_ten : log 10 ≤ 3 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  rw [show (3:ℝ) = (↑(3:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
  exact (by norm_num : (10:ℝ) ≤ 2.7^3).trans (pow_le_pow_left₀ (by norm_num)
    (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) _)

theorem log_three_hundred : log 300 ≤ 6 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  rw [show (6:ℝ) = (↑(6:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
  exact (by norm_num : (300:ℝ) ≤ 2.7^6).trans (pow_le_pow_left₀ (by norm_num)
    (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) _)

theorem affine_log {t x : ℝ} (tp : 0 < t) (xp : 0 < x) :
    log x ≤ log t + x/t - 1 := by
  have h := log_le_sub_one_of_pos (div_pos xp tp)
  rw [log_div xp.ne' tp.ne'] at h
  linarith only [h]

namespace Scale

variable {L u : ℝ} (s : Scale L u)
include s

theorem lp : 0 < L := zero_lt_one.trans_le s.one
theorem up : 0 < u := zero_lt_one.trans_le s.min

theorem ep : 0 < ell L := by
  refine lt_of_le_of_ne (log_nonneg s.one) ?_
  intro eq
  have bad := s.deep
  rw [← eq,log_zero] at bad
  norm_num at bad

theorem large : 10^14 ≤ ell L := by
  rw [← log_le_log_iff (by norm_num) s.ep,log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [s.deep,log_ten]

theorem a_low : ell L ≤ a L := by
  apply log_le_log s.lp
  exact (show L ≤ 220*L by linarith [s.lp]).trans (Nat.le_ceil _)

theorem ap : 0 < a L := s.ep.trans_le s.a_low

theorem a_high : a L ≤ ell L + 6 := by
  have small : (⌈220*L⌉₊:ℝ) ≤ 300*L := by
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 220*L by linarith [s.lp]),s.one]
  have pos := lt_of_lt_of_le (by linarith [s.lp] : 0 < 220*L) (Nat.le_ceil _)
  have h := log_le_log pos small
  rw [log_mul (by norm_num) s.lp.ne'] at h
  unfold a ell
  linarith only [h,log_three_hundred]

theorem b_low : 300 ≤ b L := s.deep.trans (log_le_log s.ep s.a_low)
theorem bp : 0 < b L := by linarith [s.b_low]

theorem b_high : 1000*b L ≤ ell L := by
  have h := affine_log (t := 10^4) (by norm_num) s.ap
  rw [log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold b
  linarith only [h,s.a_high,s.large,log_ten]

theorem u_bound : u ≤ ell L := s.max.trans (by linarith [s.b_high,s.bp])

theorem pre : 1 ≤ 10^23*u^2*a L*b L := by
  have one : 1 ≤ a L := by linarith [s.large,s.a_low]
  have two : 1 ≤ b L := by linarith [s.b_low]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ s.min)) one) two

theorem width_one : 1 ≤ width L u := s.pre.trans (Nat.le_ceil _)
theorem width_pos : 0 < width L u := zero_lt_one.trans_le s.width_one

theorem width_cap : width L u ≤ 2*10^23*u^2*a L*b L := by
  have h := Nat.ceil_lt_add_one (zero_le_one.trans s.pre)
  unfold width
  linarith only [s.pre,h]

theorem threshold : 2 ≤ cutoff L u := by
  have h := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le s.min s.one) s.width_one
  unfold cutoff
  linarith only [h]

theorem lead : L ≤ cutoff L u := by
  have h := one_le_mul_of_one_le_of_one_le s.min s.width_one
  have le := mul_le_mul_of_nonneg_left h s.lp.le
  unfold cutoff
  linarith only [le,s.lp]

end Scale

end Gap287.G23.Five
end
