import FiveScale

/-! Rounding the tolerated number of losses and bounding the multiplier. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical
open Real
namespace Scale

variable {L u : ℝ} (s : Scale L u)
include s

theorem loss_input : 2 ≤ a L/(10^72*u^6*(b L)^3) := by
  have up := s.up
  have bp := s.bp
  apply (le_div_iff₀ (by positivity)).mpr
  have logb := affine_log (t := 300) (by norm_num) bp
  have logu := log_le_log up s.max
  have log2 := log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 10)
  rw [← log_le_log_iff (by positivity) s.ap,log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  norm_num only [Nat.cast_ofNat]
  change _ ≤ b L
  linarith only [logu,logb,log2,log_ten,log_three_hundred,s.b_low]

theorem loss_one : 1 ≤ (loss L u:ℝ) :=
  Nat.one_le_cast.mpr (Nat.le_floor (by push_cast; linarith [s.loss_input]))

theorem loss_lower : 5*a L/(10^73*u^6*(b L)^3) ≤ (loss L u:ℝ) := by
  have below := Nat.lt_floor_add_one (a L/(10^72*u^6*(b L)^3))
  have scaled : 5*a L/(10^73*u^6*(b L)^3) = (a L/(10^72*u^6*(b L)^3))/2 := by
    have u := s.up
    have v := s.bp
    field_simp
    ring
  rw [scaled,loss]
  linarith only [s.loss_input,below]

theorem leads : 10^14 * (ell L)^2 ≤ L := by
  have fourth := pow_div_factorial_le_exp _ s.ep.le 4
  rw [show exp (ell L) = L from exp_log s.lp] at fourth
  norm_num [Nat.factorial] at fourth
  have h := pow_le_pow_left₀ (by norm_num) s.large 2
  have e := mul_le_mul_of_nonneg_right h (sq_nonneg (ell L))
  linarith only [fourth,e,sq_nonneg (ell L)]

theorem tolerance_big : 10^14 * u ≤ tolerance L u := by
  apply (le_div_iff₀ s.ep).mpr
  have hi := mul_le_mul_of_nonneg_right s.u_bound s.ep.le
  have h := mul_le_mul_of_nonneg_right s.loss_one s.lp.le
  linarith only [s.leads,hi,h]

theorem log_multiplier :
    log (12000000*u*width L u) ≤ 96 + 5*b L := by
  have up := s.up
  have bp := s.bp
  have ap := s.ap
  have xp := s.width_pos
  have le : 12000000*u*width L u ≤ 10^31*u^3*a L*b L := by
    have h := mul_le_mul_of_nonneg_left s.width_cap (by positivity : 0 ≤ 12000000*u)
    linarith only [h,show 0 < u^3*a L*b L by positivity]
  have lg := log_le_log (by positivity) le
  conv_rhs at lg =>
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow]
  norm_num only [Nat.cast_ofNat] at lg
  rw [show log (a L) = b L from rfl] at lg
  linarith only [lg,log_ten,log_le_log up s.max,log_le_sub_one_of_pos bp]

theorem row_room : 12000000*u*width L u ≤ 200*L := by
  have up := s.up
  have xp := s.width_pos
  have small : 12000000*u*width L u ≤ L := by
    apply (log_le_log_iff (by positivity) s.lp).mp
    change _ ≤ ell L
    linarith only [s.log_multiplier,s.large,s.b_high]
  linarith only [small,s.lp]

theorem prime_room {p : ℕ} (bound : L < (p:ℝ)^17) : 12000000*u*width L u < p := by
  have up := s.up
  have xp := s.width_pos
  have small : (12000000*u*width L u)^17 ≤ L := by
    rw [← log_le_log_iff (by positivity) s.lp,log_pow]
    norm_num only [Nat.cast_ofNat]
    change _ ≤ ell L
    linarith only [s.log_multiplier,s.b_high,s.large]
  by_contra! neg
  exact not_le.mpr (small.trans_lt bound) (pow_le_pow_left₀ (Nat.cast_nonneg _) neg _)

end Scale

end Gap287.G23.Five
end
