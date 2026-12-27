import FiveTolerance
import FlexBand

/-! Enough row primes before exclusions. The two theta bounds are
elementary inequalities without prime count hypotheses. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical
open Real OddSupport
namespace Scale

theorem wide_count {L u : ℝ} (s : Scale L u) :
    10*L/ell L ≤ (#(OddSupport.band (90*L) (218*L)):ℝ) := by
  have lp := s.lp
  have big : 10^16 ≤ 218*L := by
    have cmp := pow_le_pow_left₀ (by norm_num) s.large 2
    linarith only [cmp,s.leads]
  have low := Flex.theta_large big
  have high := theta_elementary_upper (show 0 ≤ 90*L by positivity)
  have logcap : log (218*L) ≤ 2*ell L := by
    have le := log_le_log (by norm_num : (0:ℝ) < 218) (by norm_num : (218:ℝ) ≤ 300)
    rw [log_mul (by norm_num) lp.ne',show log L = ell L from rfl]
    linarith only [le,log_three_hundred,s.large]
  have total := band_upper (l := 90*L) (by positivity) (by positivity) logcap
  rw [band_weight (by linarith only [lp])] at total
  rw [div_le_iff₀ s.ep]
  linarith only [total,low,high,lp]

end Scale

end Gap287.G23.Five
end
