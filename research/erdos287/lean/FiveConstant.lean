import FiveAmplify
import FiveActual

/-! The explicit lower bound, including the loss of three parameters. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level

def target (g : Level) := g.K/(10^122 * ell g.L * g.u^10 * (b g.L)^4)

variable {g : Level} (s : Scale g.L g.u)
include s

theorem raw_big : 6 ≤ g.raw (tolerance g.L g.u) := by
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 3*10^12) g.up)).mpr
  have h := mul_le_mul g.X_big s.tolerance_big (by linarith [g.up] : 0 ≤ 10^14*g.u)
    g.X_pos.le
  linarith only [h,g.up]

theorem raw_target (w : g.x = width g.L g.u) :
    2*g.target ≤ g.raw (tolerance g.L g.u) := by
  have up := g.up
  have lp := g.lp
  have xp := g.xp
  have kp := g.kp
  have ep := s.ep
  have ap := s.ap
  have bp := s.bp
  have den : 10^9*g.u*g.L*g.x ≤
      10^9*g.u*g.L*(2*10^23*g.u^2*a g.L*b g.L) :=
    mul_le_mul_of_nonneg_left (w.le.trans s.width_cap) (by positivity)
  have low : g.K/(10^9*g.u*g.L*(2*10^23*g.u^2*a g.L*b g.L)) ≤ g.X :=
    div_le_div_of_nonneg_left kp.le (by positivity) den
  have tol : (5*a g.L/(10^73*g.u^6*(b g.L)^3))*g.L/ell g.L ≤ tolerance g.L g.u :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right s.loss_lower lp.le) ep.le
  have bound := div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 0.01)) tol
      (by positivity) (mul_nonneg (by norm_num) g.X_pos.le))
    (show 0 ≤ 3*10^12*g.u by positivity)
  refine le_trans ?_ bound
  unfold target
  field_simp
  norm_num

theorem compare (w : g.x = width g.L g.u) :
    g.target ≤ g.raw (tolerance g.L g.u) - 3 := by
  linarith only [raw_big s,raw_target s w]

end Level

end Gap287.G23.Five
end
