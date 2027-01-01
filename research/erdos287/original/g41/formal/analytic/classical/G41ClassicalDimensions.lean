import G41ClassicalEntry

/-! The dimension hypotheses of the smooth rectangle, separated
from the arithmetic and weight hypotheses. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real

structure Dimensions (w : ℝ) (d r C : ℕ) : Prop where
  dp : 0 < d
  rp : 0 < r
  cp : 0 < C
  qhi : log d ≤ 0.025*w
  rhi : log r ≤ 0.185001*w
  shi : log C ≤ 0.406*w
  upper : log r + log C ≤ 0.57452*w
  lower : 0.49999999995*w ≤ log d + log r + log C

end Gap287.G41.Smooth
end
