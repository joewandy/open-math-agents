import G41ReversePrice
import G41MassChange

/-! Same bound for the actual sum of weighted continuum products. -/
open MeasureTheory
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 6000000

theorem productRate {V l r : ℝ} (vp : 0 < V) (lp : 0 < l) (lr : l < r)
    (lo : V ≤ Real.log l) (hi : Real.log r ≤ (1+0.0000000001)*V) :
    productCorrection V l r = ENNReal.ofReal (∫ y in l..r, perUnit V y) :=
  massIdentity checked vp lp lr lo hi

theorem productPrice {V l r : ℝ} (vp : 0 < V) (lp : 0 < l) (lr : l < r)
    (lo : V ≤ Real.log l) (hi : Real.log r ≤ (1+0.0000000001)*V) :
    productCorrection V l r ≤ ENNReal.ofReal ((r-l)*0.035254/V) ∧
    V/(r-l)*(productCorrection V l r).toReal = average V l r ∧
    V/(r-l)*(productCorrection V l r).toReal ≤ 0.035254 := by
  obtain ⟨a,b⟩ := massPrice checked vp lp lr lo hi
  exact ⟨a,b,b.le.trans (integrated vp lp lr lo hi).2.2⟩

#print axioms productRate
#print axioms productPrice
end Gap287.G41.Reverse
