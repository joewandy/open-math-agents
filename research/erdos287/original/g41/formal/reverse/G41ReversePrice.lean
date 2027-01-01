import G41Ledger
import G41SignedProfiles
import G41ProfileAverage

/-! Closed numerical and continuum results for the literal G41 table. -/
open MeasureTheory
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 6000000

theorem checked : (profiles.map (accounted Cells.table)).sum = stated :=
  actualSweep.symm.trans evaluated

theorem counts :
    profiles.length = 151788 ∧ (profiles.filter negative).length = 43925 ∧
    (profiles.filter face).length = 31498 ∧
    (profiles.filter inside).length = 120290 ∧
    (profiles.filter (contributing Cells.table face)).length = 8891 ∧
    (profiles.filter (contributing Cells.table inside)).length = 35034 :=
  signedCounts checked

theorem negativeProfiles {x : List ℕ} (g : good x) (lo : 68 < x.sum+x.length)
    (hi : x.sum ≤ 68) (neg : Cells.score x < 0) :
    4 ≤ x.length ∧ x.length ≤ 17 ∧ Cells.correction x ≤ 312302848295 ∧
    ∃ i ∈ x, (∀ j ∈ x, i ≤ j) ∧ 4 ≤ i ∧ i ≤ 14 :=
  signedGuard checked g lo hi neg

theorem certifiedSum :
    (profiles.map (charge Cells.table)).sum = 35253823002943521454263 :=
  chargeTotal (readout checked).2.2.2.2

theorem vertexPrice {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001) :
    envelope Cells.table (68*(t-1)) ≤ 0.035253823002943521454263 := by
  have a : 68*(t-1) * D ≤ 1 := by unfold D; norm_num; linarith
  exact (exactBudget checked (by linarith) a).trans_eq (by norm_num [UnitCost,checkedCost])

theorem signedPrice {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001) :
    continuousNu Cells.table t ≤ ENNReal.ofReal 0.035253823002943521454263 := by
  rw [continuousFormula Cells.table lo hi]
  exact (nuUpper Cells.table lo hi).trans (ENNReal.ofReal_le_ofReal (vertexPrice lo hi))

theorem certified {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001) :
    ENNReal.ofReal (ν t) = continuousNu Cells.table t ∧
    0 ≤ ν t ∧ ν t < 0.035254 :=
  actualIntegral checked lo hi

theorem reverseBound {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001) :
    ν t ≤ 0.035254 := (certified lo hi).2.2.le

theorem integrated {V a b : ℝ} (vp : 0 < V) (ap : 0 < a) (ab : a < b)
    (lo : V ≤ Real.log a) (hi : Real.log b ≤ (1+0.0000000001)*V) :
    IntervalIntegrable (perUnit V) volume a b ∧
    (∫ y in a..b, perUnit V y) ≤ (b-a)*0.035254/V ∧
    average V a b ≤ 0.035254 :=
  averageBound checked vp ap ab lo hi

#print axioms checked
#print axioms counts
#print axioms negativeProfiles
#print axioms certifiedSum
#print axioms vertexPrice
#print axioms signedPrice
#print axioms certified
#print axioms reverseBound
#print axioms integrated
end Gap287.G41.Reverse
