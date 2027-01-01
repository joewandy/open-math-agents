import G41Canonical
import G41Coverage
import G41Trapezoid
import G41Transfer
import G41VerifiedPrice

/-! Direct integral and absolute logarithmic volume for the signed table. -/
noncomputable section
namespace Gap287.G41.Price
open Cells

theorem directPrice {C : Curves} (d : SieveLaw C) :
    μ C signedRows ≤ 3.273362 :=
  directUpper (regular d) (panels d) knots shape exactUpper

theorem certified : μ canonical signedRows ≤ 3.273362 := directPrice canonicalLaw

theorem volumePrice :
    absolute signedRows ≤ 3.020825 :=
  volumeUpper shape absoluteVolume

theorem volumeAllowance :
    absolute signedRows ≤ 3.1 :=
  volumePrice.trans (by norm_num)

/-- The price function uses tickets validated by the cell proof, with the
same cap, index and order as the table. -/
theorem validated {a : Row} (h : a ∈ signedRows) {y : List ℕ} (hy : y ∈ pieces a.bins) :
    ∃ i : Fin a.count, a.top i = emitted 3 a.bins y ∧ a.level i = actual a y ∧
      ∀ l : List ℝ, Inside l y → Ready l (tick (actual a y)) := by
  obtain ⟨i,top,e⟩ := cell hy
  refine ⟨i,top,e,?_⟩
  intro l inside
  rw [← gridPieces] at hy
  have hl := insideCap 3 hy inside
  rw [← top] at hl
  rw [← e]
  exact cellReady (List.all_eq_true.mp checkedRows a h) hl

#print axioms directPrice
#print axioms certified
#print axioms volumePrice
#print axioms volumeAllowance
#print axioms validated
end Gap287.G41.Price
