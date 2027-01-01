import G41LogCells

/-! Passing from prime lists to the signed and absolute prices of the
same table. Both estimates use the reciprocal tail input in G41LogAtoms. -/
noncomputable section
namespace Gap287.G41.LogSwap
open Cells Price
set_option maxHeartbeats 3500000

variable {V δ : ℝ}

def signedTotal (V : ℝ) :=
  sumR signedRows (fun a => 17*rate a * sumR (pieces a.bins) (charged V a))

def volumeTotal (V : ℝ) := total (unitMass V)

private lemma scaled (f : Row → List ℕ → ℝ) :
    sumR signedRows (fun a => 17*rate a * sumR (pieces a.bins) (f a)) = 17*total f := by
  rw [total,← sumLeft]
  exact sumCongr fun _ _ => mul_assoc _ _ _

theorem signedTransfer (vp : 0 < V) (src : Input V δ) (ep : 0 ≤ δ) (small : δ ≤ 1/100) :
    |signedTotal V - μ canonical signedRows| ≤ 10^15*δ := by
  let g := fun (a : Row) y => run y (charge canonical (plus a) (actual a y)) 0
  have h : |total (charged V) - total g| ≤ 10^12*(30*δ) :=
    aggregateTightAbs (by positivity) (fun _ ha _ hy => chargedCell vp src ep small ha hy)
  have e : μ canonical signedRows = 17*total g := scaled g
  rw [signedTotal,scaled,e,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 17)]
  linarith only [h,ep]

private lemma unitArea {a : Row} (ha : a ∈ signedRows) :
    sumR (pieces a.bins) (fun y => run y (fun _ => 1) 0) = logMass a.bins := by
  have v := (shapeBounds (List.all_eq_true.mp shape a ha)).2.2.2.2.2
  rw [← gridPieces]
  apply Eq.trans _ (partitionMass v (by decide : 0 < 20))
  apply sumCongr
  intro y hy
  simpa using affine (gridValid (by decide) v hy) 1 0 0

theorem volumeTransfer (vp : 0 < V) (src : Input V δ) (ep : 0 ≤ δ) (small : δ ≤ 1/100) :
    |volumeTotal V - absolute signedRows| ≤ 10^15*δ := by
  let g := fun (_a : Row) y => run y (fun _ => 1) 0
  have h : |total (unitMass V) - total g| ≤ 10^12*(30*δ) :=
    aggregateTightAbs (by positivity) (fun _ ha _ hy => unitCell vp src ep small ha hy)
  have e : total g = absolute signedRows := by
    apply sumCongr
    intro a ha
    exact congrArg (rate a * ·) (unitArea ha)
  rw [volumeTotal,← e]
  linarith only [h,ep]

theorem prices (vp : 0 < V) (src : Input V δ) (ep : 0 ≤ δ) (small : δ ≤ 1/100) :
    signedTotal V ≤ 3.273362 + 10^15*δ ∧ volumeTotal V ≤ 3.020825 + 10^15*δ := by
  constructor
  · linarith only [(abs_le.mp (signedTransfer vp src ep small)).2,Price.certified]
  · linarith only [(abs_le.mp (volumeTransfer vp src ep small)).2,Price.volumePrice]

#print axioms signedTransfer
#print axioms volumeTransfer
#print axioms prices
end Gap287.G41.LogSwap
