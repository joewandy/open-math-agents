import G41Profiles
import G41Readout

/-! Bind the symbolic checker to the signed table of the placement proof.
The equality of scores uses every row and the same binomial factors. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000

theorem signedLegal : legal Cells.table := by
  have h : Cells.table.all (fun w => ordered 16 w.1 && decide (w.1.length ≤ 5)) = true := by
    rfl
  intro w hw
  have k := List.all_eq_true.mp h w hw
  exact ⟨(Bool.and_eq_true _ _).mp k |>.1,of_decide_eq_true ((Bool.and_eq_true _ _).mp k).2⟩

theorem signedMass : mass Cells.table ≤ 1099511627776 := by decide +kernel

theorem signedScore (x : List ℕ) :
    value Cells.table x = Cells.score x := rfl

theorem signedLoss (x : List ℕ) :
    (loss Cells.table x : ℤ) = Cells.correction x := by
  rw [loss,signedScore,Cells.correction]
  omega

theorem signedNegative (x : List ℕ) :
    0 < loss Cells.table x ↔ Cells.score x < 0 := by
  rw [loss,signedScore]
  omega

theorem actualSweep :
    sweep (bucket (word Cells.table)) 65 = (profiles.map (accounted Cells.table)).sum :=
  allCharges signedLegal signedMass

theorem singleZero {i : ℕ} (h : 17 ≤ i) : loss Cells.table [i] = 0 := by
  have z := signedLoss [i]
  rw [(Cells.primeScore h).2] at z
  omega

/-- The numerical maximum is attained on a lower-face profile. -/
theorem peakLoss : Cells.correction (List.replicate 17 4) = 312302848295 := by
  decide +kernel

#print axioms signedLegal
#print axioms signedMass
#print axioms signedScore
#print axioms signedLoss
#print axioms signedNegative
#print axioms actualSweep
#print axioms singleZero
#print axioms peakLoss
end Gap287.G41.Reverse
