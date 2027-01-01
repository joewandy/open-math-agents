import G41H2Return
import G41Reduction

/-! Private H2 reductions on the unreserved G41 sample. The two
outstanding signed estimates are not imported theorems. -/
noncomputable section
namespace Gap287.G41.H2
open Receipt Strip29.Display
set_option maxHeartbeats 3000000

theorem receipt (g : Test originalTop) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Below cut :=
  Receipt.receipt Loaded.source Application.mertens g

theorem dayGrid (sloan : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Strip29.Strip U (lastBound H))
    (g : Test (lastBound H)) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Strip29.Strip U cut :=
  Receipt.dayGrid Loaded.source Application.mertens sloan g

theorem dayMean (sloan : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Strip29.Strip U (lastBound H))
    (first : Short.Remaining cut) (avg : Averaged (lastBound H)) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Strip29.Strip U cut :=
  Receipt.dayMean Loaded.source Application.mertens sloan first avg

theorem at8200 (h : Short.Remaining (Family.maximum 8200)) :
    Strip29.Clear (Family.maximum 8200) :=
  Receipt.at8200 Loaded.source Application.mertens h

theorem failInterval {B : ℕ} (bad : ¬ Strip29.Clear B)
    (M : ℕ) (l : cut ≤ M) (u : M ≤ B) (c : 64*B ≤ 65*M) :
    ¬ Arithmetic.Target M ∧ ¬ Short.Remaining M :=
  Receipt.failInterval Loaded.source Application.mertens bad M l u c

#print axioms receipt
#print axioms dayGrid
#print axioms dayMean
#print axioms at8200
#print axioms failInterval
end Gap287.G41.H2
