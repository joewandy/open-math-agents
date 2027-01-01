import G41HBTrim
import G41ClassicalWindows

/-! The Type I obligation for the direct kernel. Its pointwise estimate
is supplied by counting the actual nonexceptional arithmetic support. -/
noncomputable section
namespace Gap287.G41.HB.Dilated
open Finset Real Setup Short Receipt Windows
open scoped Classical
set_option maxHeartbeats 2800000

theorem largeDimension (b : Forms) : 10^60 ≤ b.k :=
  (Setup.sizeFacts b.size).2.2.1

theorem smoothPiece {w : Main.Data} {i j : ℕ} {row : Cells.Row} {y : List ℕ} {z : ℝ}
    (big : cut ≤ w.M) (hi : i ∈ w.test.labels) (hj : j ∈ w.test.labels)
    (e : Roots.Expansion w 1 i j (supportSet w i j) (coefficient w i j))
    (ctx : Center.Context w i z) (hr : row ∈ Cells.signedRows) (hy : y ∈ Price.pieces row.bins)
    (pack : Gap287.G41.Smooth.Packed z (256*Thin.Y z)
      (Center.directKernel w 1 i j (supportSet w i j) (coefficient w i j) row y z)) :
    Windows.Smooth z (Center.directKernel w 1 i j (supportSet w i j) (coefficient w i j) row y z) :=
  pack.windows ctx.pos (largeDimension w.b) ctx.last
    (fun _ low up => Cap.direct ctx hi hj e big (Term.plain _ (Length.logPower w.b big))
      hr hy low up)

#print axioms largeDimension
#print axioms smoothPiece
end Gap287.G41.HB.Dilated
end
