import G41PriceData
import G41DirectGrid
import G41Table

/-! Kernel reductions for the checked signed table. -/
namespace Gap287.G41.Price
open Cells
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 4096

theorem shape : signedRows.all eligible = true := by decide +kernel

theorem absoluteVolume : 1000000 * weigh signedRows volume ≤ 3020825 * scale := by
  decide +kernel

theorem exactTotals :
    total sheet true signedRows =
       56635507633860344307676437402082699984772417269615689737629791444000000000000 ∧
    total sheet false signedRows =
       45082865560871120893486153146382177145947758474506511866324964287145932984280 := by
  decide +kernel

theorem exactUpper :
    17*1000000*total sheet true signedRows ≤
      17*1000000*total sheet false signedRows + 3273362*den := by
  rw [exactTotals.1,exactTotals.2]
  decide +kernel

#print axioms shape
#print axioms absoluteVolume
#print axioms exactTotals
#print axioms exactUpper
end Gap287.G41.Price
