import G41BV
import G41Endpoint
import G41MarkNorm
import G41Scalars

/-! The single-prime and untested estimates require just the explicit
discrepancy theorem, with no exception in the labels or sample points. -/
noncomputable section
namespace Gap287.G41.PrimeReturn
open Finset Real Setup Length
set_option maxHeartbeats 2200000

variable {b : Forms} {M v i : ℕ} {c : ℝ}

theorem instanceAt (h : BV.Input) (v : ℕ)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) (l : 1 ≤ c) (u : c ≤ 3) :
    ∃ E, Marked.Weighted b.k v (x b M i c) E := by
  have ht := Marked.endHeight b big hi l u
  have xp := (endpoint b (show 0 < M by have := Forms.large big;omega)).trans_le
    (endpointBounds b big hi l u).1
  exact Endpoint.weighted ht xp (BV.fromHeight h xp ht) v

theorem single (h : BV.Input) (s : Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M) :
    Main.Single (Progression.data M s) := by
  apply Scalars.single s big
  apply Marked.transfer s big
  · exact fun _ hi => instanceAt h v big hi (by norm_num) (by norm_num)
  · exact fun _ hi => instanceAt h v big hi (by norm_num) (by norm_num)

#print axioms instanceAt
#print axioms single
end Gap287.G41.PrimeReturn
