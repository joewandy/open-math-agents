import G41Loaded
import G41PairReturn
import Erdos287.Mertens

/-! Link both prime estimates to the complete signed calculation. -/
noncomputable section
namespace Gap287.G41.Application
open Setup
set_option maxHeartbeats 2100000

theorem mertens : Mertens.Input := by
  intro x hx hlog
  exact Erdos287.Mertens.normalized_primeProduct_error hx hlog

variable {b : Forms} {v M : ℕ}

theorem gap (s : Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (h : PairReturn.Transfers (Progression.data M s) v)
    (r : PairReturn.Reserve (Progression.data M s) v) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  PairReturn.gap Loaded.source mertens s big h r

theorem unreserved (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (h : PairReturn.Required M) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  PairReturn.plain Loaded.source mertens big h

theorem at8200 (h : PairReturn.Required (Family.maximum 8200)) :
    G33.Safe (Family.maximum 8200) :=
  PairReturn.at8200 Loaded.source mertens h

#print axioms mertens
#print axioms gap
#print axioms unreserved
#print axioms at8200
end Gap287.G41.Application
