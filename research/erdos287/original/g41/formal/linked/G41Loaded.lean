import G41PrimeReturn
import Erdos287.BombieriVinogradov

/-! Apply the pinned estimate at its exact type. No local distribution
hypotheses occur in single or at8200. The ordered-pair bounds in gap
are separate and remain explicit. -/
noncomputable section
namespace Gap287.G41.Loaded
open Setup
set_option maxHeartbeats 2600000

theorem source : BV.Input := by
  intro x d hx hd hd' Q hQ
  exact Erdos287.bombieri_vinogradov_sub_square_root hx hd hd' Q hQ

variable {M v : ℕ} {b : Forms}

theorem single (s : Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M) :
    Main.Single (Progression.data M s) :=
  PrimeReturn.single source s big

theorem at8200 (v : ℕ) (r : Reserved (11*2^4079) v) :
    ready (chosen v r) v (Family.maximum 8200) ∧
    Main.Single (Progression.data (Family.maximum 8200) (chosenSpec v r)) :=
  ⟨prescribed8200 v r,single (chosenSpec v r) ((Family.current 8200).mpr (by decide))⟩

theorem gap (s : Genuine b v) (p : Test.Prices)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (pairs : Main.Pair (Progression.data M s) p) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  Progression.gap s big (single s big) pairs

#print axioms source
#print axioms single
#print axioms at8200
#print axioms gap
end Gap287.G41.Loaded
