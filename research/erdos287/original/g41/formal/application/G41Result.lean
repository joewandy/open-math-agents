import G41Application
import G41Arithmetic

/-! Conditional return on the unreserved class. The unresolved hypotheses
in the following theorems are bounds on the signed CRT discrepancies. -/
noncomputable section
namespace Gap287.G41.Result
open Arithmetic
set_option maxHeartbeats 3000000

variable {M : ℕ}
variable (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem primes (h : Arithmetic.Target M) : Located M :=
  Arithmetic.primes big Loaded.source Application.mertens h

theorem gap (h : Arithmetic.Target M) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  Arithmetic.gap big Loaded.source Application.mertens h

theorem uniform (h : UniformTarget M) : Located M ∧ G33.Safe M :=
  ⟨primes big (relax big h),(gap big (relax big h)).2⟩

omit big in
theorem at8200 (h : Arithmetic.Target (Family.maximum 8200)) :
    Located (Family.maximum 8200) ∧ G33.Safe (Family.maximum 8200) :=
  Arithmetic.at8200 Loaded.source Application.mertens h

#print axioms primes
#print axioms gap
#print axioms uniform
#print axioms at8200
end Gap287.G41.Result
