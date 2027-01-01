import G41Unreserved
import G41Remainder

/-! Instantiate the two proved outer ranges with the imported sources.
The small moduli are absent from the hypotheses. -/
noncomputable section
namespace Gap287.G41.Reduction
open Short
set_option maxHeartbeats 3000000

variable {M : ℕ}
variable (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem combine (h : Short.Remaining M) : Arithmetic.Target M :=
  Short.combine big Loaded.source h

theorem primes (h : Short.Remaining M) : Arithmetic.Located M :=
  Short.located big Loaded.source Application.mertens h

theorem gap (h : Short.Remaining M) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  Short.gap big Loaded.source Application.mertens h

omit big in
theorem at8200 (h : Short.Remaining (Family.maximum 8200)) :
    Arithmetic.Located (Family.maximum 8200) ∧ G33.Safe (Family.maximum 8200) :=
  Short.at8200 Loaded.source Application.mertens h

#print axioms combine
#print axioms primes
#print axioms gap
#print axioms at8200
end Gap287.G41.Reduction
