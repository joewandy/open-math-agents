import Mathlib.NumberTheory.LucasLehmer

/-! Lucas-Lehmer certificates reduced by Lean's kernel. -/

namespace Gap287.G23
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 50000

theorem prime19937 : (2^19937-1 : ℕ).Prime :=
  lucas_lehmer_sufficiency 19937 (by decide) (by norm_num)
theorem prime21701 : (2^21701-1 : ℕ).Prime :=
  lucas_lehmer_sufficiency 21701 (by decide) (by norm_num)
theorem prime23209 : (2^23209-1 : ℕ).Prime :=
  lucas_lehmer_sufficiency 23209 (by decide) (by norm_num)

#print axioms prime19937
#print axioms prime21701
#print axioms prime23209
end Gap287.G23
