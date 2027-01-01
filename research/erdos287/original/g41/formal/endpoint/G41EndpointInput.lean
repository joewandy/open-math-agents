import G41MarkIntervals
import Mathlib.NumberTheory.Chebyshev

/-! Unweighted von Mangoldt discrepancies at a real endpoint.
The class bound includes every reduced class of every modulus in range. -/
noncomputable section
namespace Gap287.G41.Endpoint
open Finset

def Input (x : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, Marked.Controls 1 x ArithmeticFunction.vonMangoldt E ∧
    ∑ q ∈ Marked.moduli 1 x, E q ≤
      10000000000000 * (1 + Real.log x)^8 * x^(1 - 0.0005:ℝ)

#print axioms Input
end Gap287.G41.Endpoint
