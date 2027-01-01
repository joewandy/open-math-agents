import G41Arithmetic

/-! The two cutoff sets are on the complete modulus, including the
fixed progression and every surviving coordinate. -/
noncomputable section
namespace Gap287.G41.Short
open Finset Real
open scoped Classical

def small (V : ℝ) : Finset ℕ := Icc 1 ⌊exp (0.027 * V)⌋₊

def lead (V : ℝ) (b : ℕ) (u : ℝ) :=
  (Substitution.bin V b).filter fun p : ℕ => (p:ℝ) ≤ u

def pay (V : ℝ) := 100 * exp (-0.01 * V^(0.1:ℝ))

def First (k : ℕ) (V : ℝ) : Prop :=
  ∀ b : ℕ, 4 ≤ b → b ≤ 64 → ∀ u : ℝ, 0 < u →
    ∃ E : ℕ → ℝ, (∀ q ∈ small V, 0 ≤ E q ∧ ∀ r : ℕ, r.Coprime q →
      |(((lead V b u).filter fun p => p ≡ r [MOD q]).card:ℝ) -
        ((lead V b u).card:ℝ)/(q.totient:ℝ)| ≤ E q) ∧
      ∑ q ∈ small V, Marked.loss k q * E q ≤ pay V * u

def Average (k : ℕ) (D : Finset ℕ) (wt : ℕ → ℝ) (x m budget : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, (∀ q ∈ D, 0 ≤ E q ∧ ∀ r : ℕ, r.Coprime q →
    |Marked.prior wt q r x - m/(q.totient:ℝ)| ≤ E q) ∧
    ∑ q ∈ D, Marked.loss k q * E q ≤ budget

def switched (k : ℕ) (V : ℝ) (x : List ℕ) (u : ℝ) :=
  Average k (small V) (Term.count V x) u (Term.mass V x u)
    (pay V * u * (2+V)^17)

#print axioms small
#print axioms lead
#print axioms pay
#print axioms First
#print axioms Average
#print axioms switched
end Gap287.G41.Short
