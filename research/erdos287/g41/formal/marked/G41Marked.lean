import G41RoundReturn
import G41Local

/-! The two marked entries for Main.Single. The probability of excluding
the tested root is already accounted for by the conditional mean. -/
noncomputable section
namespace Gap287.G41.Marked
open Finset Rounding

structure Transfer (a : Main.Data) : Prop where
  single : ∀ i ∈ a.test.labels,
    |(∑ n ∈ a.test.nodes, Moment.short a.test n * a.primeWeight i n) -
      (1 / (a.w*a.v)) * (Local.model a.b.k a.v a.R {i} none none / a.I^a.b.k)| ≤
      Rounding.error a.b.k
  mixed : ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels,
    |(∑ n ∈ a.test.nodes, a.test.w*a.test.P n*a.test.Z i n*a.primeWeight j n) -
      Rounding.z a * ((1 / (a.w*a.v)) *
        (Local.model a.b.k a.v a.R {j} none (some i) / a.I^a.b.k))| ≤
      Rounding.error a.b.k

def Unscaled (a : Main.Data) : Prop := ∀ j ∈ a.test.labels, ∀ r : Option ℕ,
  |(∑ n ∈ a.test.nodes, a.test.w*a.test.P n*base a r n*a.primeWeight j n) -
    (1 / (a.w*a.v)) * (Local.model a.b.k a.v a.R {j} none r / a.I^a.b.k)| ≤
    Rounding.error a.b.k

theorem withScalars {a : Main.Data} (raw : Unscaled a) (h : Main.H a) : Transfer a := by
  refine ⟨?_,?_⟩
  · intro i hi
    have e (n : ℕ) : Moment.short a.test n = a.test.w*a.test.P n*base a none n := by
      rw [Moment.short,sq,← mul_assoc]
      rfl
    simp only [e]
    exact raw i hi none
  intro i _ j hj
  have e (n : ℕ) : a.test.w*a.test.P n*a.test.Z i n*a.primeWeight j n =
      z a * (a.test.w*a.test.P n*base a (some i) n*a.primeWeight j n) := by
    change a.test.w*a.test.P n*(z a*base a (some i) n)*a.primeWeight j n = _
    ring
  obtain ⟨zp,zu⟩ := zBounds h
  simp only [e,← mul_sum,← mul_sub,abs_mul,abs_of_nonneg zp]
  exact (mul_le_of_le_one_left (abs_nonneg _) zu).trans (raw j hj (some i))

#print axioms withScalars
end Gap287.G41.Marked
