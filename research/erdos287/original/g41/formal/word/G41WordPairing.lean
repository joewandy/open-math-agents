import G41WordModel
import G41WordSample

/-! Use the identical filtered family of moduli on the sample and in the
main term. Comparing those two sums still requires distribution estimates. -/
noncomputable section
namespace Gap287.G41.Word
open Finset Rosser
open scoped Classical
set_option maxHeartbeats 2100000

variable {a : Main.Data} {r i j : ℕ} {F : Finset Roots.Assignment}
variable {c : Roots.Assignment → ℝ} {J : Finset ℕ}

theorem samplePairs (g : Setup.Genuine a.b r) (e : Roots.Expansion a r i j F c)
    (hj : j ∈ a.test.labels) (t : ℕ) (u v : Bool) (D E z : ℝ) :
    let S := short (Setup.Z a.b.k) r a.v
    let L := long (Setup.Z a.b.k) r a.v z
    let y := a.b.T j t
    (a.unmarked {i,j} t)^2 * weight S u D (hit y) * weight L v E (hit y) =
    ∑ A ∈ F, c A * ∑ w ∈ pairs (A.image Prod.fst) S L u v D E,
      Roots.actual a A t * (if w.1.prod*w.2.prod ∣ y then sign w.1 w.2 else 0) := by
  dsimp only
  rw [e.sample,sum_mul,sum_mul]
  apply sum_congr rfl
  intro A hA
  rw [mul_assoc,mul_assoc,← mul_assoc _ (weight _ u D _),sample g (e.valid A hA) hj]

theorem modelPairs (e : Roots.Expansion a r i j F c)
    (u v : Bool) (D E z : ℝ) (pr : Primes J)
    (marks : ∀ p ∈ J, small a.v ≤ lg p ∧ z*a.v ≤ lg p) :
    let S := short (Setup.Z a.b.k) r a.v
    let L := long (Setup.Z a.b.k) r a.v z
    (∑ H ∈ S.powerset, Odds.prob S Odds.prior H *
      Tilt.hitModel a.b.k a.v a.R {i,j} H * weight S u D (Odds.flag H)) *
      weight L v E Odds.prior * (∏ p ∈ J, Odds.prior p) =
    ∑ A ∈ F, c A * ∑ w ∈ pairs (A.image Prod.fst) S L u v D E,
      sign w.1 w.2 / ((modulus (A.image Prod.fst) w.1 w.2 J).totient:ℝ) := by
  dsimp only
  rw [actualJoint e (actualBlocks a r z pr marks)]
  simp only [filtered]

#print axioms samplePairs
#print axioms modelPairs
end Gap287.G41.Word
