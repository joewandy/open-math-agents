import G41WordJoint
import G41WordRules

/-! Apply the projection identity to every term in the actual expansion of
the two-label square. Each prime conflict is removed before summation. -/
noncomputable section
namespace Gap287.G41.Word
open Finset Rosser
open scoped Classical
set_option maxHeartbeats 2200000

variable {a : Main.Data} {r i j : ℕ} {F : Finset Roots.Assignment}
variable {c : Roots.Assignment → ℝ} {S L J : Finset ℕ}

theorem linear (e : Roots.Expansion a r i j F c) (S : Finset ℕ) (u : Bool) (D : ℝ) :
    (∑ H ∈ S.powerset, Odds.prob S Odds.prior H *
      Tilt.hitModel a.b.k a.v a.R {i,j} H * weight S u D (Odds.flag H)) =
    ∑ A ∈ F, c A * ∑ H ∈ S.powerset,
      Odds.prob S Odds.prior H * Roots.mean A H * weight S u D (Odds.flag H) := by
  simp only [e.model,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro H _
  ring

theorem actualJoint (e : Roots.Expansion a r i j F c)
    (b : Blocks (short (Setup.Z a.b.k) r a.v) L J) (u v : Bool) (D E : ℝ) :
    let P := short (Setup.Z a.b.k) r a.v
    (∑ H ∈ P.powerset, Odds.prob P Odds.prior H *
      Tilt.hitModel a.b.k a.v a.R {i,j} H * weight P u D (Odds.flag H)) *
      weight L v E Odds.prior * (∏ p ∈ J, Odds.prior p) =
    ∑ A ∈ F, c A * ∑ s ∈ rules P u D, ∑ l ∈ rules L v E, entry (A.image Prod.fst) s l J := by
  dsimp only
  rw [linear e,sum_mul,sum_mul]
  apply sum_congr rfl
  intro A hA
  have h := e.valid A hA
  rw [mul_assoc,mul_assoc,← mul_assoc _ (weight L v E Odds.prior),joint b h.inj (projected h)]

#print axioms linear
#print axioms actualJoint
end Gap287.G41.Word
