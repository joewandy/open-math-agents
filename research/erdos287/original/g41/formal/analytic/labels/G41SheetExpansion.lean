import G41SheetReturn
import G41SheetGeometry

noncomputable section G41DetectExpansion

/-! Signed estimate for one finite box of the original coefficient
system. The expansion identity is needed only on the original products
in the prescribed congruence classes. -/
namespace Gap287.G41.Slot.Deal
open Finset Real Roster HB HB.Dilated Detector
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {m l : ℕ} {D : Deal m l} {A : Finset (Record m l)} {q d : Roots.Assignment → ℕ}
  {c : Roots.Assignment → ℂ} {a : Main.Data} {p : Coord m l} {ρ : ℝ}
  {i j : ℕ} {b : Roots.Assignment → ℕ} {v : ℕ} {x N₀ : ℝ} {M U N : ℕ}
  {tests : List (Test (Pos m l))}

theorem dilatedSpan (g : Stage a v i j x A q d b) (h : Closed A q d tests N₀)
    (s : Windows.Size x M U N) (scale : Invoice.Scale a.b.k x)
    (height : Marked.Height a.b.k (log x)) (hm : m ≤ 5) (hl : l ≤ 10^12)
    (place : D.Placed (log x) (log N/log x) ρ p)
    (shift : Shifted (log x) ρ p) (within : ∀ t ∈ A, Within p t.2)
    (hc : ∀ E ∈ A.image Prod.fst, ‖c E‖ ≤ 1) (r : ZMod (Setup.F a.b i)) :
    Blend.DilatedSpan x (a.b.c i) M U N (Windows.target a i) r
      (fun n => ∑ t ∈ A, c t.1 * (test a i j b t n:ℂ))
      ((50*log N₀)^tests.length) := by
  obtain ⟨κ,T,z,w,budget,norm,eq⟩ := span_tests h.large tests h.bounded
  refine ⟨κ,T,z,fun k => piece g D (w k) c,budget,?_,?_⟩
  · intro k _
    have f := D.profile place shift s height scale.pos (a.b.cp i g.hi)
    have sp : 1 ≤ (D.S p:ℝ) := Nat.one_le_cast.mpr (value_pos shift.pos _)
    have e : (D.table A q d (w k) c a i j b).Intervals
        (D.bars place shift) (p .shared) (D.S p) (D.R p) :=
      D.intervals A q d (w k) c _ _ _ g.aligned within hm hl place shift
    exact certify g s scale height hm hl sp f e (norm k) hc
  intro m n on
  have r₀ : m*n ≡ a.b.T i a.b.r [MOD Setup.F a.b i] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp on.prod
  refine (separation D c g h eq (m*n)).trans ?_
  apply sum_congr rfl
  intro k _
  exact congrArg (fun z₀ => z k*z₀) (realize D (w k) c g r₀).symm

end Gap287.G41.Slot.Deal
end G41DetectExpansion
