import FiveWideCore
import OuterApplication

/-! End-to-end result on one actual level, with no supplied layout,
inverse coverage theorem or prime-count hypotheses. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical
open Real
namespace Actual

variable {N p e : ℕ} {u : ℝ} (h : Actual N p e u)
    {Q : ℕ → ℕ → Prop} {Z : ℕ → Prop}

theorem supply (l : Outer.Family (log N) u) :
    h.level.Supply (h.level.wideCells l) 1 (tolerance (log N) u) :=
  Outer.supply h.level h.scale rfl h.log_p h.scale.wide_count l

/-- If coverage fails at this level, a single prescription has many
site-disjoint and base-disjoint pairs with adjacent endpoints. -/
theorem wide (data : h.level.Compatible Q Z) (fail : ¬ h.level.Covers Q Z) :
    h.level.Packed Q Z (length N p e / (10^122 * ell (log N) * u^10 * (b (log N))^4)) := by
  obtain ⟨l⟩ := Flex.choose_frame (Outer.standard h.scale)
  exact Level.wide_from_frame h.scale rfl l (h.supply l) data fail

/-- Without adjacent short sites every residue has an inverse subset
representation even when all short sites are omitted. -/
theorem wide_free (safe : ∀ n, h.level.H Q n → ¬ h.level.H Q (n+1)) :
    h.level.Covers Q (h.level.H Q) := by
  obtain ⟨l⟩ := Flex.choose_frame (Outer.standard h.scale)
  exact Level.wide_free_from_frame h.scale rfl l (h.supply l) safe

end Actual

end Gap287.G23.Five
end
