import FiveConstant
import FivePaper

/-! The exact geometric consequence of failure on a nonshort level.
The outer inverse-sum supply is a hypothesis at dilation one. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical
open Real

namespace Actual

variable {N p e : ℕ} {u y z : ℝ} {C : Finset Cell} {P : Finset ℕ}
    {Q : ℕ → ℕ → Prop} {Z : ℕ → Prop} (h : Actual N p e u)

/-- For a supplied marker set, the direct interface to other layouts. -/
theorem necessary (support : h.level.Support C P)
    (cells : ∀ j ∈ C, h.level.Valid j)
    (outer : h.level.Supply C 1 (tolerance (log N) u))
    (data : h.level.Compatible Q Z) (fail : ¬ h.level.Covers Q Z) :
    h.level.Packed Q Z (length N p e / (10^122 * ell (log N) * u^10 * (b (log N))^4)) := by
  have nn := (mul_nonneg (by norm_num) h.scale.up.le).trans h.scale.tolerance_big
  obtain ⟨W,many,rest⟩ := Level.amplified support cells outer nn data fail
  have s : Scale h.level.L h.level.u := h.scale
  have step := Level.compare (g := h.level) s rfl
  exact ⟨W,step.trans_lt many,rest⟩

/-- It suffices to give the rows and two inner factor bands. -/
theorem bands (layout : h.level.Bands C y z)
    (outer : h.level.Supply C 1 (tolerance (log N) u))
    (data : h.level.Compatible Q Z) (fail : ¬ h.level.Covers Q Z) :
    h.level.Packed Q Z (length N p e / (10^122 * ell (log N) * u^10 * (b (log N))^4)) :=
  h.necessary (layout.support h.scale rfl) (layout.valid h.scale rfl) outer data fail

/-- Main theorem for the exact prime intervals of the paper. -/
theorem paper (cells : ∀ j ∈ C, h.level.PaperCell j)
    (outer : h.level.Supply C 1 (tolerance (log N) u))
    (data : h.level.Compatible Q Z) (fail : ¬ h.level.Covers Q Z) :
    h.level.Packed Q Z (length N p e / (10^122 * ell (log N) * u^10 * (b (log N))^4)) :=
  h.bands (Level.paper_bands h.scale rfl cells) outer data fail

/-- Absence of an adjacent pair of short sites ensures full inverse coverage
when every short site is omitted. -/
theorem free (cells : ∀ j ∈ C, h.level.PaperCell j)
    (outer : h.level.Supply C 1 (tolerance (log N) u))
    (safe : ∀ n, h.level.H Q n → ¬ h.level.H Q (n+1)) :
    h.level.Covers Q (h.level.H Q) := by
  have layout := Level.paper_bands (g := h.level) h.scale rfl cells
  have enough : 3 ≤ tolerance (log N) u := by
    linarith only [h.scale.min,h.scale.tolerance_big]
  exact Level.unblocked (layout.valid h.scale rfl) outer enough safe

end Actual

end Gap287.G23.Five
end
