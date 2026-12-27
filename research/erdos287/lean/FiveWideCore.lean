import FiveWideAmplify
import FiveWideSupport

/-! The bridge from a single supplied wide layout to the level conclusion. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level

variable {g : Level} {Q : ℕ → ℕ → Prop} {Z : ℕ → Prop}

theorem wide_from_frame (s : Scale g.L g.u) (w : g.x = width g.L g.u)
    (l : Outer.Family g.L g.u) (supply : g.Supply (g.wideCells l) 1 (tolerance g.L g.u))
    (data : g.Compatible Q Z) (fail : ¬ g.Covers Q Z) :
    g.Packed Q Z g.target :=
  wide_failure s w (wideSupport s l) (wideValid w l) supply data fail

theorem target_positive (s : Scale g.L g.u) : 0 < g.target := by
  have ep := s.ep
  have bp := s.bp
  have up := g.up
  exact div_pos g.kp (by positivity)

theorem wide_free_from_frame (s : Scale g.L g.u) (w : g.x = width g.L g.u)
    (l : Outer.Family g.L g.u) (supply : g.Supply (g.wideCells l) 1 (tolerance g.L g.u))
    (safe : ∀ n, g.H Q n → ¬ g.H Q (n+1)) :
    g.Covers Q (g.H Q) := by
  have data : g.Compatible Q (g.H Q) :=
    ⟨fun _ h => h,fun n a _ => Or.inr (safe n a)⟩
  by_contra fail
  have many := wide_from_frame s w l supply data fail
  obtain ⟨n,hn,hn',_⟩ := many.exists_pair (target_positive s).le
  exact safe n hn hn'

end Level

end Gap287.G23.Five
end
