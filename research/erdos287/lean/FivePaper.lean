import FiveBands

/-! The particular inner prime ranges used in the paper. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level

structure PaperCell (g : Level) (j : Cell) : Prop where
  row : j.1.Prime ∧ 200*g.L < j.1 ∧ (j.1:ℝ) ≤ 218*g.L ∧ j.1 ≠ g.p
  label : (j.2.Prime ∧ 0.91*g.x < j.2 ∧ (j.2:ℝ) ≤ g.x) ∨
    ∃ r c : ℕ, r.Prime ∧ 20*a g.L < r ∧ (r:ℝ) ≤ 30*a g.L ∧ c.Prime ∧
      0.024*g.x/a g.L < c ∧ (c:ℝ) ≤ 0.030*g.x/a g.L ∧ j.2 = r*c

variable {g : Level} {C : Finset Cell}
    (s : Scale g.L g.u) (w : g.x = width g.L g.u)

include s w in
theorem paper_bands (cells : ∀ j ∈ C, g.PaperCell j) :
    g.Bands C (20*a g.L) (0.024*g.x/a g.L) := by
  have ap := s.ap
  have xp := g.xp
  refine ⟨by linarith,?_,fun j hj => (cells j hj).row,?_,?_⟩
  · apply (le_div_iff₀ ap).mpr
    have hi : 10^23*g.u^2*a g.L*b g.L ≤ g.x := by rw [w]; exact Nat.le_ceil _
    linarith only [hi,xp]
  · intro j hj
    rcases (cells j hj).label with ⟨_,lo,hi⟩|⟨r,c,_,rl,ru,_,cl,cu,eq⟩
    · exact ⟨by linarith only [lo,xp],hi⟩
    rw [eq,Nat.cast_mul]
    have bound := mul_le_mul_of_nonneg_right rl.le (Nat.cast_nonneg c)
    have upper := mul_le_mul_of_nonneg_right ru (Nat.cast_nonneg c)
    have low := (div_lt_iff₀ ap).mp cl
    have high := (le_div_iff₀ ap).mp cu
    constructor
    · linarith only [xp,bound,low]
    · linarith only [xp,upper,high]
  · intro j hj
    rcases (cells j hj).label with ⟨pr,_,_⟩|⟨r,c,pr,rl,ru,pc,cl,cu,eq⟩
    · exact Or.inl pr
    refine Or.inr ⟨r,in_markers pr rl (by linarith only [ap,ru]),c,in_markers pc cl ?_,eq⟩
    rw [← mul_div_assoc]
    exact cu.trans (div_le_div_of_nonneg_right (by linarith only [xp]) ap.le)

end Level

end Gap287.G23.Five
end
