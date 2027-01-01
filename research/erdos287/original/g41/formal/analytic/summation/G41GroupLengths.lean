import G41GroupPlacement

noncomputable section G41DetectComplete

/-! Recover uniform estimates for every fixed triple of lengths. -/
namespace Gap287.G41.Slot.Grouping
open Finset Real Rosser HB Deal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {m n h l M U N : ℕ} {f : Input m} {c : Roots.Assignment → ℝ}
    (a : Legal f) (e : Roots.Expansion f.a f.v f.i f.j f.F c)
    (hn : n < Blend.lengths (log f.x)) (hl : l ≤ 10^12)

theorem absorb (a : Legal f) : Blend.codeCost (log f.x) ≤ Blend.batchCost (log f.x) := by
  have one : 1 ≤ Blend.slots (log f.x) :=
    one_le_pow₀ (Nat.one_le_cast.mpr (Nat.succ_pos _))
  rw [Blend.batchCost,sq,mul_assoc]
  exact le_mul_of_one_le_left (Blend.cost_pos a.scale.last).le one

include a e hn hl in
theorem smooth (h₀ : ℕ) (big : Family.threshold (Family.exponent 4083 4079) ≤ f.a.M)
    (split : Splittable f l) :
    Blend.SmoothSpan Roots.Assignment f.x (256*Thin.Y f.x)
      (sum f c (f.terms n h₀ l)) (Blend.batchCost (log f.x)) := by
  have g := initial f n h₀ l
  apply Blend.Span.mono _ (absorb a)
  apply inner a g (simple f) hl
  intro p full
  obtain ⟨C,place⟩ := smoothPlace a g split full
  exact smoothGroup a (g.next _ _ p) e hn hl full big place (within a g (simple f) p)

include a e hn hl in
theorem signed (h₀ : ℕ) (scale : Invoice.Scale f.a.b.k f.x)
    (s : Windows.Size f.x M U N) (fit : Assignable f l (log N/log f.x))
    (z : ZMod (Setup.F f.a.b f.i)) :
    Blend.DilatedSpan f.x (f.a.b.c f.i) M U N (Windows.target f.a f.i) z
      (sum f c (f.terms n h₀ l)) (Blend.batchCost (log f.x)) := by
  have g := initial f n h₀ l
  apply outer a g (simple f) hl
  intro p full
  obtain ⟨ρ,D,place⟩ := signedPlace a g fit full
  have h₁ := g.next Smooth.auxMod one p
  have split := divide a place
  apply inner a h₁ split hl
  intro p' full'
  have new := place.exchange (moved full'.choose_spec)
  have z₀ := shifted a h₁ hl place full'
  exact signedGroup a (h₁.next _ _ p') split e hn hl full' s scale new z₀
    (within a h₁ split p') z

end Gap287.G41.Slot.Grouping
end G41DetectComplete
