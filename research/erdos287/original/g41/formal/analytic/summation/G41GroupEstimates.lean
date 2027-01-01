import G41GroupBins

noncomputable section G41DetectPaid

/-! The two estimates on a single group of original words. The core
and auxiliary factors cannot be chosen after seeing a coefficient
of the finite comparison expansion. -/
namespace Gap287.G41.Slot.Grouping
open Finset Real Rosser HB Deal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {m l n h : ℕ} {f : Input m} {w : Raw} {T : Finset Raw}
    {q d : PartSize} {c : Roots.Assignment → ℝ}
    {C : Cut m l} {D : Deal m l} {p : Coord m l} {ρ : ℝ} {M U N : ℕ}
    (a : Legal f) (r : Group f n h l T) (s₀ : Split f q d)
    (e : Roots.Expansion f.a f.v f.i f.j f.F c)
    (hn : n < Blend.lengths (log f.x)) (hl : l ≤ 10^12) (full : T.Nonempty)

def one : PartSize := fun _ => 1

theorem simple (f : Input m) : Split f Smooth.auxMod one :=
  fun _ _ => mul_one _

include a r e hn hl full in
theorem smoothGroup (big : Family.threshold (Family.exponent 4083 4079) ≤ f.a.M)
    (place : C.Placed (log f.x) p)
    (band : ∀ t ∈ labels m l T Smooth.auxMod one, Within p t.2) :
    Blend.SmoothSpan Roots.Assignment f.x (256*Thin.Y f.x) (sum f c T)
      (Blend.box (log f.x)) := by
  obtain ⟨_,_,h₀,_⟩ := stage a r (simple f) full hl
  have k := Cut.replete C h₀.large h₀.bounded h₀.coords (alignment m l T Smooth.auxMod one)
    (fun E g _ u v x => h₀.all E (by simpa only [mem_image] using g) _ u v x)
  apply lift a r Smooth.auxMod one hl
  exact k.smoothSpan a.genuine big a.hi a.hj a.ne a.scale.last a.scale.lo a.marked hl
    place band (word f) (fun _ h => usable a r (simple f) h)
    (fun E g => price a r (q:=Smooth.auxMod) (d:=one) e hn E
      (by simpa only [mem_image] using g))

include a r s₀ e hn hl full in
theorem signedGroup (s : Windows.Size f.x M U N) (scale : Invoice.Scale f.a.b.k f.x)
    (place : D.Placed (log f.x) (log N/log f.x) ρ p)
    (shift : Shifted (log f.x) ρ p) (band : ∀ t ∈ labels m l T q d, Within p t.2)
    (z : ZMod (Setup.F f.a.b f.i)) :
    Blend.DilatedSpan f.x (f.a.b.c f.i) M U N (Windows.target f.a f.i) z
      (sum f c T) (Blend.box (log f.x)) := by
  obtain ⟨b,g,h₀,eq⟩ := stage a r s₀ full hl
  apply lift a r q d hl
  have px : ∀ E ∈ (labels m l T q d).image Prod.fst, ‖rate f c h l E‖ ≤ 1 :=
    price a r e hn
  refine (dilatedSpan g h₀ s scale a.scale.last a.marked hl place shift band px z).congr ?_
  intro m n _
  apply sum_congr rfl
  intro t ht
  rw [eq t ht]

end Gap287.G41.Slot.Grouping
end G41DetectPaid
