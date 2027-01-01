import G41HBEnds

/-! Supply the first-square estimate for one separated family from
its supported labels and the two plans for complementary products.
The logarithmic and short-conductor bounds are discharged here. -/
noncomputable section
namespace Gap287.G41.HB.Dilated
open Finset Real Gap287.G41.Double Detector Detector.Chart Detector.Sheet
open scoped Classical
set_option maxHeartbeats 3700000

variable {I J A B Y Z : Type} {F M U N i j r m n d : ℕ} {b : Forms}
    {x Q S R : ℝ} {o : Bars (log x)} {f : Double.Family I J}
    {p : Plans f (Smooth.signedRoot b i j) A Y B Z} {fixedWeight : I → ℂ}

theorem ready (s : Windows.Size x M U N) (t : Invoice.Scale b.k x)
    (h : Marked.Height b.k (log x)) (genuine : Setup.Genuine b r)
    (hi : i ∈ range b.k) (hj : j ∈ range b.k) (ne : i ≠ j)
    (sp : 1 ≤ S) (g : Binding.Profile o Q S R ((b.c i:ℝ)*M) N)
    (price : Binding.Inventory o R p m n) (ch : Binding.Chosen o p)
    (z : Binding.Outer o Q S p) (sel : Shifts.Selected b i (log x) f)
    (e : Ranges p F S R (log x) d) (a : Ends o p)
    (fw : ∀ u ∈ f.outside, ‖fixedWeight u‖ ≤ 1) :
    Ready x F N ((b.c i:ℝ)*M) ⟨I,J,f,fixedWeight⟩ := by
  refine ⟨fw,?_⟩
  intro mp γ prepared spread β support en
  have qm := moving_guard s g
  have sn := survives g
  obtain ⟨rp,rl⟩ := inner_scale s g
  let layout := e.layout h sel sp rp mp qm rl
  exact Binding.weighted t g mp layout (e.su h sp)
    (prepared S ⌊2*R⌋₊ sp sn) sn qm (scaled_max s h t.pos hi) (s.short h)
    (sel.targets h layout) (sel.hits h t.pos hi s mp e.mult) β support en
    (signed_ne genuine hi hj ne) (signed_size h hi hj) price ch z
    (a.edged h g e ch z spread)

#print axioms ready
end Gap287.G41.HB.Dilated
end
