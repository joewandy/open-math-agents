import G41SheetEdges

noncomputable section G41DetectCertificate

/-! A direct application of the signed inequality to a recombined
table. The size profile is independent of the expansion index. -/
namespace Gap287.G41.Slot.Deal
open Finset Real Roster HB HB.Dilated Detector Detector.Chart Detector.Sheet
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000

variable {m l : ℕ} {D : Deal m l} {A : Finset (Record m l)} {q d : Roots.Assignment → ℕ}
  {w : Pos m l → ℕ → ℂ} {c : Roots.Assignment → ℂ} {a : Main.Data}
  {i j : ℕ} {b : Roots.Assignment → ℕ} {v : ℕ} {x Q S R : ℝ}
  {M U N : ℕ} {o : Bars (log x)} (g : Stage a v i j x A q d b)

local notation "Z" => D.table A q d w c a i j b

def piece (D : Deal m l) (w : Pos m l → ℕ → ℂ) (c : Roots.Assignment → ℂ) :
    Piece where
  I := RowAt m l
  J := Section m l
  f := (D.table A q d w c a i j b).family (sound D w c g)
  fixedWeight := (D.table A q d w c a i j b).outerWeight

theorem certify (s : Windows.Size x M U N) (t : Invoice.Scale a.b.k x)
    (h : Marked.Height a.b.k (log x)) (hm : m ≤ 5) (hl : l ≤ 10^12)
    (sp : 1 ≤ S) (f : Binding.Profile o Q S R ((a.b.c i:ℝ)*M) N)
    (u : (Z).Intervals o Q S R) (hw : ∀ i n, ‖w i n‖ ≤ 1)
    (hc : ∀ E ∈ A.image Prod.fst, ‖c E‖ ≤ 1) :
    HB.Dilated.Ready x (Setup.F a.b i) N ((a.b.c i:ℝ)*M) (piece g D w c) := by
  have count : (Z).Counts (Double.LabelCount.m (log x)) :=
    D.counts A q d w c b _ _ h hm hl g.setup g.hi g.valid g.cls g.split (charges D w c g h)
  have fees : (Z).Fees := D.weight A q d w c _ _ _ hw hc
  let e := sound D w c g
  exact HB.Dilated.ready (i:=i) (j:=j) (p:=(Z).plans e) (fixedWeight:=(Z).outerWeight) s t h g.setup g.hi g.hj g.ne sp f (Roster.Data.bill e u fees h count f.rp)
    (Roster.Data.chosen e u fees) (Roster.Data.outer e u) (selected D w c g e)
    (Roster.Data.ranges e u fees h count (cop D w c g e)) (Roster.Data.ends e u)
    (fun r hr => fees.shared _ (Roster.Data.row hr))

end Gap287.G41.Slot.Deal
end G41DetectCertificate
