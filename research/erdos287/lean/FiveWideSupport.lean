import FiveWideCells
import FiveWideCount
import FiveHarmonic
import OuterScale

/-! The original inner support and all wide outer rows. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical
open Real Rect Flex

namespace Level

def wideRows (g : Level) := OddSupport.band (90*g.L) (218*g.L)
def wideCells (g : Level) (l : Outer.Family g.L g.u) :=
  (g.wideRows.erase g.p) ×ˢ l.sites
def widePrimes (g : Level) (l : Outer.Family g.L g.u) := l.markers g.L ∪ g.wideRows

variable {g : Level} (s : Five.Scale g.L g.u) (w : g.x = width g.L g.u)
    (l : Outer.Family g.L g.u) {r : ℕ}

theorem wideRow (hr : r ∈ g.wideRows) :
    r.Prime ∧ 90*g.L < r ∧ (r:ℝ) ≤ 218*g.L := by
  have lp := g.lp
  exact (OddSupport.mem_band (by positivity) (by positivity)).mp hr

include s

theorem wideHarmonic : OddSupport.harmonic (g.widePrimes l) ≤ 0.2 := by
  have lp := g.lp
  have bottom : 300 ≤ log (90*g.L) :=
    (show 300 ≤ ell g.L by linarith [s.large]).trans (log_le_log lp (by linarith only [lp]))
  have extra : OddSupport.harmonic g.wideRows ≤ 0.1 := by
    refine le_trans (OddSupport.harmonic_band (by positivity) (by linarith)
      (by norm_num) bottom) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [lp]
  have old := l.harmonic_bound s.row_low
  exact (OddSupport.harmonic_union _ _).trans (by linarith only [extra,old])

theorem wideMarker (hr : r ∈ g.widePrimes l) : r.Prime ∧ g.M < r := by
  rcases mem_union.mp hr with old|row
  · exact l.marker s.row_low old
  obtain ⟨prime,low,_⟩ := wideRow row
  have cap : g.M ≤ g.L := by
    have bound : g.M*width g.L g.u ≤ g.L := Outer.room s
    exact (le_mul_of_one_le_right (by linarith [g.mp]) s.width_one).trans bound
  exact ⟨prime,by linarith only [cap,low,g.lp]⟩

theorem wideSupport : g.Support (g.wideCells l) (g.widePrimes l) := by
  refine ⟨fun _ hr => (wideMarker s l hr).1,fun _ hr => (wideMarker s l hr).2,
    wideHarmonic s l,?_⟩
  intro j hj
  obtain ⟨row,site⟩ := mem_product.mp hj
  refine ⟨mem_union_right _ (mem_erase.mp row).2,?_⟩
  rcases mem_union.mp site with h|h
  · have top : j.2 ∈ l.markers g.L :=
      mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    exact mem_union_left _ (mem_union_left _ top)
  obtain ⟨⟨r,c⟩,product,eq⟩ := mem_image.mp h
  obtain ⟨hr,hc⟩ := mem_product.mp product
  simp only [cofactor,one_mul] at eq
  have u : r ∈ l.markers g.L := mem_union_left _ (mem_union_left _ (mem_union_right _ hr))
  have v : c ∈ l.markers g.L := mem_union_left _ (mem_union_right _ hc)
  exact mem_union_right _ (mem_image.mpr ⟨(r,c),mem_product.mpr
    ⟨mem_union_left _ u,mem_union_left _ v⟩,eq⟩)

omit s in
include w in
theorem wideValid : ∀ j ∈ g.wideCells l, g.WideValid j := by
  intro j hj
  obtain ⟨row,site⟩ := mem_product.mp hj
  obtain ⟨diff,prime⟩ := mem_erase.mp row
  obtain ⟨pr,lo,hi⟩ := wideRow prime
  obtain ⟨_,hl,hh⟩ := l.site site
  refine ⟨pr,lo,hi,diff,?_,?_,fun _ hq dv => l.rough site hq dv⟩
  · rw [w]; exact hl
  · rw [w]; exact Nat.cast_le.mpr hh

end Level

end Gap287.G23.Five
end
