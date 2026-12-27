import FiveHarmonic

/-! A sufficient layout for the marker and cell hypotheses. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical
open Real

namespace Level

structure Bands (g : Level) (C : Finset Cell) (y z : ℝ) : Prop where
  first : a g.L ≤ y
  second : 10^18*g.u^2*b g.L ≤ z
  row : ∀ j ∈ C, j.1.Prime ∧ 200*g.L < j.1 ∧ (j.1:ℝ) ≤ 218*g.L ∧ j.1 ≠ g.p
  range : ∀ j ∈ C, 0.45*g.x < j.2 ∧ (j.2:ℝ) ≤ g.x
  labels : ∀ j ∈ C, j.2.Prime ∨
    ∃ r ∈ markers y (4*y), ∃ c ∈ markers z (3*z), j.2 = r*c

def primes (g : Level) (y z : ℝ) :=
  markers (200*g.L) (4*(200*g.L)) ∪ markers (0.45*g.x) (4*(0.45*g.x)) ∪
  markers y (4*y) ∪ markers z (3*z)

variable {g : Level} {C : Finset Cell} {y z : ℝ}
    (layout : g.Bands C y z) (s : Scale g.L g.u) (w : g.x = width g.L g.u)

include layout s w

theorem Bands.cost : mass (g.primes y z) ≤ 0.2 := by
  have big (v : ℝ) (hv : a g.L ≤ v) : mass (markers v (4*v)) ≤ 0.02 :=
    high_cost (s.ap.trans_le hv) (s.b_low.trans (log_le_log s.ap hv))
  have row := big _ s.row_low
  have high := big (0.45*g.x) (by rw [w]; exact s.top_low)
  have first := big _ layout.first
  have bottom := s.bottom layout.second
  have second := low_cost bottom.2.1 bottom.2.2
  rw [show (0.2:ℝ) = 0.02 + 0.02 + 0.02 + 0.14 by norm_num]
  unfold primes
  refine (mass_subadd _ _).trans (add_le_add ?_ second)
  refine (mass_subadd _ _).trans (add_le_add ?_ first)
  exact (mass_subadd _ _).trans (add_le_add row high)

theorem Bands.marker {q : ℕ} (hq : q ∈ g.primes y z) : q.Prime ∧ g.M < q := by
  rcases mem_union.mp hq with abc|d
  · rcases mem_union.mp abc with ab|c
    · rcases mem_union.mp ab with i|j
      · exact ⟨(mark i).1,((s.large_a.trans_le s.row_low).trans (mark i).2)⟩
      · have lower : a g.L ≤ 0.45*g.x := by rw [w]; exact s.top_low
        exact ⟨(mark j).1,(s.large_a.trans_le lower).trans (mark j).2⟩
    · exact ⟨(mark c).1,(s.large_a.trans_le layout.first).trans (mark c).2⟩
  · exact ⟨(mark d).1,(s.bottom layout.second).1.trans (mark d).2⟩

theorem Bands.support : g.Support C (g.primes y z) := by
  refine ⟨fun _ h => (layout.marker s w h).1,fun _ h => (layout.marker s w h).2,
    layout.cost s w,?_⟩
  intro j hj
  obtain ⟨pr,lo,hi,_⟩ := layout.row j hj
  have row : j.1 ∈ markers (200*g.L) (4*(200*g.L)) :=
    in_markers pr lo (by linarith only [hi,g.lp])
  refine ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ row)),?_⟩
  rcases layout.labels j hj with prime|⟨r,hr,c,hc,eq⟩
  · obtain ⟨a,b⟩ := layout.range j hj
    have top : j.2 ∈ markers (0.45*g.x) (4*(0.45*g.x)) :=
      in_markers prime a (by linarith only [b,g.xp])
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ top)))
  · exact mem_union_right _ (mem_image.mpr ⟨(r,c),mem_product.mpr
      ⟨mem_union_left _ (mem_union_right _ hr),mem_union_right _ hc⟩,eq.symm⟩)

theorem Bands.valid : ∀ j ∈ C, g.Valid j := by
  intro j hj
  obtain ⟨pr,lo,hi,diff⟩ := layout.row j hj
  obtain ⟨hl,hu⟩ := layout.range j hj
  refine ⟨pr,lo,hi,diff,hl,hu,?_⟩
  intro q hq dv
  have support := layout.support s w
  have unit (r : ℕ) (hr : r ∈ g.primes y z) (d : q ∣ r) : g.M < q := by
    have eq := (Nat.prime_dvd_prime_iff_eq hq (support.prime _ hr)).mp d
    exact eq.symm ▸ support.high r hr
  rcases mem_union.mp (support.shape _ hj).2 with prime|product
  · exact unit _ prime dv
  obtain ⟨⟨r,c⟩,h,e⟩ := mem_image.mp product
  obtain ⟨hr,hc⟩ := mem_product.mp h
  rw [← e] at dv
  exact (hq.dvd_mul.mp dv).elim (unit _ hr) (unit _ hc)

end Level

end Gap287.G23.Five
end
