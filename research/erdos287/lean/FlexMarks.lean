import FlexInner
import OddMarkers

/-!
The support and all outer row primes lie over a common set of primes
whose total harmonic mass is small.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {n x j t : ℕ} {a b u Z X L : ℝ} (g : Frame n x a b u Z)

def outer (L : ℝ) := band (200*L) (218*L)

def Frame.markers (L : ℝ) := upper x ∪ narrow g.u ∪ broad g.v ∪ outer L

theorem Frame.marker (wide : a ≤ 200*L) (hj : j ∈ g.markers L) :
    j.Prime ∧ limit u < j := by
  rcases mem_union.mp hj with h | h
  · rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact ⟨(mem_upper.mp h).1,g.upper_large h⟩
      · exact ⟨(g.row h).1,g.row_large h⟩
    · exact ⟨(g.col h).1,g.col_large h⟩
  · have lp : 0 < L := by linarith only [wide,g.s.basic.ap]
    obtain ⟨pr,lo,_⟩ := (mem_band (by positivity : 0 ≤ 200*L) (by positivity : 0 ≤ 218*L)).mp h
    unfold limit
    exact ⟨pr,by linarith only [wide,lo,g.s.basic.wide,g.s.basic.bp,g.s.ub]⟩

theorem Frame.harmonic_bound (wide : a ≤ 200*L) : harmonic (g.markers L) < 0.1 := by
  have := g.up
  have := g.vp
  have xp : 0 < (x:ℝ) := by exact_mod_cast g.s.xp
  have lp : 0 < L := by linarith only [wide,g.s.basic.ap]
  have mass (l : ℝ) (hl : a ≤ l) : 300 ≤ log l := by
    have le := log_le_log g.s.basic.ap hl
    linarith only [le,g.s.basic.large,g.s.basic.log_a]
  have h1 : harmonic (upper x) ≤ 0.011 := by
    refine le_trans (harmonic_band (by positivity) (by linarith) (by norm_num)
      (mass (0.45*x) (by linarith only [g.s.labels,g.s.basic.ap]))) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : harmonic (narrow g.u) ≤ 0.005 := by
    refine le_trans (harmonic_band (by positivity) (by linarith) (by norm_num)
      (mass (0.99*g.u) (by linarith only [g.rows.low,g.s.basic.ap]))) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h3 : harmonic (broad g.v) ≤ 0.077 := by
    have big : 40 ≤ log (0.46*g.v) := by
      have cmp := log_le_log (show 0 < (2:ℝ)^60 by positivity)
        (show (2:ℝ)^60 ≤ 0.46*g.v by linarith only [g.low,g.qb,g.s.basic.large])
      rw [log_pow] at cmp
      norm_num at cmp
      linarith only [cmp,log_two_gt_d9]
    refine le_trans (harmonic_band (by positivity) (by linarith) (by norm_num) big) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h4 : harmonic (outer L) ≤ 0.006 := by
    refine le_trans (harmonic_band (by positivity) (by linarith) (by norm_num) (mass _ wide)) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold Frame.markers
  linarith only [h1,h2,h3,h4,harmonic_union (upper x) (narrow g.u),
    harmonic_union (upper x ∪ narrow g.u) (broad g.v),
    harmonic_union (upper x ∪ narrow g.u ∪ broad g.v) (outer L)]

/-- Exactly the marker format needed in the five-center application,
for any specified subset C of the outer product. -/
theorem Frame.support (wide : a ≤ 200*L) {C : Finset (ℕ × ℕ)}
    (sub : C ⊆ outer L ×ˢ g.sites) :
    let P := g.markers L
    (∀ q ∈ P, Nat.Prime q) ∧ (∀ q ∈ P, limit u < q) ∧
    (∑ q ∈ P, 1/(q:ℝ)) ≤ 0.2 ∧
    ∀ j ∈ C, j.1 ∈ P ∧ j.2 ∈ P ∪ (P ×ˢ P).image (fun t => t.1*t.2) := by
  refine ⟨fun _ hj => (g.marker wide hj).1,fun _ hj => (g.marker wide hj).2,
    (g.harmonic_bound wide).le.trans (by norm_num),?_⟩
  intro j hj
  obtain ⟨row,site⟩ := mem_product.mp (sub hj)
  refine ⟨mem_union_right _ row,?_⟩
  rcases mem_union.mp site with h | h
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
  obtain ⟨⟨r,c⟩,hc,eq⟩ := mem_image.mp h
  obtain ⟨hr,hc⟩ := mem_product.mp hc
  simp only [cofactor,one_mul] at eq
  exact mem_union_right _ (mem_image.mpr ⟨(r,c),mem_product.mpr
    ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ hr)),mem_union_left _ (mem_union_right _ hc)⟩,
    eq⟩)

#print axioms Frame.marker
#print axioms Frame.harmonic_bound
#print axioms Frame.support
end Gap287.G23.Flex
end
