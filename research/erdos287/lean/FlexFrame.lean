import FlexNarrow
import FlexProfile

/-!
Choose a narrow row interval, then use all columns in a wider band.
This gives labels that are either prime or a product of two primes.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

structure Frame (n x : ℕ) (a b q Z : ℝ) where
  s : Profile n x a b q Z
  u : ℝ
  v : ℝ
  rows : Rich (10000*a) u
  scale : u*v = x
  low : 10^19*q^2*b ≤ v
  high : v ≤ 4*10^19*q^2*b

variable {n x p j r c : ℕ} {a b q Z : ℝ}

theorem Profile.labels (s : Profile n x a b q Z) : 100000*a ≤ x := by
  have bb : 1 ≤ q^2*b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.base)
    (by linarith [s.basic.large])
  linarith only [s.lower,mul_le_mul_of_nonneg_right bb s.basic.ap.le,s.basic.ap]

theorem choose_frame (s : Profile n x a b q Z) : Nonempty (Frame n x a b q Z) := by
  obtain ⟨u,ru⟩ := select_rich (y := 10000*a) (by linarith only [s.basic.wide,s.basic.large])
  have up : 0 < u := by linarith only [ru.low,s.basic.ap]
  have pp := mul_pos (sq_pos_of_pos s.up) s.basic.bp
  have small : 10^19*q^2*b ≤ x/u := by
    rw [le_div_iff₀ up]
    linarith only [mul_le_mul_of_nonneg_left ru.high pp.le,s.lower]
  have big : (x:ℝ)/u ≤ 4*10^19*q^2*b := by
    rw [div_le_iff₀ up]
    linarith only [mul_le_mul_of_nonneg_left ru.low pp.le,s.upper,mul_pos s.basic.ap pp]
  exact ⟨⟨s,u,x/u,ru,mul_div_cancel₀ _ up.ne',small,big⟩⟩

variable (g : Frame n x a b q Z)

def Frame.products := cofactors 1 (narrow g.u) (broad g.v)

def Frame.sites := upper x ∪ g.products

theorem Frame.up : 0 < g.u := by linarith only [g.rows.low,g.s.basic.ap]

include g in
theorem Frame.qb : b ≤ q^2*b := by
  simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ g.s.base (n := 2)) g.s.basic.bp.le

theorem Frame.vp : 0 < g.v := by linarith only [g.low,g.qb,g.s.basic.bp]

theorem Frame.cols : 0.006*g.v ≤ ∑ p ∈ broad g.v, log (p:ℝ) :=
  broad_weight (by linarith only [g.low,g.qb,g.s.basic.large])

theorem Frame.row (hr : r ∈ narrow g.u) :
    r.Prime ∧ 2800*a < (r:ℝ) ∧ (r:ℝ) ≤ 10000*a := by
  obtain ⟨pr,lo,hi⟩ := (mem_band (l := 0.99*g.u) (by linarith [g.up]) g.up.le).mp hr
  exact ⟨pr,by linarith only [lo,g.rows.low],hi.trans g.rows.high⟩

theorem Frame.col (hc : c ∈ broad g.v) :
    c.Prime ∧ 4*10^18*q^2*b < (c:ℝ) ∧ (c:ℝ) ≤ 4*10^19*q^2*b := by
  obtain ⟨pr,lo,hi⟩ := (mem_band (l := 0.46*g.v) (by linarith [g.vp]) g.vp.le).mp hc
  exact ⟨pr,by linarith only [lo,g.low,g.qb,g.s.basic.bp],hi.trans g.high⟩

theorem Frame.cell (hr : r ∈ narrow g.u) (hc : c ∈ broad g.v) :
    Odd (r*c) ∧ 0.45*x < (r:ℝ)*c ∧ (r:ℝ)*c ≤ x := by
  have u := g.up
  have v := g.vp
  obtain ⟨rp,rl,ru⟩ := (mem_band (l := 0.99*g.u) (by positivity) u.le).mp hr
  obtain ⟨cp,cl,cu⟩ := (mem_band (l := 0.46*g.v) (by positivity) v.le).mp hc
  have smallr : 2 < (r:ℝ) := by linarith only [(g.row hr).2.1,g.s.basic.ba,g.s.basic.large]
  have smallc : 2 < (c:ℝ) := by linarith only [(g.col hc).2.1,g.qb,g.s.basic.large]
  have ro := rp.odd_of_ne_two (by exact_mod_cast smallr.ne')
  have co := cp.odd_of_ne_two (by exact_mod_cast smallc.ne')
  have low := mul_le_mul rl.le cl.le (by positivity) (by positivity)
  have hi := mul_le_mul ru cu (by positivity) u.le
  exact ⟨ro.mul co,by linarith only [low,g.scale,mul_pos u v],hi.trans g.scale.le⟩

theorem Frame.site (hj : j ∈ g.sites) : Odd j ∧ 0.45*x < (j:ℝ) ∧ j ≤ x := by
  rcases mem_union.mp hj with hj | hj
  · obtain ⟨pr,lo,hi⟩ := mem_upper.mp hj
    have large : 2 < (j:ℝ) := by linarith only [g.s.xlarge,g.s.basic.ba,g.s.basic.large,lo]
    exact ⟨pr.odd_of_ne_two (by exact_mod_cast large.ne'),lo,hi⟩
  · obtain ⟨⟨r,c⟩,h,rfl⟩ := mem_image.mp hj
    obtain ⟨hr,hc⟩ := mem_product.mp h
    obtain ⟨odd,lo,hi⟩ := g.cell hr hc
    simp only [cofactor,one_mul,Nat.cast_mul]
    exact ⟨odd,lo,by exact_mod_cast hi⟩

theorem Frame.top_disjoint : Disjoint (upper x) g.products := by
  refine disjoint_left.mpr fun j ht hp => ?_
  obtain ⟨⟨r,c⟩,h,rfl⟩ := mem_image.mp hp
  obtain ⟨hr,_⟩ := mem_product.mp h
  obtain ⟨pr,lo,_⟩ := mem_upper.mp ht
  have div : r ∣ cofactor 1 (r,c) := dvd_mul_of_dvd_left (dvd_mul_left r 1) c
  have eq := (Nat.prime_dvd_prime_iff_eq (g.row hr).1 pr).mp div
  rw [← eq] at lo
  linarith only [lo,(g.row hr).2.2,g.s.labels,g.s.basic.ap]

theorem Frame.bands_disjoint : Disjoint (narrow g.u) (broad g.v) := by
  refine disjoint_left.mpr fun j h1 h2 => ?_
  linarith only [(g.row h1).2.1,(g.col h2).2.2,g.s.wide,g.qb,g.s.basic.bp]

#print axioms Profile.labels
#print axioms choose_frame
#print axioms Frame.up
#print axioms Frame.qb
#print axioms Frame.vp
#print axioms Frame.cols
#print axioms Frame.row
#print axioms Frame.col
#print axioms Frame.cell
#print axioms Frame.site
#print axioms Frame.top_disjoint
#print axioms Frame.bands_disjoint
end Gap287.G23.Flex
end
