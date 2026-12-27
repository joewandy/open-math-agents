import OddElementary

/-!
Choose two narrow prime bands and an odd common dilation. The support
is fixed before p is chosen, and its products occupy the original window.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real Rect
open scoped Classical

structure Layout (n x : ℕ) (a b Z : ℝ) where
  s : Scale n x a b Z
  u : ℝ
  v : ℝ
  rows : Dense (200*a) u
  cols : Dense (50000*b) v
  d : ℕ
  odd : Odd d
  small : d ≤ 69
  low : 0.8*(x:ℝ) < d*(u*v)
  high : (d:ℝ)*(u*v) ≤ x

variable {n x p j r c : ℕ} {a b Z : ℝ}

theorem odd_multiplier {y : ℝ} (lo : 10 ≤ y) (hi : y ≤ 69) :
    ∃ d : ℕ, Odd d ∧ d ≤ 69 ∧ y-2 < (d:ℝ) ∧ (d:ℝ) ≤ y := by
  let k := ⌊(y-1)/2⌋₊
  have kl : (k:ℝ) ≤ (y-1)/2 := Nat.floor_le (by linarith)
  have ku : (y-1)/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨2*k+1,⟨k,rfl⟩,?_,?_,?_⟩
  · exact_mod_cast (show 2*(k:ℝ)+1 ≤ 69 by linarith)
  · push_cast
    linarith
  · push_cast
    linarith

theorem choose_layout (s : Scale n x a b Z) : Nonempty (Layout n x a b Z) := by
  obtain ⟨u,ru⟩ := select_part (y := 200*a) (by linarith only [s.wide,s.large])
  obtain ⟨v,cv⟩ := select_part (y := 50000*b) (by linarith only [s.large])
  have up : 0 < u := by linarith only [ru.low,s.ap]
  have vp : 0 < v := by linarith only [cv.low,s.bp]
  have small : 10*(u*v) ≤ x := by
    have ub := mul_le_mul ru.high cv.high vp.le (up.le.trans ru.high)
    linarith only [ub,s.lower]
  have big : (x:ℝ) ≤ 69*(u*v) := by
    have lb := mul_le_mul ru.low cv.low (by linarith only [s.bp]) up.le
    linarith only [lb,s.upper,mul_pos s.ap s.bp]
  have pos := mul_pos up vp
  obtain ⟨d,odd,cap,dl,dh⟩ := odd_multiplier ((le_div_iff₀ pos).mpr small)
    ((div_le_iff₀ pos).mpr big)
  have dl' := (div_lt_iff₀ pos).mp (show (x:ℝ)/(u*v) < d+2 by linarith)
  exact ⟨⟨s,u,v,ru,cv,d,odd,cap,by linarith only [dl',small],(le_div_iff₀ pos).mp dh⟩⟩

variable (g : Layout n x a b Z)

def Layout.products := cofactors g.d (part g.u) (part g.v)

def Layout.sites := upper x ∪ g.products

def Layout.markers := upper x ∪ part g.u ∪ part g.v

theorem Layout.up : 0 < g.u := by linarith only [g.rows.low,g.s.ap]

theorem Layout.vp : 0 < g.v := by linarith only [g.cols.low,g.s.bp]

theorem Layout.row (hr : r ∈ part g.u) :
    r.Prime ∧ 60*a < (r:ℝ) ∧ (r:ℝ) ≤ 200*a := by
  obtain ⟨pr,lo,hi⟩ := (mem_band (l := 0.75*g.u) (by linarith [g.up]) g.up.le).mp hr
  exact ⟨pr,by linarith only [lo,g.rows.low],hi.trans g.rows.high⟩

theorem Layout.col (hc : c ∈ part g.v) :
    c.Prime ∧ 15000*b < (c:ℝ) ∧ (c:ℝ) ≤ 50000*b := by
  obtain ⟨pr,lo,hi⟩ := (mem_band (l := 0.75*g.v) (by linarith [g.vp]) g.vp.le).mp hc
  exact ⟨pr,by linarith only [lo,g.cols.low],hi.trans g.cols.high⟩

theorem Layout.cell (hr : r ∈ part g.u) (hc : c ∈ part g.v) :
    Odd (g.d*r*c) ∧ 0.45*x < (g.d:ℝ)*r*c ∧ (g.d:ℝ)*r*c ≤ x := by
  have u := g.up
  have v := g.vp
  obtain ⟨rp,rl,ru⟩ := (mem_band (l := 0.75*g.u) (by positivity) u.le).mp hr
  obtain ⟨cp,cl,cu⟩ := (mem_band (l := 0.75*g.v) (by positivity) v.le).mp hc
  have smallr : 2 < (r:ℝ) := by linarith only [(g.row hr).2.1,g.s.ba,g.s.large]
  have smallc : 2 < (c:ℝ) := by linarith only [(g.col hc).2.1,g.s.large]
  have ro := rp.odd_of_ne_two (by exact_mod_cast smallr.ne')
  have co := cp.odd_of_ne_two (by exact_mod_cast smallc.ne')
  have low := mul_le_mul rl.le cl.le (by positivity) (by positivity)
  have hi := mul_le_mul ru cu (by positivity) u.le
  have dn := Nat.cast_nonneg (α := ℝ) g.d
  exact ⟨(g.odd.mul ro).mul co,by linarith only [g.low,mul_le_mul_of_nonneg_left low dn],
    by linarith only [g.high,mul_le_mul_of_nonneg_left hi dn]⟩

theorem Layout.site (hj : j ∈ g.sites) : Odd j ∧ 0.45*x < (j:ℝ) ∧ j ≤ x := by
  rcases mem_union.mp hj with hj | hj
  · obtain ⟨pr,lo,hi⟩ := mem_upper.mp hj
    have large : 2 < (j:ℝ) := by linarith only [g.s.xlarge,g.s.ba,g.s.large,lo]
    exact ⟨pr.odd_of_ne_two (by exact_mod_cast large.ne'),lo,hi⟩
  · obtain ⟨⟨r,c⟩,h,rfl⟩ := mem_image.mp hj
    obtain ⟨hr,hc⟩ := mem_product.mp h
    obtain ⟨odd,lo,hi⟩ := g.cell hr hc
    exact ⟨odd,by simpa only [cofactor,Nat.cast_mul] using lo,by
      change g.d*r*c ≤ x
      exact_mod_cast hi⟩

theorem Layout.top_disjoint : Disjoint (upper x) g.products := by
  refine disjoint_left.mpr fun j ht hp => ?_
  obtain ⟨⟨r,c⟩,h,rfl⟩ := mem_image.mp hp
  obtain ⟨hr,_⟩ := mem_product.mp h
  obtain ⟨pr,lo,_⟩ := mem_upper.mp ht
  have div : r ∣ cofactor g.d (r,c) := dvd_mul_of_dvd_left (dvd_mul_left r g.d) c
  have eq := (Nat.prime_dvd_prime_iff_eq (g.row hr).1 pr).mp div
  rw [← eq] at lo
  linarith only [lo,(g.row hr).2.2,g.s.xlarge,g.s.ap]

theorem Layout.bands_disjoint : Disjoint (part g.u) (part g.v) := by
  refine disjoint_left.mpr fun j h1 h2 => ?_
  linarith only [(g.row h1).2.1,(g.col h2).2.2,g.s.wide,g.s.bp]

#print axioms odd_multiplier
#print axioms choose_layout
#print axioms Layout.up
#print axioms Layout.vp
#print axioms Layout.row
#print axioms Layout.col
#print axioms Layout.cell
#print axioms Layout.site
#print axioms Layout.top_disjoint
#print axioms Layout.bands_disjoint
end Gap287.G23.OddSupport
end
