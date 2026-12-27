import OuterIndexed
import FiveCells

/-!
Pass to actual integer sites with a common invertible dilation and
then to the exact supply interface of the five-center proof.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real Rect Flex Five
open scoped Classical

variable {L u : ℝ} {p lam : ℕ} {Y : Finset ℕ} {D : Finset Cell}
    {l : Family L u} {m : Cell → ℕ} (s : Five.Scale L u)

theorem site_eq (lam : ℕ) (m : Cell → ℕ) (i : Cell) :
    Five.sites lam m i = lam*(i.1*changed m i) := by
  unfold Five.sites Five.base changed
  ring

theorem term_scale [Fact p.Prime] (lam : ℕ) (m : Cell → ℕ) (i : Cell) :
    (Five.sites lam m i:ZMod p)⁻¹ = (lam:ZMod p)⁻¹ * term p (changed m) i := by
  rw [site_eq,Nat.cast_mul,mul_inv,term]

include s

theorem disjoint_sites (inside : Y ⊆ wide L) (pos : 0 < lam)
    (small : choices u m (grid l Y D)) :
    Set.InjOn (Five.sites lam m) ↑(grid l Y D) := by
  rintro ⟨r,h⟩ hr ⟨q,j⟩ hq eq
  obtain ⟨ra,hs⟩ := mem_product.mp (mem_sdiff.mp hr).1
  obtain ⟨qa,js⟩ := mem_product.mp (mem_sdiff.mp hq).1
  obtain ⟨rp,rl,_⟩ := row_bounds s (inside ra)
  obtain ⟨qp,_,_⟩ := row_bounds s (inside qa)
  have rc : K L u < r := K_small s (by linarith only [room s,s.lp,rl])
  rw [site_eq,site_eq] at eq
  have prod : r*(m (r,h)*h) = q*(m (q,j)*j) := Nat.eq_of_mul_eq_mul_left pos eq
  have dv : r ∣ q*(m (q,j)*j) := ⟨_,prod.symm⟩
  have same : r = q := by
    rcases rp.dvd_mul.mp dv with dq | ds
    · exact (Nat.prime_dvd_prime_iff_eq rp qp).mp dq
    · obtain ⟨positive,cap⟩ := change_cap js (small _ hq)
      exact False.elim ((cap.trans_lt rc).not_ge (Nat.le_of_dvd positive ds))
  subst q
  have equal := Nat.eq_of_mul_eq_mul_left rp.pos prod
  have left : h ∣ m (r,j)*j := ⟨m (r,h),equal.symm.trans (mul_comm _ _)⟩
  have right : j ∣ m (r,h)*h := ⟨m (r,j),equal.trans (mul_comm _ _)⟩
  exact Prod.ext rfl (Nat.dvd_antisymm
    ((l.coprime hs (small _ hq)).dvd_of_dvd_mul_left left)
    ((l.coprime js (small _ hr)).dvd_of_dvd_mul_left right))

/-- Any bank of at least 10L/log L row primes in (90L,218L] suffices.
The prime p itself is removed only after imposing the count. -/
theorem realized [Fact p.Prime] (big : bound L u < p) (lg : log p ≤ L)
    (inside : Y ⊆ wide L) (count : 10*L/ell L ≤ #Y) (l : Family L u)
    (limitD : (#D:ℝ) ≤ tolerance L u) (small : choices u m (grid l (Y.erase p) D))
    (unit : ¬ p ∣ lam) (t : ZMod p) :
    ∃ V ⊆ (grid l (Y.erase p) D).image (Five.sites lam m),
      ∑ j ∈ V, (j:ZMod p)⁻¹ = t := by
  have nz : (lam:ZMod p) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff]; exact unit
  have pos : 0 < lam := Nat.pos_of_ne_zero (fun eq => unit (eq ▸ dvd_zero _))
  obtain ⟨W,sub,hit⟩ := indexed s big lg inside count l limitD small (lam*t)
  have inj := disjoint_sites s ((erase_subset _ _).trans inside) pos small
  refine ⟨W.image (Five.sites lam m),image_mono _ sub,?_⟩
  rw [sum_image (inj.mono sub)]
  simp_rw [term_scale]
  rw [← mul_sum,hit,inv_mul_cancel_left₀ nz]

omit s in
theorem supply_on (g : Five.Level) (sc : Five.Scale g.L g.u)
    (size : g.x = Five.width g.L g.u) (logp : log g.p ≤ g.L)
    (inside : Y ⊆ wide g.L) (count : 10*g.L/Five.ell g.L ≤ #Y)
    (f : Family g.L g.u) (unit : ¬ g.p ∣ lam) :
    g.Supply ((Y.erase g.p) ×ˢ f.sites) lam (Five.tolerance g.L g.u) := by
  intro m hm _ D _ hd z
  let : Fact g.p.Prime := ⟨g.prime⟩
  have high := g.field
  rw [size] at high
  exact realized sc high logp inside count f (D := D) (m := m) hd
    (fun j hj => hm j (mem_sdiff.mp hj).1) unit z

omit s in
theorem supply (g : Five.Level) (sc : Five.Scale g.L g.u)
    (size : g.x = Five.width g.L g.u) (logp : log g.p ≤ g.L)
    (count : 10*g.L/Five.ell g.L ≤ #(OddSupport.band (90*g.L) (218*g.L))) (f : Family g.L g.u) :
    g.Supply (((OddSupport.band (90*g.L) (218*g.L)).erase g.p) ×ˢ f.sites) 1
      (Five.tolerance g.L g.u) :=
  supply_on g sc size logp (Subset.refl _) count f g.prime.not_dvd_one

omit s in
theorem supply_narrow (g : Five.Level) (sc : Five.Scale g.L g.u)
    (size : g.x = Five.width g.L g.u) (logp : log g.p ≤ g.L)
    (count : 10*g.L/Five.ell g.L ≤ #(Flex.outer g.L)) (f : Family g.L g.u) :
    g.Supply (((Flex.outer g.L).erase g.p) ×ˢ f.sites) 1 (Five.tolerance g.L g.u) := by
  have inc : Flex.outer g.L ⊆ wide g.L := by
    intro r hr
    have := sc.lp
    obtain ⟨pr,lo,hi⟩ := (OddSupport.mem_band (by positivity : 0 ≤ 200*g.L)
      (by positivity : 0 ≤ 218*g.L)).mp hr
    exact (OddSupport.mem_band (by positivity) (by positivity)).mpr
      ⟨pr,by linarith only [lo,sc.lp],hi⟩
  exact supply_on g sc size logp inc count f g.prime.not_dvd_one

#print axioms site_eq
#print axioms term_scale
#print axioms disjoint_sites
#print axioms realized
#print axioms supply_on
#print axioms supply
#print axioms supply_narrow
end Gap287.G23.Outer
end
