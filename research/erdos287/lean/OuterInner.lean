import OuterBands

/-!
Extend the inner exceptional-set argument to all primes in (90L,218L].
The original row product and overlap margins only require x < p ≤ n.
The prime-average argument only needs log p ≥ (2/3) log n.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real Rect OddSupport Flex
open scoped Classical

variable {n x p : ℕ} {a b u z : ℝ} (g : Frame n x a b u z)

theorem inner_array (hp : p.Prime) (xp : x < p) (cap : p ≤ n) :
    Rectangle p 1 (10000*a) (4*10^19*u^2*b) (narrow g.u) (broad g.v) := by
  have := g.s.basic.ap
  refine rectangle_of_logs hp.pos (by positivity) (by linarith [g.s.basic.ba,g.s.basic.large] : 1 ≤ 2800*a)
    (by linarith [g.qb,g.s.basic.large] : 1 ≤ 4*10^18*u^2*b) (fun _ hr => g.row hr) (fun _ hc => g.col hc)
    ?_ (g.row_supply hp.pos cap) g.column_supply
  intro r hr c hc
  have bounds := (g.cell hr hc).2
  have high : (x:ℝ) < p := by exact_mod_cast xp
  rw [one_mul]
  exact_mod_cast (show 0 < (r:ℝ)*c ∧ (r:ℝ)*c < p from
    ⟨by linarith only [bounds.1,Nat.cast_nonneg (α := ℝ) x],bounds.2.trans_lt high⟩)

theorem inner_energy [Fact p.Prime] {D : Finset ℕ} (xp : x < p) (cap : p ≤ n)
    (lost : (#D:ℝ) ≤ z/100) (h : ZMod p) (nz : h ≠ 0) :
    (limit u)^2*z ≤ phaseEnergy (g.products \ D) (invMod p) h := by
  have := g.s.basic.bp
  have rect := inner_array g (Fact.out : p.Prime) xp cap
  have clear := g.bands_disjoint
  have f : 1 ≤ 128*(4*10^19*u^2*b)^2 := by
    have l : 1 ≤ 4*10^19*u^2*b := by linarith only [g.qb,g.s.basic.large]
    linarith only [one_le_pow₀ l (n := 2)]
  have lim : 1 ≤ limit u := by unfold limit; linarith only [g.s.base]
  have lb : z ≤ (limit u)^2*z * (128*(4*10^19*u^2*b)^2) :=
    (le_mul_of_one_le_left g.s.zp.le (one_le_pow₀ lim)).trans
      (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) g.s.zp.le) f)
  have := g.s.up
  have er : 32*#D ≤ #(cofactors 1 (narrow g.u) (broad g.v)) := by
    rw [rect.card clear]
    exact_mod_cast (show 32*(#D:ℝ) ≤ (#(narrow g.u):ℝ) * #(broad g.v) by
      linarith only [g.margin,lb,lost,g.s.zp])
  have margin := (le_div_iff₀ (show 0 < 128*(4*10^19*u^2*b)^2 by positivity)).mpr g.margin
  simpa only [Frame.products,phaseEnergy,invMod,div_eq_mul_inv] using
    margin.trans (rect.cofactor_energy clear (by positivity) nz er)


theorem inner_set {P : Finset ℕ}
    (tests : ∀ p ∈ P, p.Prime ∧ x < p ∧ 2*a/3 ≤ log p ∧ p ≤ n) :
    ∃ E ⊆ P, (#E:ℝ) ≤ n/a^90 ∧
      ∀ p ∈ P, p ∉ E → ∀ D : Finset ℕ, #D ≤ ⌊z/100⌋₊ →
        ∀ m : ℕ → ℕ, (∀ j ∈ g.sites \ D, 0 < m j ∧ (m j:ℝ) ≤ limit u) →
        ∀ t : ZMod p, ∃ W ⊆ g.sites \ D, ∑ j ∈ W, ((m j*j:ℕ):ZMod p)⁻¹ = t := by
  obtain ⟨A,B,ab,whole,ma,mb⟩ := g.s.split
  have sep : Disjoint (A ∪ B) g.products := by rw [whole]; exact g.top_disjoint
  have band (j) (hj : j ∈ A ∪ B) : j.Prime ∧ j ≤ x := by
    rw [whole] at hj
    obtain ⟨pr,_,hi⟩ := mem_upper.mp hj
    exact ⟨pr,hi⟩
  have np : 0 < n := by exact_mod_cast g.s.basic.np
  obtain ⟨E,sub,bd,hit⟩ := uniform g.s.base g.s.zp np ab sep band g.s.xp
    (fun p hp => ⟨(tests p hp).1,(tests p hp).2.1,(tests p hp).2.2.1⟩)
    g.s.basic.ap (fun p hp => (tests p hp).2.2.2) ma mb
  rw [whole] at hit
  refine ⟨E,sub,g.s.rare (Nat.cast_nonneg _) bd,?_⟩
  intro p hp ok D er m range t
  obtain ⟨pr,xp,_,cap⟩ := tests p hp
  let : Fact p.Prime := ⟨pr⟩
  have lost : (#D:ℝ) ≤ z/100 := (Nat.le_floor_iff (by have := g.s.zp; positivity)).mp er
  have lt : limit u < p := g.s.limit_lt.trans (by exact_mod_cast xp)
  exact hit p hp ok D lost (inner_energy g xp cap lost) m
    (fun _ hj => ⟨(range _ hj).2,fun dv => ((range _ hj).2.trans_lt lt).not_ge
      (by exact_mod_cast Nat.le_of_dvd (range _ hj).1 dv)⟩) t

def Ready {L u : ℝ} (l : Family L u) (E : Finset ℕ) : Prop :=
  (#E:ℝ) ≤ 0.5*L/Five.ell L ∧
    ∀ r ∈ wide L, r ∉ E → ∀ D : Finset ℕ, #D ≤ Five.loss L u →
      ∀ m : ℕ → ℕ, (∀ j ∈ l.sites \ D, 0 < m j ∧ (m j:ℝ) ≤ limit u) →
      ∀ t : ZMod r, ∃ W ⊆ l.sites \ D, ∑ j ∈ W, ((m j*j:ℕ):ZMod r)⁻¹ = t

theorem ready {L u : ℝ} (s : Five.Scale L u) (l : Family L u) :
    ∃ E, Ready l E := by
  obtain ⟨E,_,cap,hit⟩ := inner_set l (fun _ h => row_test s h)
  exact ⟨E,exceptions s cap,by rw [loss_eq]; exact hit⟩

#print axioms inner_array
#print axioms inner_energy
#print axioms inner_set
#print axioms ready
end Gap287.G23.Outer
end
