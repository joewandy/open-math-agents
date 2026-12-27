import OddDecay

/-!
All residues on a single odd support after arbitrary deletions.
This version uses only the elementary Chebyshev estimates in Mathlib.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real Rect
open scoped Classical

variable {n x p : ℕ} {a b Z : ℝ} {A B : Finset ℕ} (g : Layout n x a b Z)

theorem upper_average (s : Scale n x a b Z) (sub : A ⊆ upper x) (many : (n:ℝ)^2 ≤ 2^#A) :
    ∑ p ∈ tests n, score A (invMod p) ≤ 1 + 3*n*x/a := by
  apply score_total _ s.xp _ s.ap _ many
  · intro j hj
    obtain ⟨pr,_,hi⟩ := mem_upper.mp (sub hj)
    exact ⟨pr,hi⟩
  · intro p hp
    obtain ⟨pr,lo,_⟩ := mem_tests.mp hp
    exact ⟨pr,s.test lo⟩
  · exact fun p hp => (mem_tests.mp hp).2.2

theorem Layout.hit (ab : Disjoint A B) (whole : A ∪ B = upper x) (hp : p ∈ tests n)
    (ok : p ∉ exceptions (tests n) A B Z) {D : Finset ℕ} (lost : #D ≤ ⌊Z/100⌋₊)
    (t : ZMod p) :
    ∃ W ⊆ g.sites \ D, ∑ j ∈ W, (j:ZMod p)⁻¹ = t := by
  let : Fact p.Prime := ⟨(mem_tests.mp hp).1⟩
  have er : (#D:ℝ) ≤ Z/100 := (Nat.le_floor_iff (by have := g.s.zp; positivity)).mp lost
  have sep : Disjoint (A ∪ B) g.products := by rw [whole]; exact g.top_disjoint
  obtain ⟨sa,sb⟩ := good_scores hp ok
  rw [Layout.sites, ← whole]
  exact cover_after_losses ab sep g.s.zp sa sb er (g.energy hp er) t

/-- The prime exceptions depend on the layout and the split of the prime
collection, independently of the deletions. -/
theorem Layout.fixed :
    ∃ E ⊆ tests n, (#E:ℝ) ≤ n / a^90 ∧
      ∀ p ∈ tests n, p ∉ E → ∀ D : Finset ℕ, #D ≤ ⌊Z/100⌋₊ → ∀ t : ZMod p,
        ∃ W ⊆ g.sites \ D, ∑ j ∈ W, (j:ZMod p)⁻¹ = t := by
  obtain ⟨A,B,ab,whole,pa,pb⟩ := split_upper g.s
  have avA := upper_average g.s (show A ⊆ upper x from whole ▸ subset_union_left) pa
  have avB := upper_average g.s (show B ⊆ upper x from whole ▸ subset_union_right) pb
  have rare := g.s.rare (Nat.cast_nonneg _) (exceptions_bound avA avB Z)
  exact ⟨exceptions (tests n) A B Z,filter_subset _ _,rare,
    fun _ hp ok _ lost t => g.hit ab whole hp ok lost t⟩

/-- Same x and deletion threshold as the original support. This
construction includes *all* primes in the window, hence also every
prime of its top subinterval. -/
theorem exists_odd_support (n : ℕ) (large : 300 ≤ log (log n)) :
    let a := log n
    let b := log a
    let x := ⌈100000000*a*b⌉₊
    let Z := a / (10^20*b^3)
    ∃ J E : Finset ℕ,
      (∀ j ∈ J, Odd j ∧ 0.45*x < (j:ℝ) ∧ j ≤ x) ∧
      (∀ j : ℕ, j.Prime → 0.45*x < (j:ℝ) → j ≤ x → j ∈ J) ∧
      (∀ p ∈ E, p.Prime ∧ 0.9*(n:ℝ) < p ∧ p ≤ n) ∧
      (#E:ℝ) ≤ n / a^90 ∧
      ∀ p : ℕ, p.Prime → 0.9*(n:ℝ) < p → p ≤ n → p ∉ E →
        ∀ S ⊆ J, #(J \ S) ≤ ⌊Z/100⌋₊ → ∀ t : ZMod p,
          ∃ W ⊆ S, ∑ j ∈ W, (j:ZMod p)⁻¹ = t := by
  have s := make_scale (n := n) rfl rfl large
  obtain ⟨l⟩ := choose_layout s
  obtain ⟨E,sub,rare,hit⟩ := l.fixed
  refine ⟨l.sites,E,(fun _ hj => l.site hj),?_,(fun _ hp => mem_tests.mp (sub hp)),rare,?_⟩
  · exact fun j pr lo hi => mem_union.mpr (.inl (mem_upper.mpr ⟨pr,lo,hi⟩))
  · intro p pr lo hi ok S inc lost t
    have goal := hit p (mem_tests.mpr ⟨pr,lo,hi⟩) ok (l.sites \ S) lost t
    rwa [Finset.sdiff_sdiff_eq_self inc] at goal

#print axioms upper_average
#print axioms Layout.hit
#print axioms Layout.fixed
#print axioms exists_odd_support
end Gap287.G23.OddSupport
end
