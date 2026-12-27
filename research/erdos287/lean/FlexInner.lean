import FlexUniform
import FlexBand
import FlexDecay
import FlexUnique

/-!
The flexible inner support at the exact displayed scales. It works for
every individual assignment of multipliers to surviving labels, chosen
after the prime, with one exceptional set chosen in advance.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {n x p : ℕ} {a b u Z : ℝ} (g : Frame n x a b u Z)

theorem Profile.limit_lt (s : Profile n x a b u Z) : limit u < x := by
  unfold limit
  linarith only [s.ub,s.xlarge,s.basic.wide,s.basic.bp]

theorem Profile.prime_test (s : Profile n x a b u Z) (hp : p ∈ tests n) :
    p.Prime ∧ x < p ∧ 2*a/3 ≤ log p := by
  obtain ⟨pp,lo,_⟩ := mem_tests.mp hp
  exact ⟨pp,s.test lo⟩

theorem Profile.not_dvd (s : Profile n x a b u Z) (hp : p ∈ tests n)
    {m : ℕ} (range : 0 < m ∧ (m:ℝ) ≤ limit u) : ¬p ∣ m := by
  have xp : (x:ℝ) < p := by exact_mod_cast (s.prime_test hp).2.1
  exact fun dv => ((range.2.trans_lt s.limit_lt).trans xp).not_ge
    (by exact_mod_cast Nat.le_of_dvd range.1 dv)

/-- The indexed version, convenient for a further multiplication by a
common invertible factor. -/
theorem Frame.fixed :
    ∃ Q ⊆ tests n, (#Q:ℝ) ≤ n/a^90 ∧
      ∀ p ∈ tests n, p ∉ Q → ∀ E : Finset ℕ, #E ≤ ⌊Z/100⌋₊ →
        ∀ m : ℕ → ℕ, (∀ j ∈ g.sites \ E, 0 < m j ∧ (m j:ℝ) ≤ limit u) →
        ∀ t : ZMod p, ∃ W ⊆ g.sites \ E, ∑ j ∈ W, ((m j*j:ℕ):ZMod p)⁻¹ = t := by
  obtain ⟨A,B,ab,whole,ma,mb⟩ := g.s.split
  have sep : Disjoint (A ∪ B) g.products := by rw [whole]; exact g.top_disjoint
  have band (j) (hj : j ∈ A ∪ B) : j.Prime ∧ j ≤ x := by
    rw [whole] at hj
    obtain ⟨pr,_,hi⟩ := mem_upper.mp hj
    exact ⟨pr,hi⟩
  have cap (p) (hp : p ∈ tests n) := (mem_tests.mp hp).2.2
  have np : 0 < n := by exact_mod_cast g.s.basic.np
  obtain ⟨Q,sub,bd,hit⟩ := uniform g.s.base g.s.zp np ab sep band g.s.xp
    (fun _ hp => g.s.prime_test hp) g.s.basic.ap cap ma mb
  rw [whole] at hit
  refine ⟨Q,sub,g.s.rare (Nat.cast_nonneg _) bd,?_⟩
  intro p hp ok E er m range t
  let : Fact p.Prime := ⟨(mem_tests.mp hp).1⟩
  have lost : (#E:ℝ) ≤ Z/100 := (Nat.le_floor_iff (by have := g.s.zp; positivity)).mp er
  exact hit p hp ok E lost (g.energy hp lost) m
    (fun _ hj => ⟨(range _ hj).2,g.s.not_dvd hp (range _ hj)⟩) t

/-- Unconditional flexible supply on a set of actual changed denominators.
The exceptional primes do not depend on the surviving set, assignment or
target. Every prime in the upper window is available as an original label. -/
theorem flexible_inner (n : ℕ) (large : 300 ≤ log (log n)) (u : ℝ)
    (base : 1 ≤ u) (ub : u ≤ log (log n)) :
    let a := log n
    let b := log a
    let x := ⌈10^23*u^2*a*b⌉₊
    let Z := a / (10^70*u^6*b^3)
    ∃ J Q : Finset ℕ,
      (∀ j ∈ J, Odd j ∧ 0.45*x < (j:ℝ) ∧ j ≤ x) ∧
      (∀ j : ℕ, j.Prime → 0.45*x < (j:ℝ) → j ≤ x → j ∈ J) ∧
      (∀ j ∈ J, ∀ r : ℕ, r.Prime → r ∣ j → 12000000*u < r) ∧
      (∀ m : ℕ → ℕ, (∀ j ∈ J, 0 < m j ∧ (m j:ℝ) ≤ 12000000*u) →
        Set.InjOn (fun j => m j*j) ↑J) ∧
      (∀ p ∈ Q, p.Prime ∧ 0.9*(n:ℝ) < p ∧ p ≤ n) ∧ (#Q:ℝ) ≤ n/a^90 ∧
      ∀ p : ℕ, p.Prime → 0.9*(n:ℝ) < p → p ≤ n → p ∉ Q →
        ∀ S ⊆ J, #(J \ S) ≤ ⌊Z/100⌋₊ → ∀ m : ℕ → ℕ,
          (∀ j ∈ S, 0 < m j ∧ (m j:ℝ) ≤ 12000000*u) →
          ∀ t : ZMod p, ∃ W ⊆ S.image (fun j => m j*j), ∑ j ∈ W, (j:ZMod p)⁻¹ = t := by
  have s := profile (n := n) rfl rfl large base ub
  obtain ⟨l⟩ := choose_frame s
  obtain ⟨Q,sub,rare,hit⟩ := l.fixed
  refine ⟨l.sites,Q,(fun _ hj => l.site hj),?_,(fun _ hj _ pr dv => l.rough hj pr dv),
    l.injective (Subset.refl _),
    (fun _ hp => mem_tests.mp (sub hp)),rare,?_⟩
  · exact fun j pr lo hi => mem_union.mpr (.inl (mem_upper.mpr ⟨pr,lo,hi⟩))
  · intro p pr lo hi ok S inc lost m range t
    have old := hit p (mem_tests.mpr ⟨pr,lo,hi⟩) ok (l.sites \ S) lost
    rw [Finset.sdiff_sdiff_eq_self inc] at old
    obtain ⟨W,inside,sum⟩ := old m range t
    refine ⟨W.image (fun j => m j*j),image_mono _ inside,?_⟩
    rw [sum_image ((l.injective inc m range).mono inside)]
    exact sum

#print axioms Profile.limit_lt
#print axioms Profile.prime_test
#print axioms Profile.not_dvd
#print axioms Frame.fixed
#print axioms flexible_inner
end Gap287.G23.Flex
end
