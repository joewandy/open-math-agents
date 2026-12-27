import OddAverage
import OddEnergy
import OddCover

/-!
The finite theorem assumes just the three supply inequalities. A single
exception set works for all permitted erasures and all targets.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real Rect
open scoped Classical

variable {n x p : ℕ} {a b Z : ℝ} {A B : Finset ℕ}

theorem top_average (s : Scale n x a b Z) (sub : A ⊆ top x) (many : (n:ℝ)^2 ≤ 2^#A) :
    ∑ p ∈ tests n, score A (invMod p) ≤ 1 + 3*n*x/a := by
  apply score_total _ s.xp _ s.ap _ many
  · intro j hj
    obtain ⟨pr,_,hi⟩ := mem_top.mp (sub hj)
    exact ⟨pr,hi⟩
  · intro p hp
    obtain ⟨pr,lo,_⟩ := mem_tests.mp hp
    exact ⟨pr,s.test lo⟩
  · exact fun p hp => (mem_tests.mp hp).2.2

theorem good_prime (s : Scale n x a b Z) (counts : Counts x a b)
    (ab : Disjoint A B) (whole : A ∪ B = top x) (hp : p ∈ tests n)
    (ok : p ∉ exceptions (tests n) A B Z) {D : Finset ℕ} (lost : #D ≤ ⌊Z/100⌋₊)
    (t : ZMod p) :
    ∃ W ⊆ support x a \ D, ∑ j ∈ W, (j:ZMod p)⁻¹ = t := by
  let : Fact p.Prime := ⟨(mem_tests.mp hp).1⟩
  have er : (#D:ℝ) ≤ Z/100 := (Nat.le_floor_iff (by have := s.zp; positivity)).mp lost
  have sep : Disjoint (A ∪ B) (array x a) := by rw [whole]; exact top_disjoint s
  obtain ⟨sa,sb⟩ := good_scores hp ok
  rw [support, ← whole]
  exact cover_after_losses ab sep s.zp sa sb er (array_energy s counts hp er) t

/-- Concrete support and a single exceptional set for all targets and all
choices of labels to remove. -/
theorem from_counts (s : Scale n x a b Z) (counts : Counts x a b) :
    (∀ j ∈ support x a, Odd j ∧ 0.45*x < (j:ℝ) ∧ j ≤ x) ∧
      ∃ E ⊆ tests n, (#E:ℝ) ≤ n / a^90 ∧
        ∀ p ∈ tests n, p ∉ E → ∀ D : Finset ℕ, #D ≤ ⌊Z/100⌋₊ → ∀ t : ZMod p,
          ∃ W ⊆ support x a \ D, ∑ j ∈ W, (j:ZMod p)⁻¹ = t := by
  obtain ⟨A,B,ab,whole,pa,pb⟩ := split_top s counts
  have avA := top_average s (show A ⊆ top x from whole ▸ subset_union_left) pa
  have avB := top_average s (show B ⊆ top x from whole ▸ subset_union_right) pb
  have rare := s.rare (Nat.cast_nonneg _) (exceptions_bound avA avB Z)
  exact ⟨fun _ hj => support_site s hj, exceptions (tests n) A B Z, filter_subset _ _, rare,
    fun _ hp ok _ lost t => good_prime s counts ab whole hp ok lost t⟩

/-- The subset-survival formulation. The same set E works if the
surviving subset is chosen separately for each p and each target. -/
def Conclusion (n x : ℕ) (a Z : ℝ) : Prop :=
  (∀ j ∈ support x a, Odd j ∧ 0.45*x < (j:ℝ) ∧ j ≤ x) ∧
    ∃ E : Finset ℕ, (∀ p ∈ E, p.Prime ∧ 0.9*(n:ℝ) < p ∧ p ≤ n) ∧
      (#E:ℝ) ≤ n / a^90 ∧
      ∀ p : ℕ, p.Prime → 0.9*(n:ℝ) < p → p ≤ n → p ∉ E →
        ∀ S ⊆ support x a, #(support x a \ S) ≤ ⌊Z/100⌋₊ → ∀ t : ZMod p,
          ∃ W ⊆ S, ∑ j ∈ W, (j:ZMod p)⁻¹ = t

theorem odd_support (s : Scale n x a b Z) (counts : Counts x a b) :
    Conclusion n x a Z := by
  obtain ⟨inside,E,sub,rare,hit⟩ := from_counts s counts
  refine ⟨inside,E,(fun _ hp => mem_tests.mp (sub hp)),rare,?_⟩
  intro p pr lo hi ok S inc lost t
  have goal := hit p (mem_tests.mpr ⟨pr,lo,hi⟩) ok (support x a \ S) lost t
  rwa [Finset.sdiff_sdiff_eq_self inc] at goal

#print axioms top_average
#print axioms good_prime
#print axioms from_counts
#print axioms odd_support
end Gap287.G23.OddSupport
end
