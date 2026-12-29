import Score

/-!
Any subinterval with room for mass one contains three compulsory pairs.
Two disjoint pairs force the original endpoints in all possible masks.
A fifth prime prevents every such choice.
-/
namespace Gap287.G24.Cuts
open Finset G23

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {a b l u z : ℕ} {W : Finset ℕ}

def Room (l u : ℕ) : Prop := 1 ≤ ∑ i ∈ Icc l u, 1 / (i:ℝ)
def Meets (l u : ℕ) (W : Finset ℕ) : Prop :=
  ∀ j, l ≤ j → j+1 ≤ u → j ∈ W ∨ j+1 ∈ W

theorem core (lo : a ≤ l) (hi : u ≤ b) (enough : Room l u)
    (pos : 2 ≤ a) (left : a ≤ z) (right : z+1 ≤ b)
    (head : z ≤ 2718*(a-1)/1000) (tail : b ≤ 2718*z/1000) : l ≤ z ∧ z+1 ≤ u := by
  constructor
  · by_contra! above
    have sub : Icc l u ⊆ Ioc z b := fun i h =>
      mem_Ioc.mpr ⟨above.trans_le (mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hi⟩
    have short := LocalRange.harmonic (by omega : 0 < z) (by omega : z ≤ b) tail
    exact short.not_ge (le_trans enough (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)))
  · by_contra! below
    have sub : Icc l u ⊆ Ioc (a-1) z := by
      intro i h
      rw [mem_Icc] at h
      rw [mem_Ioc]
      omega
    have short := LocalRange.harmonic (by omega : 0 < a-1) (by omega : a-1 ≤ z) head
    exact short.not_ge (le_trans enough (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)))

theorem forced (lo : A ≤ l) (hi : u ≤ M) (enough : Room l u)
    (hit : Meets l u W) (four : Four W) : A ∈ W ∧ M ∈ W ∧ 14*p ∉ W := by
  have first := core lo hi enough (z := 16*p) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have second := core lo hi enough (z := s) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨a,b,x,y⟩ := four
  have hp : p*16 ∈ W := (hit _ first.1 first.2).resolve_right (off x (by decide))
  have hq : q*14 ∈ W := (hit _ second.1 second.2).resolve_left (off y (by decide))
  have h₁ := leftMask (J := row p 7 21 W) (filter_subset _ _)
    ⟨16,mem_filter.mpr ⟨by decide,hp⟩⟩ a
  have h₂ := rightMask (J := row q 8 22 W) (filter_subset _ _)
    ⟨14,mem_filter.mpr ⟨by decide,hq⟩⟩ b
  exact ⟨(mem_filter.mp h₁.1).2, (mem_filter.mp h₂).2,
    fun h => h₁.2 (mem_filter.mpr ⟨by decide,h⟩)⟩

/-- A fresh arbitrary selection is allowed at every proposed cut. -/
theorem all_cuts (lo : A ≤ l) (hi : u ≤ M) (enough : Room l u)
    (inside : W ⊆ Icc l u) (hit : Meets l u W) (four : Four W) : l = A ∧ u = M := by
  obtain ⟨a,b,_⟩ := forced lo hi enough hit four
  exact ⟨le_antisymm (mem_Icc.mp (inside a)).1 lo, le_antisymm hi (mem_Icc.mp (inside b)).2⟩

theorem fifth (lo : A ≤ l) (hi : u ≤ M) (enough : Room l u) (hit : Meets l u W)
    (four : Four W) (extra : Pass c 1 1 W) : False := by
  have compulsory := core lo hi enough (z := c) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact (forced lo hi enough hit four).2.2
    ((hit _ compulsory.1 compulsory.2).resolve_left (off extra (by decide)))

#print axioms core
#print axioms forced
#print axioms all_cuts
#print axioms fifth
end Gap287.G24.Cuts
