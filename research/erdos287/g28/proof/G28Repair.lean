import G28Mass
import Crossing

/-! A finite loss bound for a single corrected path. Positivity of
the reserve, its grid coverage and all jump bounds are explicit hypotheses. -/
namespace Gap287.G28
open Finset
variable {W S : Finset ℕ} {a m M δ k : ℕ}

theorem loss_of_erase (left : m ≤ a + δ) (gone : #(W \ S) ≤ k) :
    #(holes S a M) ≤ #(holes W m M) + δ + 2*k := by
  let D := W \ S
  have inc : holes S a M ⊆ (holes W m M ∪ Ico a m) ∪ (D ∪ D.image (fun n => n+1)) := by
    intro i hi
    obtain ⟨b,absent⟩ := mem_sdiff.mp hi
    obtain ⟨lo,up⟩ := mem_Icc.mp b
    by_cases early : i < m
    · exact mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨lo,early⟩))
    by_cases h : i ∈ W ∪ W.image (fun n => n+1)
    · apply mem_union_right
      rcases mem_union.mp h with w | w
      · exact mem_union_left _ (mem_sdiff.mpr ⟨w,fun u => absent (mem_union_left _ u)⟩)
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp w
        exact mem_union_right _ (mem_image.mpr ⟨j,
          mem_sdiff.mpr ⟨hj,fun u => absent (mem_union_right _ (mem_image_of_mem _ u))⟩,rfl⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,up⟩,h⟩))
  refine (card_le_card inc).trans ((card_union_le _ _).trans ?_)
  apply Nat.add_le_add
  · refine (card_union_le _ _).trans ?_
    rw [Nat.card_Ico]
    omega
  · refine (card_union_le _ _).trans ?_
    rw [two_mul]
    exact Nat.add_le_add gone (card_image_le.trans gone)

open G23.Grid in
theorem repair {lo hi C F : Sites} {D : ℕ} {T : Sites → Sites}
    (bounds : lo ⊆ hi) (ends : M ∈ F) (safe : Disjoint F C)
    (span : ∀ i ∈ hi, 2 ≤ i ∧ i ≤ M ∧ m ≤ i+δ)
    (reserve : 0 < G23.Grid.mass C) (coverage : Covers D C)
    (inside : ∀ U, Between lo hi U → C ⊆ T U ∧ T U ⊆ U ∧ F ⊆ T U)
    (cost : ∀ U, Between lo hi U → #(W \ T U) + #C ≤ k)
    (grid : ∀ U, Between lo hi U → OnGrid D (G23.Grid.mass (T U)))
    (low : G23.Grid.mass (T lo) ≤ 1 + G23.Grid.mass C / 2)
    (high : 1 + G23.Grid.mass C / 2 ≤ G23.Grid.mass (T hi))
    (step : ∀ U, Between lo hi U → ∀ i ∈ hi, i ∉ U →
      G23.Grid.mass (T (insert i U)) ≤ G23.Grid.mass (T U) + G23.Grid.mass C / 6) :
    ∃ S : Sites, ∃ a, F ⊆ S ∧ S ⊆ hi ∧ M ∈ S ∧ a ∈ S ∧ 2 ≤ a ∧ S ⊆ Icc a M ∧
      G23.Grid.mass S = 1 ∧ m ≤ a+δ ∧ #(W \ S) ≤ k ∧
      #(holes S a M) ≤ #(holes W m M) + δ + 2*k := by
  have legal (U) (hu : Between lo hi U) (V : Sites) (hv : V ⊆ C) :
      F ⊆ T U \ V ∧ #(W \ (T U \ V)) ≤ k := by
    constructor
    · intro i hiF
      exact mem_sdiff.mpr ⟨(inside U hu).2.2 hiF,fun x => disjoint_left.mp safe hiF (hv x)⟩
    · have inc : W \ (T U \ V) ⊆ (W \ T U) ∪ C := by
        intro i hiW
        obtain ⟨w,h⟩ := mem_sdiff.mp hiW
        by_cases it : i ∈ T U
        · exact mem_union_right _ (hv (by by_contra n; exact h (mem_sdiff.mpr ⟨it,n⟩)))
        exact mem_union_left _ (mem_sdiff.mpr ⟨w,it⟩)
      exact (card_le_card inc).trans ((card_union_le _ _).trans (cost U hu))
  obtain ⟨U,_,V,_,sub,⟨hit,gone⟩,unit⟩ := exact_crossing
    (P := fun A => F ⊆ A ∧ #(W \ A) ≤ k) bounds reserve coverage
    (fun U hu => ⟨(inside U hu).1,(inside U hu).2.1⟩) grid legal low high step
  let A := T U \ V
  have ne : A.Nonempty := ⟨M,hit ends⟩
  have start := A.min'_mem ne
  obtain ⟨pos,_,left⟩ := span _ (sub start)
  refine ⟨A,A.min' ne,hit,sub,hit ends,start,pos,?_,unit,left,gone,loss_of_erase left gone⟩
  exact fun i hiA => mem_Icc.mpr ⟨A.min'_le i hiA,(span _ (sub hiA)).2.1⟩

#print axioms loss_of_erase
#print axioms repair
end Gap287.G28
