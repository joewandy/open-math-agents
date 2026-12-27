import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-! A frame is the family with exactly the stated pins and required
edges, with no additional conditions. Starting from all available
sites, an arbitrary separated subset of the free sites may be omitted. -/

namespace Gap287.G23.Gibbs
open Finset

structure Frame (A : Finset (Finset ℕ)) (I T H Y : Finset ℕ) : Prop where
  family : ∀ S, S ∈ A ↔ S ⊆ I ∧ S ∩ H = Y ∩ H ∧ ∀ i ∈ T, i ∈ S ∨ i+1 ∈ S
  feasible : A.Nonempty
  edges : ∀ i ∈ T, i ∈ I ∧ i+1 ∈ I
  inside : H ⊆ I

namespace Frame

def neighbors (Z : Finset ℕ) := Z.biUnion (fun i => {i-1,i+1})
def allSites (I H Y : Finset ℕ) := I \ (H \ Y)
def reserved (H Y : Finset ℕ) := (H ∩ Y) ∪ neighbors (H \ Y)
def free (I H Y : Finset ℕ) := allSites I H Y \ reserved H Y
def separated (D : Finset ℕ) : Prop := ∀ i ∈ D, i+1 ∉ D

variable {A : Finset (Finset ℕ)} {I T H Y D : Finset ℕ}

theorem sep_even (S : Finset ℕ) : separated (S.filter fun i => i%2 = 0) := by
  intro i hi hi'
  have h := (mem_filter.mp hi).2
  have h' := (mem_filter.mp hi').2
  omega

theorem sep_odd (S : Finset ℕ) : separated (S.filter fun i => ¬i%2 = 0) := by
  intro i hi hi'
  have h := (mem_filter.mp hi).2
  have h' := (mem_filter.mp hi').2
  omega

theorem neighbors_card (Z : Finset ℕ) : (neighbors Z).card ≤ 2*Z.card := by
  refine card_biUnion_le.trans ?_
  have h (i : ℕ) : ({i-1,i+1} : Finset ℕ).card = 2 := by
    rw [card_insert_of_notMem (by simp),card_singleton]
  simp only [h,sum_const,smul_eq_mul,mul_comm,le_refl]

theorem free_size (I H Y : Finset ℕ) : I.card ≤ (free I H Y).card + 3*H.card := by
  have h₀ := card_sdiff_add_card_inter I (H \ Y)
  have h₁ := card_le_card (inter_subset_right (s₁ := I) (s₂ := H \ Y))
  have h₂ := card_union_le (H ∩ Y) (neighbors (H \ Y))
  have h₃ := neighbors_card (H \ Y)
  have h₄ := card_inter_add_card_sdiff H Y
  have h₅ := card_sdiff_add_card_inter (allSites I H Y) (reserved H Y)
  have h₆ := card_le_card (inter_subset_right (s₁ := allSites I H Y) (s₂ := reserved H Y))
  unfold free allSites reserved at *
  omega

theorem omit_free (a : Frame A I T H Y) (sub : D ⊆ free I H Y) (sep : separated D) :
    allSites I H Y \ D ∈ A := by
  rw [a.family]
  have blocked (j : ℕ) (hj : j ∈ D) : j ∉ reserved H Y := (mem_sdiff.mp (sub hj)).2
  have side (j : ℕ) (hi : j ∈ I) (miss : j ∉ allSites I H Y \ D) :
      j ∈ H \ Y ∨ j ∈ D := by
    by_cases h : j ∈ H \ Y
    · exact Or.inl h
    exact Or.inr (by_contra fun nh => miss (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,h⟩,nh⟩))
  refine ⟨sdiff_subset.trans sdiff_subset,?_,?_⟩
  · ext i
    rw [mem_inter,mem_inter]
    constructor
    · rintro ⟨hi,hH⟩
      have notZero := (mem_sdiff.mp (mem_sdiff.mp hi).1).2
      exact ⟨by_contra fun h => notZero (mem_sdiff.mpr ⟨hH,h⟩),hH⟩
    · rintro ⟨hi,hH⟩
      have avail : i ∈ allSites I H Y := mem_sdiff.mpr
        ⟨a.inside hH, fun h => (mem_sdiff.mp h).2 hi⟩
      exact ⟨mem_sdiff.mpr ⟨avail,fun h => blocked _ h
        (mem_union_left _ (mem_inter.mpr ⟨hH,hi⟩))⟩,hH⟩
  · intro i hi
    by_contra! no
    rcases side _ (a.edges i hi).1 no.1 with z | d <;>
      rcases side _ (a.edges i hi).2 no.2 with z' | d'
    · obtain ⟨S,hS⟩ := a.feasible
      have pin := ((a.family S).mp hS).2
      have keep (j : ℕ) (hj : j ∈ S) (hz : j ∈ H \ Y) : False := by
        have mem : j ∈ S ∩ H := mem_inter.mpr ⟨hj,(mem_sdiff.mp hz).1⟩
        rw [pin.1] at mem
        exact (mem_sdiff.mp hz).2 (mem_inter.mp mem).1
      exact (pin.2 i hi).elim (fun h => keep i h z) (fun h => keep _ h z')
    · exact blocked _ d' (mem_union_right _ (mem_biUnion.mpr ⟨i,z,by simp⟩))
    · exact blocked _ d (mem_union_right _ (mem_biUnion.mpr ⟨i+1,z',by simp⟩))
    · exact sep i d d'

theorem maximal (a : Frame A I T H Y) : allSites I H Y ∈ A := by
  simpa using a.omit_free (D := ∅) (empty_subset _) (by simp [separated])

theorem free_family (a : Frame A I T H Y) :
    ∃ C ⊆ A, C.Nonempty ∧ ∃ k : ℕ, I.card ≤ 2*k+3*H.card ∧ C.card = 2^k := by
  let D := free I H Y
  have pick : ∃ P ⊆ D, separated P ∧ D.card ≤ 2*P.card := by
    have counts := card_filter_add_card_filter_not (s := D) (fun i => i%2 = 0)
    by_cases h : D.card ≤ 2*(D.filter (fun i => i%2 = 0)).card
    · exact ⟨_,filter_subset _ _,sep_even D,h⟩
    · exact ⟨_,filter_subset _ _,sep_odd D,by omega⟩
  obtain ⟨P,sub,sep,size⟩ := pick
  let f := fun U => allSites I H Y \ U
  have inj : Set.InjOn f P.powerset := by
    intro S hs U hu eq
    have back (Z : Finset ℕ) (hz : Z ∈ P.powerset) : allSites I H Y \ f Z = Z :=
      Finset.sdiff_sdiff_eq_self (((mem_powerset.mp hz).trans sub).trans sdiff_subset)
    rw [← back S hs,eq,back U hu]
  refine ⟨P.powerset.image f,?_,?_,P.card,?_,card_image_of_injOn inj |>.trans (card_powerset P)⟩
  · intro S hs
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hs
    have h := mem_powerset.mp hz
    exact a.omit_free (h.trans sub) (fun i hi hi' => sep i (h hi) (h hi'))
  · exact ⟨f ∅,mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩
  · exact (free_size I H Y).trans (Nat.add_le_add_right size _)

#print axioms neighbors_card
#print axioms free_size
#print axioms omit_free
#print axioms maximal
#print axioms free_family
end Frame
end Gap287.G23.Gibbs
