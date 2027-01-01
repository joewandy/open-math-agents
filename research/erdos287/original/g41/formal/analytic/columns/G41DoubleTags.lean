import G41DoubleColour

/-! Two fresh binary tags per prime. Ordinary even tags distinguish the
two chosen products across the next square. Odd tags separate their union
from all remaining factors before the rotation. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

namespace Tags
variable {A B E C : Finset ℕ}

def fst (p : ℕ) := 2*p
def snd (p : ℕ) := 2*p+1

def yes (A B : Finset ℕ) := A.image fst ∪ (A ∪ B).image snd
def no (B E : Finset ℕ) := B.image fst ∪ E.image snd

def Accept (A B E C : Finset ℕ) := Colour.permits (yes A B) (no B E) C

def Left (A C : Finset ℕ) := A.image fst ⊆ C ∧ A.image snd ⊆ C
def Right (B C : Finset ℕ) := Disjoint (B.image fst) C ∧ B.image snd ⊆ C
def Outer (E C : Finset ℕ) := Disjoint (E.image snd) C

theorem accept : Accept A B E C ↔ Left A C ∧ Right B C ∧ Outer E C := by
  simp only [Accept,Colour.permits,yes,no,image_union,union_subset_iff,disjoint_union_left,
    Left,Right,Outer]
  tauto

theorem leftRight (ha : Left A C) (hb : Right B C) : Disjoint A B := by
  apply disjoint_left.mpr
  intro p hp hq
  exact disjoint_left.mp hb.1 (mem_image_of_mem fst hq) (ha.1 (mem_image_of_mem fst hp))

theorem away (h : A.image snd ⊆ C) (e : Outer E C) : Disjoint A E := by
  apply disjoint_left.mpr
  intro p hp hq
  exact disjoint_left.mp e (mem_image_of_mem snd hq) (h (mem_image_of_mem snd hp))

theorem first : Function.Injective fst := by intro a b h; unfold fst at h; omega

theorem second : Function.Injective snd := by intro a b h; unfold snd at h; omega

theorem different (A B : Finset ℕ) : Disjoint (A.image fst) (B.image snd) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,e⟩ := mem_image.mp hq
  unfold snd fst at e
  omega

theorem same {f : ℕ → ℕ} (h : Function.Injective f) (d : Disjoint A B) :
    Disjoint (A.image f) (B.image f) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨j,hj,e⟩ := mem_image.mp hq
  exact disjoint_left.mp d hi (h e ▸ hj)

theorem clear (d : Disjoint A B) (e : Disjoint (A ∪ B) E) :
    Disjoint (yes A B) (no B E) := by
  simp only [yes,no,disjoint_union_left,disjoint_union_right]
  exact ⟨⟨same first d,(different _ _).symm⟩,⟨different _ _,same second e⟩⟩

theorem count (e : Disjoint (A ∪ B) E) :
    (yes A B ∪ no B E).card = (A ∪ B).card + ((A ∪ B).card + E.card) := by
  have u : yes A B ∪ no B E =
      (A ∪ B).image fst ∪ ((A ∪ B) ∪ E).image snd := by
    simp only [yes,no,image_union]
    ac_rfl
  rw [u,card_union_of_disjoint (different _ _),card_image_of_injective _ first,
    card_image_of_injective _ second,card_union_of_disjoint e]

def outside (E : Finset ℕ) : ℂ := 2^E.card

theorem fee (e : Disjoint (A ∪ B) E) :
    Colour.fee (yes A B) (no B E) = Colour.fee A B ^ 2 * outside E := by
  rw [Colour.fee,count e,pow_add,pow_add,Colour.fee,outside,pow_two,mul_assoc]

#print axioms clear
#print axioms fee
end Tags
end Gap287.G41.Double
