import Exclusion
import Mathlib.Data.Finset.Sort

namespace Gap287.G32
open Finset

/-- One packet of new small denominators, followed by the prior set scaled by 131. -/
def extend (B A : Finset ℕ) : Finset ℕ := B ∪ A.image (fun n => n*131)

theorem extendPacket {l M : ℕ} {B A : Finset ℕ}
    (low : l ≤ 131) (small : B ⊆ Icc l 130) (inside : A ⊆ Icc 1 M) (last : M ∈ A) :
    extend B A ⊆ Icc l (M*131) ∧ M*131 ∈ extend B A ∧
    mass (extend B A) = mass B + mass A / 131 := by
  let F := A.image (fun n => n*131)
  have big : F ⊆ Icc 131 (M*131) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp (inside hn)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have sep : Disjoint B F := by
    apply disjoint_left.mpr
    intro n hb hf
    exact (Nat.not_succ_le_self 130)
      ((mem_Icc.mp (big hf)).1.trans (mem_Icc.mp (small hb)).2)
  have inj : Set.InjOn (fun n : ℕ => n*131) ↑A := by
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 131) he
  refine ⟨?_,mem_union_right _ (mem_image.mpr ⟨M,last,rfl⟩),?_⟩
  · have h := (mem_Icc.mp (inside last)).1
    exact union_subset (small.trans (Icc_subset_Icc le_rfl (by omega)))
      (big.trans (Icc_subset_Icc low le_rfl))
  · unfold mass extend
    rw [sum_union sep,sum_image inj,div_eq_mul_inv (∑ n ∈ A, 1 / (n : ℝ)),sum_mul]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,← div_eq_mul_inv,div_mul_eq_div_div]

/-- Internal layers use {1,2,21}. The last layer uses the forced row. -/
theorem packetTail (r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (7*131^r) ∧ 7*131^r ∈ A ∧ mass A = 131/84 := by
  induction r with
  | zero =>
    refine ⟨{1,4,6,7},by decide,by decide,?_⟩
    norm_num [mass]
  | succ r ih =>
    obtain ⟨A,inside,last,unit⟩ := ih
    let B : Finset ℕ := {1,2,21}
    obtain ⟨bound,inc,eq⟩ := extendPacket (l := 1) (B := B) (by decide) (by decide) inside last
    rw [pow_succ,← Nat.mul_assoc]
    refine ⟨_,bound,inc,?_⟩
    rw [eq,unit]
    norm_num [mass,B]

/-- Every exponent is attainable, independently of the analytic scale. -/
theorem attainable {r : ℕ} (hr : 0 < r) :
    ∃ A : Finset ℕ, A ⊆ Icc 2 (7*131^r) ∧ 2 ∈ A ∧ 7*131^r ∈ A ∧ mass A = 1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨A,inside,last,unit⟩ := packetTail r
  let B : Finset ℕ := {2,3,7,84}
  obtain ⟨bound,inc,eq⟩ := extendPacket (l := 2) (B := B) (by decide) (by decide) inside last
  rw [pow_succ,← Nat.mul_assoc]
  refine ⟨_,bound,mem_union_left _ (by decide : 2 ∈ B),inc,?_⟩
  rw [eq,unit]
  norm_num [mass,B]

/-- Sorting the constructed set yields a genuine increasing unit-sum list. -/
theorem attainableList {r : ℕ} (hr : 0 < r) :
    ∃ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s ∧
      1 < s ⟨0,by omega⟩ ∧ (∑ i, 1 / (s i : ℝ)) = 1 ∧ s ⟨k-1,by omega⟩ = 7*131^r := by
  obtain ⟨A,inside,first,last,unit⟩ := attainable hr
  let e := A.orderEmbOfFin rfl
  have pow : 0 < 131^r := pow_pos (by decide) _
  have hk : 2 ≤ A.card := one_lt_card.mpr ⟨_,first,_,last,by omega⟩
  have bd (i : Fin A.card) : 2 ≤ e i ∧ e i ≤ 7*131^r :=
    mem_Icc.mp (inside (A.orderEmbOfFin_mem rfl i))
  have image : univ.image e = A := A.image_orderEmbOfFin_univ rfl
  refine ⟨A.card,hk,e,e.strictMono,(bd _).1,?_,?_⟩
  · have sum : mass (univ.image e) = 1 := by rw [image,unit]
    rwa [mass,sum_image e.injective.injOn] at sum
  · apply le_antisymm (bd _).2
    rw [← image] at last
    obtain ⟨i,_,hi⟩ := mem_image.mp last
    exact hi.ge.trans (e.monotone (Fin.le_def.mpr (by dsimp; omega)))

#print axioms extendPacket
#print axioms packetTail
#print axioms attainable
#print axioms attainableList
end Gap287.G32
