import G32Core
import Mathlib.Data.Finset.Sort

namespace Gap287.G36
open Finset

variable {M r : ℕ} {A : Finset ℕ}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 40000 in
theorem rowPrime : Nat.Prime 485432477 := by norm_num

/-- The maximum forces an occupied row. Even all cofactors from 4 to 22
    together have numerator only 432407505 over 232792560, below the prime.
    Thus some multiple of the full prime power has cofactor at most 3. -/
theorem endpoint (hr : 0 < r)
    (sub : A ⊆ Icc 2 (22*485432477^r)) (last : 22*485432477^r ∈ A) (one : mass A = 1) :
    ∃ j ∈ Icc 1 3, j*485432477^r ∈ A := by
  by_contra no
  let t : ℕ := 485432477^r
  have tp : 0 < t := pow_pos (by decide) _
  let F := A.filter (fun n => t ∣ n)
  let C := F.image (fun n => n/t)
  have cof (n : ℕ) (hn : n ∈ F) : n/t ∈ Icc 4 22 := by
    obtain ⟨hnA,dv⟩ := mem_filter.mp hn
    refine mem_Icc.mpr ⟨?_,Nat.le_of_mul_le_mul_right ?_ tp⟩
    · by_contra! bad
      have pos : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (sub hnA)).1
      exact no ⟨n/t,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos dv) tp,by omega⟩,
        by change n/t*t ∈ A; rwa [Nat.div_mul_cancel dv]⟩
    · rw [Nat.div_mul_cancel dv]
      exact (mem_Icc.mp (sub hnA)).2
  have inj : Set.InjOn (fun n => n/t) ↑F := by
    intro i hi j hj eq
    change i/t = j/t at eq
    rw [← Nat.div_mul_cancel (show t ∣ i from (mem_filter.mp hi).2),
        ← Nat.div_mul_cancel (show t ∣ j from (mem_filter.mp hj).2), eq]
  have inside : C ⊆ Icc 4 22 := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    exact cof n hn
  have endpt : 22 ∈ C := mem_image.mpr ⟨22*t,mem_filter.mpr ⟨last,dvd_mul_left t 22⟩,
    Nat.mul_div_cancel _ tp⟩
  have clear : ∀ j ∈ (Icc 4 22 : Finset ℕ), j ∣ 232792560 := by decide
  have legal : 485432477 ∣ ∑ j ∈ C, 232792560/j := by
    unfold C
    rw [sum_image inj]
    apply row_dvd one (fun n hn => lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (sub hn)).1)
      rowPrime hr
    exact fun n hn dv => clear _ (cof n (mem_filter.mpr ⟨hn,dv⟩))
  have pos : 0 < ∑ j ∈ C, 232792560/j := (show 0 < 232792560 / (22 : ℕ) by decide).trans_le
    (single_le_sum (f := fun j => 232792560/j) (fun _ _ => Nat.zero_le _) endpt)
  have cap : ∑ j ∈ C, 232792560/j ≤ 432407505 := calc
    _ ≤ ∑ j ∈ Icc (4 : ℕ) 22, 232792560/j :=
      sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ => Nat.zero_le _)
    _ = 432407505 := by decide
  exact (by decide : ¬ (485432477 : ℕ) ≤ 432407505) ((Nat.le_of_dvd pos legal).trans cap)

/-- Add a small packet after scaling all previous denominators by 485432477. -/
def extend (B A : Finset ℕ) : Finset ℕ := B ∪ A.image (fun n => n*485432477)

theorem extendPacket {l : ℕ} {B : Finset ℕ}
    (low : l ≤ 485432477) (small : B ⊆ Icc l 232792560) (inside : A ⊆ Icc 1 M) (last : M ∈ A) :
    extend B A ⊆ Icc l (M*485432477) ∧ M*485432477 ∈ extend B A ∧
    mass (extend B A) = mass B + mass A / 485432477 := by
  let F := A.image (fun n => n*485432477)
  have big : F ⊆ Icc 485432477 (M*485432477) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp (inside hn)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have sep : Disjoint B F := by
    apply disjoint_left.mpr
    intro n hb hf
    exact (by decide : ¬ (485432477 : ℕ) ≤ 232792560)
      ((mem_Icc.mp (big hf)).1.trans (mem_Icc.mp (small hb)).2)
  have inj : Set.InjOn (fun n : ℕ => n*485432477) ↑A := by
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 485432477) he
  refine ⟨?_,mem_union_right _ (mem_image.mpr ⟨M,last,rfl⟩),?_⟩
  · have h := (mem_Icc.mp (inside last)).1
    exact union_subset (small.trans (Icc_subset_Icc le_rfl (by omega)))
      (big.trans (Icc_subset_Icc low le_rfl))
  · unfold mass extend
    rw [sum_union sep,sum_image inj,div_eq_mul_inv (∑ n ∈ A, 1 / (n : ℝ)),sum_mul]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,← div_eq_mul_inv,div_mul_eq_div_div]

def top : Finset ℕ := {3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,21,22}
def middle : Finset ℕ := {1,2,3,4,520,813960,19399380}
def outer : Finset ℕ := {2,3,7,44,935,79560,6466460,232792560}

theorem topSet : top = Icc 3 22 \ {18,20} := by decide

set_option maxHeartbeats 1000000 in
theorem topMass : mass top = 485432477/232792560 := by norm_num [mass,top]

theorem middleMass : mass middle = 485432476/232792560 := by norm_num [mass,middle]

theorem outerMass : mass outer = 232792559/232792560 := by norm_num [mass,outer]

/-- The top packet starts the induction. Adding a middle packet to the
    scaled tail restores its mass, for any number of middle packets. -/
theorem packetTail (r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (22*485432477^r) ∧ 22*485432477^r ∈ A ∧
      mass A = 485432477/232792560 := by
  induction r with
  | zero => exact ⟨top,by decide,by decide,topMass⟩
  | succ r ih =>
    obtain ⟨A,inside,last,unit⟩ := ih
    have small : middle ⊆ Icc 1 232792560 := by
      simp [middle,insert_subset_iff]
    obtain ⟨bound,inc,eq⟩ := extendPacket (by decide) small inside last
    rw [pow_succ,← Nat.mul_assoc]
    refine ⟨_,bound,inc,?_⟩
    rw [eq,unit,middleMass]
    norm_num

/-- The outer packet excludes 1 and contributes all but 1/232792560. -/
theorem attainable (hr : 0 < r) :
    ∃ A : Finset ℕ, A ⊆ Icc 2 (22*485432477^r) ∧ 2 ∈ A ∧ 22*485432477^r ∈ A ∧ mass A = 1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨A,inside,last,unit⟩ := packetTail r
  have small : outer ⊆ Icc 2 232792560 := by
    simp [outer,insert_subset_iff]
  obtain ⟨bound,inc,eq⟩ := extendPacket (by decide) small inside last
  rw [pow_succ,← Nat.mul_assoc]
  refine ⟨_,bound,mem_union_left _ (by decide : 2 ∈ outer),inc,?_⟩
  rw [eq,unit,outerMass]
  norm_num

/-- Sorting gives a strictly increasing exact list with this maximum. -/
theorem attainableList (hr : 0 < r) :
    ∃ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s ∧
      1 < s ⟨0,by omega⟩ ∧ (∑ i, 1 / (s i : ℝ)) = 1 ∧ s ⟨k-1,by omega⟩ = 22*485432477^r := by
  obtain ⟨A,inside,first,last,unit⟩ := attainable hr
  let e := A.orderEmbOfFin rfl
  have pow : 0 < 485432477^r := pow_pos (by decide) _
  have hk : 2 ≤ A.card := one_lt_card.mpr ⟨_,first,_,last,by omega⟩
  have bd (i : Fin A.card) : 2 ≤ e i ∧ e i ≤ 22*485432477^r :=
    mem_Icc.mp (inside (A.orderEmbOfFin_mem rfl i))
  have image : univ.image e = A := A.image_orderEmbOfFin_univ rfl
  refine ⟨A.card,hk,e,e.strictMono,(bd _).1,?_,?_⟩
  · have sum : mass (univ.image e) = 1 := by rw [image,unit]
    rwa [mass,sum_image e.injective.injOn] at sum
  · apply le_antisymm (bd _).2
    rw [← image] at last
    obtain ⟨i,_,hi⟩ := mem_image.mp last
    exact hi.ge.trans (e.monotone (Fin.le_def.mpr (by dsimp; omega)))

/-- One omitted adjacent pair for all exact sets under a common ceiling. -/
def Pair (M : ℕ) : Prop :=
  ∃ z : ℕ, 139*M < 1000*z ∧ z+1 ≤ M ∧
    ∀ A : Finset ℕ, A ⊆ Icc 2 M → mass A = 1 → z ∉ A ∧ z+1 ∉ A

/-- Take the last index below the omitted pair. The endpoint argument
    supplies such an index for the family without a start hypothesis. -/
theorem orderedGap {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0, by omega⟩)
    (one : (∑ i, 1 / (s i : ℝ)) = 1) (last : s ⟨k-1, by omega⟩ = M)
    (h : Pair M) (start : 1000*s ⟨0, by omega⟩ ≤ 139*M ∨ ∃ r : ℕ, 0 < r ∧ M = 22*485432477^r) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j := by
  let F := univ.image s
  have mem (i : Fin k) : s i ∈ F := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have endpt : M ∈ F := last ▸ mem ⟨k-1,by omega⟩
  have sub : F ⊆ Icc 2 M := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    refine mem_Icc.mpr ⟨first.trans_le (mono.monotone (Fin.le_def.mpr (Nat.zero_le _))),?_⟩
    rw [← last]
    exact mono.monotone (Fin.le_def.mpr (show i.val ≤ k - 1 by omega))
  have unit : mass F = 1 := by
    unfold mass F
    rw [sum_image mono.injective.injOn]
    exact one
  obtain ⟨z,lo,hi,miss⟩ := h
  obtain ⟨nox,noy⟩ := miss F sub unit
  have early : s ⟨0,by omega⟩ < z := by
    rcases start with start | ⟨r,hr,rfl⟩
    · omega
    · obtain ⟨j,hj,ha⟩ := endpoint hr sub endpt unit
      obtain ⟨i,_,hi⟩ := mem_image.mp ha
      have low := Nat.mul_le_mul_right (485432477^r) (mem_Icc.mp hj).2
      have h0 : s ⟨0,by omega⟩ ≤ s i := mono.monotone (Fin.le_def.mpr (Nat.zero_le _))
      omega
  let I := univ.filter (fun i => s i < z)
  have ne : I.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,early⟩⟩
  let i := I.max' ne
  have low : s i < z := (mem_filter.mp (I.max'_mem ne)).2
  have after := Fin.lt_def.mp (mono.lt_iff_lt.mp (show s i < s ⟨k-1,by omega⟩ by omega))
  let j : Fin k := ⟨i.val + 1,by omega⟩
  have lt : i < j := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have high : ¬ s j < z := fun hj => lt.not_ge (I.le_max' _ (mem_filter.mpr ⟨mem_univ _,hj⟩))
  have nz : s j ≠ z := fun e => nox (e ▸ mem j)
  have ns : s j ≠ z+1 := fun e => noy (e ▸ mem j)
  exact ⟨i,j,rfl,by omega⟩

/-- For any maximum, the pair suffices for starts at or below .139M. -/
theorem earlyGap {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0, by omega⟩)
    (one : (∑ i, 1 / (s i : ℝ)) = 1) (last : s ⟨k-1, by omega⟩ = M)
    (h : Pair M) (start : 1000*s ⟨0, by omega⟩ ≤ 139*M) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j :=
  orderedGap hk s mono first one last h (.inl start)

/-- Attainability holds at each positive exponent. A pair at that maximum
    then gives the gap for every strictly increasing exact list ending there. -/
theorem familyFromPair (hr : 0 < r) (h : Pair (22*485432477^r)) :
    (∃ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s ∧
      1 < s ⟨0,by omega⟩ ∧ (∑ i, 1 / (s i : ℝ)) = 1 ∧ s ⟨k-1,by omega⟩ = 22*485432477^r) ∧
    (∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s →
      1 < s ⟨0,by omega⟩ → (∑ i, 1 / (s i : ℝ)) = 1 → s ⟨k-1,by omega⟩ = 22*485432477^r →
      ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j) :=
  ⟨attainableList hr,fun _ hk s mono first one last =>
    orderedGap hk s mono first one last h (.inr ⟨r,hr,rfl⟩)⟩

#print axioms rowPrime
#print axioms endpoint
#print axioms extendPacket
#print axioms topSet
#print axioms topMass
#print axioms middleMass
#print axioms outerMass
#print axioms packetTail
#print axioms attainable
#print axioms attainableList
#print axioms orderedGap
#print axioms earlyGap
#print axioms familyFromPair
end Gap287.G36
