import G41Corner
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sort

/-! Count distinct label orders when bins can repeat. The recursive
partition uses one branch per distinct first bin. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 4000000

def orbit (x : List ℕ) : Finset (List ℕ) := x.permutations.toFinset

theorem orbitIff {x y : List ℕ} : y ∈ orbit x ↔ y.Perm x := by
  rw [orbit,List.mem_toFinset,List.mem_permutations]

theorem repetitionPerm {x y : List ℕ} (p : x.Perm y) : repetition x = repetition y := by
  have e : x.toFinset = y.toFinset := by
    ext i
    rw [List.mem_toFinset,List.mem_toFinset,p.mem_iff]
  rw [repetition,repetition,e]
  apply Finset.prod_congr rfl
  intro i _
  rw [p.count_eq]

private def leading (x : List ℕ) (a : ℕ) : Finset (List ℕ) :=
  (orbit (x.erase a)).image (a::·)

private lemma heads (x : List ℕ) (ne : x ≠ []) :
    orbit x = x.toFinset.biUnion (leading x) := by
  ext y
  rw [orbitIff,Finset.mem_biUnion]
  constructor
  · intro p
    cases y with
    | nil => exact (ne (by simpa using p.symm)).elim
    | cons a y =>
      have h : a ∈ x := p.mem_iff.mp (.head _)
      exact ⟨a,List.mem_toFinset.mpr h,Finset.mem_image.mpr
        ⟨y,orbitIff.mpr (p.trans (List.perm_cons_erase h)).cons_inv,rfl⟩⟩
  · rintro ⟨a,h,m⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp m
    exact ((orbitIff.mp hz).cons _).trans (List.perm_cons_erase (List.mem_toFinset.mp h)).symm

private lemma separate (x : List ℕ) :
    (x.toFinset : Set ℕ).PairwiseDisjoint (leading x) := by
  intro a _ b _ ne
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hy
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hy'
  exact ne (List.cons.inj (hu.trans hv.symm)).1

private lemma countOrders (n : ℕ) (x : List ℕ) (h : x.length = n) :
    (orbit x).card * repetition x = n.factorial := by
  induction n generalizing x with
  | zero =>
    rw [List.length_eq_zero_iff.mp h]
    simp [orbit,repetition]
  | succ n ih =>
    have ne : x ≠ [] := by rintro rfl; simp at h
    rw [heads x ne,Finset.card_biUnion (separate x),Finset.sum_mul,Nat.factorial_succ]
    calc
      _ = ∑ a ∈ x.toFinset, x.count a * n.factorial := by
        apply Finset.sum_congr rfl
        intro a ha
        have p := List.perm_cons_erase (List.mem_toFinset.mp ha)
        have k := p.length_eq
        rw [List.length_cons,h] at k
        have inj : Function.Injective (fun y : List ℕ => a::y) :=
          fun _ _ e => (List.cons.inj e).2
        rw [leading,Finset.card_image_of_injective _ inj,repetitionPerm p,repetitionCons,
          p.count_eq,List.count_cons_self,mul_left_comm,ih (x.erase a) (by omega)]
      _ = _ := by rw [← Finset.sum_mul,List.sum_toFinset_count_eq_length,h]

theorem orbitSize (x : List ℕ) :
    (orbit x).card * repetition x = x.length.factorial := countOrders _ _ rfl

theorem sortedRep (x : List ℕ) :
    ∃ y : List ℕ, x.Perm y ∧ y.Pairwise (· ≤ ·) :=
  ⟨_,(List.mergeSort_perm x _).symm,List.pairwise_mergeSort' (· ≤ ·) x⟩

#print axioms orbitIff
#print axioms repetitionPerm
#print axioms orbitSize
#print axioms sortedRep
end Gap287.G41.Reverse
