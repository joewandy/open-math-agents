import G41Book
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range

/-! Enumerate every full profile, in descending order internally.
Reverse once to get the nondecreasing lists used for the density. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 3000000

def catalogue : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | n+1, j, q =>
      [] :: (List.range (min j q - 3)).flatMap fun i =>
        (catalogue n (j-(i+4)) (i+4)).map ((i+4) :: ·)

theorem member {x : List ℕ} {n j q : ℕ} :
    x ∈ catalogue n j q ↔ ordered q x = true ∧ x.sum ≤ j ∧ x.length ≤ n := by
  induction n generalizing j q x with
  | zero => cases x <;> simp [catalogue,ordered]
  | succ n ih =>
    cases x with
    | nil => simp [catalogue,ordered]
    | cons b x =>
      simp only [catalogue,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,
        List.mem_range,List.mem_map,List.cons.injEq,ordered,Bool.and_eq_true,
        decide_eq_true_eq,List.length_cons,List.sum_cons]
      constructor
      · rintro ⟨i,hi,y,hy,e,u⟩
        subst b
        subst y
        obtain ⟨o,v,l⟩ := ih.mp hy
        exact ⟨⟨⟨by omega,by omega⟩,o⟩,by omega,by omega⟩
      · rintro ⟨⟨⟨lo,hi⟩,o⟩,s,l⟩
        refine ⟨b-4,by omega,x,ih.mpr ?_,by omega,rfl⟩
        rw [Nat.sub_add_cancel lo]
        exact ⟨o,by omega,by omega⟩

theorem distinct (n j q : ℕ) : (catalogue n j q).Nodup := by
  induction n generalizing j q with
  | zero => simp [catalogue]
  | succ n ih =>
    rw [catalogue,List.nodup_cons,List.nodup_flatMap]
    refine ⟨by simp,fun i _ => (ih _ _).map (by intro a b e; exact (List.cons.inj e).2),?_⟩
    apply List.Pairwise.imp _ (show (List.range (min j q - 3)).Nodup from List.nodup_range)
    intro i k ne
    apply List.disjoint_left.mpr
    intro y h₁ h₂
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h₁
    obtain ⟨b,_,e⟩ := List.mem_map.mp h₂
    exact ne (Nat.add_right_cancel (List.cons.inj e).1.symm)

private lemma listBound {n j q : ℕ} (hj : j ≤ 68) :
    (catalogue n j q).length ≤ 69^n := by
  induction n generalizing q j with
  | zero => simp [catalogue]
  | succ n ih =>
    let f := fun i => (catalogue n (j-(i+4)) (i+4)).map ((i+4) :: ·)
    have piece (k : ℕ) : ((List.range k).flatMap f).length ≤ k * 69^n := by
      induction k with
      | zero => simp
      | succ k z =>
        rw [List.range_succ,List.flatMap_append,List.length_append,Nat.succ_mul]
        apply Nat.add_le_add z
        simp only [List.flatMap_singleton,f,List.length_map]
        exact ih (by omega)
    rw [catalogue,List.length_cons,pow_succ']
    have h := (piece (min j q - 3)).trans (Nat.mul_le_mul_right (69^n)
      (show min j q - 3 ≤ 68 by omega))
    have hp : 0 < 69^n := Nat.pow_pos (by decide)
    change ((List.range _).flatMap f).length+1 ≤ _
    omega

private lemma orderIff {x : List ℕ} {q : ℕ} :
    ordered q x = true ↔ x.Pairwise (· ≥ ·) ∧ ∀ i ∈ x, 4 ≤ i ∧ i ≤ q := by
  induction x generalizing q with
  | nil => simp [ordered]
  | cons i x ih =>
    rw [ordered,Bool.and_eq_true,decide_eq_true_eq,ih,List.pairwise_cons]
    constructor
    · rintro ⟨⟨il,iu⟩,p,a⟩
      refine ⟨⟨fun y hy => (a y hy).2,p⟩,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact ⟨il,iu⟩
      · exact ⟨(a y h).1,(a y h).2.trans iu⟩
    · rintro ⟨⟨z,p⟩,a⟩
      exact ⟨a i (.head _),p,fun y h => ⟨(a y (.tail _ h)).1,z _ h⟩⟩

private lemma sumBound {x : List ℕ} (h : ∀ i ∈ x, 4 ≤ i) :
    4*x.length ≤ x.sum ∧ ∀ j ∈ x, j ≤ x.sum := by
  induction x with
  | nil => simp
  | cons i x ih =>
    obtain ⟨s,b⟩ := ih (fun j hj => h j (.tail _ hj))
    have u := h i (.head _)
    rw [List.length_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h'
    · omega
    · exact (b _ h').trans (Nat.le_add_left _ _)

def kept (x : List ℕ) : Bool := decide (2 ≤ x.length ∧ 68-x.sum < x.length)
def profiles := ((catalogue 17 68 68).map List.reverse).filter kept

theorem uniqueProfiles : profiles.Nodup :=
  ((distinct 17 68 68).map List.reverse_injective).filter _

theorem crudeLength : profiles.length ≤ 69^17 := by
  apply le_trans (List.length_filter_le _ _)
  rw [List.length_map]
  exact listBound le_rfl

/-- Both lower-face and interior profiles. The missing upper corner is
excluded by the strict upper endpoint of every actual bin. -/
theorem fullRange {x : List ℕ} :
    x ∈ profiles ↔ x.Pairwise (· ≤ ·) ∧ (∀ i ∈ x, 4 ≤ i) ∧
      2 ≤ x.length ∧ x.sum ≤ 68 ∧ 68 < x.sum+x.length := by
  rw [profiles,List.mem_filter,List.mem_map,kept,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,a,c⟩
    obtain ⟨o,k,_⟩ := member.mp hy
    obtain ⟨ord,b⟩ := orderIff.mp o
    refine ⟨List.pairwise_reverse.mpr ord,fun i hi => (b i (List.mem_reverse.mp hi)).1,
      a,by rwa [List.sum_reverse],?_⟩
    omega
  · rintro ⟨ord,h,a,s,z⟩
    obtain ⟨l,b⟩ := sumBound h
    refine ⟨⟨x.reverse,member.mpr ?_,List.reverse_reverse x⟩,a,by omega⟩
    rw [List.sum_reverse,List.length_reverse,orderIff]
    refine ⟨⟨List.pairwise_reverse.mpr ord,?_⟩,s,by omega⟩
    intro i hi
    have m := List.mem_reverse.mp hi
    exact ⟨h i m,(b i m).trans s⟩

#print axioms member
#print axioms distinct
#print axioms uniqueProfiles
#print axioms crudeLength
#print axioms fullRange
end Gap287.G41.Reverse
