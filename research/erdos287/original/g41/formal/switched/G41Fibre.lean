import G41FactorBins
import G41PrimeLists

/-! Labelled prime lists of a fixed product. The upper count permits
repetition. The lower bound constructs witnesses from distinct primes
and recovers the full product of factorials for repeated bin labels. -/
noncomputable section
namespace Gap287.G41.Switched
open Finset Reverse Substitution
set_option maxHeartbeats 3200000

def fibre (V : ℝ) (x : List ℕ) (n : ℕ) : Finset (List ℕ) :=
  (lists V x).filter fun y => y.prod = n

private lemma choicesLength (V : ℝ) (a : ℕ) (P : List ℕ) :
    (P.filter fun p => Test.bin V p == a).length = (P.map (Test.bin V)).count a := by
  induction P with
  | nil => simp
  | cons p P ih =>
    rw [List.filter_cons,List.map_cons,List.count_cons]
    split <;> simp_all

variable {V l r : ℝ} {n : ℕ} {P x : List ℕ}

theorem multiplicity (vp : 0 < V) (d : P.Nodup) (pr : ∀ p ∈ P, Nat.Prime p)
    (perm : (P.map (Test.bin V)).Perm x) : repetition x ≤ (fibre V x P.prod).card := by
  induction x generalizing P with
  | nil =>
    have e := perm.length_eq
    simp only [List.length_map,List.length_nil,List.length_eq_zero_iff] at e
    simp [e,repetition,fibre,lists]
    exact ⟨[],mem_filter.mpr ⟨mem_singleton_self _,rfl⟩⟩
  | cons a x ih =>
    let A := (P.filter fun p => Test.bin V p == a).toFinset
    let I := fun p => (fibre V x (P.erase p).prod).image (p::·)
    have C : A.card = x.count a + 1 := by
      unfold A
      rw [List.toFinset_card_of_nodup (d.filter _),choicesLength,
        perm.count_eq,List.count_cons_self]
    have D : (A : Set ℕ).PairwiseDisjoint I := by
      intro p _ q _ ne
      apply disjoint_left.mpr
      intro y hp hq
      obtain ⟨u,_,hu⟩ := mem_image.mp hp
      obtain ⟨v,_,hv⟩ := mem_image.mp hq
      exact ne (List.cons.inj (hu.trans hv.symm)).1
    have H (p : ℕ) (hp : p ∈ A) : p ∈ P ∧ Test.bin V p = a := by
      simpa [A] using hp
    have L (p : ℕ) (hp : p ∈ A) : repetition x ≤ (I p).card := by
      obtain ⟨m,b⟩ := H p hp
      have e := (List.perm_cons_erase m).map (Test.bin V)
      rw [List.map_cons,b] at e
      have inj : Function.Injective (fun y : List ℕ => p::y) :=
        fun _ _ h => (List.cons.inj h).2
      dsimp only [I]
      rw [card_image_of_injective _ inj]
      exact ih (d.erase p) (fun q h => pr q (List.mem_of_mem_erase h))
        (e.symm.trans perm).cons_inv
    have B : A.biUnion I ⊆ fibre V (a::x) P.prod := by
      intro y hy
      obtain ⟨p,hp,h⟩ := mem_biUnion.mp hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      obtain ⟨m,b⟩ := H p hp
      obtain ⟨w,c⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨memLists.mpr ⟨(memBin vp).mpr ⟨pr p m,?_⟩,w⟩,?_⟩
      · rw [← b]
        exact physical vp (pr p m)
      · rw [List.prod_cons,c,← List.prod_cons,← (List.perm_cons_erase m).prod_eq]
    apply le_trans _ (card_le_card B)
    rw [card_biUnion D]
    apply le_trans _ (sum_le_sum L)
    rw [sum_const,smul_eq_mul,C,repetitionCons]

theorem profileCount (vp : 0 < V) (sq : Squarefree n)
    (perm : (Test.profile V n).Perm x) : repetition x ≤ (fibre V x n).card := by
  have m := multiplicity (P := n.primeFactors.toList) vp (nodup_toList _)
    (fun p h => (Nat.mem_primeFactors.mp (mem_toList.mp h)).1) perm
  rwa [radical sq] at m

theorem fibreSum (V : ℝ) (x : List ℕ) (lp : 0 ≤ l) (rp : 0 ≤ r) :
    (∑ n ∈ Ioc ⌊l⌋₊ ⌊r⌋₊, (fibre V x n).card) = (hits V x l r).card := by
  have d : ((Ioc ⌊l⌋₊ ⌊r⌋₊ : Finset ℕ) : Set ℕ).PairwiseDisjoint (fibre V x) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro y a b
    exact ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have e : (Ioc ⌊l⌋₊ ⌊r⌋₊).biUnion (fibre V x) = hits V x l r := by
    ext y
    rw [mem_biUnion,hits,mem_filter,Set.mem_Ioc]
    simp only [mem_Ioc,Nat.floor_lt lp,Nat.le_floor_iff rp,fibre,mem_filter]
    constructor
    · rintro ⟨i,h,m,rfl⟩
      exact ⟨m,h⟩
    · rintro ⟨m,h⟩
      exact ⟨_,h,m,rfl⟩
  rw [← e,card_biUnion d]

/-- In each actual cut product, the first slot of a negative sorted
profile supplies a prime in the small range used for switching. -/
theorem leadingPrime {y : List ℕ} (vp : 0 < V) (m : x ∈ negativeSet)
    (hy : y ∈ hits V x l r) :
    ∃ a z p t, x = a::z ∧ y = p::t ∧ 4 ≤ a ∧ a ≤ 14 ∧
      Nat.Prime p ∧ (p:ℝ) ∈ physicalBin V a ∧ t ∈ lists V z ∧
      4/68 ≤ Real.log (p:ℝ)/V ∧ Real.log (p:ℝ)/V < 15/68 := by
  obtain ⟨h,neg⟩ := mem_filter.mp m
  obtain ⟨ord,g,k,s,b⟩ := fullRange.mp (List.mem_toFinset.mp h)
  cases x with
  | nil => simp at k
  | cons a z =>
    obtain ⟨i,mi,_,_,u⟩ := Cells.negativeMinimum g b s neg
    have ai : a ≤ i := by
      rcases List.mem_cons.mp mi with rfl|q
      · exact le_rfl
      · exact (List.pairwise_cons.mp ord).1 _ q
    have al := g a (.head _)
    have ah := ai.trans u
    have v := (mem_filter.mp hy).1
    rw [lists] at v
    obtain ⟨⟨p,t⟩,w,rfl⟩ := mem_image.mp v
    obtain ⟨hp,ht⟩ := mem_product.mp w
    obtain ⟨pp,hp'⟩ := (memBin vp).mp hp
    have e := (physicalIff vp (by exact_mod_cast pp.pos : (0:ℝ) < p) a).mp hp'
    have l' : (4:ℝ) ≤ a := by exact_mod_cast al
    have h' : (a:ℝ) ≤ 14 := by exact_mod_cast ah
    refine ⟨a,z,p,t,rfl,rfl,al,ah,pp,hp',ht,?_,?_⟩
    · exact le_trans (by linarith only [l']) e.1
    · exact lt_of_lt_of_le e.2 (by linarith only [h'])

#print axioms leadingPrime
#print axioms multiplicity
#print axioms profileCount
#print axioms fibreSum
end Gap287.G41.Switched
