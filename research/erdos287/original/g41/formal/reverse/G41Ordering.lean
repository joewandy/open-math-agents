import G41ProfileOrbit
import G41Nu

/-! Ordered formulation of the same rate, with r! in the denominator.
The profile sum and ordered sum both range over arbitrary list lengths. -/
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 5000000

theorem goodPerm {x y : List ℕ} (p : x.Perm y) (h : good x) : good y :=
  fun i hi => h i (p.mem_iff.mpr hi)

theorem valuePerm (T : Book) {x y : List ℕ} (p : x.Perm y) : value T x = value T y := by
  unfold value
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  unfold amount choices
  apply congrArg (fun n : ℕ => z.2 * (n:ℤ))
  apply Finset.prod_congr rfl
  intro i _
  rw [p.count_eq]

theorem lossPerm (T : Book) {x y : List ℕ} (p : x.Perm y) : loss T x = loss T y := by
  rw [loss,loss,valuePerm T p]

noncomputable def orderedPiece (T : Book) (t : ℝ) (x : List ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((loss T x : ℝ) / (100000000 * x.length.factorial)) * rate x t

noncomputable def orderedNu (T : Book) (t : ℝ) : ℝ≥0∞ := by
  classical
  exact ∑' x : List ℕ, if good x ∧ 2 ≤ x.length then orderedPiece T t x else 0

theorem oneOrbit (T : Book) (t : ℝ) (x : List ℕ) :
    ∑ y ∈ orbit x, orderedPiece T t y = piece T t x := by
  calc
    _ = ∑ _ ∈ orbit x, orderedPiece T t x := by
      apply Finset.sum_congr rfl
      intro y hy
      have p := orbitIff.mp hy
      rw [orderedPiece,orderedPiece,ratePerm p,p.length_eq,lossPerm T p]
    _ = _ := by
      have a : 0 < (orbit x).card := Finset.card_pos.mpr ⟨x,orbitIff.mpr (.refl _)⟩
      have b := repeatPositive x
      rw [Finset.sum_const,nsmul_eq_mul,orderedPiece,piece,← mul_assoc,
        ← ENNReal.ofReal_natCast (orbit x).card,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply congrArg (fun z => ENNReal.ofReal z * rate x t)
      rw [← orbitSize,Nat.cast_mul]
      field_simp

def orderedProfiles := profiles.toFinset.biUnion orbit

theorem orderedRange {x : List ℕ} :
    x ∈ orderedProfiles ↔ good x ∧ 2 ≤ x.length ∧ x.sum ≤ 68 ∧ 68 < x.sum+x.length := by
  rw [orderedProfiles,Finset.mem_biUnion]
  constructor
  · rintro ⟨y,m,v⟩
    obtain ⟨_,g,n,a,b⟩ := fullRange.mp (List.mem_toFinset.mp m)
    have p := orbitIff.mp v
    rw [p.length_eq,p.sum_eq]
    exact ⟨goodPerm p.symm g,n,a,b⟩
  · rintro ⟨g,n,a,b⟩
    obtain ⟨y,p,h⟩ := sortedRep x
    rw [p.length_eq] at n b
    rw [p.sum_eq] at a b
    exact ⟨y,List.mem_toFinset.mpr (fullRange.mpr ⟨h,goodPerm p g,n,a,b⟩),orbitIff.mpr p⟩

private lemma separated : (profiles.toFinset : Set (List ℕ)).PairwiseDisjoint orbit := by
  intro x hx y hy ne
  apply Finset.disjoint_left.mpr
  intro z a b
  have p := (orbitIff.mp a).symm.trans (orbitIff.mp b)
  exact ne (p.eq_of_pairwise' (fullRange.mp (List.mem_toFinset.mp hx)).1
    (fullRange.mp (List.mem_toFinset.mp hy)).1)

private lemma orderedFiniteAux (T : Book) {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001)
    (I : Finset (List ℕ)) (e : ∀ x, x ∈ I ↔ good x ∧ 2 ≤ x.length ∧ x.sum ≤ 68 ∧ 68 < x.sum+x.length) :
    orderedNu T t = ∑ x ∈ I, orderedPiece T t x := by
  classical
  unfold orderedNu
  rw [tsum_eq_sum (s := I)]
  · apply Finset.sum_congr rfl
    intro y hy
    obtain ⟨g,k,_⟩ := (e y).mp hy
    exact if_pos ⟨g,k⟩
  · intro x hx
    by_cases h : good x ∧ 2 ≤ x.length
    · have e : rate x t = 0 := by
        by_contra ne
        exact hx ((e x).mpr ⟨h.1,h.2,rateSupport lo hi ne⟩)
      rw [if_pos h,orderedPiece,e,mul_zero]
    · rw [if_neg h]

theorem orderedFinite (T : Book) {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001) :
    orderedNu T t = ∑ x ∈ orderedProfiles, orderedPiece T t x :=
  orderedFiniteAux T lo hi orderedProfiles (fun _ => orderedRange)

theorem orderedFormula (T : Book) {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001) :
    orderedNu T t = nu T t := by
  rw [orderedFinite T lo hi,fullNu T lo hi,← List.sum_toFinset _ uniqueProfiles,
    orderedProfiles,Finset.sum_biUnion separated]
  exact Finset.sum_congr rfl fun x _ => oneOrbit T t x

#print axioms goodPerm
#print axioms valuePerm
#print axioms lossPerm
#print axioms oneOrbit
#print axioms orderedRange
#print axioms orderedFinite
#print axioms orderedFormula
end Gap287.G41.Reverse
