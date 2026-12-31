import G40Sparse

open Finset
namespace Gap287.G40
set_option maxHeartbeats 1600000

def oddSites (m N : ℕ) := (Icc m N).filter (fun n => ¬Even n)

def extra (m N : ℕ) (T Y : Finset ℕ) :=
  insert m (insert N (Y ∪ ((T \ Y).image Nat.pred ∪ (T \ Y).image Nat.succ)))

/-- This numeric estimate, in place of an existence assumption for a low
    word, is the only lower-margin input to the final equivalence. -/
def LowBudget (m N : ℕ) (T : Finset ℕ) (ε : ℝ) : Prop :=
  mass (oddSites m N) + ((2 : ℝ) * T.card + 2) / m ≤ 1 - ε

variable {m N P : ℕ} {T Y X : Finset ℕ} {ε : ℝ}

theorem extraCount (m N : ℕ) (hy : Y ⊆ T) : (extra m N T Y).card ≤ 2 * T.card + 2 := by
  let A := (T \ Y).image Nat.pred
  let B := (T \ Y).image Nat.succ
  have h1 : A.card ≤ (T \ Y).card := card_image_le
  have h2 : B.card ≤ (T \ Y).card := card_image_le
  have h3 := card_union_le A B
  have h4 := card_union_le Y (A ∪ B)
  have h5 := card_insert_le N (Y ∪ (A ∪ B))
  have h6 := card_insert_le m (insert N (Y ∪ (A ∪ B)))
  have h7 := card_sdiff_add_card_eq_card hy
  change (insert m (insert N (Y ∪ (A ∪ B)))).card ≤ 2 * T.card + 2
  omega

theorem extraMass (hm : 0 < m) (hx : X ⊆ Icc m N) (hy : Y ⊆ T)
    (h : X \ oddSites m N ⊆ extra m N T Y) :
    mass X ≤ mass (oddSites m N) + ((2 : ℝ) * T.card + 2) / m := by
  let A := X ∩ oddSites m N
  have add : mass (X \ A) + mass A = mass X := massDiff inter_subset_left
  have low : mass A ≤ mass (oddSites m N) := by
    rw [← massDiff (show A ⊆ oddSites m N from inter_subset_right)]
    exact le_add_of_nonneg_left (nonnegative _)
  have sub : X \ A ⊆ extra m N T Y := by
    intro n hn
    obtain ⟨x,a⟩ := mem_sdiff.mp hn
    exact h (mem_sdiff.mpr ⟨x,fun o => a (mem_inter.mpr ⟨x,o⟩)⟩)
  have many : ((X \ A).card : ℝ) ≤ 2 * T.card + 2 := by
    exact_mod_cast (card_le_card sub).trans (extraCount m N hy)
  have cost : mass (X \ A) ≤ ((2 : ℝ) * T.card + 2) / m := by
    calc
      _ ≤ ∑ _ ∈ X \ A, (1 : ℝ) / m := by
        apply sum_le_sum
        intro n hn
        have ge := (mem_Icc.mp (hx (mem_sdiff.mp hn).1)).1
        exact one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast ge)
      _ = ((X \ A).card : ℝ) / m := by rw [sum_const,nsmul_eq_mul,mul_one_div]
      _ ≤ _ := div_le_div_of_nonneg_right many (by positivity)
  rw [← add, add_comm]
  exact add_le_add low cost

/-- Select the free odd sites. Keep the original endpoints, all prescribed
    ones and the selected neighbors of each prescribed zero. -/
theorem lowerOfBudget (hm : 0 < m) (budget : LowBudget m N T ε) :
    Lower m N P T Y ε := by
  intro X w pat _
  let Z := T \ Y
  let A := (oddSites m N \ Z) ∪ (X ∩ extra m N T Y)
  have hy : Y ⊆ T := pat ▸ inter_subset_right
  have inside : A ⊆ Icc m N :=
    union_subset (sdiff_subset.trans (filter_subset ..)) (inter_subset_left.trans w.span)
  have keep (n : ℕ) (h : n ∈ X) (e : n ∈ extra m N T Y) : n ∈ A :=
    mem_union.mpr (Or.inr (mem_inter.mpr ⟨h,e⟩))
  have off (n : ℕ) (z : n ∈ Z) (h : n ∈ X) : False := by
    obtain ⟨a,b⟩ := mem_sdiff.mp z
    exact b (pat ▸ mem_inter.mpr ⟨h,a⟩)
  refine ⟨A,⟨inside,keep _ w.first (by simp [extra]),keep _ w.last (by simp [extra]),?_⟩,?_,?_⟩
  · intro n lo hi
    by_cases even : Even n
    · have odd : ¬Even (n+1) := by
        rw [Nat.even_iff] at even ⊢
        omega
      by_cases z : n+1 ∈ Z
      · have e : n ∈ Z.image Nat.pred := mem_image.mpr ⟨n+1,z,Nat.pred_succ n⟩
        have x := (w.hits n lo hi).resolve_right (off _ z)
        exact Or.inl (keep n x (by simp [extra,show n ∈ (T \ Y).image Nat.pred from e]))
      have o : n+1 ∈ oddSites m N := mem_filter.mpr ⟨mem_Icc.mpr (by omega),odd⟩
      exact Or.inr (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨o,z⟩)))
    by_cases z : n ∈ Z
    · have e : n+1 ∈ Z.image Nat.succ := mem_image.mpr ⟨n,z,rfl⟩
      have x := (w.hits n lo hi).resolve_left (off _ z)
      exact Or.inr (keep (n+1) x (by simp [extra,show n+1 ∈ (T \ Y).image Nat.succ from e]))
    have o : n ∈ oddSites m N := mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi.le⟩,even⟩
    exact Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨o,z⟩)))
  · ext n
    constructor
    · intro h
      obtain ⟨ha,ht⟩ := mem_inter.mp h
      by_contra b
      have z : n ∈ Z := mem_sdiff.mpr ⟨ht,b⟩
      exact (mem_union.mp ha).elim (fun t => (mem_sdiff.mp t).2 z)
        (fun t => off n z (mem_inter.mp t).1)
    intro y
    have x : n ∈ X := (mem_inter.mp (show n ∈ X ∩ T from pat.symm ▸ y)).1
    exact mem_inter.mpr ⟨keep n x (by simp [extra,y]),hy y⟩
  · apply le_trans _ budget
    apply extraMass hm inside hy
    intro n hn
    obtain ⟨a,o⟩ := mem_sdiff.mp hn
    exact (mem_inter.mp ((mem_union.mp a).resolve_left (fun k => o (mem_sdiff.mp k).1))).2

#print axioms extraCount
#print axioms extraMass
#print axioms lowerOfBudget
end Gap287.G40
