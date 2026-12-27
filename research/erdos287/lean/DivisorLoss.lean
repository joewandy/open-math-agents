import LossMass

/-!
Count even sites with both neighbours in the interval. A missing site can
exclude at most its own position and both adjacent ones.
-/

noncomputable section
namespace Gap287.G23.DivisorLoss

open Finset Real
open scoped Classical


def interiorEven (m N : ℕ) := (Icc m N).filter fun n =>
  Even n ∧ n-1 ∈ Icc m N ∧ n+1 ∈ Icc m N

def safe (m N Q : ℕ) := (Icc m N).filter fun n =>
  Even n ∧ n-1 ∈ Icc m N ∧ n+1 ∈ Icc m N ∧ n ∣ Q ∧ n-1 ∣ Q ∧ n+1 ∣ Q

def avoid (m N : ℕ) (D : Finset ℕ) := (interiorEven m N).filter fun n =>
  n ∉ D ∧ n-1 ∉ D ∧ n+1 ∉ D

variable {N m T : ℕ}

theorem count_interior (m N : ℕ) : N ≤ m + 2*#(interiorEven m N) + 3 := by
  have h : #(Ico (m/2+1) (N/2)) ≤ #(interiorEven m N) := by
    apply card_le_card_of_injOn (fun j => 2*j)
    · intro j hj
      obtain ⟨lo,hi⟩ := mem_Ico.mp hj
      change 2*j ∈ interiorEven m N
      rw [interiorEven,mem_filter,Nat.even_iff]
      simp only [mem_Icc]
      omega
    · intro i _ j _ eq
      dsimp at eq
      omega
  rw [Nat.card_Ico] at h
  omega

theorem avoid_cover (m N : ℕ) (D : Finset ℕ) :
    interiorEven m N ⊆ avoid m N D ∪ (D ∪ Gibbs.Frame.neighbors D) := by
  intro n hn
  by_cases yes : n ∈ D
  · exact mem_union_right _ (mem_union_left _ yes)
  by_cases left : n-1 ∈ D
  · by_cases np : n = 0
    · exact (yes (by simpa only [np,Nat.zero_sub] using left)).elim
    refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨n-1,left,?_⟩))
    exact mem_insert_of_mem (mem_singleton.mpr (by omega))
  by_cases right : n+1 ∈ D
  · refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨n+1,right,?_⟩))
    exact mem_insert.mpr (Or.inl (by omega))
  exact mem_union_left _ (mem_filter.mpr ⟨hn,yes,left,right⟩)

theorem avoid_size (m N : ℕ) (D : Finset ℕ) :
    N ≤ m + 2*#(avoid m N D) + 6*#D + 3 := by
  have h := (card_le_card (avoid_cover m N D)).trans (card_union_le _ _)
  have j := card_union_le D (Gibbs.Frame.neighbors D)
  have k := Gibbs.Frame.neighbors_card D
  have l := count_interior m N
  omega

theorem safe_eq (pos : 0 < m) (N T : ℕ) :
    safe m N (Nat.lcmUpto T) = avoid m N (lost N T) := by
  have good (n : ℕ) (h : n ∈ Icc m N) :
      n ∉ lost N T ↔ n ∣ Nat.lcmUpto T := by
    obtain ⟨lo,up⟩ := mem_Icc.mp h
    have inside : n ∈ Icc 1 N := mem_Icc.mpr ⟨pos.trans_le lo,up⟩
    simp [lost,inside]
  ext n
  simp only [safe,avoid,interiorEven,mem_filter]
  constructor
  · rintro ⟨i,e,l,r,d,a,b⟩
    exact ⟨⟨i,e,l,r⟩,(good n i).mpr d,(good _ l).mpr a,(good _ r).mpr b⟩
  · rintro ⟨⟨i,e,l,r⟩,d,a,b⟩
    exact ⟨i,e,l,r,(good n i).mp d,(good _ l).mp a,(good _ r).mp b⟩

theorem safe_size (h : Window N m) :
    0.29*N ≤ (#(safe m N (Nat.lcmUpto (limit N))):ℝ) := by
  rw [safe_eq (window_pos h)]
  have b := avoid_size m N (lost N (limit N))
  have t : (N:ℝ) ≤ m + 2*(#(avoid m N (lost N (limit N))):ℝ) +
      6*(#(lost N (limit N)):ℝ) + 3 := by exact_mod_cast b
  linarith only [t,h.right,huge h.large,loss_scaled (scale h.large)]

theorem even_count (big : 10^18 ≤ log N)
    (left : 0.32*(N:ℝ) ≤ m) (right : (m:ℝ) ≤ (N:ℝ)/3) :
    0.23*N ≤ (#(safe m N (Nat.lcmUpto (limit N))):ℝ) :=
  (mul_le_mul_of_nonneg_right (by norm_num : (0.23:ℝ) ≤ 0.29) (Nat.cast_nonneg N)).trans
    (safe_size ⟨big,left,right⟩)

#print axioms count_interior
#print axioms avoid_cover
#print axioms avoid_size
#print axioms safe_eq
#print axioms safe_size
#print axioms even_count
end Gap287.G23.DivisorLoss
end
