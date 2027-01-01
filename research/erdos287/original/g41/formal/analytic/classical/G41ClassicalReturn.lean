import G41ClassicalGram
import G41ClassicalCover

/-! Sum the completed square over the signed determinant windows. The
diagonal is estimated directly before the nonzero-window estimate. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287 Erdos287.PairPrimeMoment Gap287.Signed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
attribute [local irreducible] DICutoff.order

variable {R H : Finset ℕ} {A : ℤ} {r h : ℕ} {K M ε X U D C F : ℝ} {J : Type}
  {u : ℕ+} {S : Finset Cell}

def diagonalCost (r h : ℕ) (K M D C : ℝ) := 42 * C * D * M^2 * r * h * K

def totalCost (r h : ℕ) (A : ℤ) (K M ε X U D C F : ℝ) :=
  diagonalCost r h K M D C +
    ∑ i ∈ buckets r h A, (slab r i).cost ε X U D C F (energyCap K M r h)

theorem diagonal_bound (b : Box R H A r h K) (label : Row → J) (a : Row → ℂ)
    (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M)
    (hD : 1 ≤ D) (hC : 1 ≤ C) (u : ℕ+) :
    ‖∑ t ∈ typeIFirstDiagonal (rect R H) A,
        pairWeight label a t * kernel D C u (key A t)‖ ≤ diagonalCost r h K M D C := by
  have cp := zero_lt_one.trans_le hC
  have dp := zero_lt_one.trans_le hD
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _t ∈ typeIFirstDiagonal (rect R H) A, M^2 * (42 * C * D) := by
      apply sum_le_sum
      intro t ht
      rw [norm_mul]
      exact mul_le_mul (norm_pair label a ha t (mem_filter.mp ht).1)
        (norm_kernel hD hC _ _) (norm_nonneg _) (sq_nonneg _)
    _ ≤ r * (h:ℝ) * K * (M^2 * (42 * C * D)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right b.diagonal (by positivity)
    _ = _ := by unfold diagonalCost; ring

theorem paired_split (R H : Finset ℕ) (A : ℤ) (u : ℕ+) (label : Row → J)
    (a : Row → ℂ) (D C : ℝ) :
    paired R H A u label a D C =
      (∑ t ∈ typeIFirstDiagonal (rect R H) A, pairWeight label a t * kernel D C u (key A t)) +
      ∑ k ∈ parts R H A, merged (rect R H) A label a k * kernel D C u k := by
  let W := fun t => pairWeight label a t * kernel D C u (key A t)
  let off := (rect R H).filter (fun t => ¬typeIFirstNativeFrequency A t = 0)
  have image : ∀ t ∈ off, key A t ∈ parts R H A :=
    fun t ht => mem_filter.mpr ⟨mem_image.mpr ⟨t,(mem_filter.mp ht).1,rfl⟩,
      (mem_filter.mp ht).2⟩
  have split : paired R H A u label a D C =
      (∑ t ∈ typeIFirstDiagonal (rect R H) A, W t) + ∑ t ∈ off, W t :=
    (sum_filter_add_sum_filter_not (rect R H) (fun t => typeIFirstNativeFrequency A t = 0) W).symm
  rw [split, ← sum_fiberwise_of_maps_to (g := key A) image W]
  congr 1
  apply sum_congr rfl
  intro k hk
  have e : off.filter (fun t => key A t = k) = typeIFirstSubfibre (rect R H) 1 A k := by
    ext t
    simp only [off,typeIFirstSubfibre,mem_filter]
    refine ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,?_⟩,z.2⟩⟩
    have nz := (mem_filter.mp hk).2
    have f : typeIFirstNativeFrequency A t = k.2 := congrArg Prod.snd z.2
    exact f ▸ nz
  rw [e,merged,sum_mul]
  apply sum_congr rfl
  intro t ht
  exact congrArg (fun x => pairWeight label a t * kernel D C u x) (mem_filter.mp ht).2

/-- A simultaneous bound on all nonzero determinants after merging j.
No parameter depends on the entries of the table beyond the amplitude cap. -/
theorem parts_bound (b : Box R H A r h K) (label : Row → J) (a : Row → ℂ)
    (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M)
    (hu : u ∈ posWin U) (g : Guard r h A ε X U D C F) :
    ‖∑ k ∈ parts R H A, merged (rect R H) A label a k * kernel D C u k‖ ≤
      ∑ i ∈ buckets r h A, (slab r i).cost ε X U D C F (energyCap K M r h) := by
  have assign : ∀ k ∈ parts R H A, tag r k ∈ buckets r h A := fun _ hk => tag_mem b hk
  rw [← sum_fiberwise_of_maps_to (g := tag r) assign]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  apply slice_bound b label a ha hu _ (g.valid b.pos hi)
  intro k hk
  obtain ⟨z,e⟩ := mem_filter.mp hk
  rw [← e]
  exact tag_keys b z

theorem paired_bound (b : Box R H A r h K) (label : Row → J) (a : Row → ℂ)
    (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M)
    (hu : u ∈ posWin U) (g : Guard r h A ε X U D C F) :
    ‖paired R H A u label a D C‖ ≤ totalCost r h A K M ε X U D C F := by
  rw [paired_split]
  exact (norm_add_le _ _).trans (add_le_add (diagonal_bound b label a ha g.base.d g.base.c u)
    (parts_bound b label a ha hu g))

theorem square_bound [Fintype J] (b : Box R H A r h K) (label : Row → J) (a : Row → ℂ)
    (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M)
    (hu : u ∈ posWin U) (g : Guard r h A ε X U D C F) (inside : Inside D C S) :
    (∑ p ∈ S, ∑ j : J, ‖row R H A u label a p j‖ ^ 2) ≤ totalCost r h A K M ε X U D C F :=
  (majorant b u label a (zero_lt_one.trans_le g.base.d) (zero_lt_one.trans_le g.base.c)
    inside).trans (paired_bound b label a ha hu g)

#print axioms diagonal_bound
#print axioms paired_split
#print axioms parts_bound
#print axioms paired_bound
#print axioms square_bound
end Gap287.G41.Smooth
end
