import OuterErase

/-!
Every row that survives the two exclusions gives the complete set of
residues required by the integer packing argument. Apply that argument
to prime rows after arbitrary changes of the column multipliers.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real Rect Flex Five
open scoped Classical

def changed (m : Cell → ℕ) (i : Cell) := m i * i.2

def choices (u : ℝ) (m : Cell → ℕ) (C : Finset Cell) :=
  ∀ j ∈ C, 0 < m j ∧ (m j:ℝ) ≤ limit u

def grid {L u : ℝ} (l : Family L u) (A : Finset ℕ) (D : Finset Cell) :=
  (A ×ˢ l.sites) \ D

variable {A B E : Finset ℕ} {D : Finset Cell} {L u : ℝ} {p r h : ℕ}
    {l : Family L u} {m : Cell → ℕ} {i : Cell} (s : Five.Scale L u)

theorem grid_mono (sub : A ⊆ B) : grid l A D ⊆ grid l B D :=
  sdiff_subset_sdiff (product_subset_product sub (Subset.refl _)) (Subset.refl _)

theorem change_cap (site : h ∈ l.sites) {c : ℕ} (small : 0 < c ∧ (c:ℝ) ≤ limit u) :
    0 < c*h ∧ c*h ≤ K L u := by
  obtain ⟨_,lo,hi⟩ := l.site site
  have hp : (0:ℝ) < h := by linarith only [lo,Nat.cast_nonneg (α := ℝ) (X L u)]
  refine ⟨Nat.mul_pos small.1 (Nat.cast_pos.mp hp),Nat.le_floor ?_⟩
  rw [Nat.cast_mul]
  exact mul_le_mul small.2 (by exact_mod_cast hi : (h:ℝ) ≤ X L u)
    hp.le (limit_pos l.s.base).le

theorem in_grid (hr : r ∈ A) (hh : h ∈ l.sites \ cut D r) : (r,h) ∈ grid l A D :=
  mem_sdiff.mpr ⟨mem_product.mpr ⟨hr,(mem_sdiff.mp hh).1⟩,fun hd =>
    (mem_sdiff.mp hh).2 (mem_cut.mpr hd)⟩

include s

theorem grid_size (rows : A ⊆ wide L) (l : Family L u) (D : Finset Cell) :
    #(grid l A D) ≤ N L * X L u := by
  have ar : A ⊆ Icc 1 (N L) := by
    intro r hr
    obtain ⟨pr,_,_,cap⟩ := row_test s (rows hr)
    exact mem_Icc.mpr ⟨pr.pos,cap⟩
  have ah : l.sites ⊆ Icc 1 (X L u) := by
    intro h hh
    obtain ⟨_,lo,hi⟩ := l.site hh
    have hp : (0:ℝ) < h := by linarith only [lo,Nat.cast_nonneg (α := ℝ) (X L u)]
    exact mem_Icc.mpr ⟨Nat.cast_pos.mp hp,hi⟩
  have cmp := card_le_card (Subset.trans (sdiff_subset : grid l A D ⊆ A ×ˢ l.sites)
    (product_subset_product ar ah))
  simpa only [grid,card_product,Nat.card_Icc,Nat.add_sub_cancel] using cmp

theorem grid_unit (pp : p.Prime) (big : bound L u < p) (rows : A ⊆ (wide L).erase p)
    (small : choices u m (grid l A D)) (hi : i ∈ grid l A D) :
    ¬p ∣ i.1 * changed m i := by
  obtain ⟨row,site⟩ := mem_product.mp (mem_sdiff.mp hi).1
  obtain ⟨pr,_,_,diff,_⟩ := row_info s (rows row)
  obtain ⟨pos,cap⟩ := change_cap site (small i hi)
  rw [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp pr]
  exact not_or.mpr ⟨diff.symm,fun dv => (cap.trans_lt (K_small s big)).not_ge
    (Nat.le_of_dvd pos dv)⟩

theorem rows_ready (ready : Ready l E) (bank : Bank L p A)
    (small : choices u m (grid l A D)) :
    Rows (kept L u A E D) (K L u) (changed m) (grid l (kept L u A E D) D) := by
  have sub : kept L u A E D ⊆ A := sdiff_subset
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨pr,_,_,_,cap⟩ := row_info s (bank.1 (sub hr))
    exact ⟨pr,cap⟩
  · intro i hi
    obtain ⟨row,site⟩ := mem_product.mp (mem_sdiff.mp hi).1
    exact ⟨row,change_cap site (small i (grid_mono sub hi))⟩
  · intro r hr t
    obtain ⟨row,ok,lost⟩ := mem_kept hr
    obtain ⟨V,inside,sum⟩ := ready.2 r (mem_erase.mp (bank.1 row)).2 ok (cut D r)
      lost (fun j => m (r,j)) (fun j hj => small (r,j) (in_grid row hj)) t
    refine ⟨V.image (Prod.mk r),?_,?_,?_⟩
    · intro i hi
      obtain ⟨h,hh,rfl⟩ := mem_image.mp hi
      exact in_grid hr (inside hh)
    · intro i hi
      obtain ⟨_,_,rfl⟩ := mem_image.mp hi
      rfl
    · rw [sum_image]
      · exact sum
      · intro i _ j _ eq
        exact congrArg Prod.snd eq

theorem bank_wave [Fact p.Prime] (big : bound L u < p) (lg : log p ≤ L)
    (ready : Ready l E) (bank : Bank L p A) (limitD : (#D:ℝ) ≤ tolerance L u)
    (small : choices u m (grid l A D)) :
    (p:ℝ) ≤ exp (depth L u) * #(reach (grid l (kept L u A E D) D) (term p (changed m))) := by
  have sub : kept L u A E D ⊆ A := sdiff_subset
  have inc := sub.trans bank.1
  exact (rows_ready s ready bank small).wave_bound
    (fun i hi => grid_unit s Fact.out big bank.1 small (grid_mono sub hi))
    (kept_product s Fact.out lg ready bank limitD)
    (wave_room s (grid_size s (inc.trans (erase_subset _ _)) l D))

#print axioms grid_mono
#print axioms change_cap
#print axioms in_grid
#print axioms grid_size
#print axioms grid_unit
#print axioms rows_ready
#print axioms bank_wave
end Gap287.G23.Outer
end
