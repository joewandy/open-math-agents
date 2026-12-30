import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith

/-!
Finite crossing for a corrected mass that may decrease when sites are added.
The last adjustment uses only the reserved sites.
-/

namespace Gap287.G23.Grid
open Finset

abbrev Sites := Finset ℕ

def mass (U : Sites) : ℚ := ∑ n ∈ U, (n:ℚ)⁻¹

def Between (lo hi U : Sites) : Prop := lo ⊆ U ∧ U ⊆ hi

def OnGrid (D : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (D:ℚ)*x = (z:ℚ)

/-- Only the middle third of the reserve's range has to be filled. -/
def Covers (D : ℕ) (C : Sites) : Prop :=
  ∀ x : ℚ, OnGrid D x → mass C / 3 ≤ x → x ≤ 2 * mass C / 3 →
    ∃ V ⊆ C, mass V = x

variable {lo hi U V C : Sites} {D : ℕ} {x y : ℚ}

theorem mass_nonneg (U : Sites) : 0 ≤ mass U :=
  sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

theorem mass_mono (h : U ⊆ V) : mass U ≤ mass V :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

theorem mass_union (U V : Sites) : mass (U ∪ V) ≤ mass U + mass V := by
  have eq : mass (U ∪ V) + mass (U ∩ V) = mass U + mass V := sum_union_inter
  exact (le_add_of_nonneg_right (mass_nonneg _)).trans_eq eq

theorem mass_remove (h : V ⊆ U) : mass (U \ V) + mass V = mass U := sum_sdiff h

theorem OnGrid.sub_one (h : OnGrid D x) : OnGrid D (x - 1) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z - (D:ℤ),?_⟩
  rw [mul_sub, hz, mul_one, Int.cast_sub, Int.cast_natCast]

/-- A smallest selection reaching the target either equals the low
selection or has a predecessor strictly below the target. Only upward
jumps need to be bounded. -/
theorem crossing {F : Sites → ℚ} {target cap : ℚ}
    (bounds : lo ⊆ hi) (hc : 0 ≤ cap)
    (low : F lo ≤ target) (high : target ≤ F hi)
    (step : ∀ U, Between lo hi U → ∀ i ∈ hi, i ∉ U → F (insert i U) ≤ F U + cap) :
    ∃ U, Between lo hi U ∧ target ≤ F U ∧ F U ≤ target + cap := by
  classical
  let L := hi.powerset.filter (fun U => lo ⊆ U ∧ target ≤ F U)
  have top : hi ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bounds,high⟩
  obtain ⟨U,hu,minimal⟩ := exists_min_image L card ⟨hi,top⟩
  obtain ⟨up,lb,hit⟩ := mem_filter.mp hu
  have ub := mem_powerset.mp up
  refine ⟨U,⟨lb,ub⟩,hit,?_⟩
  by_cases h : U ⊆ lo
  · rw [subset_antisymm h lb]
    exact low.trans (le_add_of_nonneg_right hc)
  obtain ⟨i,hiu,hil⟩ := exists_of_ssubset (show lo ⊂ U from ⟨lb,h⟩)
  have le : lo ⊆ U.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨fun e => hil (e ▸ hj),lb hj⟩
  have ue : U.erase i ⊆ hi := (erase_subset ..).trans ub
  have miss : F (U.erase i) < target := by
    by_contra! he
    exact (card_erase_lt_of_mem hiu).not_ge
      (minimal _ (mem_filter.mpr ⟨mem_powerset.mpr ue,le,he⟩))
  have jump := step _ ⟨le,ue⟩ i (ub hiu) (notMem_erase i U)
  rw [insert_erase hiu] at jump
  exact jump.trans (add_le_add_left miss.le _)

/-- A legal selection of exact mass one with the two witnesses retained.
The predicate may express any contact, endpoint or bit conditions. -/
theorem exact_crossing {W : Sites → Sites} {P : Sites → Prop}
    (bounds : lo ⊆ hi) (reserve : 0 < mass C) (coverage : Covers D C)
    (inside : ∀ U, Between lo hi U → C ⊆ W U ∧ W U ⊆ U)
    (grid : ∀ U, Between lo hi U → OnGrid D (mass (W U)))
    (legal : ∀ U, Between lo hi U → ∀ V ⊆ C, P (W U \ V))
    (low : mass (W lo) ≤ 1 + mass C / 2) (high : 1 + mass C / 2 ≤ mass (W hi))
    (step : ∀ U, Between lo hi U → ∀ i ∈ hi, i ∉ U →
      mass (W (insert i U)) ≤ mass (W U) + mass C / 6) :
    ∃ U, Between lo hi U ∧ ∃ V ⊆ C,
      W U \ V ⊆ hi ∧ P (W U \ V) ∧ mass (W U \ V) = 1 := by
  obtain ⟨U,hu,lb,ub⟩ := crossing (F := fun X => mass (W X))
    (cap := mass C / 6) bounds (by linarith) low high step
  obtain ⟨V,hv,ev⟩ := coverage _ (grid U hu).sub_one (by linarith) (by linarith)
  obtain ⟨cw,wu⟩ := inside U hu
  refine ⟨U,hu,V,hv,sdiff_subset.trans (wu.trans hu.2),legal U hu V hv,?_⟩
  have total := mass_remove (hv.trans cw)
  linarith

#print axioms mass_nonneg
#print axioms mass_mono
#print axioms mass_union
#print axioms mass_remove
#print axioms OnGrid.sub_one
#print axioms crossing
#print axioms exact_crossing
end Gap287.G23.Grid
