import Jump
import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3
import FiniteBase

/-!
Convert the finite branch of @sloan111's nested reduction to the original
gap statement at every maximum in its range. The archived prefix supplies
the small cases. The finite adjacent exclusions remain an explicit input.
-/

section
namespace Gap287.G23.FiniteRoot

open Finset
open OMA.R_Erdos287_erdos_287_R1_H2_R3

/-- Use only the first 37 maxima from the archived real reciprocal theorem. -/
theorem small : Jump.Range 0 37 := by
  intro M _ hi k hk s mono first mass last
  exact LtsPrefix.bound k hk s mono first mass
    (last.le.trans (hi.trans (by decide)))

/-- At each larger maximum in the finite interval, use the actual sequence to
supply the row of multiples for whichever member of the pair is selected. -/
theorem from_pair (finite : OMA.R_Erdos287_erdos_287_R1_H2_R3.H2) :
    Jump.Range 38 (1116544*2^13475/1000000) := by
  intro M lo hi k hk s mono first mass last
  have cut : 1000000 * M ≤ 1116544 * 2 ^ 13475 := by
    rw [Nat.mul_comm 1000000 M]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 1000000)).mp hi
  obtain ⟨x, right, short, blocked⟩ := finite M lo cut
  clear hi finite cut
  let S := univ.image s
  have bounds (n : ℕ) (hn : n ∈ S) : s ⟨0, by omega⟩ ≤ n ∧ n ≤ M := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact ⟨mono.monotone (Fin.le_def.mpr (Nat.zero_le _)),
      (mono.monotone (Fin.le_def.mpr (by change i.val ≤ k - 1; omega))).trans last.le⟩
  have sub : S ⊆ Icc 2 M := fun n hn =>
    mem_Icc.mpr ⟨le_trans first (bounds n hn).1, (bounds n hn).2⟩
  have total : (∑ n ∈ S, 1 / (n : ℝ)) = 1 := by
    unfold S
    rw [sum_image mono.injective.injOn]
    exact mass
  refine cross_pair k hk s x ?_ (right.trans last.ge) ?_
  · by_contra above
    have inside : S ⊆ Ioc x M := fun n hn => mem_Ioc.mpr
      ⟨(Nat.lt_of_not_ge above).trans_le (bounds n hn).1, (bounds n hn).2⟩
    have le := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ))
      inside (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))
    rw [total] at le
    exact short.not_ge le
  · intro i hit
    obtain ⟨p, D, _, py, hd, hall, off, bad⟩ := blocked (s i) hit
    have mem : s i ∈ S := mem_image.mpr ⟨i, mem_univ _, rfl⟩
    exact bad (S.filter (fun n => p ∣ n))
      (fun _ hn => sub (mem_filter.mp hn).1)
      (fun _ hn => (mem_filter.mp hn).2) (mem_filter.mpr ⟨mem, py⟩)
      (restrict_row M p D S sub total hd hall off)

/-- The complete finite range, conditional only on Sloan's finite hypothesis. -/
theorem through (finite : OMA.R_Erdos287_erdos_287_R1_H2_R3.H2) :
    Jump.Range 0 (1116544*2^13475/1000000) :=
  Jump.Range.join small (from_pair finite) (by decide)

#print axioms small
#print axioms from_pair
#print axioms through
end Gap287.G23.FiniteRoot
end
