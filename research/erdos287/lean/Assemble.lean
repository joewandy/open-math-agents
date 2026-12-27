import Prefix
import FiniteEnd
import FiniteRoot
import LocalBand
import LocalTarget
import PriorUpper

/-!
Compare the original question with the independent-choice question.
Following @sloan111's row restriction, a single exact sum supplies a legal
row at every prime. This implication has only one direction.
-/

namespace Gap287.G23.Continuous

open Finset
open OMA.R_Erdos287_erdos_287_R1_H2_R3

/-- Inclusive end of the chain of thirty new pairs. -/
def U : ℕ := LocalBand.u31

/-- The original question restricted to the strict middle. -/
def Middle : Prop := ∀ M : ℕ, U < M → M < (2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10))) → Jump.SafeAt M

theorem endpoints : 4770660693 * Lift.X ≤ U ∧ U < 4770660694 * Lift.X :=
  LocalBand.last_scale

theorem grows : Lift.X ≤ U :=
  (Nat.le_mul_of_pos_left Lift.X (by decide : 0 < 4770660693)).trans endpoints.1

/-- No input about the earlier finite calculation enters this equivalence. -/
theorem h4_iff :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1.H4 ↔ LocalRange.Remaining U :=
  LocalRange.h4_iff grows LocalBand.step31

theorem sloan_iff :
    OMA.R_Erdos287_erdos_287_R1_H2_R3.H3 ↔ LocalRange.Remaining U := by
  constructor
  · intro h A M first le lo _ mass
    exact h A M first le (LocalRange.above.mp (grows.trans_lt lo)) mass
  · intro h
    exact G21.sloan_of_middle (h4_iff.mpr h)

/-- At a single maximum take every row from the same list. -/
theorem safe {M : ℕ} (h : ∀ A : ℕ, 2 ≤ A → A ≤ M →
    1 ≤ (∑ n ∈ Icc A M, 1 / (n : ℝ)) → LocalRange.Independent A M) :
    Jump.SafeAt M := by
  intro k hk s mono first mass last
  let A := s ⟨0, by omega⟩
  let S := univ.image s
  have hin : S ⊆ Icc A M := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨mono.monotone (Fin.le_def.mpr (Nat.zero_le _)),
      (mono.monotone (Fin.le_def.mpr (by change i.val ≤ k - 1; omega))).trans last.le⟩
  have sub : S ⊆ Icc 2 M := fun n hn =>
    mem_Icc.mpr ⟨le_trans first (mem_Icc.mp (hin hn)).1, (mem_Icc.mp (hin hn)).2⟩
  have total : (∑ n ∈ S, 1 / (n : ℝ)) = 1 := by
    unfold S
    rw [sum_image mono.injective.injOn]
    exact mass
  have le : A ≤ M := (mem_Icc.mp (hin (mem_image.mpr
    ⟨⟨0, by omega⟩, mem_univ _, rfl⟩))).2
  have enough := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ))
    hin (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))
  rw [total] at enough
  obtain ⟨P, D, all, rows, fail⟩ := h A first le enough
  let W := fun p : ℕ => S.filter (p ∣ ·)
  have legal : ∀ p ∈ P, W p ⊆ Icc A M ∧ (∀ n ∈ W p, p ∣ n) ∧
      p ∣ (∑ n ∈ W p, D / n) := by
    intro p hp
    obtain ⟨_, hd, off⟩ := rows p hp
    exact ⟨fun _ hn => hin (mem_filter.mp hn).1, fun _ hn => (mem_filter.mp hn).2,
      restrict_row M p D S sub total hd all off⟩
  obtain ⟨j, p, q, left, right, _, _, dp, dq, skip, skip'⟩ := fail W legal
  refine cross_pair k hk s j left (right.trans last.ge) ?_
  intro i hit
  have mem : s i ∈ S := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  rcases hit with e | e
  · rw [e] at mem
    exact skip (mem_filter.mpr ⟨mem, dp⟩)
  · rw [e] at mem
    exact skip' (mem_filter.mpr ⟨mem, dq⟩)

theorem middle_of_independent (h : LocalRange.Remaining U) : Middle :=
  fun M lo hi => safe (fun A first le mass => h A M first le lo hi mass)

/-- Reuse the existing prefix and replace the old last calculation. -/
theorem assemble (band : FiniteBand.Band 2202 13475) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3.H2 :=
  FiniteEnd.to_parent OMA.solution (FiniteBand.pred_lower band)

theorem extend (f : OMA.R_Erdos287_erdos_287_R1_H2_R3.H2) :
    LocalRange.Range 38 U :=
  LocalRange.Range.join (LocalRange.finite_iff.mp f) LocalBand.step31 le_rfl

theorem through (f : OMA.R_Erdos287_erdos_287_R1_H2_R3.H2) : Jump.Range 0 U :=
  Jump.Range.join FiniteRoot.small (fun M lo hi =>
    safe (fun _ first _ mass => (extend f M lo hi).independent first mass)) (by decide)

/-- The same statement as the original conjecture, with only the still open
maxima retained on the right. The type on the left uses no term of the conjecture. -/
theorem reduce (f : Jump.Range 0 U) : (type_of% @Erdos287.erdos_287) ↔ Middle := by
  constructor
  · intro h _ _ _ k hk s mono first mass _
    exact h k hk s mono first mass
  · intro h k hk s mono first mass
    let M := s ⟨k-1, by omega⟩
    rcases le_or_gt M U with low | lo
    · exact f M (Nat.zero_le _) low k hk s mono first mass rfl
    rcases lt_or_ge M (2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10))) with hi | top
    · exact h M lo hi k hk s mono first mass rfl
    exact G21.upper k hk s mono first mass top

#print axioms endpoints
#print axioms grows
#print axioms h4_iff
#print axioms sloan_iff
#print axioms safe
#print axioms middle_of_independent
#print axioms assemble
#print axioms extend
#print axioms through
#print axioms reduce
end Gap287.G23.Continuous
