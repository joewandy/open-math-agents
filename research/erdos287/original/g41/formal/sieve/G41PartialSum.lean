import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Finite summation by parts for a decreasing test. The affine upper
bound on cumulative mass has an atom A at r and constant density B. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset MeasureTheory
set_option maxHeartbeats 2400000

variable {ι : Type} [DecidableEq ι]
variable {r A B T c : ℝ} {q : ℝ → ℝ} {t a : ι → ℝ} {S : Finset ι}

def Caps (S : Finset ι) (t a : ι → ℝ) (r A B : ℝ) :=
  ∀ u : ℝ, r ≤ u → ∑ i ∈ S with t i ≤ u, a i ≤ A+B*(u-r)

theorem stretch (bp : 0 ≤ B) (cont : Continuous q) (anti : AntitoneOn q (Set.Ici r))
    (left : r ≤ c) (right : c ≤ T) {mass total : ℝ} (room : mass ≤ A+B*(c-r))
    (start : total + (A+B*(c-r)-mass)*q c ≤ A*q r + B*(∫ x in r..c, q x)) :
    total + (A+B*(T-r)-mass)*q T ≤ A*q r + B*(∫ x in r..T, q x) := by
  have mono := anti left (left.trans right) right
  have tail : (∫ _ in c..T, q T) ≤ ∫ x in c..T, q x := by
    apply intervalIntegral.integral_mono_on right intervalIntegrable_const
      (cont.intervalIntegrable _ _)
    intro x hx
    exact anti (left.trans hx.1) (left.trans right) hx.2
  rw [intervalIntegral.integral_const,smul_eq_mul] at tail
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable r c) (cont.intervalIntegrable c T)]
  linarith only [start,mul_le_mul_of_nonneg_left tail bp,
    mul_nonneg (sub_nonneg.mpr room) (sub_nonneg.mpr mono)]

theorem partialSum (ap : 0 ≤ A) (bp : 0 ≤ B) (cont : Continuous q)
    (anti : AntitoneOn q (Set.Ici r)) (rt : r ≤ T)
    (pos : ∀ i ∈ S, 0 ≤ a i)
    (bounds : ∀ i ∈ S, r ≤ t i ∧ t i ≤ T) (cap : Caps S t a r A B) :
    (∑ i ∈ S, a i*q (t i)) + (A+B*(T-r)-(∑ i ∈ S, a i))*q T ≤
      A*q r + B*(∫ x in r..T, q x) := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|h
    · subst S
      simp only [sum_empty]
      exact stretch bp cont anti le_rfl rt (by simpa using ap) (by simp)
    obtain ⟨m,hm,maximal⟩ := exists_max_image S t h
    have lo := (bounds m hm).1
    have hi := (bounds m hm).2
    have room := cap (t m) lo
    rw [filter_true_of_mem maximal] at room
    apply stretch bp cont anti lo hi room
    have sub : S.erase m ⊆ S := erase_subset ..
    have step : Caps (S.erase m) t a r A B := by
      intro u hu
      apply le_trans _ (cap u hu)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
        (fun i h _ => pos i (mem_filter.mp h).1)
    have ind := ih _ (erase_ssubset hm) lo (fun i h => pos i (sub h))
      (fun i h => ⟨(bounds i (sub h)).1,maximal i (sub h)⟩) step
    rw [← add_sum_erase S (fun i => a i * q (t i)) hm,← add_sum_erase S a hm]
    linarith only [ind]

theorem partialBound (ap : 0 ≤ A) (bp : 0 ≤ B) (cont : Continuous q)
    (anti : AntitoneOn q (Set.Ici r)) (posq : ∀ x, r ≤ x → 0 ≤ q x)
    (pos : ∀ i ∈ S, 0 ≤ a i)
    (bounds : ∀ i ∈ S, r ≤ t i) (cap : Caps S t a r A B) :
    ∃ T : ℝ, r ≤ T ∧ (∑ i ∈ S, a i*q (t i)) ≤
      A*q r + B*(∫ x in r..T, q x) := by
  have ex : ∃ T : ℝ, r ≤ T ∧ ∀ i ∈ S, t i ≤ T := by
    rcases S.eq_empty_or_nonempty with e|h
    · subst S
      exact ⟨r,le_rfl,by simp⟩
    obtain ⟨m,hm,maximal⟩ := exists_max_image S t h
    exact ⟨t m,bounds _ hm,maximal⟩
  obtain ⟨T,rt,all⟩ := ex
  have room := cap T rt
  rw [filter_true_of_mem all] at room
  exact ⟨T,rt,(le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr room) (posq _ rt))).trans
    (partialSum ap bp cont anti rt pos (fun i h => ⟨bounds _ h,all _ h⟩) cap)⟩

#print axioms stretch
#print axioms partialSum
#print axioms partialBound
end Gap287.G41.Rosser
