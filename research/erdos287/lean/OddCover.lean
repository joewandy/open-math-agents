import OddCollision

/-!
Two separate collision bounds control the sum of products of the two
absolute Fourier transforms. The third collection supplies damping at
each nonzero frequency, uniformly after the permitted erasures.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real Rect
open scoped Classical

variable {ι : Type*} [DecidableEq ι] {p : ℕ} {Z : ℝ} {A B R D : Finset ι}
    {f : ι → ZMod p}

/-- Use a common upper bound on the number of erased labels in each part.
Even this weaker conditioning estimate fits the energy margin. -/
theorem after_conditioning (small : score A f ≤ exp (Z/2)) (lost : (#D:ℝ) ≤ Z/100) :
    score (A \ D) f ≤ exp Z := by
  have extra : ((2:ℝ)^#D)^2 ≤ exp (Z/2) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow, log_pow]
    norm_num
    have bound := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
      (Nat.cast_nonneg (α := ℝ) #D)
    linarith only [lost, bound, Nat.cast_nonneg (α := ℝ) #D]
  refine (erase_score A D f).trans ((mul_le_mul small extra (by positivity) (exp_pos _).le).trans ?_)
  rw [← exp_add, add_halves]

variable [NeZero p]

theorem mode_union (ab : Disjoint A B) (rect : Disjoint (A ∪ B) R)
    (f : ι → ZMod p) (t h : ZMod p) :
    mode (A ∪ B ∪ R) f t h = mode A f 0 h * mode B f 0 h * mode R f t h := by
  simp only [mode, prod_union rect, prod_union ab, neg_zero, mul_zero,
    AddChar.map_zero_eq_one, one_mul]
  ring

omit [DecidableEq ι] in
/-- Pair the two collections by the elementary inequality 2uv ≤ u²+v². -/
theorem overlap_sum (sa : score A f ≤ exp Z) (sb : score B f ≤ exp Z)
    (H : Finset (ZMod p)) :
    ∑ h ∈ H, ‖mode A f 0 h‖ * ‖mode B f 0 h‖ ≤ exp Z := by
  have one (C) (sc : score C f ≤ exp Z) :
      ∑ h ∈ H, ‖mode C f 0 h‖^2 ≤ exp Z := by
    rw [← score_fourier] at sc
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => sq_nonneg _)) sc
  calc
    _ ≤ ∑ h ∈ H, (‖mode A f 0 h‖^2 + ‖mode B f 0 h‖^2)/2 := by
      refine sum_le_sum fun h _ => ?_
      linarith only [sq_nonneg (‖mode A f 0 h‖ - ‖mode B f 0 h‖)]
    _ ≤ exp Z := by
      rw [← Finset.sum_div, sum_add_distrib]
      linarith only [one A sa, one B sb]

/-- The sum at nonzero frequencies is too small to cancel the zero mode. -/
theorem damped_sum (ab : Disjoint A B) (rect : Disjoint (A ∪ B) R)
    (pos : 0 < Z) (sa : score A f ≤ exp Z) (sb : score B f ≤ exp Z)
    (energy : ∀ h, h ≠ 0 → Z ≤ phaseEnergy R f h) (t : ZMod p) :
    ‖∑ h ∈ univ.erase 0, mode (A ∪ B ∪ R) f t h‖ < 1 := by
  have point (h) (hh : h ∈ univ.erase 0) :
      ‖mode (A ∪ B ∪ R) f t h‖ ≤ ‖mode A f 0 h‖ * ‖mode B f 0 h‖ * exp (-2*Z) := by
    rw [mode_union ab rect, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ((mode_bound R f t h).trans (exp_le_exp.mpr ?_))
      (by positivity)
    linarith only [energy h (mem_erase.mp hh).1]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans (sum_le_sum point)) ?_
  rw [← Finset.sum_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (overlap_sum sa sb _) (exp_pos _).le) ?_
  rw [← exp_add, Real.exp_lt_one_iff]
  linarith

theorem cover (ab : Disjoint A B) (rect : Disjoint (A ∪ B) R)
    (pos : 0 < Z) (sa : score A f ≤ exp Z) (sb : score B f ≤ exp Z)
    (energy : ∀ h, h ≠ 0 → Z ≤ phaseEnergy R f h) (t : ZMod p) :
    ∃ W ⊆ A ∪ B ∪ R, ∑ j ∈ W, f j = t := by
  have live : (witnesses (A ∪ B ∪ R) f t).Nonempty := by
    by_contra fail
    have small := damped_sum ab rect pos sa sb energy t
    rw [sum_erase_eq_sub (mem_univ _), inversion, mode_zero,
      not_nonempty_iff_eq_empty.mp fail] at small
    simp at small
  obtain ⟨W, hw⟩ := live
  obtain ⟨inside,total⟩ := mem_filter.mp hw
  exact ⟨W,mem_powerset.mp inside,total⟩

theorem cover_after_losses (ab : Disjoint A B) (rect : Disjoint (A ∪ B) R)
    (pos : 0 < Z) (sa : score A f ≤ exp (Z/2)) (sb : score B f ≤ exp (Z/2))
    (lost : (#D:ℝ) ≤ Z/100) (energy : ∀ h, h ≠ 0 → Z ≤ phaseEnergy (R \ D) f h)
    (t : ZMod p) :
    ∃ W ⊆ (A ∪ B ∪ R) \ D, ∑ j ∈ W, f j = t := by
  rw [union_sdiff_distrib, union_sdiff_distrib]
  apply cover (ab.mono sdiff_subset sdiff_subset) _ pos (after_conditioning sa lost)
    (after_conditioning sb lost) energy
  rw [← union_sdiff_distrib]
  exact rect.mono sdiff_subset sdiff_subset

#print axioms after_conditioning
#print axioms mode_union
#print axioms overlap_sum
#print axioms damped_sum
#print axioms cover
#print axioms cover_after_losses
end Gap287.G23.OddSupport
end
