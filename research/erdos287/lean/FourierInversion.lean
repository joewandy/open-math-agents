import FourierBound

/-!
Exact finite Fourier inversion for subset sums. Subsets of the index
set are counted separately even if their residues coincide. The proof
counts the empty subset and uses no independence hypothesis.
-/

open Finset Real
namespace Gap287.G23.Rect

variable {ι : Type*} {p : ℕ} [NeZero p]

/-- Subsets attaining the prescribed residue, without multiplicities
on indices. -/
def witnesses (C : Finset ι) (f : ι → ZMod p) (t : ZMod p) : Finset (Finset ι) :=
  C.powerset.filter fun W => (∑ j ∈ W, f j) = t

private theorem character_sum (C : Finset ι) (g : ι → ZMod p) :
    (∏ j ∈ C, ZMod.stdAddChar (g j)) = ZMod.stdAddChar (∑ j ∈ C, g j) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert j C hj ih =>
    rw [prod_insert hj, sum_insert hj, ih, AddChar.map_add_eq_mul]

/-- Expanding the product gives one character for each subset. -/
theorem mode_expand (C : Finset ι) (f : ι → ZMod p) (t h : ZMod p) :
    mode C f t h =
      (∑ W ∈ C.powerset, ZMod.stdAddChar (h*((∑ j ∈ W, f j) - t))) / (2:ℂ)^#C := by
  rw [mode, prod_div_distrib, prod_const, prod_one_add, ← mul_div_assoc, mul_sum]
  refine congrArg (· / (2:ℂ)^#C) (sum_congr rfl fun W _ => ?_)
  rw [character_sum, ← AddChar.map_add_eq_mul, ← mul_sum, ← mul_add,
    add_comm (-t), ← sub_eq_add_neg]

/-- Summing over all frequencies isolates exactly the subsets whose
sum is t. The factor p appears before the normalization by 2^|C|. -/
theorem inversion (C : Finset ι) (f : ι → ZMod p) (t : ZMod p) :
    (∑ h : ZMod p, mode C f t h) = (p:ℂ) * #(witnesses C f t) / 2^#C := by
  simp_rw [mode_expand]
  rw [← Finset.sum_div, sum_comm]
  refine congrArg (· / (2:ℂ)^#C) ?_
  calc
    _ = ∑ W ∈ C.powerset, if (∑ j ∈ W, f j) = t then (p:ℂ) else 0 := by
      refine sum_congr rfl fun W _ => ?_
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
      by_cases sum : (∑ j ∈ W, f j) = t <;> simp [sub_eq_zero, sum]
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl

/-- Quantitative deviation of p times the hit probability from one. -/
theorem deviation {C : Finset ι} {f : ι → ZMod p} {L : ℝ}
    (large : ∀ h : ZMod p, h ≠ 0 → L ≤ phaseEnergy C f h) (t : ZMod p) :
    |(p:ℝ) * #(witnesses C f t) / 2^#C - 1| ≤ ((p:ℝ)-1) * exp (-2*L) := by
  let H := (univ : Finset (ZMod p)).erase 0
  have eq : ∑ h ∈ H, mode C f t h =
      ((((p:ℝ) * #(witnesses C f t) / 2^#C - 1) : ℝ) : ℂ) := by
    unfold H
    rw [sum_erase_eq_sub (mem_univ _), mode_zero, inversion]
    push_cast
    rfl
  have hcard : (#H:ℝ) = (p:ℝ) - 1 := by
    unfold H
    rw [cast_card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have cost (h) (hh : h ∈ H) : ‖mode C f t h‖ ≤ exp (-2*L) := by
    refine (mode_bound C f t h).trans (exp_le_exp.mpr ?_)
    linarith only [large h (mem_erase.mp hh).1]
  calc
    _ = ‖∑ h ∈ H, mode C f t h‖ := by rw [eq, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ _h ∈ H, exp (-2*L) := (norm_sum_le _ _).trans (sum_le_sum cost)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]

/-- Explicit hit probability for every target. -/
theorem probability_lower {C : Finset ι} {f : ι → ZMod p} {L : ℝ}
    (large : ∀ h : ZMod p, h ≠ 0 → L ≤ phaseEnergy C f h) (t : ZMod p) :
    (1 - ((p:ℝ)-1) * exp (-2*L))/p ≤ (#(witnesses C f t):ℝ)/2^#C := by
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  apply (div_le_iff₀ pp).mpr
  rw [div_mul_eq_mul_div, mul_comm _ (p:ℝ)]
  linarith only [(abs_le.mp (deviation large t)).1]

/-- The nontrivial frequencies together cannot cancel the zero
frequency when p ≤ exp L. -/
theorem subsets_cover {C : Finset ι} {f : ι → ZMod p} {L : ℝ}
    (pos : 0 < L) (cap : (p:ℝ) ≤ exp L)
    (large : ∀ h : ZMod p, h ≠ 0 → L ≤ phaseEnergy C f h) (t : ZMod p) :
    ∃ W ⊆ C, ∑ j ∈ W, f j = t := by
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have small : ((p:ℝ)-1) * exp (-2*L) < 1 := by
    rw [show -2*L = -(2*L) by ring, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    have h := exp_lt_exp.mpr (show L < 2*L by linarith)
    linarith only [cap, h]
  have lower := lt_of_lt_of_le (div_pos (sub_pos.mpr small) pp) (probability_lower large t)
  have live : (witnesses C f t).Nonempty := by
    by_contra fail
    rw [not_nonempty_iff_eq_empty.mp fail, card_empty, Nat.cast_zero, zero_div] at lower
    exact (lt_irrefl _ lower)
  obtain ⟨W, hw⟩ := live
  obtain ⟨inside, total⟩ := mem_filter.mp hw
  exact ⟨W, mem_powerset.mp inside, total⟩

#print axioms mode_expand
#print axioms inversion
#print axioms deviation
#print axioms probability_lower
#print axioms subsets_cover
end Gap287.G23.Rect
