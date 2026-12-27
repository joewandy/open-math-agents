import FourierInversion

/-!
The collision score is p times the probability that two fair subset sums
agree. We use this definition even when summing over several moduli.
The Fourier interpretation only needs the current modulus to be positive.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real Rect
open scoped Classical

variable {ι : Type*} {p : ℕ}

def pairs (C : Finset ι) (f : ι → ZMod p) : ℕ :=
  ∑ V ∈ C.powerset, #(witnesses C f (∑ i ∈ V, f i))

def score (C : Finset ι) (f : ι → ZMod p) : ℝ :=
  (p:ℝ) * pairs C f / ((2:ℝ)^#C)^2

theorem score_nonneg (C : Finset ι) (f : ι → ZMod p) : 0 ≤ score C f := by
  unfold score
  positivity

theorem pairs_mono {C D : Finset ι} (sub : D ⊆ C) (f : ι → ZMod p) :
    pairs D f ≤ pairs C f := by
  have sub' : D.powerset ⊆ C.powerset :=
    fun _ hv => mem_powerset.mpr ((mem_powerset.mp hv).trans sub)
  unfold pairs
  refine le_trans (sum_le_sum (g := fun V => #(witnesses C f (∑ i ∈ V, f i))) ?_)
    (sum_le_sum_of_subset_of_nonneg sub' (fun _ _ _ => Nat.zero_le _))
  exact fun V _ => card_le_card (filter_subset_filter _ sub')

/-- Removing any set of labels restricts each copy to a smaller powerset. -/
theorem erase_score [DecidableEq ι] (C D : Finset ι) (f : ι → ZMod p) :
    score (C \ D) f ≤ score C f * ((2:ℝ)^#D)^2 := by
  have mono : (pairs (C \ D) f : ℝ) ≤ pairs C f := by
    exact_mod_cast pairs_mono sdiff_subset f
  have cap : (2:ℝ)^#C ≤ 2^#(C \ D) * 2^#D := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) card_le_card_sdiff_add_card
  unfold score
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (p:ℝ) * pairs C f * ((2:ℝ)^#(C \ D) * 2^#D)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left mono (by positivity))
        (pow_le_pow_left₀ (by positivity) cap _) (by positivity) (by positivity)
    _ = _ := by ring

variable [NeZero p]

/-- Average the shifted characteristic function over an independent
uniform target drawn from the same collection. -/
theorem squared_mode (C : Finset ι) (f : ι → ZMod p) (h : ZMod p) :
    ((‖mode C f 0 h‖^2:ℝ):ℂ) =
      (∑ V ∈ C.powerset, mode C f (∑ j ∈ V, f j) h) / 2^#C := by
  have con : (starRingEnd ℂ) (mode C f 0 h) =
      (∑ V ∈ C.powerset, ZMod.stdAddChar (h * (-(∑ j ∈ V, f j)))) / (2:ℂ)^#C := by
    rw [mode_expand, map_div₀, map_sum]
    simp only [sub_zero, mul_neg, AddChar.map_neg_eq_conj, map_pow, map_ofNat]
  rw [Complex.sq_norm, ← Complex.mul_conj, con, ← mul_div_assoc, mul_sum]
  refine congrArg (· / (2:ℂ)^#C) (sum_congr rfl fun V _ => ?_)
  simp only [mode, neg_zero, mul_zero, AddChar.map_zero_eq_one, one_mul, mul_comm]

/-- Exact finite orthogonality with both copies of the sum normalized by
the original number of subsets. -/
theorem score_fourier (C : Finset ι) (f : ι → ZMod p) :
    (∑ h : ZMod p, ‖mode C f 0 h‖^2) = score C f := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [squared_mode]
  rw [← Finset.sum_div, sum_comm]
  simp_rw [inversion]
  rw [← Finset.sum_div, ← mul_sum, score, pairs]
  push_cast
  ring

#print axioms score_nonneg
#print axioms pairs_mono
#print axioms erase_score
#print axioms squared_mode
#print axioms score_fourier
end Gap287.G23.OddSupport
end
