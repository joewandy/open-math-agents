import OddArray
import OddInteger
import FourierBound

/-!
The array alone supplies uniform Fourier damping, including erasures
chosen after the modulus and depending on the target.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real Rect
open scoped Classical

variable {n x p : ℕ} {a b Z : ℝ} {D : Finset ℕ}

theorem column_live (s : Scale n x a b Z) (counts : Counts x a b) : 1 ≤ #(columns x a) := by
  by_contra! e
  have zero : columns x a = ∅ := card_eq_zero.mp (by omega)
  have low := counts.weight
  rw [zero,sum_empty] at low
  linarith only [low,s.bp]

theorem array_margin (s : Scale n x a b Z) (counts : Counts x a b) :
    Z * (128*(10000000*b)^2) ≤ (#(rows a):ℝ) * #(columns x a) := by
  have := s.bp
  have lb := (div_le_iff₀ s.bp).mp counts.nrow
  have cc : (1:ℝ) ≤ #(columns x a) := by exact_mod_cast column_live s counts
  refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg _) cc)
  rw [s.threshold]
  field_simp
  linarith only [lb,s.ap]

theorem array_losses (s : Scale n x a b Z) (counts : Counts x a b)
    (lost : (#D:ℝ) ≤ Z/100) :
    32*#D ≤ #(rows a) * #(columns x a) := by
  have f : 1 ≤ 128*(10000000*b)^2 := by
    have l : 1 ≤ 10000000*b := by linarith [s.large]
    linarith only [one_le_pow₀ l (n := 2)]
  have lb := le_mul_of_one_le_right s.zp.le f
  exact_mod_cast (show 32*(#D:ℝ) ≤ (#(rows a):ℝ) * #(columns x a) by
    linarith only [array_margin s counts,lb,lost,s.zp])

theorem array_energy [Fact p.Prime] (s : Scale n x a b Z) (counts : Counts x a b)
    (hp : p ∈ tests n) (lost : (#D:ℝ) ≤ Z/100) (h : ZMod p) (nz : h ≠ 0) :
    Z ≤ phaseEnergy (array x a \ D) (invMod p) h := by
  have := s.bp
  have rect := rectangle s counts hp
  have clear := bands_disjoint s
  have er : 32*#D ≤ #(cofactors 1 (rows a) (columns x a)) := by
    rw [rect.card clear]
    exact array_losses s counts lost
  have margin := (le_div_iff₀ (show 0 < 128*(10000000*b)^2 by positivity)).mpr
    (array_margin s counts)
  simpa only [array, phaseEnergy, invMod, div_eq_mul_inv] using
    margin.trans (rect.cofactor_energy clear (by positivity) nz er)

#print axioms column_live
#print axioms array_margin
#print axioms array_losses
#print axioms array_energy
end Gap287.G23.OddSupport
end
