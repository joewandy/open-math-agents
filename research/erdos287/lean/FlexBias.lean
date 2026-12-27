import FlexTransfer

/-!
Absolute constants for the multiplier range in the flexible supply.
The cap is real and the multipliers need only be integers below it.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

def limit (u : ℝ) := 12000000*u

def alpha (u : ℝ) := 1/(10^16*u^2)

variable {u : ℝ}

theorem limit_pos (base : 1 ≤ u) : 0 < limit u := by unfold limit; linarith

theorem alpha_range (base : 1 ≤ u) : 0 < alpha u ∧ alpha u ≤ 1/2 := by
  have up : 0 < u := by linarith
  unfold alpha
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [one_le_pow₀ base (n := 2)]

theorem alpha_certificate (base : 1 ≤ u) : 4*alpha u*(limit u)^2 = 0.0576 := by
  have up : 0 < u := by linarith
  unfold alpha limit
  field_simp
  ring

theorem variable_bias (base : 1 ≤ u) : Bias (alpha u) ⌊limit u⌋₊ := by
  obtain ⟨ap,hi⟩ := alpha_range base
  have cap := Nat.floor_le (limit_pos base).le
  have non : 0 ≤ 1-alpha u := by linarith
  refine ⟨ap.le,by linarith,?_⟩
  have sq := pow_le_pow_left₀ (by positivity) cap 2
  calc
    _ ≤ 4*alpha u*(1-alpha u)*(limit u)^2 :=
      mul_le_mul_of_nonneg_left sq (by positivity)
    _ ≤ 4*alpha u*(limit u)^2 := by
      linarith only [sq_nonneg (alpha u * limit u)]
    _ ≤ _ := by rw [alpha_certificate base]; norm_num

theorem variable_product {ι : Type*} {p : ℕ} [Fact p.Prime]
    (base : 1 ≤ u) (C : Finset ι) (i H : ι → ℕ)
    (choose : ∀ j ∈ C, (i j:ℝ) ≤ limit u ∧ ¬p ∣ i j) (t h : ZMod p) :
    ‖mode C (fun j => ((i j * H j : ℕ) : ZMod p)⁻¹) t h‖ ≤
    ‖transform (alpha u) C (fun j => (H j:ZMod p)⁻¹) h‖ :=
  product_inverse (variable_bias base) i H
    (fun j hj => ⟨Nat.le_floor (choose j hj).1,(choose j hj).2⟩) t h

#print axioms limit_pos
#print axioms alpha_range
#print axioms alpha_certificate
#print axioms variable_bias
#print axioms variable_product
end Gap287.G23.Flex
end
