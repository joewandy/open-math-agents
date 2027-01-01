import G41MertensDensity
import G41MertensTotal
import G41RoundScale

/-! At the threshold all the cutoffs used in the Mertens estimates
are in range. The sole analytic input is the normalized prime product
estimate in G41MertensInput. -/
noncomputable section
namespace Gap287.G41.Mertens
open Real Rosser Setup
set_option maxHeartbeats 2000000

variable {b : Forms} {M v : ℕ} {z : ℝ}

theorem cutoffs (b : Forms) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (lo : 1/34 ≤ z) :
    lg (Z b.k) < z*Length.V b M ∧ small (Length.V b M) ≤ z*Length.V b M ∧
    10^22 ≤ z*Length.V b M/(1+η) := by
  have vp := Length.logPower b big
  have low := mul_le_mul_of_nonneg_right lo vp.le
  have kp : (1:ℝ) ≤ b.k := by
    exact_mod_cast (show 1 ≤ b.k by have := b.kLower; omega)
  have up := Rounding.growth b big
  have sq := pow_le_pow_right₀ kp (show 2 ≤ 4 by decide)
  have a : lg (Z b.k) ≤ (b.k:ℝ)^2 / 1000 := (Progression.below b.size).2
  have c := (cutoffHuge b.size).2.2
  refine ⟨?_,?_,?_⟩
  · linarith only [c,a,sq,up,low]
  · unfold Rosser.small
    linarith only [vp,low]
  · rw [le_div_iff₀ rightPos,η]
    linarith only [c,a,sq,up,low]

/-- Both actual density statements and the normalized prior survival.
The proof only needs the lower endpoint of the stated z interval. -/
theorem actual (rs : Input) (s : Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (lo : 1/34 ≤ z) (_hi : z ≤ 1/4) :
    let a := Progression.data M s
    Density (short (Z b.k) v a.v) (Odds.after b.k) (small a.v) ∧
    Density (long (Z b.k) v a.v z) Odds.prior (z*a.v) ∧
    |a.w*a.v*survival (short (Z b.k) v a.v) Odds.prior*
      survival (long (Z b.k) v a.v z) Odds.prior*z*exp eulerMascheroniConstant - 1| ≤
      0.000000001 := by
  obtain ⟨top,order,large⟩ := cutoffs b big lo
  exact ⟨blockDensity rs b.size (Or.inr rfl) v 0 (small (Length.V b M)),
    blockDensity rs b.size (Or.inl rfl) v (small (Length.V b M)) (z*Length.V b M),
    pairTotal rs b.size s.reserved (Or.inl rfl) top order large⟩

#print axioms cutoffs
#print axioms actual
end Gap287.G41.Mertens
