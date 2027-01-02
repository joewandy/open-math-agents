import G41Actual
import G41ResidueCount

/-! At each prescribed maximum, for every permissible reservation, the
constructed class is nonempty and has the stated continuous mass to within
one argument. The prime estimates must still be proved on that class. -/
noncomputable section
namespace Gap287.G41.Setup
open Finset Real Length
set_option maxHeartbeats 1500000

variable {b : Forms} {v M : ℕ}

theorem Genuine.sampleCount (s : Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M) :
    |((b.sample M).card:ℝ) - Length.mass b M| < 1 ∧ 10^7 < Length.mass b M ∧ (b.sample M).Nonempty := by
  apply Setup.sampleCount b big s.interval.2
  rw [s.wheel]
  have kp := b.kLower
  have two : 1 < b.k^(1000*b.k^3) := by
    apply Nat.one_lt_pow (by positivity) kp
  simpa only [one_mul] using fixedUpper b.size (by decide : 0 < 1) two v

def ready (b : Forms) (v M : ℕ) : Prop :=
  Genuine b v ∧ |((b.sample M).card:ℝ) - Length.mass b M| < 1 ∧
    10^7 < Length.mass b M ∧ (b.sample M).Nonempty ∧
    (∀ j ∈ range 11, 11*((range b.k).filter fun i => b.g i = j).card = b.k) ∧
    ∀ i ∈ range b.k, b.c i ∣ b.D ∧ (b.c i:ℝ) < V b M ^ (1/8:ℝ) ∧
      log (F b i:ℝ) < (2:ℝ)^((b.k:ℝ)^(1.6:ℝ)) ∧
      (b.T i b.r).Coprime (F b i) ∧
      (F b i).totient = A b i * b.W.totient ∧
      (x b M i 2.999 - x b M i 2.997) / ((F b i).totient:ℝ) =
        Length.mass b M / ((b.W.totient:ℝ)/b.W)

theorem Genuine.ready (s : Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M) : ready b v M := by
  obtain ⟨err,mass,existsArg⟩ := s.sampleCount big
  exact ⟨s,err,mass,existsArg,s.equal,fun i hi => ⟨s.divisor i hi,workingCoeff b big hi,
    s.fixedBudget hi,(s.reduced hi).1,(s.reduced hi).2,s.intervalMass hi M⟩⟩

theorem prescribed (v : ℕ) (r : Reserved (11*2^4079) v) {a : ℕ} (ha : 8191 ≤ a) :
    ready (chosen v r) v (Family.maximum a) :=
  (chosenSpec v r).ready ((Family.current a).mpr ha)

theorem prescribed8200 (v : ℕ) (r : Reserved (11*2^4079) v) :
    ready (chosen v r) v (Family.maximum 8200) :=
  prescribed v r (by decide)

#print axioms Genuine.sampleCount
#print axioms Genuine.ready
#print axioms prescribed
#print axioms prescribed8200
end Gap287.G41.Setup
