import G41Construction
import G41FixedSize
import G41Coordinates

/-! One fixed class in each tested coordinate, including exact endpoints,
fixed modulus, density, and the support of the extended wheel. -/
noncomputable section
namespace Gap287.G41.Setup
open Real Finset Length
set_option maxHeartbeats 1700000

variable {b : Forms} {v i m M p : ℕ}

theorem Genuine.fixedBudget (s : Genuine b v) (hi : i ∈ range b.k) :
    log (F b i:ℝ) < (2:ℝ)^((b.k:ℝ)^(1.6:ℝ)) := by
  obtain ⟨pos,up⟩ := slopeRange b hi
  rw [F,s.wheel]
  exact fixedUpper b.size pos (up.trans_lt b.db) v

theorem Genuine.changed (s : Genuine b v) (hi : i ∈ range b.k) :
    m ∈ (b.sample M).image (b.T i) ↔
    m ≡ b.T i b.r [MOD F b i] ∧ x b M i 2.997 < (m:ℝ) ∧ (m:ℝ) ≤ x b M i 2.999 :=
  imageClass b hi s.interval.2

theorem Genuine.primes (s : Genuine b v) (pp : p.Prime) :
    (p ∣ b.W ↔ (p:ℝ) ≤ bound b.k ∧ p ≠ v) ∧
    (p ∣ Nat.lcm b.W v ↔ (p:ℝ) ≤ bound b.k ∨ p = v) := by
  rw [s.wheel, onWheel pp, wheelSpec,← extendedModulus s.reserved]
  refine ⟨and_iff_right pp,?_⟩
  constructor
  · intro d
    obtain ⟨q,hq,dq⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff (fun p => p)).mp d
    have info := (primeSet s.reserved).mp hq
    have eq := (Nat.prime_dvd_prime_iff_eq pp info.1).mp dq
    exact eq.symm ▸ info.2
  intro h
  exact dvd_prod_of_mem (fun p => p) ((primeSet s.reserved).mpr ⟨pp,h⟩)

theorem Genuine.densities (s : Genuine b v) :
    (b.W.totient:ℝ)/b.W = ∏ p ∈ Setup.wheel b.k v, (1-1/(p:ℝ)) ∧
    ((Nat.lcm b.W v).totient:ℝ)/(Nat.lcm b.W v : ℕ) =
      ∏ p ∈ enlarged b.k v, (1-1/(p:ℝ)) := by
  rw [s.wheel,← extendedModulus s.reserved]
  exact ⟨densityEq (fun _ hp => (wheelSpec.mp hp).1),
    densityEq (fun _ hp => ((primeSet s.reserved).mp hp).1)⟩

theorem Genuine.intervalMass (s : Genuine b v) (hi : i ∈ range b.k) (M : ℕ) :
    (x b M i 2.999 - x b M i 2.997) / ((F b i).totient:ℝ) =
      Length.mass b M / ((b.W.totient:ℝ)/b.W) := by
  have a : (0:ℝ) < A b i := Nat.cast_pos.mpr (slopeRange b hi).1
  have wp : 0 < b.W := by rw [s.wheel];exact wheelPos ..
  have r : (0:ℝ) < b.W := Nat.cast_pos.mpr wp
  have h : (0:ℝ) < b.W.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr wp)
  have e : (F b i).totient = A b i * b.W.totient := (s.reduced hi).2
  rw [x,x,Length.mass,e,Nat.cast_mul]
  field_simp
  ring

#print axioms Genuine.fixedBudget
#print axioms Genuine.changed
#print axioms Genuine.primes
#print axioms Genuine.densities
#print axioms Genuine.intervalMass
end Gap287.G41.Setup
