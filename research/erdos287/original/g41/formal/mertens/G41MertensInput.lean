import G41Progression
import G41Partner
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Closed prime products at logarithmic cutoffs. The input has the
exact statement of Erdos287.Mertens.normalized_primeProduct_error. -/
noncomputable section
namespace Gap287.G41.Mertens
open Finset Real Wheel Rosser Setup
set_option maxHeartbeats 2300000

def primeProduct (x : ℝ) : ℝ :=
  ∏ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)

def Input : Prop := ∀ {x : ℝ}, 2 ≤ x → 20 ≤ log x →
  |exp eulerMascheroniConstant * log x * primeProduct x - 1| ≤ 40 / log x

/-- All internal cutoffs in this file are in logarithmic units. -/
def closed (t : ℝ) := (Ioc 0 ⌊exp t⌋₊).filter Nat.Prime
def η : ℝ := 1/10^18

theorem etaPos : 0 < η := by norm_num [η]
theorem leftPos : 0 < 1-η := by norm_num [η]
theorem rightPos : 0 < 1+η := by norm_num [η]

variable {t : ℝ} {k p : ℕ} {P Q : Finset ℕ}

theorem closedSpec : p ∈ closed t ↔ p.Prime ∧ lg p ≤ t := by
  rw [closed,mem_filter,mem_Ioc,Nat.le_floor_iff (exp_pos _).le]
  constructor
  · rintro ⟨⟨_,h⟩,pp⟩
    exact ⟨pp,(log_le_iff_le_exp (Nat.cast_pos.mpr pp.pos)).mpr h⟩
  · rintro ⟨pp,h⟩
    exact ⟨⟨pp.pos,(log_le_iff_le_exp (Nat.cast_pos.mpr pp.pos)).mp h⟩,pp⟩

theorem closedPrimes (u : ℝ) : valid (closed u) := fun _ h => (closedSpec.mp h).1

theorem closedBounds (rs : Input) (ht : 10^22 ≤ t) :
    1-η ≤ exp eulerMascheroniConstant * t * density (closed t) ∧
    exp eulerMascheroniConstant * t * density (closed t) ≤ 1+η := by
  have tp : 0 < t := by linarith
  have a := rs (x := exp t) (by linarith only [ht,Real.add_one_le_exp t])
    (by rw [log_exp]; linarith)
  rw [log_exp] at a
  have b : 40/t ≤ η := by
    rw [div_le_iff₀ tp,η]
    linarith
  have e : primeProduct (exp t) = density (closed t) := rfl
  rw [e] at a
  obtain ⟨l,u⟩ := abs_le.mp (a.trans b)
  exact ⟨by linarith only [l],by linarith only [u]⟩

theorem densityAnti (pr : valid Q) (sub : P ⊆ Q) : density Q ≤ density P := by
  have m : density (Q \ P) * density P = density Q := prod_sdiff sub
  have h : valid (Q \ P) := fun p hp => pr p (mem_sdiff.mp hp).1
  rw [← m]
  exact mul_le_of_le_one_left (between (P := P) (fun p hp => pr p (sub hp))).1.le
    (between h).2

theorem cutoffHuge (sz : k = 11*2^4079) :
    2*k ≤ Z k ∧ (k:ℝ)^2 ≤ Z k ∧ 10^22 ≤ lg (Z k) := by
  have a := (sizeFacts sz).1
  have k0 : 0 < k := by omega
  have b := belowZ sz
  have c := (Nat.pow_le_pow_right k0 (show 2 ≤ 902*k by omega)).trans b
  have d : 2*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
  refine ⟨d.trans c,by exact_mod_cast c,?_⟩
  have kp := Nat.cast_pos (α := ℝ) |>.mpr k0
  have high : (k:ℝ)^(902*k) ≤ Z k := by exact_mod_cast b
  have u := log_le_log (pow_pos kp (902*k)) high
  rw [log_pow] at u
  push_cast at u
  have l : (10:ℝ)^60 ≤ k := (Rate.logs sz).2.2
  have e := mul_le_mul_of_nonneg_left (Rate.logs sz).1.le kp.le
  unfold lg
  linarith only [e,l,u]

theorem correctionBudget (sz : k = 11*2^4079) :
    (4:ℝ)*k*(1/(Z k:ℝ)) ≤ η := by
  have h := (cutoffHuge sz).2.1
  have u := (Rate.logs sz).2.2
  have kp : (0:ℝ) < k := by linarith only [u]
  have zp := (pow_pos kp 2).trans_le h
  rw [mul_one_div,div_le_iff₀ zp,η]
  linarith only [h,mul_le_mul_of_nonneg_right u kp.le]

theorem primeBudget (sz : k = 11*2^4079) (h : k < p) :
    1/(p:ℝ) ≤ η := by
  have a : (k:ℝ) < p := by exact_mod_cast h
  have u := (Rate.logs sz).2.2
  rw [div_le_iff₀ (by linarith only [a,u] : (0:ℝ) < p),η]
  linarith only [a,u]

#print axioms etaPos
#print axioms leftPos
#print axioms rightPos
#print axioms closedSpec
#print axioms closedPrimes
#print axioms closedBounds
#print axioms densityAnti
#print axioms cutoffHuge
#print axioms correctionBudget
#print axioms primeBudget
end Gap287.G41.Mertens
