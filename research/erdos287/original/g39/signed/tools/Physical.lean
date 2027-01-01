import Erdos287.DIPoisson.Block
import Erdos287.DICutoff.Fourier
import Erdos287.DIZeroFrequency.Ramanujan

namespace Gap287.Signed
noncomputable section
open Erdos287
open scoped Classical FourierTransform SchwartzMap

def cutoff := DICutoff.schwartzPhi (10 ^ 20)

def term (D C : ℝ) (u v c : ℕ+) (w h : ℤ) : ℂ :=
  let l := DIPoisson.cellModulus v c
  if (u : ℕ).Coprime l then
    cutoff ((c : ℝ) / C) * ((D / (l : ℝ)) •
      ((𝓕 cutoff) ((D / (l : ℝ)) * h) *
        Kloosterman.sum l (h : ZMod l) ((w : ZMod l) * (u : ZMod l)⁻¹)))
  else 0

def original (D C : ℝ) (u v c : ℕ+) (w : ℤ) : ℂ :=
  let l := DIPoisson.cellModulus v c
  if (u : ℕ).Coprime l then
    cutoff ((c : ℝ) / C) * ∑' z : ℤ, if IsUnit (z : ZMod l) then
      ZMod.stdAddChar ((w : ZMod l) * (u : ZMod l)⁻¹ * (z : ZMod l)⁻¹) *
        cutoff ((z : ℝ) / D) else 0
  else 0

/-- The frequency and coefficient with the sign and normalization used here. -/
theorem complete {D : ℝ} (hD : 0 < D) (C : ℝ) (u v c : ℕ+) (w : ℤ) :
    original D C u v c w = ∑' h : ℤ, term D C u v c w h := by
  exact DIPoisson.cellCount_poisson cutoff cutoff hD C u v c w

theorem summable {D : ℝ} (hD : 0 < D) (C : ℝ) (u v c : ℕ+) (w : ℤ) :
    Summable (fun h : ℤ => ‖term D C u v c w h‖) := by
  exact DIPoisson.summable_norm_cellFrequency cutoff cutoff hD C u v c w

/-- The estimate on the zero frequency is separate from the signed inequality. -/
theorem zero (u v c : ℕ+) (w : ℤ) (hu : (u : ℕ).Coprime (DIPoisson.cellModulus v c)) :
    let l := DIPoisson.cellModulus v c
    ‖Kloosterman.sum l 0 ((w : ZMod l) * (u : ZMod l)⁻¹)‖ ≤
      ((w.natAbs.gcd v : ℕ) : ℝ) * ((w.natAbs.gcd c : ℕ) : ℝ) := by
  refine (DIZeroFrequency.ramanujan_raw_inverse_bound _ w u hu).trans ?_
  rw [Nat.gcd_comm]
  have hvc := DIZeroFrequency.gcd_mul_le w.natAbs v c v.pos c.pos
  exact_mod_cast hvc

theorem properties (t : ℝ) : ∃ a : ℝ, cutoff t = a ∧ 0 ≤ a ∧ a ≤ 1 ∧
    (t ∈ Set.Icc (1 : ℝ) 4 → a = 1) ∧ (t ≤ 1/2 → a = 0) ∧ (5 ≤ t → a = 0) := by
  refine ⟨DICutoff.phi (10 ^ 20) t, rfl, ?_, ?_, DICutoff.phi_eq_one,
    DICutoff.phi_eq_zero_left, DICutoff.phi_eq_zero_right⟩
  · exact (DICutoff.phi_bounds _ _).1
  · exact (DICutoff.phi_bounds _ _).2

theorem decay {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 cutoff t‖ ≤ 5 * (16 * (((10 ^ 20 : ℕ) : ℝ) + 1) / |t|) ^ (10 ^ 20 : ℕ) :=
  DICutoff.schwartzPhi_fourier_decay _ _ (Nat.le_succ _) ht

#print axioms complete
#print axioms summable
#print axioms zero
#print axioms properties
#print axioms decay
end
end Gap287.Signed
