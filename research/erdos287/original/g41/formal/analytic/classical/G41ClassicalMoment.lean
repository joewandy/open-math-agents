import Erdos287.ClassicalDI.MellinBudget.SourceAbel

/-! The tenth derivative gives an explicit ninth absolute Fourier moment
by Plancherel. This recovers the endpoint missed by pointwise decay. -/

noncomputable section
namespace Gap287.G41.ClassicalTransfer

open Erdos287 Erdos287.ClassicalDI Erdos287.PairPrimeMoment
open MeasureTheory
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma schwartz_derivative (f : 𝓢(ℝ, ℂ)) (j : ℕ) :
    ∃ g : 𝓢(ℝ, ℂ), (g : ℝ → ℂ) = iteratedDeriv j (f : ℝ → ℂ) := by
  induction j generalizing f with
  | zero => exact ⟨f, by rw [iteratedDeriv_zero]⟩
  | succ j ih =>
    rw [iteratedDeriv_succ']
    exact ih (SchwartzMap.derivCLM ℝ ℂ f)

lemma fourier_derivative_lower (f g : 𝓢(ℝ, ℂ)) (j : ℕ)
    (hg : (g : ℝ → ℂ) = iteratedDeriv j (f : ℝ → ℂ)) (t : ℝ) :
    |t| ^ j * ‖𝓕 f t‖ ≤ ‖𝓕 g t‖ := by
  have hphase : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hder : (2 * Real.pi * |t|) ^ j * ‖𝓕 f t‖ = ‖𝓕 (iteratedDeriv j (f : ℝ → ℂ)) t‖ := by
    rw [Real.fourier_iteratedDeriv (f.smooth ⊤ : ContDiff ℝ (⊤ : ℕ∞) _)
      (fun n _ => schwartz_iteratedDeriv_integrable f n) (by simp), norm_smul, norm_pow]
    simp [abs_of_nonneg Real.pi_nonneg, mul_assoc, SchwartzMap.fourier_coe]
  rw [← hg] at hder
  apply le_trans _ hder.le
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) hphase) _

lemma fourier_sq_bound (f : 𝓢(ℝ, ℂ)) {A : ℝ} (hA : 0 ≤ A)
    (hsup : ∀ u, ‖f u‖ ≤ A) (h₁ : (∫ u : ℝ, ‖f u‖) ≤ A) :
    (∫ t : ℝ, ‖𝓕 f t‖ ^ 2) ≤ A ^ 2 := by
  rw [SchwartzMap.integral_norm_sq_fourier]
  have hi : Integrable (fun u : ℝ => ‖f u‖ ^ 2) := (f.memLp 2).norm.integrable_sq
  calc
    _ ≤ ∫ u : ℝ, A * ‖f u‖ := integral_mono hi (f.integrable.norm.const_mul A)
      (fun u => by rw [sq]; exact mul_le_mul_of_nonneg_right (hsup u) (norm_nonneg _))
    _ ≤ _ := by rw [integral_const_mul, sq]; exact mul_le_mul_of_nonneg_left h₁ hA

lemma moment_point {A x y : ℝ} (hA : 0 < A) (hx : 0 ≤ x) (t : ℝ)
    (hw : |t| ^ 10 * x ≤ y) :
    (1 + |t|) ^ 9 * x ≤ (2 ^ (9 : ℕ) / A) *
      (A ^ 2 * (1 + t ^ 2)⁻¹ + x ^ 2 + y ^ 2) := by
  let u := 1 + |t|
  have hu : 0 < u := by unfold u; positivity
  have hsq : 1 + t ^ 2 ≤ u ^ 2 := by unfold u; nlinarith [abs_nonneg t, sq_abs t]
  have hpow : u ^ 10 ≤ (2 : ℝ) ^ 9 * (1 + |t| ^ 10) := by
    simpa only [u, one_pow] using add_pow_le zero_le_one (abs_nonneg t) 10
  have h₁ : u ^ 10 * x ≤ (2 : ℝ) ^ 9 * (x + y) := by
    apply (mul_le_mul_of_nonneg_right hpow hx).trans
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (by positivity)
  have h₂ : (A / u) ^ 2 ≤ A ^ 2 * (1 + t ^ 2)⁻¹ := by
    rw [div_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq
  have h₃ : (A / u) * (x + y) ≤ A ^ 2 * (1 + t ^ 2)⁻¹ + x ^ 2 + y ^ 2 := by
    nlinarith only [h₂, sq_nonneg (A / u - x), sq_nonneg (A / u - y), sq_nonneg x, sq_nonneg y]
  calc
    _ = (1 / A) * ((A / u) * (u ^ 10 * x)) := by
      change u ^ 9 * x = _
      field_simp
    _ ≤ (1 / A) * ((A / u) * ((2 : ℝ) ^ 9 * (x + y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)
    _ = (2 ^ (9 : ℕ) / A) * ((A / u) * (x + y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)

def ninth (f : 𝓢(ℝ, ℂ)) (t : ℝ) := (1 + |t|) ^ 9 * ‖𝓕 f t‖

theorem ninth_moment (f : 𝓢(ℝ, ℂ)) {A : ℝ} (hA : 0 < A)
    (hp : ∀ j ≤ 10, ∀ u : ℝ, ‖iteratedDeriv j (f : ℝ → ℂ) u‖ ≤ A)
    (hl : ∀ j ≤ 10, (∫ u : ℝ, ‖iteratedDeriv j (f : ℝ → ℂ) u‖) ≤ A) :
    Integrable (ninth f) ∧ (∫ t : ℝ, ninth f t) ≤ 4096 * A := by
  obtain ⟨g, hg⟩ := schwartz_derivative f 10
  have hf := fourier_sq_bound f hA.le (by simpa only [iteratedDeriv_zero] using hp 0 (by norm_num))
    (by simpa only [iteratedDeriv_zero] using hl 0 (by norm_num))
  have hg' := fourier_sq_bound g hA.le (by rw [hg]; exact hp 10 le_rfl)
    (by rw [hg]; exact hl 10 le_rfl)
  let k : ℝ → ℝ := fun t => A ^ 2 * (1 + t ^ 2)⁻¹
  have hk : Integrable k := integrable_inv_one_add_sq.const_mul _
  have hi : Integrable (fun t : ℝ => ‖𝓕 f t‖ ^ 2) := ((𝓕 f).memLp 2).norm.integrable_sq
  have hj : Integrable (fun t : ℝ => ‖𝓕 g t‖ ^ 2) := ((𝓕 g).memLp 2).norm.integrable_sq
  have hm (t : ℝ) : ninth f t ≤ (2 ^ (9 : ℕ) / A) * (k t + ‖𝓕 f t‖ ^ 2 + ‖𝓕 g t‖ ^ 2) :=
    moment_point hA (norm_nonneg _) t (fourier_derivative_lower f g 10 hg t)
  have hdom := ((hk.add hi).add hj).const_mul (2 ^ (9 : ℕ) / A)
  have hI : Integrable (ninth f) := by
    apply hdom.mono' (by unfold ninth; fun_prop)
    apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold ninth; positivity)]
    exact hm t
  refine ⟨hI, ?_⟩
  calc
    _ ≤ ∫ t : ℝ, (2 ^ (9 : ℕ) / A) * (k t + ‖𝓕 f t‖ ^ 2 + ‖𝓕 g t‖ ^ 2) :=
      integral_mono hI hdom hm
    _ = (2 ^ (9 : ℕ) / A) * (A ^ 2 * Real.pi + (∫ t : ℝ, ‖𝓕 f t‖ ^ 2) +
        (∫ t : ℝ, ‖𝓕 g t‖ ^ 2)) := by
      have hkf : Integrable (fun t : ℝ => k t + ‖𝓕 f t‖ ^ 2) := hk.add hi
      rw [integral_const_mul, integral_add hkf hj, integral_add hk hi]
      unfold k
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ (2 ^ (9 : ℕ) / A) * (A ^ 2 * 4 + A ^ 2 + A ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (sq_nonneg _)) hf) hg')
        (by positivity)
    _ ≤ _ := by field_simp; nlinarith

#print axioms ninth_moment
end Gap287.G41.ClassicalTransfer
