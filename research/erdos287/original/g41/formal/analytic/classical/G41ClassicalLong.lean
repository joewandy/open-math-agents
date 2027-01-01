import Erdos287.RootDistributionReduction.ModerateTypeI.LongCutoffDerivatives
import Erdos287.RootDistributionReduction.ModerateTypeI.LongCutoffCount
import Erdos287.RootDistributionReduction.ModerateTypeI.SchwartzTail
import Erdos287.ClassicalDI.IntervalMean.Abel
import Mathlib.Analysis.Complex.RealDeriv

/-! A one-variable inward cutoff. The real-to-complex derivative
identity is from ModerateTypeI/HighSchwartzBudget.lean at 5c8d4de.
First differences in c below use only the length of the support. -/
noncomputable section
namespace Gap287.G41.Smooth
open Set MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI.IntervalMean
open scoped ContDiff SchwartzMap FourierTransform
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

private theorem iteratedDeriv_ofReal_high {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun t ↦ (f t : ℂ)) = fun t ↦ ((iteratedDeriv j f t : ℝ) : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [iteratedDeriv_succ] using
      ((hf.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt.ofReal_comp).deriv


structure Profile (ψ : 𝓢(ℝ, ℂ)) (Y : ℕ) : Prop where
  zero : ∀ u : ℝ, u < 0 ∨ (Y:ℝ) < u → ψ u = 0
  short : ∀ u : ℝ, ‖ψ u‖ ≤ 1

variable {ψ : 𝓢(ℝ, ℂ)} {Y L : ℕ} {w : ℝ}

theorem profile_long (r : ℕ) (hw : 0 < w) (L Y : ℕ) :
    Profile (typeILongSchwartz r hw L Y) Y := by
  constructor
  · intro u hu
    rw [typeILongSchwartz_apply]
    rcases hu with h | h
    · rw [typeILongCutoff_zero_left r hw (h.le.trans (Nat.cast_nonneg _)),Complex.ofReal_zero]
    rw [typeILongCutoff_zero_right r hw h.le,Complex.ofReal_zero]
  intro u
  have p := typeILongCutoff_bounds r w L Y u
  rw [typeILongSchwartz_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p.1]
  exact p.2

theorem Profile.outside (p : Profile ψ Y) (u : ℝ) (hu : u ∉ Icc (0:ℝ) Y) : ψ u = 0 :=
  p.zero _ (by simpa only [mem_Icc,not_and_or,not_le] using hu)

theorem Profile.derivative_outside (p : Profile ψ Y) (r : ℕ) (u : ℝ) (hu : u ∉ Icc (0:ℝ) Y) :
    iteratedDeriv r (ψ : ℝ → ℂ) u = 0 := by
  have sub : tsupport (ψ : ℝ → ℂ) ⊆ Icc (0:ℝ) Y :=
    closure_minimal (fun x hx => Classical.byContradiction fun h => hx (p.outside x h)) isClosed_Icc
  have hz : iteratedFDeriv ℝ r (ψ : ℝ → ℂ) u = 0 :=
    Function.notMem_support.mp (fun h => hu (sub (support_iteratedFDeriv_subset r h)))
  rw [iteratedDeriv_eq_iteratedFDeriv,hz]
  rfl

theorem Profile.int (p : Profile ψ Y) (r : ℕ) {k : ℝ}
    (b : ∀ u : ℝ, ‖iteratedDeriv r (ψ : ℝ → ℂ) u‖ ≤ k) :
    (∫ u : ℝ, ‖iteratedDeriv r (ψ : ℝ → ℂ) u‖) ≤ (Y:ℝ)*k := by
  have zz (u : ℝ) (hu : u ∉ Icc (0:ℝ) Y) :
      ‖iteratedDeriv r (ψ : ℝ → ℂ) u‖ = 0 := by rw [p.derivative_outside _ _ hu,norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zz]
  calc
    _ ≤ ∫ _u in Icc (0:ℝ) Y, k :=
      setIntegral_mono_on (schwartz_iteratedDeriv_integrable _ r).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc (fun u _ => b u)
    _ = _ := by simp

theorem derivative_long (r : ℕ) (hw : 0 < w) (L Y : ℕ) :
    (∫ u : ℝ, ‖iteratedDeriv r (typeILongSchwartz r hw L Y : ℝ → ℂ) u‖) ≤
      (Y:ℝ)*(8*((r:ℝ)+1)/w)^r := by
  apply (profile_long r hw L Y).int r
  intro u
  change ‖iteratedDeriv r (fun t => (typeILongCutoff r w L Y t:ℂ)) u‖ ≤ _
  rw [iteratedDeriv_ofReal_high (typeILongCutoff_contDiff ..),Complex.norm_real,Real.norm_eq_abs]
  exact typeILongCutoff_derivative_bound r r (Nat.le_succ _) hw _ _ _

theorem Profile.fourier (p : Profile ψ Y) (t : ℝ) : ‖𝓕 ψ t‖ ≤ Y :=
  (Real.norm_fourier_le_integral_norm _ _).trans (by
    simpa only [iteratedDeriv_zero,mul_one] using p.int 0 p.short)

def integrand (ψ : 𝓢(ℝ, ℂ)) (t x : ℝ) := unitPhase (-2*Real.pi*x*t) * ψ x

theorem Profile.restrict (p : Profile ψ Y) (t : ℝ) :
    𝓕 ψ t = ∫ x in Icc (0:ℝ) Y, integrand ψ t x := by
  have z (x : ℝ) (h : x ∉ Icc (0:ℝ) Y) : integrand ψ t x = 0 :=
    by rw [integrand,p.outside x h,mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z]
  change 𝓕 (ψ : ℝ → ℂ) t = _
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [smul_eq_mul,integrand,unitPhase,mul_comm _ Complex.I]

theorem Profile.lipschitz (p : Profile ψ Y) (t s : ℝ) :
    ‖𝓕 ψ t - 𝓕 ψ s‖ ≤ 8*(Y:ℝ)^2*|t-s| := by
  have c (b : ℝ) : Continuous (integrand ψ b) := by
    unfold integrand unitPhase
    fun_prop
  rw [p.restrict t,p.restrict s,← integral_sub (c t).integrableOn_Icc (c s).integrableOn_Icc]
  calc
    _ ≤ ∫ _x in Icc (0:ℝ) Y, 8*(Y:ℝ)*|t-s| := by
      apply (norm_integral_le_integral_norm _).trans
      apply setIntegral_mono_on ((c t).integrableOn_Icc.sub (c s).integrableOn_Icc).norm
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro x hx
      change ‖integrand ψ t x - integrand ψ s x‖ ≤ _
      unfold integrand
      rw [← sub_mul,norm_mul]
      apply (mul_le_of_le_one_right (norm_nonneg _) (p.short _)).trans
      apply (norm_unitPhase_sub_le _ _).trans
      rw [← mul_sub,abs_mul,abs_of_nonpos (by
        have h := hx.1
        have j := Real.pi_pos
        nlinarith only [mul_nonneg j.le h] : -2*Real.pi*x ≤ 0)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      nlinarith only [hx.2,mul_le_mul_of_nonneg_right Real.pi_lt_four.le hx.1]
    _ = _ := by simp;ring

#print axioms profile_long
#print axioms derivative_long
#print axioms Profile.fourier
#print axioms Profile.lipschitz
end Gap287.G41.Smooth
end
