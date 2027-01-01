import Erdos287.DICutoff.Fourier

/-! The majorant for the long variable, including its precise rescaling in
the retained additive transform. -/
noncomputable section
namespace Gap287.G41.Double
open MeasureTheory Erdos287
open scoped Classical SchwartzMap FourierTransform ContDiff
set_option maxHeartbeats 1700000

variable {M : ℝ}

theorem phiZero (j : ℕ) (mp : 0 < M) (x : ℝ) (z : x < 0 ∨ 5*M < x) :
    DICutoff.phi j (x/M) = 0 := by
  rcases z with h|h
  · exact DICutoff.phi_eq_zero_left ((div_le_iff₀ mp).mpr (by linarith))
  exact DICutoff.phi_eq_zero_right ((le_div_iff₀ mp).mpr h.le)

theorem phiCompact (j : ℕ) (mp : 0 < M) :
    HasCompactSupport (fun x => DICutoff.phi j (x/M)) := by
  apply (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) (5*M))).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact ⟨le_of_not_gt fun z => hx (phiZero j mp x (Or.inl z)),
    le_of_not_gt fun z => hx (phiZero j mp x (Or.inr z))⟩

def major (j : ℕ) (mp : 0 < M) : 𝓢(ℝ,ℂ) :=
  ((phiCompact j mp).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((DICutoff.phi_contDiff j).comp (contDiff_id.div_const M)))

theorem majorApply (j : ℕ) (mp : 0 < M) (x : ℝ) :
    major j mp x = (DICutoff.phi j (x/M) : ℂ) := rfl

theorem majorOne (j : ℕ) (mp : 0 < M) {x : ℝ} (lo : M ≤ x) (hi : x ≤ 4*M) :
    major j mp x = 1 := by
  rw [majorApply,DICutoff.phi_eq_one
    (show x/M ∈ Set.Icc (1:ℝ) 4 from ⟨(le_div_iff₀ mp).mpr (by simpa using lo),
      (div_le_iff₀ mp).mpr hi⟩),Complex.ofReal_one]

theorem majorFourier (j : ℕ) (mp : 0 < M) (a : ℝ) :
    (𝓕 (major j mp)) a = (M:ℂ) * (𝓕 (DICutoff.schwartzPhi j)) (M*a) := by
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,
    Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have h := Measure.integral_comp_div (fun x : ℝ =>
    Complex.exp (((-2*Real.pi*x*(M*a):ℝ):ℂ)*Complex.I) * DICutoff.schwartzPhi j x) M
  rw [abs_of_pos mp] at h
  apply Eq.trans _ h
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [show -2*Real.pi*(x/M)*(M*a) = -2*Real.pi*x*a by field_simp]
  rfl

def amplitude (j k : ℕ) := 5 * (16*((j:ℝ)+1))^k

theorem majorDerivative (j k : ℕ) (mp : 0 < M) (hj : k ≤ j+1) :
    M^k * (∫ x : ℝ, ‖iteratedDeriv k (major j mp : ℝ → ℂ) x‖) ≤ M*amplitude j k := by
  have eq : (major j mp : ℝ → ℂ) = fun x => DICutoff.schwartzPhi j (M⁻¹*x) := by
    funext x
    rw [mul_comm M⁻¹,← div_eq_mul_inv]
    rfl
  have c : ContDiff ℝ k (DICutoff.schwartzPhi j : ℝ → ℂ) := (DICutoff.schwartzPhi j).smooth k
  rw [eq,iteratedDeriv_comp_const_smul c]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (inv_pos.mpr mp) k)]
  rw [integral_const_mul,← mul_assoc,← mul_pow,mul_inv_cancel₀ mp.ne',one_pow,one_mul]
  rw [Measure.integral_comp_inv_mul_left
    (fun y => ‖iteratedDeriv k (DICutoff.schwartzPhi j : ℝ → ℂ) y‖) M,
    abs_of_pos mp,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (DICutoff.schwartzPhi_derivative_l1_bound j k hj) mp.le

theorem majorMass (j : ℕ) (mp : 0 < M) :
    (∫ x : ℝ, ‖major j mp x‖) ≤ M*5 := by
  simpa only [iteratedDeriv_zero,pow_zero,one_mul,amplitude,mul_one] using
    majorDerivative j 0 mp (Nat.zero_le _)

theorem coefficientSix (j : ℕ) : 6 ≤ amplitude j 2 := by
  have p : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  unfold amplitude
  exact le_trans (by norm_num : (6:ℝ) ≤ 5*(16*1)^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (mul_le_mul_of_nonneg_left p (by norm_num)) _) (by norm_num))

#print axioms majorFourier
#print axioms majorDerivative

theorem smallTail {j : ℕ} {M W d v : ℝ} (hj : 10^20 ≤ j) (vp : 1 ≤ v)
    (mp : 0 < M) (mu : M ≤ Real.exp (3*v)) (wp : 0 < W) (wu : W ≤ Real.exp (3*v))
    (dp : 0 ≤ d) (du : 16*((j:ℝ)+1) * d ≤ Real.exp (-v/10^15)) :
    4*(M*amplitude j j)*d^j*W^2 ≤ 1 := by
  have pj : ((10:ℝ)^20) ≤ j := by exact_mod_cast hj
  have p : (20:ℝ) ≤ Real.exp 20 := by
    linarith only [Real.add_one_le_exp 20]
  have vj := mul_le_mul_of_nonneg_right pj (show 0 ≤ v by linarith)
  calc
    _ = 20*M*(16*((j:ℝ)+1)*d)^j*W^2 := by
      unfold amplitude
      rw [mul_pow _ d]
      ring
    _ ≤ Real.exp 20 * Real.exp (3*v) * Real.exp (-v/10^15)^j * Real.exp (3*v)^2 := by
      gcongr
    _ = Real.exp (20 + 3*v + j*(-v/10^15) + 2*(3*v)) := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
      norm_num
    _ ≤ _ := Real.exp_le_one_iff.mpr (by linarith only [vj,vp])

#print axioms smallTail
end Gap287.G41.Double
