import Erdos287.RootDistributionReduction.ModerateTypeI.LongCutoffDerivatives
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Euler
import Erdos287.DIMellin.Columns
import Mathlib.Analysis.Complex.RealDeriv
import Erdos287.ClassicalDI.FirstPoisson.Euler
import G41FourierTile
import G41DivisorGeometry
import Mathlib.Analysis.Fourier.Inversion
import G41FourierNetwork
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Int.Interval

noncomputable section G41Slices

/-! A smooth partition into actual dyadic frequency windows. The first
window needs a different left edge to carry the integer one. -/
namespace Gap287.G41.Slices
open Erdos287 Erdos287.PairPrimeMoment Erdos287.KernelIntegrals
open Erdos287.DIMellin Erdos287.DIBilinear
open scoped ContDiff
set_option maxHeartbeats 2500000

def T (j : ℕ) : ℝ := (3/2:ℝ)^j

def slope (j : ℕ) : ℝ := if j = 0 then -2 else -3
def offset (j : ℕ) : ℝ := if j = 0 then 2 else 4

def gate (j : ℕ) (r : ℝ) := averagedCutoff 8 (slope j * r + offset j)
def taper (j : ℕ) (r : ℝ) := gate j r - averagedCutoff 8 ((-2)*r+4)

theorem lower (j : ℕ) : 1 ≤ T j := one_le_pow₀ (by norm_num)
theorem pos (j : ℕ) : 0 < T j := zero_lt_one.trans_le (lower j)

theorem first {x : ℝ} (h : 1 ≤ x) : gate 0 (x/T 0) = 1 := by
  simp only [gate,T,pow_zero,div_one,slope,offset,ite_true]
  apply averagedCutoff_eq_one
  linarith

theorem step (j : ℕ) (x : ℝ) :
    taper j (x/T j) = gate j (x/T j) - gate (j+1) (x/T (j+1)) := by
  have e : -2*(x/T j)+4 = -3*(x/T (j+1))+4 := by
    have h := pos j
    rw [show T (j+1) = T j * (3/2) by rw [T,T,pow_succ]]
    field_simp
  rw [taper,e]
  simp only [gate,slope,offset,Nat.succ_ne_zero,ite_false]

theorem partition {x : ℝ} (j : ℕ) (h : 1 ≤ x) (hx : x ≤ T (j+1)) :
    ∑ k ∈ Finset.range (j+1), taper k (x/T k) = 1 := by
  have z : gate (j+1) (x/T (j+1)) = 0 := by
    simp only [gate,slope,offset,Nat.succ_ne_zero,ite_false]
    apply averagedCutoff_eq_zero
    linarith [(div_le_one (pos (j+1))).mpr hx]
  simp_rw [step]
  rw [Finset.sum_range_sub' (fun i => gate i (x/T i)) (j+1),first h,z,sub_zero]

theorem left {j : ℕ} {x : ℝ} (h : x ≤ 1/2) : taper j x = 0 := by
  have e : gate j x = 0 := by
    apply averagedCutoff_eq_zero
    unfold slope offset
    split <;> linarith
  rw [taper,e,averagedCutoff_eq_zero (by linarith : 1 ≤ (-2)*x+4),sub_zero]

theorem inner {j : ℕ} {x : ℝ} (p : j ≠ 0) (h : x ≤ 1) : taper j x = 0 := by
  simp only [taper,gate,slope,offset,p,ite_false]
  rw [averagedCutoff_eq_zero (by linarith : 1 ≤ (-3)*x+4),
    averagedCutoff_eq_zero (by linarith : 1 ≤ (-2)*x+4),sub_zero]

theorem right {j : ℕ} {x : ℝ} (h : 2 ≤ x) : taper j x = 0 := by
  have e : gate j x = 1 := by
    apply averagedCutoff_eq_one
    unfold slope offset
    split <;> linarith
  rw [taper,e,averagedCutoff_eq_one (by linarith : (-2)*x+4 ≤ 0),sub_self]

theorem support {j : ℕ} {n : ℤ} (h : taper j (n/T j) ≠ 0) :
    ∃ m ∈ frequencyWindow (T j), n = (m:ℤ) := by
  have a := lt_of_not_ge (fun u => h (left u))
  have b := lt_of_not_ge (fun u => h (right u))
  have c : 0 < (n:ℝ) := by linarith [(lt_div_iff₀ (pos j)).mp a,pos j]
  have c' : 0 < n := by exact_mod_cast c
  lift n to ℕ using c'.le
  simp only [Int.cast_natCast] at h a b
  have c₀ : 1 ≤ n := by omega
  have t : T j ≤ (n:ℝ) := by
    by_cases p : j = 0
    · rw [p,T,pow_zero]
      exact_mod_cast c₀
    exact le_of_lt (lt_of_not_ge fun v => h (inner p ((div_le_one (pos j)).mpr v)))
  have v : (n:ℝ) ≤ 2*T j := ((div_lt_iff₀ (pos j)).mp b).le
  exact ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c₀,Nat.le_floor v⟩,t⟩,rfl⟩

def input (a b : ℝ) (r : ℝ) := averagedCutoff 8 (a*r+b)

theorem input_smooth (a b : ℝ) : ContDiff ℝ ∞ (input a b) :=
  (averagedCutoff_contDiff 8).comp ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem smooth (j : ℕ) : ContDiff ℝ ∞ (taper j) :=
  (input_smooth (slope j) (offset j)).sub (input_smooth (-2) 4)

theorem realDiff {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (n : ℕ) :
    iteratedDeriv n (fun r => ((u r - v r:ℝ):ℂ)) =
      fun r => ((iteratedDeriv n u r - iteratedDeriv n v r:ℝ):ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext r
    have a := (hu.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n) r).hasDerivAt
    have b := (hv.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n) r).hasDerivAt
    simp only [iteratedDeriv_succ]
    exact (a.fun_sub b).ofReal_comp.deriv

theorem bound (j n : ℕ) (hn : n ≤ 8) (r : ℝ) :
    ‖iteratedDeriv n (fun x => (taper j x:ℂ)) r‖ ≤ 2*108^n := by
  have one (a b : ℝ) (ha : |a| ≤ 3) :
      |iteratedDeriv n (input a b) r| ≤ 108^n := by
    apply (averagedCutoff_affine_derivative_bound 8 n (by omega) a b r).trans
    apply pow_le_pow_left₀ (by positivity)
    norm_num
    linarith
  change ‖iteratedDeriv n
    (fun x => ((input (slope j) (offset j) x - input (-2) 4 x:ℝ):ℂ)) r‖ ≤ _
  rw [realDiff (input_smooth _ _) (input_smooth _ _),Complex.norm_real,Real.norm_eq_abs]
  apply (abs_sub ..).trans
  rw [two_mul]
  exact add_le_add (one _ _ (by unfold slope;split <;> norm_num)) (one _ _ (by norm_num))

theorem tsupport_sub (j : ℕ) : tsupport (taper j) ⊆ Set.Icc (1/2:ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact ⟨(lt_of_not_ge fun h => hx (left h)).le,(lt_of_not_ge fun h => hx (right h)).le⟩

theorem compact (j : ℕ) : HasCompactSupport (taper j) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_sub j)

end Gap287.G41.Slices
end G41Slices

noncomputable section G41SlicePhase

/-! Actual compact output weights for the positive trace, including
the two logarithmic phases. Use an L1 derivative estimate before
Fourier inversion so that all losses remain uniform in the twist. -/
namespace Gap287.G41.Slices
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI.FirstPoisson
open Set MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform
set_option maxHeartbeats 2800000

def profile (j : ℕ) (τ r : ℝ) : ℂ := (taper j r:ℂ) * physicalLogPhase τ r

theorem profile_smooth (j : ℕ) (τ : ℝ) : ContDiff ℝ ∞ (profile j τ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : r = 0
  · have z : profile j τ =ᶠ[nhds r] fun _ => (0:ℂ) := by
      subst r
      filter_upwards [Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)] with x hx
      rw [profile,left hx.le,Complex.ofReal_zero,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq z
  exact (Complex.ofRealCLM.contDiff.comp (smooth j)).contDiffAt.mul
    (physicalLogPhase_contDiffAt τ hr)

theorem profile_compact (j : ℕ) (τ : ℝ) : HasCompactSupport (profile j τ) :=
  ((compact j).comp_left Complex.ofReal_zero).mul_right

def window (j : ℕ) (τ : ℝ) : 𝓢(ℝ,ℂ) :=
  (profile_compact j τ).toSchwartzMap (profile_smooth j τ)

theorem intD (j : ℕ) (τ : ℝ) (n : ℕ) : Integrable (iteratedDeriv n (profile j τ)) := by
  apply ((profile_smooth j τ).continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((profile_compact j τ).iteratedFDeriv n).comp_left (map_zero _)

theorem boundD (j n : ℕ) (hn : n ≤ 8) (τ : ℝ) {x : ℝ} (hx : 1/2 ≤ x) :
    ‖iteratedDeriv n (profile j τ) x‖ ≤ 2*(108 + 16*(1+|τ|))^n := by
  have d : ContDiff ℝ ∞ (fun x => (taper j x:ℂ)) := Complex.ofRealCLM.contDiff.comp (smooth j)
  change ‖iteratedDeriv n ((fun x => (taper j x:ℂ)) * physicalLogPhase τ) x‖ ≤ _
  rw [iteratedDeriv_mul (d.contDiffAt.of_le (by simp))
    ((physicalLogPhase_contDiffAt τ (by linarith : x ≠ 0)).of_le (by simp))]
  apply (norm_sum_le _ _).trans
  rw [add_pow,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  have f := physicalLogPhase_derivative_budget 8 τ hx (n-i) (by omega)
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*8=16 by norm_num] at f
  apply (mul_le_mul
    (mul_le_mul_of_nonneg_left (bound j i (h.trans hn) x) (Nat.cast_nonneg _))
    f (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem l1 (j n : ℕ) (hn : n ≤ 8) (τ : ℝ) :
    (∫ x : ℝ, ‖iteratedDeriv n (profile j τ) x‖) ≤
      4*(108 + 16*(1+|τ|))^n := by
  have zero : ∀ x : ℝ, x ∉ Icc (1/2:ℝ) 2 → ‖iteratedDeriv n (profile j τ) x‖ = 0 := by
    intro x hx
    have hs : tsupport (profile j τ) ⊆ Icc (1/2:ℝ) 2 := by
      apply closure_minimal _ isClosed_Icc
      intro r hr
      apply tsupport_sub j
      apply subset_tsupport
      intro p
      exact hr (by simp [profile,show taper j r = 0 from p])
    have he : iteratedFDeriv ℝ n (profile j τ) x = 0 :=
      Function.notMem_support.mp (fun h => hx (hs (support_iteratedFDeriv_subset n h)))
    rw [iteratedDeriv_eq_iteratedFDeriv,he]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  let k := (108 + 16*(1+|τ|))^n
  apply (setIntegral_mono_on (intD j τ n).norm.integrableOn
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
    (g := fun _ => 2*k) (fun x hx => boundD j n hn τ hx.1)).trans
  change (∫ _ in Icc (1/2:ℝ) 2, 2*k) ≤ 4*k
  rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul]
  have kp : 0 ≤ k := by unfold k;positivity
  linarith

def inverse (j : ℕ) (τ : ℝ) (c : ℂ) : Detector.Weight :=
  ⟨fun η => c * 𝓕 (window j τ) η, ((𝓕 (window j τ)).integrable).const_mul c⟩

theorem evaluated (j : ℕ) (τ : ℝ) (c : ℂ) (r : ℝ) :
    (inverse j τ c).W r = c * profile j τ r := by
  have h := DFunLike.congr_fun
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ,ℂ)) (window j τ)) r
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at h
  have hw : (∫ u, Detector.e (r*u) * 𝓕 (window j τ) u) = profile j τ r := by
    change _ = window j τ r
    simpa only [Detector.e,RCLike.inner_apply,conj_trivial,smul_eq_mul,
      mul_assoc,mul_comm,mul_left_comm] using h
  rw [← hw,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  change Detector.e (r*u) * (c * 𝓕 (window j τ) u) = _
  ring

theorem power (j n : ℕ) (hn : n ≤ 8) (τ η : ℝ) :
    |η|^n * ‖𝓕 (window j τ) η‖ ≤ 4*(108+16*(1+|τ|))^n := by
  have k : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have a : ‖𝓕 (iteratedDeriv n (profile j τ)) η‖ =
      (2*Real.pi*|η|)^n * ‖𝓕 (window j τ) η‖ := by
    rw [Real.fourier_iteratedDeriv
      (profile_smooth j τ : ContDiff ℝ (⊤ : ℕ∞) _)
      (fun i _ => intD j τ i) (by simp),norm_smul,norm_pow]
    rw [SchwartzMap.fourier_coe]
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg Real.pi_nonneg]
    norm_num
    exact Or.inl rfl
  apply le_trans _ ((Real.norm_fourier_le_integral_norm (iteratedDeriv n (profile j τ)) η).trans (l1 j n hn τ))
  rw [a]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) k) _

theorem decay (j : ℕ) (τ : ℝ) {c : ℂ} (hc : ‖c‖ = 1)
    {V : ℝ} (v : 1 ≤ V) (h : |τ| ≤ 8*V) (η : ℝ) :
    Shift.Decay ((inverse j τ c).a η) (10^21) (|η|/V) := by
  change Shift.Decay (c*𝓕 (window j τ) η) _ _
  constructor
  · rw [norm_mul,hc,one_mul]
    have a := power j 0 (by decide) τ η
    rw [pow_zero,pow_zero,one_mul,mul_one] at a
    exact a.trans (by norm_num)
  rw [norm_mul,hc,one_mul,div_pow,← mul_div_assoc,mul_comm]
  apply (div_le_iff₀ (by positivity : 0 < V^8)).mpr
  refine (power j 8 le_rfl τ η).trans ?_
  have k := pow_le_pow_left₀ (show 0 ≤ 108+16*(1+|τ|) by positivity)
    (show 108+16*(1+|τ|) ≤ 252*V by linarith) 8
  rw [mul_pow] at k
  exact (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 4)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end Gap287.G41.Slices
end G41SlicePhase

noncomputable section G41SliceFeed

/-! The determinant series is cut before taking the trace. Both
factors are Mellin modulations of the very same frequency slice. -/
namespace Gap287.G41.Slices
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI
open Detector Finset
open scoped Classical
set_option maxHeartbeats 2900000

def base (j : ℕ) := inverse j 0 1

theorem eval_base (j : ℕ) (x : ℝ) : (base j).W x = taper j x := by
  rw [base,evaluated,profile]
  simp [physicalLogPhase]

def modulation (b : Bool) (t ω : ℝ) : ℝ :=
  (if b then -1 else 1) * (2*Real.pi*t) + ω/2

def weigh (j : ℕ) (b : Bool) (t ω : ℝ) :=
  inverse j (modulation b t ω) (IntervalMean.logPhase (ω/2) (T j))

theorem mul_phase (j : ℕ) (b : Bool) (t ω : ℝ) {x : ℝ} (hx : x ≠ 0) :
    phase b (T j) t ω x =
      IntervalMean.logPhase (ω/2) (T j) * physicalLogPhase (modulation b t ω) x := by
  have h := Real.log_mul hx (pos j).ne'
  cases b <;>
    simp only [phase,Detector.flip,geometricMellinPhase,IntervalMean.logPhase,IntervalMean.unitPhase,
      physicalLogPhase,Bool.false_eq_true,ite_false,ite_true,modulation,h,Complex.star_def,
      ← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,← Complex.exp_add] <;>
      congr 1 <;> push_cast <;> ring

theorem eval_weigh (j : ℕ) (b : Bool) (t ω x : ℝ) :
    (weigh j b t ω).W x = Detector.flip b ((base j).W x) * phase b (T j) t ω x := by
  rw [eval_base,weigh,evaluated,profile]
  have f : Detector.flip b (taper j x:ℂ) = taper j x := by cases b <;> simp [Detector.flip]
  rw [f]
  by_cases z : x = 0
  · rw [z,left (by norm_num : (0:ℝ) ≤ 1/2),Complex.ofReal_zero,zero_mul,zero_mul,mul_zero]
  rw [mul_phase j b t ω z]
  ring

theorem uniform (j : ℕ) (b : Bool) (t ω η : ℝ) {V : ℝ}
    (v : 1+|t|+|ω| ≤ V) : Shift.Decay ((weigh j b t ω).a η) (10^21) (|η|/V) := by
  have tv : 1 ≤ V := by linarith [abs_nonneg t,abs_nonneg ω]
  have z : ‖IntervalMean.logPhase (ω/2) (T j)‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  apply decay j _ z tv
  unfold modulation
  apply (abs_add_le ..).trans
  have eq : |(if b then (-1:ℝ) else 1)| = 1 := by split <;> norm_num
  rw [abs_mul,eq,one_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [Real.pi_lt_four,abs_nonneg t,abs_nonneg ω,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg t)]

def data (j : ℕ) (s : Block) (d : Rectangle) : Data := ⟨s,d,base j,T j⟩

theorem data_support (j : ℕ) (s : Block) (d : Rectangle) :
    (data j s d).Supported (DIMellin.frequencyWindow (T j)) := by
  intro u _ v _ _ e
  apply support
  intro f
  apply e
  change taper j ((s.output u v:ℝ)/T j) = 0 at f
  simp only [Data.row,data,eval_base,f,Complex.ofReal_zero,mul_zero]

theorem used (j : ℕ) (s : Block) (d : Rectangle) (b : Bool) (t ω : ℝ) :
    (data j s d).Used b (weigh j b t ω) t ω := eval_weigh j b t ω

theorem vec_exact (j : ℕ) (s : Block) (d : Rectangle) (n : ℕ) :
    (data j s d).vec n =
      (∑ h ∈ d.I, ∑ l ∈ d.K,
       if s.active h l ∧ s.output h l = (n:ℤ) then d.f h * d.g l else 0) *
       (taper j (n/T j) : ℂ) := by
  simp only [Data.vec,Data.row,data,eval_base,sum_mul]
  refine sum_congr rfl fun h _ => sum_congr rfl fun l _ => ?_
  split
  · rename_i e
    rw [e.2,Int.cast_natCast]
  simp

theorem original (J : ℕ) (s : Block) (d : Rectangle) {n : ℕ}
    (p : 1 ≤ n) (h : (n:ℝ) ≤ T (J+1)) :
    ∑ j ∈ range (J+1), (data j s d).vec n =
      ∑ h ∈ d.I, ∑ l ∈ d.K,
        if s.active h l ∧ s.output h l = (n:ℤ) then d.f h * d.g l else 0 := by
  simp only [vec_exact,← mul_sum,← Complex.ofReal_sum,
    partition J (by exact_mod_cast p : (1:ℝ) ≤ n) h,Complex.ofReal_one,mul_one]

end Gap287.G41.Slices
end G41SliceFeed

noncomputable section G41SliceDiff

/-! Finite differences of complex samples. The scale can be
negative. The support is allowed to end between sample points. -/
namespace Gap287.G41.Slices
open Finset
open scoped ContDiff
set_option maxHeartbeats 2400000

theorem sampleD (δ : ℝ) (h : ℤ) (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) {M : ℝ} (g : ∀ x, ‖iteratedDeriv n f x‖ ≤ M) :
    ‖(Shift.diff^[n]) (fun i : ℤ => f (i*δ)) h‖ ≤ M * |δ|^n := by
  induction n generalizing f M with
  | zero =>
    simpa using g (h*δ)
  | succ n ih =>
    let u := fun x => f (x - δ)
    have hu : ContDiff ℝ ∞ u := hf.comp (contDiff_id.sub contDiff_const)
    have e : Shift.diff (fun i : ℤ => f (i*δ)) = fun i : ℤ => (u-f) (i*δ) := by
      ext1 i
      simp only [Shift.diff,Pi.sub_apply,u,Int.cast_sub,Int.cast_one,sub_mul,one_mul]
    rw [Function.iterate_succ_apply,e,pow_succ',← mul_assoc]
    apply ih (hu.sub hf)
    intro x
    rw [iteratedDeriv_fun_sub (hu.contDiffAt.of_le (by simp)) (hf.contDiffAt.of_le (by simp))]
    unfold u
    rw [iteratedDeriv_comp_sub_const]
    have d := hf.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)
    have v : ∀ x, ‖deriv (iteratedDeriv n f) x‖ ≤ M := by
      simpa only [iteratedDeriv_succ] using g
    have b := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun y _ => d y) (fun y _ => v y) (Set.mem_univ x) (Set.mem_univ (x-δ))
    simpa only [sub_right_comm x δ x,sub_self,zero_sub,norm_neg,Real.norm_eq_abs] using b

def strip (J n : ℕ) : Finset ℤ := Icc (-(2*(J:ℤ))) (2*(J:ℤ)+n)

theorem strip_zero {f : ℤ → ℂ} {J : ℕ} (hf : ∀ i ∉ strip J 0, f i = 0)
    (n : ℕ) : ∀ h ∉ strip J n, (Shift.diff^[n]) f h = 0 := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro h hh
    simp only [strip,mem_Icc] at hh
    have b : h-1 ∉ strip J n := by simp only [strip,mem_Icc];omega
    have a : h ∉ strip J n := by simp only [strip,mem_Icc];omega
    rw [Function.iterate_succ_apply',Shift.diff,ih _ b,ih _ a,sub_zero]

theorem strip_count {J n : ℕ} (hj : 1 ≤ J) (hn : n ≤ 8) :
    ((strip J n).card:ℝ) ≤ 13*J := by
  have e : (strip J n).card ≤ 13*J := by
    rw [strip,Int.card_Icc]
    omega
  exact_mod_cast e

theorem regular {J : ℕ} (hj : 1 ≤ J) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) {P U M δ : ℝ} (mp : 0 ≤ M) (pp : 0 ≤ P)
    (h : ∀ i ∉ strip J 0, f (i*δ) = 0)
    (size : ∀ x, ‖f x‖ ≤ M) (eighth : ∀ x, ‖iteratedDeriv 8 f x‖ ≤ M * P^8)
    (speed : P*|δ| ≤ U/J) :
    Shift.Window (strip J 0) (fun i : ℤ => f (i*δ)) J U (13*M) := by
  refine ⟨h,?_,?_⟩
  · apply (sum_le_card_nsmul _ _ M (fun _ _ => size _)).trans
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (strip_count hj (by decide : 0 ≤ 8)) mp).trans_eq
      (by ring)
  rw [tsum_eq_sum (s:=strip J 8) (fun h' z => by
    rw [strip_zero (f:=fun i : ℤ => f (i*δ)) h _ _ z,norm_zero])]
  apply (sum_le_card_nsmul _ _ (M * (U/J)^8) ?_).trans
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (strip_count hj le_rfl) (by positivity)).trans_eq
      (by ring)
  intro i _
  apply (sampleD δ i 8 hf eighth).trans
  rw [mul_assoc,← mul_pow]
  gcongr

end Gap287.G41.Slices
end G41SliceDiff

noncomputable section G41SliceSample

/-! Explicit integer windows for both signs of the first frequency.
Each bound includes the differences crossing zero and the outer endpoint. -/
namespace Gap287.G41.Slices
open Finset
open scoped ContDiff
set_option maxHeartbeats 2400000

def size (j : ℕ) : ℕ := ⌈T j⌉₊

theorem size_lo (j : ℕ) : T j ≤ size j := Nat.le_ceil _

theorem size_pos (j : ℕ) : 1 ≤ size j := by exact_mod_cast (lower j).trans (size_lo j)

theorem size_hi (j : ℕ) : (size j:ℝ) ≤ 2*T j := by
  have h := Nat.ceil_lt_add_one (pos j).le
  unfold size
  linarith [lower j]

def delta (j : ℕ) (b : Bool) := (if b then (-1:ℝ) else 1) / T j
def sample (j : ℕ) (b : Bool) (τ : ℝ) (h : ℤ) := profile j τ (h*delta j b)
def drift (τ : ℝ) := 108+16*(1+|τ|)
def speed (τ : ℝ) := 2 * drift τ

theorem speed_lo (τ : ℝ) : 1 ≤ speed τ := by
  unfold speed drift
  linarith [abs_nonneg τ]

theorem derivative (j : ℕ) (n : ℕ) (hn : n ≤ 8) (τ x : ℝ) :
    ‖iteratedDeriv n (profile j τ) x‖ ≤ 2*drift τ ^ n := by
  by_cases hx : 1/2 ≤ x
  · exact boundD j n hn τ hx
  have hs : tsupport (profile j τ) ⊆ Set.Icc (1/2:ℝ) 2 := by
    apply closure_minimal _ isClosed_Icc
    intro r hr
    apply tsupport_sub j
    apply subset_tsupport
    intro p
    exact hr (by simp [profile,show taper j r = 0 from p])
  have e : iteratedFDeriv ℝ n (profile j τ) x = 0 :=
    Function.notMem_support.mp (fun h => hx (hs (support_iteratedFDeriv_subset n h)).1)
  rw [iteratedDeriv_eq_iteratedFDeriv,e]
  simp only [zero_apply,norm_zero]
  unfold drift
  positivity

theorem step_abs (j : ℕ) (b : Bool) : |delta j b| = 1 / T j := by
  cases b <;> simp [delta,abs_div,abs_of_pos (pos j)]

theorem in_strip {j : ℕ} {b : Bool} {τ : ℝ} {h : ℤ} (p : sample j b τ h ≠ 0) :
    h ∈ strip (size j) 0 := by
  have w : taper j (h * delta j b) ≠ 0 := by
    intro r; exact p (by simp [sample,profile,r])
  have x : (h:ℝ)*delta j b ∈ Set.Icc (1/2:ℝ) 2 := by
    apply tsupport_sub j
    apply subset_tsupport
    exact w
  have z : |(h:ℝ)| * (1/T j) ≤ 2 := by
    rw [← step_abs j b,← abs_mul,abs_of_nonneg (show 0 ≤ (h:ℝ)*delta j b by linarith [x.1])]
    exact x.2
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (pos j)] at z
  have m : -(2*(size j:ℝ)) ≤ (h:ℝ) ∧ (h:ℝ) ≤ 2*size j :=
    abs_le.mp (z.trans (by gcongr;exact size_lo j))
  simp only [strip,mem_Icc,Nat.cast_zero,add_zero]
  exact_mod_cast m

theorem sampled (j : ℕ) (b : Bool) (τ : ℝ) :
    Shift.Window (strip (size j) 0) (sample j b τ) (size j) (speed τ) 26 := by
  have a : 0 < (size j:ℝ) := (pos j).trans_le (size_lo j)
  have pp : 0 ≤ drift τ := by unfold drift;positivity
  rw [show (26:ℝ) = 13*2 by norm_num]
  unfold sample
  apply regular (size_pos j) (profile_smooth j τ) (by norm_num : 0 ≤ (2:ℝ)) pp
  · intro i hi;by_contra h;exact hi (in_strip (j:=j) (b:=b) (τ:=τ) h)
  · intro x; simpa using derivative j 0 (by decide) τ x
  · exact derivative j 8 le_rfl τ
  rw [step_abs,speed,← mul_div_assoc,mul_one,div_le_div_iff₀ (pos j) a]
  exact (mul_le_mul_of_nonneg_left (size_hi j) pp).trans_eq (by ring)

end Gap287.G41.Slices
end G41SliceSample
