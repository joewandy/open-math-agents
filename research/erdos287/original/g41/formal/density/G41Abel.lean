import G41Theta
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Abel summation on each real subinterval, with relative control.
The term from the left endpoint is retained for both signs. -/
noncomputable section
namespace Gap287.G41.PrimeMass
open Real Finset Marked MeasureTheory intervalIntegral
set_option maxHeartbeats 2800000

variable {V l r : ℝ} {f : ℝ → ℝ}
def tot (t : ℝ) := ∑ n ∈ Icc 0 ⌊t⌋₊, theta n
def tested (f : ℝ → ℝ) (l r : ℝ) := ∑ n ∈ Ioc ⌊l⌋₊ ⌊r⌋₊, f n * theta n
def δ (V : ℝ) := 1/V^100

theorem parts (lr : l ≤ r) (hf : ∀ x ∈ Set.Icc l r, DifferentiableAt ℝ f x)
    (hi : ContinuousOn (deriv f) (Set.Icc l r)) :
    (∫ t in l..r, f t) = f r * r - f l * l - ∫ t in l..r, deriv f t * t := by
  have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := f) (v := fun t => t) (v' := fun _ => 1) (u' := deriv f)
    (a := l) (b := r)
    (by rw [Set.uIcc_of_le lr];exact fun _ hx => (hf _ hx).continuousAt.continuousWithinAt)
    continuousOn_id
    (fun x hx => (hf x (by rw [min_eq_left lr,max_eq_right lr] at hx; exact Set.Ioo_subset_Icc_self hx)).hasDerivAt)
    (fun x _ => hasDerivAt_id' x)
    (by apply ContinuousOn.intervalIntegrable;rw [Set.uIcc_of_le lr];exact hi)
    intervalIntegrable_const
  simpa only [mul_one] using h

theorem abel (bv : BV.Input) (v : High V) (lp : 0 < l) (lr : l ≤ r)
    (cut : V/32 ≤ log l) (hf : ∀ x ∈ Set.Icc l r, DifferentiableAt ℝ f x)
    (hi : ContinuousOn (deriv f) (Set.Icc l r))
    (hp : ∀ x ∈ Set.Icc l r, 0 ≤ f x) (hn : ∀ x ∈ Set.Icc l r, deriv f x ≤ 0) :
    |tested f l r - ∫ t in l..r, f t| ≤
      δ V * ((∫ t in l..r, f t) + 2 * f l * l) := by
  have step : tested f l r = f r * tot r - f l * tot l - ∫ t in l..r, deriv f t * tot t := by
    rw [integral_of_le lr]
    exact sum_mul_eq_sub_sub_integral_mul theta lp.le lr hf hi.integrableOn_Icc
  have h (x) (hx : x ∈ Set.Icc l r) : |tot x - x| ≤ δ V * x := by
    rw [δ,one_div,inv_mul_eq_div]
    exact discrepancy bv v (lp.trans_le hx.1) (cut.trans (log_le_log lp hx.1))
  have facts (x) (hx : x ∈ Set.Icc l r) :
      |f x * tot x - f x * x| ≤ δ V * (f x * x) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (hp x hx),mul_left_comm (δ V)]
    exact mul_le_mul_of_nonneg_left (h x hx) (hp x hx)
  have int0 : IntervalIntegrable (fun t => deriv f t * tot t) volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le lr).mpr
      (integrableOn_mul_sum_Icc theta lp.le hi.integrableOn_Icc)
  have int1 : IntervalIntegrable (fun t => deriv f t * t) volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le lr]
    exact hi.mul continuousOn_id

  have dev : |(∫ t in l..r, deriv f t * tot t) - ∫ t in l..r, deriv f t * t| ≤
      (-δ V) * ∫ t in l..r, deriv f t * t := by
    rw [← integral_sub int0 int1,← intervalIntegral.integral_const_mul]
    apply le_trans (abs_integral_le_integral_abs lr)
    apply integral_mono_on lr (int0.sub int1).abs (int1.const_mul (-δ V))
    intro t ht
    rw [← mul_sub,abs_mul,abs_of_nonpos (hn _ ht)]
    apply (mul_le_mul_of_nonneg_left (h t ht) (neg_nonneg.mpr (hn _ ht))).trans
    exact le_of_eq (by ring)
  obtain ⟨a,b⟩ := abs_le.mp (facts l ⟨le_rfl,lr⟩)
  obtain ⟨c,d⟩ := abs_le.mp (facts r ⟨lr,le_rfl⟩)
  obtain ⟨e,g⟩ := abs_le.mp dev
  rw [step,parts lr hf hi,abs_le]
  constructor <;> linarith only [a,b,c,d,e,g]

def f0 (t : ℝ) := 1/log t

theorem integrand (hp : 0 < l) (cut : 1 ≤ log l) :
    (∀ t ∈ Set.Icc l r, DifferentiableAt ℝ f0 t) ∧
    ContinuousOn (deriv f0) (Set.Icc l r) ∧
    (∀ t ∈ Set.Icc l r, 0 ≤ f0 t) ∧ (∀ t ∈ Set.Icc l r, deriv f0 t ≤ 0) ∧
    (∀ t ∈ Set.Icc l r, f0 t ≤ 1) := by
  have high (t) (h : t ∈ Set.Icc l r) : 0 < t ∧ 1 ≤ log t :=
    ⟨hp.trans_le h.1,cut.trans (log_le_log hp h.1)⟩
  have diff (t) (h : t ∈ Set.Icc l r) :
      HasDerivAt f0 (-(t⁻¹)/(log t)^2) t := by
    obtain ⟨p,q⟩ := high t h
    rw [show f0 = (log : ℝ → ℝ)⁻¹ by ext x;simp [f0]]
    exact (Real.hasDerivAt_log p.ne').inv (by linarith only [q] : log t ≠ 0)
  refine ⟨fun t h => (diff _ h).differentiableAt,?_,?_,?_,?_⟩
  · apply ContinuousOn.congr (f := fun t : ℝ => -(t⁻¹)/(log t)^2) _
      (fun t h => (diff _ h).deriv)
    intro t ht
    obtain ⟨p,q⟩ := high t ht
    have l0 := zero_lt_one.trans_le q
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  · intro t h
    exact div_nonneg zero_le_one (zero_le_one.trans (high t h).2)
  · intro t h
    rw [(diff _ h).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (high t h).1.le))
      (sq_nonneg _)
  · intro t h
    exact one_div_le_one_div_of_le zero_lt_one (high t h).2 |>.trans (by norm_num)

def between (l r : ℝ) := (Ioc ⌊l⌋₊ ⌊r⌋₊).filter Nat.Prime

theorem count (l r : ℝ) : tested f0 l r = ((between l r).card:ℝ) := by
  rw [tested,between,← sum_boole]
  apply sum_congr rfl
  intro n _
  by_cases p : n.Prime
  · have ln := Real.log_pos (show (1:ℝ) < n by exact_mod_cast p.one_lt)
    simp [f0,theta,p,ln.ne']
  · simp [theta,p]

theorem number (bv : BV.Input) (v : High V) (lp : 0 < l) (lr : l ≤ r)
    (cut : V/32 ≤ log l) :
    |((between l r).card:ℝ) - ∫ t in l..r, f0 t| ≤ 3 * δ V * r := by
  have high := (uniform v cut).1.vp
  obtain ⟨d,i,p,n,m⟩ := integrand (r := r) lp high
  rw [← count]
  apply le_trans (abel bv v lp lr cut d i p n)
  have a : IntervalIntegrable f0 volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le lr]
    exact fun t h => (d t h).continuousAt.continuousWithinAt
  have b := integral_mono_on lr a intervalIntegrable_const m
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at b
  rw [mul_comm 3,mul_assoc (δ V) 3]
  apply mul_le_mul_of_nonneg_left _ (by unfold δ;positivity)
  linarith only [b,lr,lp,mul_le_of_le_one_left lp.le (m _ ⟨le_rfl,lr⟩)]

#print axioms parts
#print axioms abel
#print axioms integrand
#print axioms count
#print axioms number
end Gap287.G41.PrimeMass
