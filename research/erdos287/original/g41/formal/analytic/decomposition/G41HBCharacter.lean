import G41HBWindowII
import Erdos287.RootDistributionReduction.PrefixZeroMode.RawFactorIntervals

/-! Small-modulus cancellation for the exact short convolution.
All integer interval endpoints are arbitrary. The extra coprimality
test is applied to the product, including when it cuts through a box. -/
noncomputable section
namespace Gap287.G41.HB.WindowII
open Finset Real Erdos287 Erdos287.PairPrimeMoment WindowI
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 3000000

variable {x Y : ℝ} {j q d : ℕ} {b : Box x j}

def saving (x : ℝ) := (10:ℝ)^23 * (2+log x) * x^(-(1/25600000:ℝ))

theorem saving_pos (hx : 1 < x) : 0 < saving x := by
  have p := log_pos hx
  have a := zero_lt_one.trans hx
  unfold saving
  positivity

theorem slot_price (hx : 1 < x) {z : ℝ} (hl : x^(1/128:ℝ) ≤ z) (hu : z ≤ x) (d : ℕ) :
    10 * (1 + log (2*z)) * RoughFactors.envelope z (exp 2) d ≤
      (saving x * (d.divisors.card:ℝ)^2) * z := by
  have xp := zero_lt_one.trans hx
  have z1 : 1 ≤ z := (one_le_rpow hx.le (by norm_num)).trans hl
  have zp := zero_lt_one.trans_le z1
  have vx := log_pos hx
  have p : z^(1-1/200000:ℝ) ≤ z * x^(-(1/25600000:ℝ)) := by
    rw [sub_eq_add_neg,rpow_add zp,rpow_one]
    apply mul_le_mul_of_nonneg_left _ zp.le
    have t := rpow_le_rpow_of_nonpos (rpow_pos_of_pos xp _) hl
      (by norm_num : -(1/200000:ℝ) ≤ 0)
    rw [← rpow_mul xp.le,show (1/128:ℝ)*(-(1/200000)) = -(1/25600000) by norm_num] at t
    exact t
  have e : z^(1 - 1/(2*2):ℝ) ≤ z^(1-1/200000:ℝ) :=
    rpow_le_rpow_of_exponent_le z1 (by norm_num)
  have l : 1 + log (2*z) ≤ 2 + log x := by
    rw [log_mul (by norm_num) zp.ne']
    linarith only [log_le_log zp hu,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have t : 2000*z^(1-1/200000:ℝ) + z^(1 - 1/(2*2):ℝ) ≤
      2001*(z * x^(-(1/25600000:ℝ))) := by linarith only [e,p]
  let D := (d.divisors.card:ℝ)^2
  have dp : 0 ≤ D := sq_nonneg _
  unfold RoughFactors.envelope RoughFactors.loss
  rw [log_exp]
  calc
    _ ≤ 10 * (2 + log x) * ((1000000 * D * (2+2)^20) *
        (2001 * (z * x^(-(1/25600000:ℝ))))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left l (by norm_num))
        (mul_le_mul_of_nonneg_left t (by positivity)) (by positivity) (by positivity)
    _ = (10*1000000*(2+2)^20*2001) *
        ((2+log x) * x^(-(1/25600000:ℝ)) * D * z) := by ring
    _ ≤ (10:ℝ)^23 * ((2+log x) * x^(-(1/25600000:ℝ)) * D * z) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by unfold saving D; ring

theorem slot_inputs (hx : 1 < x) (hlog : (10:ℝ)^24 ≤ log x)
    (hq : (q:ℝ) ≤ x^(1/256000000:ℝ)) {z : ℝ} (hl : x^(1/128:ℝ) ≤ z) :
    exp 2000000 ≤ z ∧ (q:ℝ) ≤ z^(1/2000000:ℝ) := by
  have xp := zero_lt_one.trans hx
  constructor
  · apply le_trans _ hl
    rw [← le_log_iff_exp_le (rpow_pos_of_pos xp _),log_rpow xp]
    linarith only [hlog]
  apply hq.trans
  apply le_trans _ (rpow_le_rpow (rpow_pos_of_pos xp _).le hl (by norm_num : (0:ℝ) ≤ 1/2000000))
  rw [← rpow_mul xp.le,show (1/128:ℝ)*(1/2000000)=1/256000000 by norm_num]

private theorem root_large {v : ℝ} (h : (10:ℝ)^24 ≤ v) : (10:ℝ)^12 ≤ √v := by
  rw [le_sqrt (by norm_num) ((by norm_num : (0:ℝ) ≤ 10^24).trans h),← pow_mul]
  exact h

theorem small_modulus (hx : 1 < x) (hlog : (10:ℝ)^24 ≤ log x)
    (hq : (q:ℝ) ≤ exp (2*(log x)^(0.1:ℝ))) : (q:ℝ) ≤ x^(1/256000000:ℝ) := by
  have vp := log_pos hx
  have xp := zero_lt_one.trans hx
  have a := mul_le_mul_of_nonneg_right (root_large hlog) (sqrt_nonneg (log x))
  rw [mul_self_sqrt vp.le] at a
  have r := rpow_le_rpow_of_exponent_le (by linarith only [hlog] : 1 ≤ log x)
    (by norm_num : (0.1:ℝ) ≤ 1/2)
  rw [← sqrt_eq_rpow] at r
  apply hq.trans
  rw [← le_log_iff_exp_le (rpow_pos_of_pos xp _),log_rpow xp]
  linarith only [a,r,sqrt_nonneg (log x)]

/-- The analytic gain of the single entry absorbs the full untruncated
divisor moment of the complementary product. -/
theorem price (hx : 1 < x) (hlog : (10:ℝ)^24 ≤ log x) :
    loss x * saving x ≤ exp (-((log x)^(0.15:ℝ))) := by
  have xp := zero_lt_one.trans hx
  have vp := log_pos hx
  have w := root_large hlog
  have a := mul_le_mul_of_nonneg_right w (sqrt_nonneg (log x))
  rw [mul_self_sqrt vp.le] at a
  have r := rpow_le_rpow_of_exponent_le (by linarith only [hlog] : 1 ≤ log x)
    (by norm_num : (0.15:ℝ) ≤ 1/2)
  rw [← sqrt_eq_rpow] at r
  have log256 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 256)
  have log10 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
  have bound {y : ℝ} (yp : 0 < y) (yl : y ≤ log x + 256) :
      log y ≤ 4 * √(log x) := by
    have e : y ≤ (log x)^2 := by
      nlinarith only [yl,hlog,mul_le_mul_of_nonneg_right hlog vp.le]
    have h := log_le_log yp e
    rw [log_pow,Nat.cast_ofNat] at h
    have p := log_le_sub_one_of_pos (sqrt_pos.mpr vp)
    rw [log_sqrt vp.le] at p
    linarith only [h,p]
  let A := 2 + log x
  let B := 1 + log (256*x)
  have ap : 0 < A := by unfold A; positivity
  have bp : 0 < B := by
    have l := log_nonneg (by linarith only [hx] : 1 ≤ 256*x)
    unfold B
    positivity
  have u := bound ap (by unfold A; linarith)
  have v := bound bp (by unfold B; rw [log_mul (by norm_num) xp.ne']; linarith only [log256])
  have mul (a b c : ℝ) : a^8 * (256 * b^256) * ((10:ℝ)^23 * a * c) =
      (10:ℝ)^23 * 256 * a^9 * b^256 * c := by ring
  have eq : loss x * saving x = (10:ℝ)^23 * 256 * A^9 * B^256 * x^(-(1/25600000:ℝ)) :=
    mul A B _
  rw [eq,← log_le_log_iff (by positivity) (exp_pos _),log_exp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_rpow xp]
  norm_num only [Nat.cast_ofNat]
  linarith only [u,v,w,a,r,log256,log10]


def twist (χ : DirichletCharacter ℂ q) (d n : ℕ) : ℂ :=
  if n.Coprime d then χ n else 0

theorem twist_mul (χ : DirichletCharacter ℂ q) (d a m : ℕ) :
    twist χ d (a*m) = twist χ d a * twist χ d m := by
  unfold twist
  by_cases h : (a*m).Coprime d
  · obtain ⟨ha,hm⟩ := Nat.coprime_mul_iff_left.mp h
    rw [ite_eq_left h,ite_eq_left ha,ite_eq_left hm,Nat.cast_mul,map_mul]
  rw [ite_eq_right h]
  by_cases ha : a.Coprime d
  · have hm : ¬m.Coprime d := fun t => h (Nat.coprime_mul_iff_left.mpr ⟨ha,t⟩)
    rw [ite_eq_right hm,mul_zero]
  rw [ite_eq_right ha,zero_mul]

theorem twist_norm (χ : DirichletCharacter ℂ q) (d n : ℕ) :
    ‖twist χ d n‖ ≤ 1 := by
  unfold twist
  split
  · exact χ.norm_le_one _
  simp

def entryKind (j k : ℕ) : RoughFactors.Kind :=
  if k < j then .moebius else if k = j+(j-1) then .log else .one

theorem entry_eq (χ : DirichletCharacter ℂ q) (d j k m : ℕ) :
    (atom j k m:ℂ) * twist χ d m =
      (if m.Coprime d then RoughFactors.factor (entryKind j k) m else 0) * χ m := by
  unfold atom twist entryKind
  split_ifs <;> simp [RoughFactors.factor]

variable [NeZero q]

theorem norm_entry (hx : 1 < x) (hlog : (10:ℝ)^24 ≤ log x)
    (hq : (q:ℝ) ≤ x^(1/256000000:ℝ)) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hd : 1 ≤ d) {z : ℝ} (hl : x^(1/128:ℝ) ≤ z) (hu : z ≤ x)
    (j k : ℕ) {L U : ℕ} (hL : z ≤ L) (hU : (U:ℝ) ≤ 2*z) :
    ‖∑ m ∈ Icc L U, (atom j k m:ℂ) * twist χ d m‖ ≤
      (saving x * (d.divisors.card:ℝ)^2) * z := by
  obtain ⟨hz,hm⟩ := slot_inputs hx hlog hq hl
  by_cases he : L ≤ U
  · simp_rw [entry_eq]
    exact (raw_factor_interval_coprime_bound χ hχ (entryKind j k) hz hm he hL hU
      (le_refl (exp 2)) hd).trans (slot_price hx hl hu d)
  rw [Icc_eq_empty_of_lt (lt_of_not_ge he),sum_empty,norm_zero]
  have := saving_pos hx
  have := (exp_pos _).trans_le hz
  positivity

/-- The same character occurs on both factors. Only one interval per
complementary product is used. No lower bound on the interval length is needed. -/
theorem norm_twisted (hx : 1 < x) (hlog : (10:ℝ)^24 ≤ log x)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x Y j) (hII : TypeII x j b)
    (hq : (q:ℝ) ≤ x^(1/256000000:ℝ)) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hd : 1 ≤ d) (L U : ℕ) :
    ‖∑ n ∈ Icc L U, (coeff x j b n:ℂ) * twist χ d n‖ ≤
      (N x j b:ℝ) * (d.divisors.card:ℝ)^2 * exp (-((log x)^(0.15:ℝ))) := by
  obtain ⟨i,hi,hT,hN,_⟩ := slot hII
  have hTX : (T x j b i:ℝ) ≤ x :=
    (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (posH x j b i)).trans_eq hN)).trans
      (lower_le hx.le hj hj4 hb)
  let W := (saving x * (d.divisors.card:ℝ)^2) * (T x j b i:ℝ)
  have wp : 0 ≤ W := by
    have := saving_pos hx
    unfold W
    positivity
  have row (a : ℕ) :
      ‖∑ m ∈ Icc (rowLo x j b i L a) (rowHi x j b i U a),
        (atom j i.val m:ℂ) * twist χ d (a*m)‖ ≤ W := by
    have eq : (∑ m ∈ Icc (rowLo x j b i L a) (rowHi x j b i U a),
        (atom j i.val m:ℂ) * twist χ d (a*m)) =
        twist χ d a * ∑ m ∈ Icc (rowLo x j b i L a) (rowHi x j b i U a),
          (atom j i.val m:ℂ) * twist χ d m := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [twist_mul]
      ring
    rw [eq,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (twist_norm χ d a)).trans
    obtain ⟨l,u⟩ := rowSize x j b i L U a
    exact norm_entry hx hlog hq χ hχ hd hT.le hTX j i.val (by exact_mod_cast l)
      (by exact_mod_cast u.le)
  rw [hyperbola hj hi L U (twist χ d)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ side b (tail x j b i), |rest x j b i a| * W := by
      refine sum_le_sum fun a _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (row a) (abs_nonneg _)
    _ ≤ (loss x * H x j b i) * W := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (restMass hx.le hj hj4 hb hi) wp
    _ = ((H x j b i * T x j b i:ℕ):ℝ) * (d.divisors.card:ℝ)^2 *
          (loss x * saving x) := by
      rw [Nat.cast_mul]
      unfold W
      ring
    _ ≤ _ := by
      rw [hN]
      exact mul_le_mul_of_nonneg_left (price hx hlog) (by positivity)

/-- A coprimality test for any positive d. The size condition applies to the
actual modulus of the nonprincipal character. -/
theorem norm_signed (hx : 1 < x) (hlog : (10:ℝ)^24 ≤ log x)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x Y j) (hII : TypeII x j b)
    (hq : (q:ℝ) ≤ exp (2*(log x)^(0.1:ℝ))) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hd : 1 ≤ d) (L U : ℕ) :
    ‖∑ n ∈ Icc L U, (if n.Coprime d then (coeff x j b n:ℂ) else 0) * χ n‖ ≤
      (N x j b:ℝ) * (d.divisors.card:ℝ)^2 * exp (-((log x)^(0.15:ℝ))) := by
  simpa only [twist,mul_ite,ite_mul,mul_zero,zero_mul] using
    norm_twisted hx hlog hj hj4 hb hII (small_modulus hx hlog hq) χ hχ hd L U

theorem norm_plain (hx : 1 < x) (hlog : (10:ℝ)^24 ≤ log x)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x Y j) (hII : TypeII x j b)
    (hq : (q:ℝ) ≤ exp (2*(log x)^(0.1:ℝ))) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (L U : ℕ) :
    ‖∑ n ∈ Icc L U, (coeff x j b n:ℂ) * χ n‖ ≤
      (N x j b:ℝ) * exp (-((log x)^(0.15:ℝ))) := by
  simpa using norm_signed hx hlog hj hj4 hb hII hq χ hχ (d := 1) le_rfl L U

#print axioms slot_price
#print axioms slot_inputs
#print axioms small_modulus
#print axioms price
#print axioms norm_entry
#print axioms norm_twisted
#print axioms norm_signed
#print axioms norm_plain
end Gap287.G41.HB.WindowII
end
