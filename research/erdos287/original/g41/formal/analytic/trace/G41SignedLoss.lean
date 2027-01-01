import G41SignedCost
import Erdos287.ClassicalDI.Threshold.IntervalConstants
import Erdos287.ClassicalDI.CorrectedBound.Numerical
import G41Divisors

noncomputable section G41DetectLarge

/-! Use the actual double-exponential onset to pay the numerical
constants of the classical mean theorem and both Poisson summations. -/
namespace Gap287.G41.Invoice
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open IntervalMean Real
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] DICutoff.order averageExponent initialExponent

def eta : ℝ := 1/10^14
def small (X : ℝ) := X^eta

structure Scale (k : ℕ) (X : ℝ) : Prop where
  kp : 10^60 ≤ k
  start : (2:ℝ)^(2^(3*k^2) : ℕ) ≤ X

namespace Scale
variable {k : ℕ} {X : ℝ}

theorem x (t : Scale k X) : 1 ≤ X := (one_le_pow₀ (by norm_num)).trans t.start
theorem pos (t : Scale k X) : 0 < X := zero_lt_one.trans_le t.x
theorem low (t : Scale k X) : 1 ≤ small X :=
  Real.one_le_rpow t.x (by norm_num [eta])
theorem sp (t : Scale k X) : 0 < small X := zero_lt_one.trans_le t.low

theorem offset (t : Scale k X) : averageExponent + 300 ≤ 3*k^2 := by
  have a := t.kp
  have b : k ≤ k^2 := Nat.le_self_pow (by decide) k
  unfold averageExponent
  omega

theorem large (t : Scale k X) :
    2^(averageExponent+300) * Real.log 2 ≤ Real.log X := by
  have y : (2:ℝ)^(averageExponent+300) ≤ (2:ℝ)^(3*k^2) :=
    pow_le_pow_right₀ (by norm_num) t.offset
  have g := Real.log_le_log (pow_pos (by norm_num) _) t.start
  rw [Real.log_pow] at g
  push_cast at g
  exact (mul_le_mul_of_nonneg_right y (Real.log_nonneg (by norm_num))).trans g

theorem huge (t : Scale k X) : 10^80 ≤ Real.log X := by
  have b : (2:ℝ)^300 ≤ (2:ℝ)^(averageExponent+300) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  apply le_trans _ t.large
  exact (show (10:ℝ)^80 ≤ 2^300 * 0.6 by rw [show (300:ℕ) = 100*3 by rfl,pow_mul]; norm_num).trans
    (mul_le_mul b (by linarith only [Real.log_two_gt_d9]) (by norm_num) (by positivity))

theorem log_small (t : Scale k X) : Real.log (small X) = eta * Real.log X :=
  Real.log_rpow t.pos _

theorem exponential (t : Scale k X) : Real.exp (10^60) ≤ small X := by
  apply (Real.le_log_iff_exp_le t.sp).mp
  rw [t.log_small,eta]
  linarith only [t.huge]

theorem huge_small (t : Scale k X) : 10^60 ≤ small X :=
  le_trans (by linarith only [Real.add_one_le_exp ((10:ℝ)^60)]) t.exponential

theorem logCost (t : Scale k X) : 100*(1+Real.log X) ≤ small X := by
  let a : ℝ := Real.log X / (2*10^14)
  have e : Real.exp a * Real.exp a = small X := by
    rw [← Real.exp_add]
    have p : a + a = eta * Real.log X := by unfold a eta;ring
    rw [p,← t.log_small,Real.exp_log t.sp]
  have i := t.huge
  have d : 0 ≤ a := by dsimp [a];linarith
  have p := Real.add_one_le_exp a
  rw [← e]
  apply le_trans _ (mul_le_mul p p (by positivity) (Real.exp_pos _).le)
  have h := mul_le_mul_of_nonneg_right i (Real.log_nonneg t.x)
  dsimp [a]
  nlinarith only [i,h]

theorem average (t : Scale k X) : averageConstant ≤ small X := by
  apply (Real.log_le_log_iff averageConstant_pos t.sp).mp
  rw [Threshold.log_averageConstant,t.log_small]
  apply le_trans _ (mul_le_mul_of_nonneg_left t.large (show 0 ≤ eta by norm_num [eta]))
  rw [pow_add, show (300:ℕ) = 100*3 by rfl,pow_mul]
  have y := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) averageExponent)
    (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  unfold eta
  norm_num
  linarith only [y]

theorem initial (t : Scale k X) : initialConstant ≤ small X := by
  apply Threshold.initialConstant_lt_majorant.le.trans
  apply le_trans _ t.average
  unfold averageConstant initialConstantMajorant
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (pow_le_pow_right₀ (by norm_num) (by norm_num [initialExponent,averageExponent]))

theorem tiny (t : Scale k X) {U : ℝ} (u : U ≤ 10^60) : Real.exp U ≤ small X :=
  (Real.exp_le_exp.mpr u).trans t.exponential

theorem nat_constant (t : Scale k X) :
    100000 * (16 * ((DICutoff.order : ℝ) + 1)) ^ DICutoff.order ≤ small X := by
  have e : (DICutoff.order:ℝ) = 10^20 := by
    unfold DICutoff.order
    norm_num
  have u : 16*((DICutoff.order:ℝ)+1) ≤ Real.exp (10^24) := by
    rw [e]
    linarith only [Real.add_one_le_exp ((10:ℝ)^24)]
  have w : (100000:ℝ) ≤ Real.exp 100000 := by linarith only [Real.add_one_le_exp 100000]
  apply (mul_le_mul w (pow_le_pow_left₀ (by positivity) u DICutoff.order) (by positivity)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,e]
  exact t.tiny (by norm_num)

theorem divisor (t : Scale k X) {n : ℕ} (h : (n:ℝ) ≤ X^8) :
    (n.divisors.card:ℝ) ≤ small X := by
  have kp : 8 ≤ 10*k := by have := t.kp;omega
  have j := Divisors.fourier (n:=n) t.kp t.start (show (1:ℝ) ≤ 1 from le_rfl)
    (by simpa using h.trans (pow_le_pow_right₀ t.x kp))
  rw [Real.one_rpow,mul_one] at j
  exact j.trans (Real.rpow_le_rpow_of_exponent_le t.x (by norm_num [eta]))

theorem normal (t : Scale k X) : small X ≤ X :=
  Real.rpow_le_self_of_one_le t.x (by norm_num [eta])

theorem raised (t : Scale k X) {p : ℝ} (hp : 0 ≤ p) (q : p ≤ X^8) (a : ℝ)
    (h : 0 ≤ a) (e : 8*a ≤ eta) :
    p^a ≤ small X := by
  apply (Real.rpow_le_rpow hp q h).trans
  rw [← Real.rpow_natCast_mul t.pos.le]
  exact Real.rpow_le_rpow_of_exponent_le t.x (by simpa using e)

theorem little_log (t : Scale k X) {p : ℝ} (hp : 0 < p) (q : p ≤ X^8) :
    1+Real.log p ≤ small X := by
  have a := Real.log_le_log hp q
  rw [Real.log_pow] at a
  push_cast at a
  linarith only [t.logCost,t.huge,a]

theorem pow80 (t : Scale k X) : 10^60 ≤ X :=
  t.huge_small.trans t.normal

end Scale

end Gap287.G41.Invoice
end G41DetectLarge

noncomputable section G41DetectCommon

/-! A single budget for the low and high first windows at all the
admissible levels. The auxiliary exponent is 10^(-14). -/
namespace Gap287.G41.Invoice
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open IntervalMean Real PairPrimeMoment DIMellin ClassicalTransfer Gap287.Signed
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] DICutoff.order averageExponent initialExponent

def common (X : ℝ) := small X ^ 128

namespace Scale
variable {k : ℕ} {X U V C D Q R : ℝ} (t : Scale k X)
    (r : Ranges eta X U V D C Q)

theorem powered (s : Scale k X) {n : ℕ} (p : n ≤ 128) :
    small X^n ≤ common X := pow_le_pow_right₀ s.low p

theorem weak (s : Scale k X) : small X ≤ common X := le_self_pow₀ s.low (by decide)

theorem up (s : Scale k X) {a : ℝ} (h : a ≤ 10^60) : a ≤ small X :=
  h.trans s.huge_small

theorem long (s : Scale k X) {a : ℝ} (h : a ≤ 10^60) : a ≤ X :=
  h.trans s.pow80

theorem av (s : Scale k X) : averagedMassConstant ≤ small X^3 := by
  have c := averageConstant_pos
  have i := s.low
  have u : 2 ≤ small X := s.up (by norm_num)
  have q : 1+averageConstant ≤ small X^2 := by
    rw [sq]
    nlinarith only [i,u,s.average]
  exact averagedMassConstant_le_exp.trans
    ((mul_le_mul (s.tiny (by norm_num)) q (by positivity : 0 ≤ 1+averageConstant) s.sp.le).trans_eq (by ring))

include r in
theorem dimension : 1 ≤ U*V ∧ U*V ≤ X^2 := by
  have u := zero_lt_one.trans r.u
  have v := zero_lt_one.trans_le r.v
  have u₁ := r.ux
  have v₁ := r.vx
  exact ⟨one_le_mul_of_one_le_of_one_le r.u.le r.v,by rw [sq];exact mul_le_mul u₁ v₁ v.le (u.le.trans u₁)⟩

include t r in
theorem frequency : 1 ≤ topWindow eta X V C D ∧ topWindow eta X V C D ≤ X^4 := by
  have d := r.d
  have v := zero_lt_one.trans_le r.v
  have c := zero_lt_one.trans_le r.c
  have i := t.x
  have w : max 1 (V*C/D) ≤ X^2 := by
    apply max_le (one_le_pow₀ i)
    apply (div_le_self (by positivity) d).trans
    rw [sq]
    exact mul_le_mul r.vx r.cx c.le t.pos.le
  change 1 ≤ 30 * small X * _ ∧ 30 * small X * _ ≤ X^4
  refine ⟨one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) t.low) (le_max_left ..),?_⟩
  exact (mul_le_mul (mul_le_mul (t.long (by norm_num)) t.normal t.sp.le t.pos.le) w
    (by positivity) (by positivity)).trans_eq (by ring)

include t r in
theorem combined :
    8*(U*V)*max (topWindow eta X V C D) ((U*V)^2) ≤ X^8 := by
  have vv := dimension r
  have ve := zero_le_one.trans vv.1
  have w := t.frequency r
  have a : max (topWindow eta X V C D) ((U*V)^2) ≤ X^4 :=
    max_le w.2 ((pow_le_pow_left₀ ve vv.2 2).trans_eq (by ring))
  have u := t.pos
  calc
    _ ≤ X^2*X^2*X^4 :=
      mul_le_mul (mul_le_mul ((t.long (by norm_num)).trans (le_self_pow₀ t.x (by decide)))
        vv.2 ve (by positivity)) a (by positivity) (by positivity)
    _ = _ := by ring

include t r in
theorem spread (c : C ≤ small X * U * D) :
    1+topWindow eta X V C D / (U*V) ≤ common X := by
  have l := zero_lt_one.trans_le (dimension r).1
  have u := zero_lt_one.trans r.u
  have v := zero_lt_one.trans_le r.v
  have dp := zero_lt_one.trans_le r.d
  have i := t.low
  have w : max 1 (V*C/D) ≤ small X*(U*V) := by
    refine max_le (one_le_mul_of_one_le_of_one_le t.low (dimension r).1)
      ((div_le_iff₀ dp).mpr ?_)
    exact (mul_le_mul_of_nonneg_left c v.le).trans_eq (by ring)
  have z : topWindow eta X V C D/(U*V) ≤ 30*small X^2 := by
    apply (div_le_iff₀ l).mpr
    exact (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 30*small X)).trans_eq (by ring)
  have a := mul_le_mul_of_nonneg_right (t.up (show (31:ℝ) ≤ 10^60 by norm_num)) (sq_nonneg (small X))
  apply le_trans _ (t.powered (by decide : 3 ≤ 128))
  linarith only [a,z,one_le_pow₀ i (n:=2)]

include t r in
theorem base (c : C ≤ small X * U * D) :
    Base (common X) (U*V) (topWindow eta X V C D) (small X) := by
  have b := t.sp
  have i := t.low
  have u := zero_lt_one.trans r.u
  have v₁ := zero_lt_one.trans_le r.v
  have x : (U*V)^(5*d) ≤ small X := by
    apply (Real.rpow_le_rpow (by positivity) (dimension r).2 (show 0 ≤ 5*d by norm_num [d])).trans
    rw [← Real.rpow_natCast_mul t.pos.le]
    exact Real.rpow_le_rpow_of_exponent_le t.x (by norm_num [d,eta])
  have y := t.raised (by positivity) (t.combined r) epsilon epsilon_pos.le
    (by norm_num [eta,epsilon,d])
  refine ⟨(t.up (by norm_num)).trans t.weak,(dimension r).1,(t.frequency r).1,t.low,
    t.spread r c,?_,?_,?_⟩
  · apply le_trans _ (t.powered (by decide : 5 ≤ 128))
    exact (mul_le_mul (mul_le_mul_of_nonneg_right t.av b.le) x (by positivity)
      (by positivity)).trans_eq (by ring)
  · apply le_trans _ (t.powered (by decide : 4 ≤ 128))
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (t.up (by norm_num)) b.le)
      (mul_le_mul t.initial y (by positivity) b.le)
      (mul_nonneg initialConstant_pos.le (by positivity)) (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul (t.up (by norm_num)) (t.tiny (by norm_num)) (by positivity) b.le).trans
      (by rw [← sq];exact t.powered (by decide))

include t r in
theorem levelDiv (l : ℕ+) (_lo : U*V ≤ (l:ℝ)) (hi : (l:ℝ) ≤ 4*(U*V)) :
    ((l:ℕ).divisors.card:ℝ) ≤ small X := by
  have z := t.pos
  apply t.divisor
  apply hi.trans
  have l₁ := zero_le_one.trans (dimension r).1
  apply (mul_le_mul (t.long (by norm_num)) (dimension r).2 l₁ z.le).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ t.x (by decide)

end Scale

end Gap287.G41.Invoice
end G41DetectCommon

noncomputable section G41DetectNumerical

/-! Numerical allowances for the completion and signed error terms.
The proof only needs the indicated height at the largest window. -/
namespace Gap287.G41.Invoice
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open IntervalMean Real PairPrimeMoment DIMellin ClassicalTransfer Gap287.Signed
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] DICutoff.order averageExponent initialExponent

namespace Scale
variable {k : ℕ} {X U V C D Q R E H : ℝ} (t : Scale k X)
    (r : Ranges eta X U V D C Q)

include t r in
theorem limits : Limits (common X) eta X U V C D Q := by
  have x := t.pos
  have u := zero_lt_one.trans r.u
  have v := zero_lt_one.trans_le r.v
  have c := zero_lt_one.trans_le r.c
  have q := zero_lt_one.trans_le r.t
  have e : 6 ≤ eta * (DICutoff.order : ℝ) := by
    unfold DICutoff.order eta
    norm_num
  have f (A z : ℝ) (a : A ≤ 10^60) (j : 0 < A) (h : 0 < z) (y : z ≤ X) :
      1+Real.log (A*z) ≤ common X :=
    (t.little_log (by positivity) ((mul_le_mul (t.long a) y h.le x.le).trans
      (by rw [← sq];exact pow_le_pow_right₀ t.x (by decide)))).trans t.weak
  refine ⟨t.nat_constant.trans t.weak,e,(t.tiny (by norm_num)).trans t.weak,
    f 2 Q (by norm_num) (by norm_num) q r.tx,f 4 V (by norm_num) (by norm_num) v r.vx,?_,?_⟩
  · have a : 1 ≤ 2*Real.pi*Real.sqrt (1*Q) :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
        (Real.one_le_sqrt.mpr (by simpa using r.t))
    have h : 2 * Gap287.Signed.height U V C 1 Q ≤ X^8 := by
      have y := ((Real.sqrt_le_iff).mpr ⟨u.le,le_self_pow₀ r.u.le (by decide : 2 ≠ 0)⟩).trans r.ux
      unfold Gap287.Signed.height
      apply (mul_le_mul_of_nonneg_left (div_le_self (by positivity) a)
        (by norm_num : (0:ℝ) ≤ 2)).trans
      have j := t.long (by norm_num : (2:ℝ) ≤ 10^60)
      have vx := r.vx
      have cx := r.cx
      calc
        _ ≤ X*(X*X*X) := by gcongr
        _ = X^4 := by ring
        _ ≤ _ := pow_le_pow_right₀ t.x (by decide)
    have i : 0 < 2*Gap287.Signed.height U V C 1 Q := by unfold Gap287.Signed.height;positivity
    have l := t.little_log i h
    rw [← mul_assoc]
    apply le_trans _ (t.powered (by decide : 3 ≤ 128))
    have w := mul_le_mul (t.up (show (2:ℝ) ≤ 10^60 by norm_num))
      (t.tiny (show (200:ℝ) ≤ 10^60 by norm_num)) (Real.exp_pos _).le t.sp.le
    apply (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*Real.exp 200)).trans
    exact (mul_le_mul_of_nonneg_right w t.sp.le).trans_eq (by ring)
  · have y : completionHeight eta X V C D ≤ X^4 := by
      apply le_trans _ (t.frequency r).2
      unfold completionHeight topWindow
      gcongr
      norm_num
    have i : 0 < completionHeight eta X V C D :=
      lt_of_lt_of_le (by norm_num) (completionHeight_ge_two r.cap r.eps)
    have u := Real.log_le_log i y
    rw [Real.log_pow] at u
    push_cast at u
    apply le_trans _ t.weak
    linarith only [u,t.huge,t.logCost]

include t r in
theorem traces (rp : 1 ≤ R) (rx : R ≤ X^3) :
    traceFactor (U*V/Q*R) ≤ common X := by
  have y := t.pos
  have u := zero_lt_one.trans r.u
  have v := zero_lt_one.trans_le r.v
  have q := zero_lt_one.trans_le r.t
  have p := zero_lt_one.trans_le rp
  have a : 2*(U*V/Q*R) ≤ X^8 := by
    have l := (div_le_self (by positivity : 0 ≤ U*V) r.t).trans (dimension r).2
    have b := t.long (show (2:ℝ) ≤ 10^60 by norm_num)
    calc
      _ ≤ X*(X^2*X^3) := by gcongr
      _ = X^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ t.x (by decide)
  have h := t.little_log (by positivity) a
  have sp := t.sp
  have i := t.tiny (show (301000:ℝ) ≤ 10^60 by norm_num)
  have j := t.tiny (show (301200:ℝ) ≤ 10^60 by norm_num)
  have o := t.up (show (16:ℝ) ≤ 10^60 by norm_num)
  have z := t.up (show (10000000000000:ℝ) ≤ 10^60 by norm_num)
  have e := t.up (show (2:ℝ) ≤ 10^60 by norm_num)
  unfold traceFactor
  calc
    _ ≤ small X + 16*(2*Real.exp 301200*small X*10000000000000) := by gcongr
    _ ≤ small X + small X*(small X*small X*small X*small X) := by gcongr
    _ ≤ small X^6 := by
      have w := mul_le_mul_of_nonneg_right e (pow_nonneg sp.le 5)
      linarith only [w,le_self_pow₀ t.low (by decide : 5 ≠ 0)]
    _ ≤ _ := t.powered (by decide)

include t r in
theorem tail (rp : 1 ≤ R) (rx : R ≤ X^3) (q : Q ≤ U*V)
    (e : 0 ≤ E) (h : 0 ≤ H) (w : H ≤ common X*E) :
    Tail (common X) (U*V) Q R E H :=
  ⟨zero_lt_one.trans_le r.t,q,rp,e,h,w,t.traces r rp rx⟩

end Scale

end Gap287.G41.Invoice
end G41DetectNumerical
