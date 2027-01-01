import G41DivisorUnits
import G41Fourier
import G41Divisors
import G41DivisorGeometry
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section G41LiftGeometry

/-! The exact geometric denominators and the three payments of
G41TraceSum, with the joint multiplicity and new gain threshold.
The frequency guard is allowed to grow with the shell. -/
namespace Gap287.G41.Lift
open Finset Trace TraceSum
set_option maxHeartbeats 2700000

variable {B Q D F A J R G X Y τ θ Δ α : ℕ} {S : Finset Index} {u : Blocks}

/-- Complex weights may vary arbitrarily over all admissible entries. -/
theorem combined (h : Joint S u B Q D F A G X Y τ Δ α)
    (s : Second S u Δ α) (cap : DivCap S u θ)
    (bp : 0 < B) (qp : 0 < Q) (dp : 0 < D) (fp : 0 < F)
    (xp : 1 ≤ X) (yp : 1 ≤ Y) (ap : 0 < A) (δp : 0 < Δ)
    {V : ℝ} {w : Index → ℕ → Entry → ℂ} (vp : 0 ≤ V)
    (wt : ∀ i ∈ S, ∀ q ∈ u.qset i, ∀ e ∈ u.reps i q, ‖w i q e‖ ≤ V) :
    ‖trace u S w‖ ≤ 512 * V * F^2 * α * G * θ^2 * tab A X Y τ / ((A:ℝ)^2 * Δ^2) := by
  let K := (Δ*Q*D^2)^2 * (A^2*(Δ*B))
  have pk : 0 < K := by unfold K;positivity
  let v := V * G / K
  have h1 : ‖trace u S w‖ ≤ ∑ i ∈ S, ∑ q ∈ u.qset i, ∑ _ ∈ u.reps i q, v := by
    apply oneSum
    intro i hi
    apply oneSum
    intro q hq
    apply oneSum
    intro e he
    exact payOne (wt i hi q hq e he) (jointPay h hi hq he) pk
  have vz : 0 ≤ v := by unfold v;positivity
  have h2 : ‖trace u S w‖ ≤ (amount u S : ℝ) * v := by
    simpa only [amount,Nat.cast_sum,Finset.sum_mul,sum_const,nsmul_eq_mul] using h1
  apply le_trans h2
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (Lift.total h s cap bp qp dp fp xp yp)) vz)
  apply le_of_eq
  unfold v K
  push_cast
  field_simp

/-- Split the payment into the two-exact, one-exact and nonexact
products. The latter retains the full fourth power of D. -/
theorem three (a f j r q d b x t δ z : ℝ)
    (ap : 0 < a) (jp : 0 < j) (rp : 1 ≤ r) (xp : 0 ≤ x)
    (tp : 0 ≤ t) (δp : 0 < δ) (bp : 0 ≤ b)
    (zx : x*j ≤ z*a) :
    f^2 * (j^4 / r^2) *
      (16*t^2*a^2 + 72*t^2*a*x^2 + 54*t^3*((2*δ*b)*(8*δ*q*d^2)^2*x^2*r^2)*x^2) /
      (a^2*δ^2) ≤
    (16*t^2*f^2*j^4 + 72*t^2*f^2*a*z^2*j^2) / δ^2 +
      6912*t^3*f^2*δ*b*q^2*d^4*z^4*a^2 := by
  have xj : (x*j)^2 ≤ (z*a)^2 := by gcongr
  have xj4 : (x*j)^4 ≤ (z*a)^4 := by gcongr
  have rr : 1 ≤ r^2 := one_le_pow₀ rp
  have rp' : 0 < r := by linarith
  have h1 : 16*t^2*f^2*j^4*a^2 * 1 ≤ 16*t^2*f^2*j^4*a^2 * r^2 := by gcongr
  have h2 : 72*t^2*f^2*a*j^2 * (x*j)^2 * 1 ≤ 72*t^2*f^2*a*j^2 * (z*a)^2 * r^2 := by gcongr
  have h3 := mul_le_mul_of_nonneg_left xj4
    (show 0 ≤ 6912*t^3*f^2*δ^3*b*q^2*d^4*r^2 by positivity)
  field_simp
  linear_combination h1+h2+h3

/-- Pay with the new gain and the two weaker size hypotheses. -/
theorem boost (a f j q d b t δ z c : ℝ)
    (ap : 0 < a) (jp : 0 < j) (fp : 0 < f) (tp : 1 ≤ t)
    (δp : 1 ≤ δ) (zp : 1 ≤ z) (cp : 1 ≤ c)
    (first : f ≤ a) (mixed : f*j^2 ≤ a^2) (gain : f*b*q^2*d^4 ≤ c*j^2) :
    (16*t^2*f^2*j^4 + 72*t^2*f^2*a*z^2*j^2) / δ^2 +
      6912*t^3*f^2*δ*b*q^2*d^4*z^4*a^2 ≤
      7000*t^3*δ*c*z^4*f*a^2*j^2 := by
  have tm : 0 < t := by linarith
  have dm : 0 < δ := by linarith
  have zm : 0 < z := by linarith
  have tc : 1 ≤ t*δ*c := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le tp δp) cp
  have h1 : 16*t^2*f*j^2 * (f*j^2) * 1 ≤
      16*t^2*f*j^2 * a^2 * (t*δ*c*z^4) := by
    apply mul_le_mul _ (one_le_mul_of_one_le_of_one_le tc (one_le_pow₀ zp)) (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left mixed (by positivity)
  have h2 : 72*t^2*f*a*j^2*z^2 * f * 1 ≤
      72*t^2*f*a*j^2*z^2 * a * (t*δ*c*z^2) := by
    apply mul_le_mul _ (one_le_mul_of_one_le_of_one_le tc (one_le_pow₀ zp)) (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left first (by positivity)
  have h3 := mul_le_mul_of_nonneg_left gain
    (show 0 ≤ 6912*t^3*f*δ*z^4*a^2 by positivity)
  apply le_trans (add_le_add_left
    (div_le_self (by positivity) (one_le_pow₀ δp)) _)
  linear_combination h1+h2+h3

/-- One dyadic block of the reduced determinant trace. The full window
costs 512 * 7000 before any separate charge for multiple sign choices. -/
theorem weighted (h : Joint S u B Q D F A G X (ceiling B Q D Δ X R) τ Δ α)
    (s : Second S u Δ α) (cap : DivCap S u θ)
    (bp : 0 < B) (qp : 0 < Q) (dp : 0 < D) (fp : 0 < F)
    (xp : 1 ≤ X) (rp : 1 ≤ R) (ap : 0 < A) (δp : 0 < Δ)
    (jp : 0 < J) (tp : 1 ≤ τ)
    {C Z V : ℝ} {w : Index → ℕ → Entry → ℂ} (vp : 0 ≤ V) (cp : 1 ≤ C) (zp : 1 ≤ Z)
    (wt : ∀ i ∈ S, ∀ q ∈ u.qset i, ∀ e ∈ u.reps i q,
      ‖w i q e‖ ≤ V * ((J:ℝ)^4 / (R:ℝ)^2))
    (width : (X:ℝ) * J ≤ Z * A)
    (first : F ≤ A) (mixed : F*J^2 ≤ A^2) (gain : (F:ℝ)*B*Q^2*D^4 ≤ C*J^2) :
    ‖trace u S w‖ ≤ 3584000 * V * α * G * θ^2 * τ^3 * Δ * C * Z^4 * F * A^2 * J^2 := by
  have yp : 1 ≤ ceiling B Q D Δ X R := by
    unfold ceiling
    change 0 < _
    positivity
  have z := Lift.combined h s cap bp qp dp fp xp yp ap δp (by positivity) wt
  have h1 := Lift.three (A:ℝ) F J R Q D B X τ Δ Z
    (by exact_mod_cast ap) (by exact_mod_cast jp) (by exact_mod_cast rp)
    (by positivity) (by positivity) (by positivity) (by positivity) width
  have h2 := Lift.boost (A:ℝ) F J Q D B τ Δ Z C
    (by exact_mod_cast ap) (by exact_mod_cast jp) (by exact_mod_cast fp)
    (by exact_mod_cast tp) (by exact_mod_cast (show 1 ≤ Δ from δp))
    zp cp (by exact_mod_cast first) (by exact_mod_cast mixed) gain
  have p := mul_le_mul_of_nonneg_left (h1.trans h2)
    (show (0:ℝ) ≤ 512*V*α*G*θ^2 by positivity)
  apply le_trans z
  unfold tab ceiling
  push_cast
  convert p using 1 <;> ring

end Gap287.G41.Lift
end G41LiftGeometry

noncomputable section G41LiftColumn

/-! Sum the joint-lift payments over unbounded Fourier shells. The form
of a shell follows G41Column, with weaker length and gain conditions.
Only three of the five divisor factors grow with the shell radius. -/
namespace Gap287.G41.Lift
open TraceSum Gap287.G41.Fourier
set_option maxHeartbeats 3200000

structure Shape where
  B : ℕ
  Q : ℕ
  D : ℕ
  F : ℕ
  A : ℕ
  G : ℕ
  J : ℕ
  R : ℕ
  Δ : ℕ
  α : ℕ
  C : ℝ
  V : ℝ
  Z : ℝ
  T : ℝ
  bp : 0 < B
  qp : 0 < Q
  dp : 0 < D
  fp : 0 < F
  ap : 0 < A
  jp : 0 < J
  δp : 0 < Δ
  rp : 1 ≤ R
  vp : 0 ≤ V
  cp : 1 ≤ C
  zp : 1 ≤ Z
  tp : 0 ≤ T
  first : F ≤ A
  mixed : F*J^2 ≤ A^2
  gain : (F:ℝ)*B*Q^2*D^4 ≤ C*J^2

def price (s : Shape) : ℝ :=
  3584000 * s.V * s.α * s.G * s.T^5 * s.Δ * s.C * s.Z^4 * s.F * s.A^2 * s.J^2

def radius (L : ℝ) (j : ℕ) := L*2^j

structure Shell (s : Shape) (L : ℝ) (j : ℕ) where
  X : ℕ
  τ : ℕ
  θ : ℕ
  set : Finset Index
  boxes : Blocks
  w : Index → ℕ → Trace.Entry → ℂ
  xp : 1 ≤ X
  tp : 1 ≤ τ
  div : (τ:ℝ) ≤ s.T * radius L j ^ (1/32 : ℝ)
  low : 1 ≤ s.Z * radius L j
  width : (X:ℝ) * s.J ≤ s.Z * radius L j * s.A
  good : Joint set boxes s.B s.Q s.D s.F s.A s.G X (ceiling s.B s.Q s.D s.Δ X s.R) τ s.Δ s.α
  second : Second set boxes s.Δ s.α
  cap : DivCap set boxes θ
  fixedDiv : (θ:ℝ) ≤ s.T
  wt : ∀ i ∈ set, ∀ q ∈ boxes.qset i, ∀ e ∈ boxes.reps i q,
    ‖w i q e‖ ≤ s.V / (2^j : ℝ)^8 * ((s.J:ℝ)^4 / (s.R:ℝ)^2)

variable {s : Shape} {L : ℝ} {j : ℕ}

theorem one (d : Shell s L j) (hl : 1 ≤ L) :
    ‖trace d.boxes d.set d.w‖ ≤ price s *
    (((L*2^j) ^ (1/32 : ℝ))^4 * (L * 2^j)^4 / (2^j : ℝ)^8) := by
  have vp := s.vp
  have cp := s.cp
  have zp := s.zp
  have tp := s.tp
  have lp : 0 < L := by linarith
  apply le_trans (Lift.weighted d.good d.second d.cap s.bp s.qp s.dp s.fp d.xp s.rp s.ap s.δp s.jp d.tp
    (by positivity) s.cp d.low d.wt d.width s.first s.mixed s.gain)
  have t := d.div
  have h := d.fixedDiv
  have r : 1 ≤ radius L j := one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ (by norm_num))
  have pow : 1 ≤ radius L j ^ (1/32 : ℝ) := Real.one_le_rpow r (by norm_num)
  calc
    _ ≤ 3584000 * (s.V/(2^j:ℝ)^8) * s.α * s.G * s.T^2 * (s.T * radius L j ^ (1/32 : ℝ))^3 *
        s.Δ * s.C * (s.Z * radius L j)^4 * s.F * s.A^2 * s.J^2 := by
      have : 0 ≤ s.C := by linarith
      gcongr
    _ = price s * ((radius L j ^ (1/32 : ℝ))^3 * (radius L j)^4 / (2^j : ℝ)^8) := by
      unfold price radius
      ring
    _ ≤ _ := by
      have nn : 0 ≤ price s := by unfold price; positivity
      change _ ≤ price s * ((radius L j ^ (1/32 : ℝ))^4 * (radius L j)^4 / (2^j : ℝ)^8)
      gcongr
      norm_num

def geometric (d : ∀ j, Shell s L j) := ∑' j, trace (d j).boxes (d j).set (d j).w

theorem pricePos (s : Shape) : 0 ≤ price s := by
  have vp := s.vp
  have cp : 0 < s.C := zero_lt_one.trans_le s.cp
  have tp := s.tp
  unfold price
  positivity

theorem geometricBound (d : ∀ j, Shell s L j) (hl : 1 ≤ L) :
    Summable (fun j => trace (d j).boxes (d j).set (d j).w) ∧
    ∑' j, ‖trace (d j).boxes (d j).set (d j).w‖ ≤ 8/7 * price s * L^(33/8 : ℝ) ∧
    ‖geometric d‖ ≤ 8/7 * price s * L^(33/8 : ℝ) := by
  have h := series hl (pricePos s) (fun j => one (d j) hl)
  exact h

/-- Combine any finite collection of modulus windows. Their costs retain
the actual common divisor, Fourier cap, smooth test, height and level. -/
theorem allBlocks {ι : Type} {b : ι → Shape} (S : Finset ι)
    (d : ∀ i j, Shell (b i) L j) (hl : 1 ≤ L) :
    ‖∑ i ∈ S, geometric (d i)‖ ≤ 8/7 * (∑ i ∈ S, price (b i)) * L^(33/8 : ℝ) := by
  rw [Finset.mul_sum,Finset.sum_mul]
  exact oneSum (fun i _ => (geometricBound (d i) hl).2.2)

end Gap287.G41.Lift
end G41LiftColumn

noncomputable section G41ShiftKeys

/-! Exact partitions of the two-dimensional shift domain and finite
ranges for all the translates which can occur in one shell. -/
namespace Gap287.G41.Shift
open MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 2800000

def possible (x : ℝ) : Finset ℤ := Icc ⌈-x-1⌉ ⌊x+1⌋

def keys (p : Frame) (u : Row) (V : ℝ) (j : ℕ) : Finset Key :=
  let H := |base p u| + V * 2^j * |u.slope p|
  possible (p.y*H) ×ˢ possible (p.x*H)

def plane (p : Frame) (u v : Row) (J U V : ℝ) (j : ℕ) : Set (ℝ × ℝ) :=
  {z | At j (max (radius p u J U V z.1) (radius p v J U V z.2))}

def portion (p : Frame) (u v : Row) (J U V : ℝ) (j : ℕ) (a b : Key) : Set (ℝ × ℝ) :=
  {z | z ∈ plane p u v J U V j ∧ key p u z.1 = a ∧ key p v z.2 = b}

variable {p : Frame} {u v : Row} {J U V η ξ : ℝ} {j : ℕ} {a b : Key}
  {g h : Kernel J U V}

theorem possible_mem {x t : ℝ} (h : |t| ≤ x) : round t ∈ possible x := by
  have a := abs_sub_round t
  rw [abs_le] at h a
  rw [possible,mem_Icc,Int.ceil_le,Int.le_floor]
  constructor <;> linarith

theorem key_mem (hv : 0 < V) (h : radius p u J U V η ≤ 2^j) :
    key p u η ∈ keys p u V j := by
  have m := (div_le_iff₀ hv).mp (max_le_iff.mp h).2
  rw [mul_comm _ V] at m
  have y : |angle p u η| ≤ |base p u| + V * 2^j * |u.slope p| := by
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    gcongr
  simp only [keys,key,mem_product]
  constructor
  · apply possible_mem
    rw [left,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p.y:ℝ))]
    exact mul_le_mul_of_nonneg_left y (by positivity)
  · apply possible_mem
    rw [right,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p.x:ℝ))]
    exact mul_le_mul_of_nonneg_left y (by positivity)

theorem splitPoint (hv : 0 < V) :
    ∑ a ∈ keys p u V j, ∑ b ∈ keys p v V j, cell g h p u v j a b η ξ =
      (plane p u v J U V j).indicator
        (fun z => g.term p u z.1 * h.term p v z.2) (η,ξ) := by
  by_cases d : At j (max (radius p u J U V η) (radius p v J U V ξ))
  · have av := key_mem hv (max_le_iff.mp d.1.le).1
    have bv := key_mem hv (max_le_iff.mp d.1.le).2
    rw [sum_eq_single_of_mem _ av, sum_eq_single_of_mem _ bv]
    · simp [cell,plane,Set.indicator,d]
    · intro b _ e
      simp [cell,d,Ne.symm e]
    · intro a _ e
      simp [cell,d,Ne.symm e]
  · simp [cell,plane,Set.indicator,d]

theorem planes (p : Frame) (u v : Row) (J U V : ℝ) :
    (⋃ j : ℕ, plane p u v J U V j) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  exact Set.mem_iUnion.mpr (uniqueShell _).exists

theorem plane_disjoint (p : Frame) (u v : Row) (J U V : ℝ) :
    Pairwise fun j k => Disjoint (plane p u v J U V j) (plane p u v J U V k) := by
  intro j k ne
  apply Set.disjoint_left.mpr
  intro z hj hk
  exact ne ((uniqueShell (max (radius p u J U V z.1) (radius p v J U V z.2))).unique hj hk)

private theorem round_m : Measurable (fun t : ℝ => round t) := by
  simp only [round_eq]
  exact (measurable_id.add_const _).floor

private theorem depth_m (J U : ℝ) : Measurable (depth J U) := by
  have ir : Measurable (fun t : ℝ => (round t:ℝ)) :=
    (measurable_of_countable (fun z : ℤ => (z:ℝ))).comp round_m
  exact (measurable_const.mul (continuous_abs.measurable.comp (measurable_id.sub ir))).div_const _

private theorem left_c (p : Frame) (u : Row) : Continuous (left p u) := by
  unfold left angle
  fun_prop

private theorem right_c (p : Frame) (u : Row) : Continuous (right p u) := by
  unfold right angle
  fun_prop

theorem radius_m (p : Frame) (u : Row) (J U V : ℝ) : Measurable (radius p u J U V) :=
  (((depth_m J U).comp (left_c p u).measurable).max
    ((depth_m J U).comp (right_c p u).measurable)).max ((show Measurable (fun t : ℝ => |t|) from continuous_abs.measurable).div_const _)

theorem key_m (p : Frame) (u : Row) : Measurable (key p u) :=
  (round_m.comp (left_c p u).measurable).prodMk (round_m.comp (right_c p u).measurable)

theorem plane_m (p : Frame) (u v : Row) (J U V : ℝ) (j : ℕ) :
    MeasurableSet (plane p u v J U V j) := by
  let d (z : ℝ × ℝ) := max (radius p u J U V z.1) (radius p v J U V z.2)
  have m : Measurable d := ((radius_m p u J U V).comp measurable_fst).max
    ((radius_m p v J U V).comp measurable_snd)
  by_cases h : j = 0
  · simp only [plane,At,h,true_or,and_true]
    exact measurableSet_lt m measurable_const
  · simp only [plane,At,h,false_or]
    exact (measurableSet_lt m measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.mul m))

theorem portion_m (p : Frame) (u v : Row) (J U V : ℝ) (j : ℕ) (a b : Key) :
    MeasurableSet (portion p u v J U V j a b) := by
  exact (plane_m p u v J U V j).inter
    ((((key_m p u).comp measurable_fst) (measurableSet_singleton a)).inter
      (((key_m p v).comp measurable_snd) (measurableSet_singleton b)))

end Gap287.G41.Shift
end G41ShiftKeys

noncomputable section G41ShiftPartition

/-! Exact two-shift grouping. Fubini and the countable partition are
applied to actual integrable functions. The sets of integer translates
are finite separately on each shell. -/
namespace Gap287.G41.Shift
open MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 3600000

variable {p : Frame} {u v : Row} {J U V η ξ : ℝ} {j : ℕ} {a b : Key}
  {g h : Kernel J U V}

theorem Kernel.integrable (g : Kernel J U V) (p : Frame) (u : Row)
    (ha : Integrable g.a) : Integrable (g.term p u) := by
  let T := fun η : ℝ =>
    sum g.I g.g (if g.flip then -left p u η else left p u η) *
    sum g.K g.h (if g.flip then right p u η else -right p u η)
  have c : Continuous T := by
    unfold T sum e left right angle
    cases g.flip <;> simp <;> fun_prop
  apply ha.bdd_mul (c := g.M * J * (g.N * J)) c.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  unfold T
  rw [norm_mul]
  exact mul_le_mul (g.first.norm _) (g.second.norm _) (norm_nonneg _)
    ((norm_nonneg _).trans (g.first.norm 0))

def paired (g h : Kernel J U V) (p : Frame) (u v : Row) (z : ℝ × ℝ) :=
  g.term p u z.1 * h.term p v z.2

theorem paired_integrable (p : Frame) (u v : Row) (hg : Integrable g.a) (hh : Integrable h.a) :
    Integrable (paired g h p u v) (volume.prod volume) :=
  (g.integrable p u hg).mul_prod (h.integrable p v hh)

theorem cell_integrable (p : Frame) (u v : Row) (j : ℕ) (a b : Key)
    (hg : Integrable g.a) (hh : Integrable h.a) :
    Integrable (fun z : ℝ × ℝ => cell g h p u v j a b z.1 z.2) (volume.prod volume) := by
  have e : (fun z : ℝ × ℝ => cell g h p u v j a b z.1 z.2) =
      (portion p u v J U V j a b).indicator (paired g h p u v) := by
    funext z
    simp only [cell,portion,plane,Set.indicator,Set.mem_ofPred_eq,paired]
    split <;> rename_i h0 <;> simp [h0]
  rw [e]
  exact (paired_integrable p u v hg hh).indicator (portion_m ..)

theorem planeIntegral (p : Frame) (u v : Row) (j : ℕ) (hv : 0 < V)
    (hg : Integrable g.a) (hh : Integrable h.a) :
    ∫ z in plane p u v J U V j, paired g h p u v z ∂(volume.prod volume) =
      ∑ a ∈ keys p u V j, ∑ b ∈ keys p v V j, piece g h p u v j a b := by
  have e : (plane p u v J U V j).indicator (paired g h p u v) =
      fun z : ℝ × ℝ => ∑ a ∈ keys p u V j, ∑ b ∈ keys p v V j, cell g h p u v j a b z.1 z.2 := by
    funext z
    exact (splitPoint (η := z.1) (ξ := z.2) hv).symm
  rw [← integral_indicator (plane_m ..),e]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => cell_integrable p u v j a b hg hh)]
  apply sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => cell_integrable p u v j a b hg hh)]
  apply sum_congr rfl
  intro b _
  exact integral_prod _ (cell_integrable p u v j a b hg hh)

/-- No shell, integral translate or sign is dropped at a boundary. -/
theorem partition (p : Frame) (u v : Row) (hv : 0 < V)
    (hg : Integrable g.a) (hh : Integrable h.a) :
    HasSum (fun j : ℕ => ∑ a ∈ keys p u V j, ∑ b ∈ keys p v V j, piece g h p u v j a b)
      ((∫ η : ℝ, g.term p u η) * ∫ ξ : ℝ, h.term p v ξ) := by
  have hi := paired_integrable p u v hg hh
  have z := hasSum_integral_iUnion (plane_m p u v J U V) (plane_disjoint p u v J U V)
    (hi.integrableOn)
  rw [planes,setIntegral_univ] at z
  simp_rw [planeIntegral p u v _ hv hg hh] at z
  have eq : ∫ z, paired g h p u v z ∂(volume.prod volume) =
      (∫ η : ℝ, g.term p u η) * ∫ ξ : ℝ, h.term p v ξ :=
    integral_prod_mul (g.term p u) (h.term p v)
  rwa [eq] at z

end Gap287.G41.Shift
end G41ShiftPartition

noncomputable section G41ShiftPrice

/-! Offset and representative widths scale independently. Adapt the
three payments of G41LiftGeometry with an extra width variable. -/
namespace Gap287.G41.Shift
open Finset Trace TraceSum Gap287.G41.Lift
set_option maxHeartbeats 3100000

variable {B Q D F A J R G X Y τ θ Δ α : ℕ} {S : Finset Index} {u : Blocks}

theorem three (a f j r q d b x y t δ z w : ℝ)
    (ap : 0 < a) (jp : 0 < j) (rp : 1 ≤ r) (xp : 0 ≤ x) (yp : 0 ≤ y)
    (tp : 0 ≤ t) (δp : 0 < δ) (bp : 0 ≤ b)
    (zx : x*j ≤ z*a) (wy : y*j ≤ w*a) :
    f^2 * (j^4 / r^2) *
      (16*t^2*a^2 + 72*t^2*a*x^2 + 54*t^3*((2*δ*b)*(8*δ*q*d^2)^2*y^2*r^2)*x^2) /
      (a^2*δ^2) ≤
    (16*t^2*f^2*j^4 + 72*t^2*f^2*a*z^2*j^2) / δ^2 +
      6912*t^3*f^2*δ*b*q^2*d^4*z^2*w^2*a^2 := by
  have xj : (x*j)^2 ≤ (z*a)^2 := by gcongr
  have yj : (y*j)^2 ≤ (w*a)^2 := by gcongr
  have xj4 := mul_le_mul xj yj (by positivity) (by positivity)
  have rr : 1 ≤ r^2 := one_le_pow₀ rp
  have rp' : 0 < r := by linarith
  have h1 : 16*t^2*f^2*j^4*a^2 * 1 ≤ 16*t^2*f^2*j^4*a^2 * r^2 := by gcongr
  have h2 : 72*t^2*f^2*a*j^2 * (x*j)^2 * 1 ≤ 72*t^2*f^2*a*j^2 * (z*a)^2 * r^2 := by gcongr
  have h3 := mul_le_mul_of_nonneg_left xj4
    (show 0 ≤ 6912*t^3*f^2*δ^3*b*q^2*d^4*r^2 by positivity)
  field_simp
  linear_combination h1+h2+h3

theorem boost (a f j q d b t δ z w c : ℝ)
    (ap : 0 < a) (jp : 0 < j) (fp : 0 < f) (tp : 1 ≤ t)
    (δp : 1 ≤ δ) (zp : 1 ≤ z) (wp : 1 ≤ w) (cp : 1 ≤ c)
    (first : f ≤ a) (mixed : f*j^2 ≤ a^2) (gain : f*b*q^2*d^4 ≤ c*j^2) :
    (16*t^2*f^2*j^4 + 72*t^2*f^2*a*z^2*j^2) / δ^2 +
      6912*t^3*f^2*δ*b*q^2*d^4*z^2*w^2*a^2 ≤
      7000*t^3*δ*c*z^2*w^2*f*a^2*j^2 := by
  have tm : 0 < t := by linarith
  have dm : 0 < δ := by linarith
  have tc : 1 ≤ t*δ*c := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le tp δp) cp
  have h1 : 16*t^2*f*j^2 * (f*j^2) * 1 ≤
      16*t^2*f*j^2 * a^2 * (t*δ*c*z^2*w^2) := by
    apply mul_le_mul _ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le tc (one_le_pow₀ zp)) (one_le_pow₀ wp)) (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left mixed (by positivity)
  have h2 : 72*t^2*f*a*j^2*z^2 * f * 1 ≤
      72*t^2*f*a*j^2*z^2 * a * (t*δ*c*w^2) := by
    apply mul_le_mul _ (one_le_mul_of_one_le_of_one_le tc (one_le_pow₀ wp)) (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left first (by positivity)
  have h3 := mul_le_mul_of_nonneg_left gain
    (show 0 ≤ 6912*t^3*f*δ*z^2*w^2*a^2 by positivity)
  apply le_trans (add_le_add_left
    (div_le_self (by positivity) (one_le_pow₀ δp)) _)
  linear_combination h1+h2+h3

theorem weighted (h : Joint S u B Q D F A G X (ceiling B Q D Δ Y R) τ Δ α)
    (s : Second S u Δ α) (cap : DivCap S u θ)
    (bp : 0 < B) (qp : 0 < Q) (dp : 0 < D) (fp : 0 < F)
    (xp : 1 ≤ X) (ypos : 1 ≤ Y) (rp : 1 ≤ R) (ap : 0 < A) (δp : 0 < Δ)
    (jp : 0 < J) (tp : 1 ≤ τ)
    {C Z W V : ℝ} {w : Index → ℕ → Entry → ℂ} (vp : 0 ≤ V) (cp : 1 ≤ C) (zp : 1 ≤ Z) (wp : 1 ≤ W)
    (wt : ∀ i ∈ S, ∀ q ∈ u.qset i, ∀ e ∈ u.reps i q,
      ‖w i q e‖ ≤ V * ((J:ℝ)^4 / (R:ℝ)^2))
    (width : (X:ℝ) * J ≤ Z * A) (height : (Y:ℝ) * J ≤ W * A)
    (first : F ≤ A) (mixed : F*J^2 ≤ A^2) (gain : (F:ℝ)*B*Q^2*D^4 ≤ C*J^2) :
    ‖trace u S w‖ ≤ 3584000 * V * α * G * θ^2 * τ^3 * Δ * C * Z^2 * W^2 * F * A^2 * J^2 := by
  have yp : 1 ≤ ceiling B Q D Δ Y R := by
    unfold ceiling
    change 0 < _
    positivity
  have z := Lift.combined h s cap bp qp dp fp xp yp ap δp (by positivity) wt
  have h1 := Shift.three (A:ℝ) F J R Q D B X Y τ Δ Z W
    (by exact_mod_cast ap) (by exact_mod_cast jp) (by exact_mod_cast rp)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) width height
  have h2 := Shift.boost (A:ℝ) F J Q D B τ Δ Z W C
    (by exact_mod_cast ap) (by exact_mod_cast jp) (by exact_mod_cast fp)
    (by exact_mod_cast tp) (by exact_mod_cast (show 1 ≤ Δ from δp))
    zp wp cp (by exact_mod_cast first) (by exact_mod_cast mixed) gain
  have p := mul_le_mul_of_nonneg_left (h1.trans h2)
    (show (0:ℝ) ≤ 512*V*α*G*θ^2 by positivity)
  apply le_trans z
  unfold tab ceiling
  push_cast
  convert p using 1 <;> ring

end Gap287.G41.Shift
end G41ShiftPrice

noncomputable section G41ShiftColumn

/-! Sixth-power decay after integration in the two shift variables.
U controls the additive windows. W controls the enlarged absolute lift
width. The two guard costs remain explicit. -/
namespace Gap287.G41.Shift
open TraceSum
set_option maxHeartbeats 3500000

structure Shell (s : Lift.Shape) (U W : ℝ) (j : ℕ) where
  X : ℕ
  Y : ℕ
  τ : ℕ
  θ : ℕ
  set : Finset Index
  boxes : Blocks
  w : Index → ℕ → Trace.Entry → ℂ
  xp : 1 ≤ X
  yp : 1 ≤ Y
  tp : 1 ≤ τ
  div : (τ:ℝ) ≤ s.T * (W * 2^j) ^ (1/32 : ℝ)
  width : (X:ℝ) * s.J ≤ s.Z * (U * 2^j) * s.A
  height : (Y:ℝ) * s.J ≤ s.Z * (W * 2^j) * s.A
  good : Joint set boxes s.B s.Q s.D s.F s.A s.G X (ceiling s.B s.Q s.D s.Δ Y s.R) τ s.Δ s.α
  second : Lift.Second set boxes s.Δ s.α
  cap : Lift.DivCap set boxes θ
  fixedDiv : (θ:ℝ) ≤ s.T
  wt : ∀ i ∈ set, ∀ q ∈ boxes.qset i, ∀ e ∈ boxes.reps i q,
    ‖w i q e‖ ≤ s.V * U^2 / (2^j : ℝ)^6 * ((s.J:ℝ)^4 / (s.R:ℝ)^2)

variable {s : Lift.Shape} {U W : ℝ} {j : ℕ}

theorem annular (hw : 1 ≤ W) (j : ℕ) :
    ((W * 2^j) ^ (1/32 : ℝ))^3 * W^2 * (2^j:ℝ)^4 / (2^j:ℝ)^6 ≤
      W^(67/32:ℝ) * (1/2:ℝ)^j := by
  have p : 0 < W := by linarith
  have tw : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have a : ((W * 2^j) ^ (1/32 : ℝ))^3 ≤ W^(3/32:ℝ) * (2^j:ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity),show (1/32:ℝ)*(↑(3:ℕ))=3/32 by norm_num,
      Real.mul_rpow p.le (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le tw (show (3/32:ℝ) ≤ 1 by norm_num)).trans_eq
        (Real.rpow_one _)) (by positivity)
  calc
    _ ≤ W^(3/32:ℝ) * (2^j:ℝ) * W^2 * (2^j:ℝ)^4 / (2^j:ℝ)^6 := by gcongr
    _ = _ := by
      rw [show W^(67/32:ℝ) = W^(3/32:ℝ) * W^2 by
        rw [← Real.rpow_natCast W 2,← Real.rpow_add p]
        norm_num,one_div,inv_pow]
      field_simp

theorem one (d : Shell s U W j) (hu : 1 ≤ U) (hw : 1 ≤ W) :
    ‖trace d.boxes d.set d.w‖ ≤
      Lift.price s * U^4 * W^(67/32:ℝ) * (1/2:ℝ)^j := by
  have vp := s.vp
  have cp : 0 ≤ s.C := zero_le_one.trans s.cp
  have zp : 0 ≤ s.Z := zero_le_one.trans s.zp
  have tp := s.tp
  have up : 0 ≤ U := zero_le_one.trans hu
  have wp : 0 ≤ W := zero_le_one.trans hw
  have t := d.div
  have h := d.fixedDiv
  have tw : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  apply le_trans (Shift.weighted d.good d.second d.cap s.bp s.qp s.dp s.fp d.xp d.yp
    s.rp s.ap s.δp s.jp d.tp (by positivity) s.cp
    (one_le_mul_of_one_le_of_one_le s.zp (one_le_mul_of_one_le_of_one_le hu tw))
    (one_le_mul_of_one_le_of_one_le s.zp (one_le_mul_of_one_le_of_one_le hw tw))
    d.wt d.width d.height s.first s.mixed s.gain)
  calc
    _ ≤ 3584000 * (s.V * U^2 / (2^j:ℝ)^6) * s.α * s.G * s.T^2 *
        (s.T * (W * 2^j) ^ (1/32 : ℝ))^3 *
        s.Δ * s.C * (s.Z * (U * 2^j))^2 * (s.Z * (W * 2^j))^2 * s.F * s.A^2 * s.J^2 := by
      gcongr
    _ = Lift.price s * U^4 *
        (((W * 2^j) ^ (1/32 : ℝ))^3 * W^2 * (2^j:ℝ)^4 / (2^j:ℝ)^6) := by
      unfold Lift.price
      ring
    _ ≤ _ := by
      rw [mul_assoc (Lift.price s * U^4)]
      exact mul_le_mul_of_nonneg_left (annular hw j)
        (mul_nonneg (Lift.pricePos s) (by positivity))

theorem series {z : ℕ → ℂ} {P : ℝ} (h : ∀ j : ℕ, ‖z j‖ ≤ P * (1/2:ℝ)^j) :
    Summable z ∧ ∑' j, ‖z j‖ ≤ 2 * P ∧ ‖∑' j, z j‖ ≤ 2 * P := by
  have g := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (1/2:ℝ) < 1)
  have tot : HasSum (fun j : ℕ => P * (1/2:ℝ)^j) (2*P) := by
    convert! g.mul_left P using 1
    ring
  have hs := tot.summable.of_norm_bounded h
  have b := hs.norm.tsum_le_tsum h tot.summable
  rw [tot.tsum_eq] at b
  exact ⟨hs,b,(norm_tsum_le_tsum_norm hs.norm).trans b⟩

def geometric (d : ∀ j, Shell s U W j) := ∑' j, trace (d j).boxes (d j).set (d j).w

theorem geometricBound (d : ∀ j, Shell s U W j) (hu : 1 ≤ U) (hw : 1 ≤ W) :
    Summable (fun j => trace (d j).boxes (d j).set (d j).w) ∧
    ∑' j, ‖trace (d j).boxes (d j).set (d j).w‖ ≤ 2 * (Lift.price s * U^4 * W^(67/32:ℝ)) ∧
    ‖geometric d‖ ≤ 2 * (Lift.price s * U^4 * W^(67/32:ℝ)) :=
  series fun j => one (d j) hu hw

end Gap287.G41.Shift
end G41ShiftColumn
