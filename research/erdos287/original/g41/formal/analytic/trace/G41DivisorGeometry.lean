import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import G41Lattice

noncomputable section G41ShiftDiff

/-! Integer windows, signs and repeated finite differences. A window's
difference bound is taken after extension by zero outside its support. -/
namespace Gap287.G41.Shift
open Finset
set_option maxHeartbeats 1700000

def e (v : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))

def sum (I : Finset ℤ) (f : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ h ∈ I, f h * e ((h:ℝ)*θ)

def diff (f : ℤ → ℂ) (h : ℤ) : ℂ := f (h - 1) - f h

structure Window (I : Finset ℤ) (f : ℤ → ℂ) (J U M : ℝ) : Prop where
  zero : ∀ h ∉ I, f h = 0
  mass : ∑ h ∈ I, ‖f h‖ ≤ M * J
  eighth : ∑' h, ‖(diff^[8]) f h‖ ≤ M * J * (U/J)^8

variable {I : Finset ℤ} {f : ℤ → ℂ} {θ J U M : ℝ} {k : ℤ}

theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_int (k : ℤ) : e k = 1 := by
  unfold e
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

theorem e_sub_int (x : ℝ) (k : ℤ) : e (x-k) = e x := by
  have t := e_add (x-k) k
  rwa [sub_add_cancel,e_int,mul_one,eq_comm] at t

theorem e_norm (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem chord {x : ℝ} (k : ℤ) (h : |x-k| ≤ 1/2) : 4*|x-k| ≤ ‖e x - 1‖ := by
  rw [← e_sub_int x k,e,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have p := Real.pi_pos
  rw [show 2 * Real.pi * (x-k) / 2 = Real.pi * (x-k) by ring]
  have b : |Real.pi * (x-k)| ≤ Real.pi / 2 := by
    rw [abs_mul,abs_of_pos p]
    linarith [mul_le_mul_of_nonneg_left h p.le]
  have a := Real.mul_abs_le_abs_sin b
  rw [abs_mul,abs_of_pos p,show (2 / Real.pi) * (Real.pi * |x-k|) = 2 * |x-k| by field_simp] at a
  linarith

def transform (f : ℤ → ℂ) (θ : ℝ) : ℂ := ∑' h : ℤ, f h * e ((h:ℝ)*θ)

theorem sum_eq_transform (h : ∀ k ∉ I, f k = 0) (θ : ℝ) :
    sum I f θ = transform f θ := by
  symm
  exact tsum_eq_sum fun k hk => by rw [h k hk,zero_mul]

theorem shift_identity (k : ℤ) (θ : ℝ) :
    e ((k:ℝ)*θ) = e (((k-1:ℤ):ℝ)*θ) * e θ := by
  rw [← e_add]
  congr 1
  push_cast
  ring

theorem finite_diff (a : ∀ h ∉ I, f h = 0) :
    ∀ h ∉ I.image (fun h => h+1) ∪ I, diff f h = 0 := by
  intro h hh
  have z : h-1 ∉ I := by
    intro k
    exact hh (mem_union.mpr (.inl (mem_image.mpr ⟨h-1,k,sub_add_cancel ..⟩)))
  rw [diff,a _ z,a _ (fun k => hh (mem_union.mpr (.inr k))),sub_zero]

theorem finite_iterate (a : ∀ h ∉ I, f h = 0) (n : ℕ) :
    ∃ S : Finset ℤ, ∀ k ∉ S, (diff^[n]) f k = 0 := by
  induction n with
  | zero => exact ⟨I,a⟩
  | succ n ih =>
    obtain ⟨S,h⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨_,finite_diff h⟩

theorem transform_diff (a : ∀ h ∉ I, f h = 0) (θ : ℝ) :
    transform (diff f) θ = transform f θ * (e θ - 1) := by
  have h₁ : Summable (fun k : ℤ => f (k-1) * e ((k:ℝ)*θ)) := by
    apply summable_of_ne_finset_zero (s := I.image fun h => h+1)
    intro k hk
    have o : k-1 ∉ I := fun m => hk (mem_image.mpr ⟨k-1,m,sub_add_cancel ..⟩)
    rw [a _ o,zero_mul]
  have h₂ : Summable (fun k : ℤ => f k * e ((k:ℝ)*θ)) :=
    summable_of_ne_finset_zero (s := I) fun k hk => by rw [a _ hk,zero_mul]
  have h₃ : ∑' k : ℤ, f (k-1) * e ((k:ℝ)*θ) = transform f θ * e θ := by
    rw [transform,← tsum_mul_right,← (Equiv.subRight (1:ℤ)).tsum_eq
      (fun k : ℤ => f k * e ((k:ℝ)*θ) * e θ)]
    apply tsum_congr
    intro k
    change f (k-1) * e ((k:ℝ)*θ) = f (k-1) * e (((k-1:ℤ):ℝ)*θ) * e θ
    rw [shift_identity k θ,mul_assoc]
  unfold transform diff
  simp only [sub_mul]
  rw [h₁.tsum_sub h₂,h₃,mul_sub,mul_one]
  rfl

theorem transform_iterate (a : ∀ h ∉ I, f h = 0) (θ : ℝ) (n : ℕ) :
    transform ((diff^[n]) f) θ = transform f θ * (e θ - 1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨S,h⟩ := finite_iterate a n
    rw [Function.iterate_succ_apply',transform_diff h,ih,pow_succ,mul_assoc]

theorem transform_norm (a : ∀ h ∉ I, f h = 0) (θ : ℝ) :
    ‖transform f θ‖ ≤ ∑' h, ‖f h‖ := by
  have hs : Summable (fun h : ℤ => ‖f h * e ((h:ℝ)*θ)‖) :=
    summable_of_ne_finset_zero (s := I) fun k hk => by rw [a _ hk,zero_mul,norm_zero]
  simpa only [transform,norm_mul,e_norm,mul_one] using norm_tsum_le_tsum_norm hs

theorem Window.norm (a : Window I f J U M) (θ : ℝ) :
    ‖sum I f θ‖ ≤ M * J := by
  unfold sum
  apply le_trans (norm_sum_le _ _)
  simpa only [norm_mul,e_norm,mul_one] using a.mass

/-- The estimate remains meaningful at a zero residual frequency. -/
theorem Window.weighted (a : Window I f J U M) (hj : 0 < J)
    (small : |θ-k| ≤ 1/2) :
    ‖sum I f θ‖ * (4 * J * |θ-k|)^8 ≤ M * J * U^8 := by
  obtain ⟨S,hs⟩ := finite_iterate a.zero 8
  have v := (transform_norm hs θ).trans a.eighth
  rw [transform_iterate a.zero,norm_mul,norm_pow] at v
  rw [sum_eq_transform a.zero]
  calc
    _ = ‖transform f θ‖ * (4 * |θ-k|)^8 * J^8 := by rw [show 4*J*|θ-k| = 4 * |θ-k| * J by ring,mul_pow,mul_assoc]
    _ ≤ ‖transform f θ‖ * ‖e θ - 1‖^8 * J^8 := by
      have c := chord k small
      gcongr
    _ ≤ M * J * (U/J)^8 * J^8 := mul_le_mul_of_nonneg_right v (by positivity)
    _ = _ := by rw [div_pow]; field_simp

theorem Window.bound (a : Window I f J U M) (hj : 0 < J) (hu : 0 < U)
    (small : |θ-k| ≤ 1/2) :
    ‖sum I f θ‖ ≤ M * J / max 1 ((4 * J * |θ-k| / U)^8) := by
  rw [le_div_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left ..))]
  rcases le_total 1 ((4 * J * |θ-k| / U)^8) with h | h
  · rw [max_eq_right h,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact a.weighted hj small
  · rw [max_eq_left h,mul_one]
    exact a.norm _

theorem Window.roundBound (a : Window I f J U M) (hj : 0 < J) (hu : 0 < U)
    (θ : ℝ) :
    ‖sum I f θ‖ ≤ M * J / max 1 ((4 * J * |θ-round θ| / U)^8) :=
  a.bound hj hu (abs_sub_round θ)

theorem Window.signed (a : Window I f J U M) (hj : 0 < J)
    (small : |θ-k| ≤ 1/2) (neg : Bool) :
    ‖sum I f (if neg then -θ else θ)‖ * (4 * J * |θ-k|)^8 ≤ M * J * U^8 := by
  cases neg
  · exact a.weighted hj small
  · have eq : |-θ-((-k:ℤ):ℝ)| = |θ-k| := by rw [Int.cast_neg,neg_sub_neg,abs_sub_comm]
    have h := a.weighted (θ := -θ) (k := -k) hj (by rwa [eq])
    rw [eq] at h
    exact h

end Gap287.G41.Shift
end G41ShiftDiff

noncomputable section G41ShiftGeometry

/-! Geometry for one shifted pair of additive phases. The two phases
are evaluated on opposite factors before rounding. Their representatives
have a common real shift, which cancels exactly in the difference. -/
namespace Gap287.G41.Shift
open Finset
set_option maxHeartbeats 2600000

structure Frame where
  x : ℕ
  y : ℕ
  b : ℕ
  G : ℝ
  T : ℝ
  xp : 0 < x
  yp : 0 < y
  bp : 0 < b
  gp : 0 < G
  tp : 0 < T

/-- q and D already include the full rotation parameters.
The numerator a is signed and equals αt. -/
structure Row where
  q : ℕ
  D : ℕ
  z : ℕ
  i : ℕ
  a : ℤ
  qp : 0 < q
  dp : 0 < D

def Row.m (u : Row) : ℕ := u.q * u.D
def Row.r (u : Row) : ℤ := u.q * u.a
def Row.slope (u : Row) (p : Frame) : ℝ := u.a / (p.G*u.D*p.T)

def base (p : Frame) (u : Row) : ℝ :=
  (Bridge.phase p.x p.y p.b u.q u.D u.z u.i u.a : ℝ)

def angle (p : Frame) (u : Row) (η : ℝ) : ℝ := base p u + η * u.slope p
def left (p : Frame) (u : Row) (η : ℝ) : ℝ := p.y * angle p u η
def right (p : Frame) (u : Row) (η : ℝ) : ℝ := p.x * angle p u η

def l₁ (p : Frame) (u : Row) (k : ℤ) : ℤ := Lattice.lift u.m p.x p.y p.b u.r u.z u.i k
def l₂ (p : Frame) (u : Row) (k : ℤ) : ℤ := Lattice.lift u.m p.y p.x p.b u.r u.z u.i k
def common (p : Frame) (u : Row) : ℝ := (p.x:ℝ) * p.y * p.b * u.m * u.slope p
def stretch (p : Frame) (u : Row) (J : ℝ) : ℝ :=
  (max (p.x:ℝ) p.y) * |u.slope p| * J

def Near (p : Frame) (u : Row) (η J W : ℝ) (k l : ℤ) : Prop :=
  J * |left p u η - k| ≤ W ∧ J * |right p u η - l| ≤ W

variable {p : Frame} {u : Row} {k l : ℤ} {η J W R C : ℝ}

theorem common_eq (p : Frame) (u : Row) :
    common p u = (p.x:ℝ)*p.y*p.b*u.q*u.a/(p.G*p.T) := by
  have g := p.gp
  have t := p.tp
  have d := u.dp
  unfold common Row.slope Row.m
  push_cast
  field_simp

private theorem unshifted {x y b : ℕ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (u : Row) (k : ℤ) :
    (Lattice.lift u.m x y b u.r u.z u.i k : ℝ) =
      (x:ℝ)*b*u.m * (y * (Bridge.phase x y b u.q u.D u.z u.i u.a : ℝ) - k) := by
  have h := congrArg (fun t : ℚ => (t:ℝ)) (Lattice.frequency hx hy hb u.qp u.dp u.a u.z u.i k)
  have q := u.qp
  have d := u.dp
  push_cast at h
  unfold Row.r Row.m
  push_cast
  have nz : (x:ℝ)*b*(u.q*u.D) ≠ 0 := by positivity
  exact ((div_eq_iff nz).mp h).trans (mul_comm ..)

theorem left_eq (p : Frame) (u : Row) (η : ℝ) (k : ℤ) :
    (l₁ p u k : ℝ) + common p u * η =
      (p.x:ℝ)*p.b*u.m * (left p u η - k) := by
  unfold l₁ left angle base common
  rw [unshifted p.xp p.yp p.bp u k]
  ring

theorem right_eq (p : Frame) (u : Row) (η : ℝ) (k : ℤ) :
    (l₂ p u k : ℝ) + common p u * η =
      (p.y:ℝ)*p.b*u.m * (right p u η - k) := by
  unfold l₂ right angle base common
  rw [unshifted p.yp p.xp p.bp u k]
  have eq : Bridge.phase p.y p.x p.b u.q u.D u.z u.i u.a =
      Bridge.phase p.x p.y p.b u.q u.D u.z u.i u.a := by
    unfold Bridge.phase
    rw [Nat.mul_comm p.x p.y]
  rw [eq]
  ring

end Gap287.G41.Shift
end G41ShiftGeometry

noncomputable section G41ShiftShell

/-! A single shell contains both shift variables and all four distances
to the nearest integer. The two copies may use unrelated signs and
complex weights. -/
namespace Gap287.G41.Shift
set_option maxHeartbeats 2600000

structure Decay (z : ℂ) (B d : ℝ) : Prop where
  size : ‖z‖ ≤ B
  tail : ‖z‖ * d^8 ≤ B

variable {J U V M B C d f η ξ : ℝ} {z w : ℂ} {j : ℕ}

theorem Decay.mul (h : Decay z B d) (g : Decay w C f) :
    Decay (z*w) (B*C) (max d f) := by
  constructor
  · rw [norm_mul]
    exact mul_le_mul h.size g.size (norm_nonneg _) ((norm_nonneg _).trans h.size)
  rw [norm_mul]
  rcases le_total d f with df | fd
  · rw [max_eq_right df,mul_assoc]
    exact mul_le_mul h.size g.tail (by positivity) ((norm_nonneg _).trans h.size)
  · rw [max_eq_left fd,mul_right_comm]
    exact mul_le_mul h.tail g.size (norm_nonneg _) ((norm_nonneg _).trans h.size)

def depth (J U θ : ℝ) : ℝ := J * |θ - round θ| / U

theorem Window.decay {I : Finset ℤ} {g : ℤ → ℂ} (h : Window I g J U M)
    (hj : 0 < J) (hu : 0 < U) (θ : ℝ) (neg : Bool) :
    Decay (sum I g (if neg then -θ else θ)) (M*J) (depth J U θ) := by
  refine ⟨h.norm _,?_⟩
  rw [depth,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_trans _ (h.signed hj (abs_sub_round θ) neg)
  gcongr
  linarith

/-- No boundary overlap. Even an exactly integral frequency belongs to
one shell. -/
def At (j : ℕ) (d : ℝ) : Prop := d < 2^j ∧ (j = 0 ∨ (2:ℝ)^j ≤ 2*d)

theorem uniqueShell (d : ℝ) : ∃! j : ℕ, At j d := by
  have ex : ∃ j : ℕ, At j d := by
    by_cases h : d < 1
    · exact ⟨0,by simp [At,h]⟩
    obtain ⟨n,a,b⟩ := exists_nat_pow_near (le_of_not_gt h) (show (1:ℝ) < 2 by norm_num)
    exact ⟨n+1,b,.inr (by rw [pow_succ]; linarith)⟩
  have lim {j k : ℕ} (hj : At j d) (hk : At k d) : k ≤ j := by
    by_contra! h
    have p := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show j+1 ≤ k from h)
    rw [pow_succ] at p
    have l := hk.2.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
    linarith [hj.1]
  obtain ⟨j,hj⟩ := ex
  exact ⟨j,hj,fun i hi => le_antisymm (lim hj hi) (lim hi hj)⟩

theorem Decay.shell (h : Decay z B d) (a : At j d) :
    ‖z‖ ≤ 256*B/(2^j:ℝ)^8 := by
  rcases a.2 with rfl | b
  · have p := (norm_nonneg z).trans h.size
    rw [pow_zero,one_pow,div_one]
    linarith [h.size]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖z‖ * (2*d)^8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b _) (norm_nonneg _)
    _ = 256 * (‖z‖ * d^8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.tail (by norm_num)

/-- The two opposing additive phases of one determinant and the
independent determinant Fourier coefficient. -/
structure Kernel (J U V : ℝ) where
  flip : Bool
  I : Finset ℤ
  K : Finset ℤ
  g : ℤ → ℂ
  h : ℤ → ℂ
  a : ℝ → ℂ
  M : ℝ
  N : ℝ
  P : ℝ
  first : Window I g J U M
  second : Window K h J U N
  fourier : ∀ η : ℝ, Decay (a η) P (|η| / V)

def Kernel.pay (g : Kernel J U V) : ℝ := g.M * g.N * g.P

def Kernel.term (g : Kernel J U V) (p : Frame) (u : Row) (η : ℝ) :=
  sum g.I g.g (if g.flip then -left p u η else left p u η) *
  sum g.K g.h (if g.flip then right p u η else -right p u η) * g.a η

def radius (p : Frame) (u : Row) (J U V η : ℝ) : ℝ :=
  max (max (depth J U (left p u η)) (depth J U (right p u η))) (|η| / V)

theorem Kernel.decay (g : Kernel J U V) (p : Frame) (u : Row) (η : ℝ)
    (hj : 0 < J) (hu : 0 < U) :
    Decay (g.term p u η) (g.pay * J^2) (radius p u J U V η) := by
  have a := g.first.decay hj hu (left p u η) g.flip
  have b := g.second.decay hj hu (right p u η) (!g.flip)
  have c := (a.mul b).mul (g.fourier η)
  rw [show g.M*J*(g.N*J)*g.P = g.pay*J^2 by unfold pay; ring] at c
  unfold term
  cases e : g.flip <;> simp [e] at c ⊢ <;> exact c

theorem Kernel.shell {p : Frame} {u v : Row} (g h : Kernel J U V)
    (hj : 0 < J) (hu : 0 < U)
    (a : At j (max (radius p u J U V η) (radius p v J U V ξ))) :
    ‖g.term p u η * h.term p v ξ‖ ≤ 256 * (g.pay*h.pay) * J^4 / (2^j:ℝ)^8 := by
  have x := ((g.decay p u η hj hu).mul (h.decay p v ξ hj hu)).shell a
  convert x using 1
  ring

end Gap287.G41.Shift
end G41ShiftShell

noncomputable section G41ShiftBarrier

/-! Necessary bounds on the signed representatives of a shifted pair,
and the common shift interval for prescribed integral translates. -/
namespace Gap287.G41.Shift
open Finset
set_option maxHeartbeats 3000000

variable {p : Frame} {u : Row} {k l : ℤ} {η J W V R C : ℝ} {H K : ℕ}

theorem Near.residual (h : Near p u η J W k l) :
    J * |(l₁ p u k:ℝ) + common p u * η| ≤ (p.x:ℝ) * p.b * u.m * W ∧
    J * |(l₂ p u l:ℝ) + common p u * η| ≤ (p.y:ℝ) * p.b * u.m * W := by
  rw [left_eq,right_eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p.x:ℝ) * p.b * u.m),
    abs_mul (p.y * (p.b:ℝ) * u.m),abs_of_nonneg (by positivity : 0 ≤ (p.y:ℝ) * p.b * u.m)]
  rw [mul_left_comm J,mul_left_comm J ((p.y:ℝ)*p.b*u.m)]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),
    mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

/-- Subtract before bounding η. In particular no determinant Fourier
variable or transverse factor occurs in this width. -/
theorem Near.gap (h : Near p u η J W k l) (hj : 0 ≤ J) :
    J * |(l₂ p u l:ℝ) - l₁ p u k| ≤ ((p.x:ℝ)+p.y)*p.b*u.m*W := by
  obtain ⟨a,b⟩ := h.residual
  have t := abs_sub_le ((l₂ p u l:ℝ) + common p u * η) 0 ((l₁ p u k:ℝ) + common p u * η)
  rw [add_sub_add_right_eq_sub,sub_zero,zero_sub,abs_neg] at t
  have m := mul_le_mul_of_nonneg_left t hj
  linarith

theorem stretch_nonneg (p : Frame) (u : Row) (hj : 0 ≤ J) : 0 ≤ stretch p u J := by
  unfold stretch
  positivity

theorem common_bound (p : Frame) (u : Row) (hj : 0 ≤ J) :
    J * |common p u| ≤ max (p.x:ℝ) p.y * p.b * u.m * stretch p u J := by
  unfold common stretch
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p.x:ℝ)*p.y*p.b*u.m)]
  calc
    _ = (p.x:ℝ) * p.b * u.m * (p.y * |u.slope p| * J) := by ring
    _ ≤ _ := by gcongr <;> first | exact le_max_left .. | exact le_max_right ..

def Sized (p : Frame) (u : Row) (J W V : ℝ) (H K : ℕ) : Prop :=
  max (p.x:ℝ) p.y * p.b * u.m * (W + stretch p u J * V) ≤ J*H ∧
  ((p.x:ℝ)+p.y) * p.b * u.m * W ≤ J*K

private theorem natAbs_le {z : ℤ} {t : ℕ} (hj : 0 < J)
    (h : J * |(z:ℝ)| ≤ J * t) : z.natAbs ≤ t := by
  have u := le_of_mul_le_mul_left h hj
  rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs]
  exact_mod_cast u

theorem Near.bounds (h : Near p u η J W k l) (hj : 0 < J) (hw : 0 ≤ W)
    (hη : |η| ≤ V) (size : Sized p u J W V H K) :
    (l₁ p u k).natAbs ≤ H ∧ (l₂ p u l).natAbs ≤ H ∧ (l₂ p u l-l₁ p u k).natAbs ≤ K := by
  let M := max (p.x:ℝ) p.y * p.b * u.m
  have a : J * |common p u * η| ≤ M * stretch p u J * V := by
    rw [abs_mul,← mul_assoc]
    exact mul_le_mul (common_bound p u hj.le) hη (abs_nonneg _) (by
      unfold M
      exact mul_nonneg (by positivity) (stretch_nonneg _ _ hj.le))
  have one (z : ℤ) (d : ℕ) (hd : (d:ℝ) ≤ max (p.x:ℝ) p.y)
      (b : J * |(z:ℝ) + common p u * η| ≤ (d:ℝ) * p.b * u.m * W) :
      z.natAbs ≤ H := by
    apply natAbs_le hj
    have v := abs_sub_le ((z:ℝ) + common p u * η) 0 (common p u * η)
    rw [add_sub_cancel_right,sub_zero,zero_sub,abs_neg] at v
    have t : (d:ℝ) * p.b * u.m * W ≤ M * W := by unfold M; gcongr
    have g := mul_le_mul_of_nonneg_left v hj.le
    apply le_trans _ size.1
    change J * |(z:ℝ)| ≤ M * _
    linarith
  refine ⟨one _ p.x (le_max_left ..) h.residual.1,one _ p.y (le_max_right ..) h.residual.2,?_⟩
  apply natAbs_le hj
  rw [Int.cast_sub]
  exact (h.gap hj.le).trans size.2

def center (p : Frame) (u : Row) (k l : ℤ) : ℝ :=
  if (p.x:ℝ) ≤ p.y then ((k:ℝ)-p.y*base p u)/(p.y*u.slope p)
  else ((l:ℝ)-p.x*base p u)/(p.x*u.slope p)

private theorem intervalAux {a b d : ℝ} (hd : 0 < d) (ha : a ≠ 0) (k : ℤ) :
    d * |a| * J * |η - ((k:ℝ)-d*b)/(d*a)| =
      J * |d * (b + η*a) - k| := by
  rw [show d * (b + η*a) - k = d*a * (η - ((k:ℝ)-d*b)/(d*a)) by
    rw [mul_sub,mul_div_cancel₀ _ (mul_ne_zero hd.ne' ha)]
    ring,abs_mul,abs_mul d,abs_of_pos hd]
  ring

/-- A fixed pair of integral translates restricts η to a single closed
interval even if the signed numerator is negative. -/
theorem Near.interval (h : Near p u η J W k l) (hr : 0 < R) (hc : 0 ≤ C)
    (lower : R ≤ C * stretch p u J) :
    η ∈ Set.Icc (center p u k l - C*W/R) (center p u k l + C*W/R) := by
  have nz : u.slope p ≠ 0 := by
    intro e
    simp only [stretch,e,abs_zero,mul_zero,zero_mul] at lower
    exact hr.not_ge lower
  have b : stretch p u J * |η - center p u k l| ≤ W := by
    unfold center stretch
    split
    · rename_i hxy
      rw [max_eq_right hxy,intervalAux (by exact_mod_cast p.yp) nz]
      exact h.1
    · rename_i hyx
      rw [max_eq_left (le_of_not_ge hyx),intervalAux (by exact_mod_cast p.xp) nz]
      exact h.2
  have w : |η-center p u k l| ≤ C*W/R := by
    rw [le_div_iff₀ hr,mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right lower (abs_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left b hc
  rw [abs_le] at w
  exact Set.mem_Icc.mpr ⟨by linarith,by linarith⟩

end Gap287.G41.Shift
end G41ShiftBarrier

noncomputable section G41ShiftIntegral

/-! Group the two independent shift integrals by the actual four
integral translates and one shell. Section lengths use opposite factors,
so the two integration costs retain the inverse square of R. -/
namespace Gap287.G41.Shift
open MeasureTheory
open scoped Classical
set_option maxHeartbeats 3500000

abbrev Key := ℤ × ℤ

def key (p : Frame) (u : Row) (η : ℝ) : Key :=
  (round (left p u η), round (right p u η))

def cell {J U V : ℝ} (g h : Kernel J U V) (p : Frame) (u v : Row)
    (j : ℕ) (a b : Key) (η ξ : ℝ) : ℂ :=
  if At j (max (radius p u J U V η) (radius p v J U V ξ)) ∧
      key p u η = a ∧ key p v ξ = b then
    g.term p u η * h.term p v ξ
  else 0

def piece {J U V : ℝ} (g h : Kernel J U V) (p : Frame) (u v : Row)
    (j : ℕ) (a b : Key) :=
  ∫ η : ℝ, ∫ ξ : ℝ, cell g h p u v j a b η ξ

variable {p : Frame} {u v : Row} {J U V R C η ξ : ℝ} {j : ℕ} {a b : Key}
  {g h : Kernel J U V}

theorem nearKey (hu : 0 < U) (hv : 0 < V)
    (m : radius p u J U V η ≤ 2^j) (k : key p u η = a) :
    Near p u η J (U * 2^j) a.1 a.2 ∧ |η| ≤ V*2^j := by
  unfold radius depth at m
  rw [max_le_iff,max_le_iff,div_le_iff₀ hu,div_le_iff₀ hu,div_le_iff₀ hv] at m
  rw [← k,mul_comm U,mul_comm V]
  exact m

theorem cellSupport (hu : 0 < U) (hv : 0 < V)
    (h0 : cell g h p u v j a b η ξ ≠ 0) :
    (Near p u η J (U * 2^j) a.1 a.2 ∧ |η| ≤ V*2^j) ∧
    (Near p v ξ J (U * 2^j) b.1 b.2 ∧ |ξ| ≤ V*2^j) := by
  unfold cell at h0
  split at h0
  · rename_i s
    have d := max_le_iff.mp s.1.1.le
    exact ⟨nearKey hu hv d.1 s.2.1,nearKey hu hv d.2 s.2.2⟩
  · contradiction

theorem Kernel.pay_nonneg (g : Kernel J U V) (p : Frame) (u : Row)
    (hj : 0 < J) (hu : 0 < U) : 0 ≤ g.pay := by
  have h := (norm_nonneg _).trans (g.decay p u 0 hj hu).size
  exact nonneg_of_mul_nonneg_left h (by positivity)

theorem cellBound (hj : 0 < J) (hu : 0 < U) :
    ‖cell g h p u v j a b η ξ‖ ≤ 256 * (g.pay*h.pay) * J^4 / (2^j:ℝ)^8 := by
  unfold cell
  split
  · rename_i d
    exact g.shell h hj hu d.1
  · have ga := g.pay_nonneg p u hj hu
    have hb := h.pay_nonneg p v hj hu
    rw [norm_zero]
    positivity

theorem intervalBound {f : ℝ → ℂ} {M c r : ℝ} (hr : 0 ≤ r)
    (supp : ∀ η, f η ≠ 0 → η ∈ Set.Icc (c-r) (c+r)) (bd : ∀ η, ‖f η‖ ≤ M) :
    ‖∫ η : ℝ, f η‖ ≤ M * (2*r) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := f) (s := Set.Icc (c-r) (c+r))
    (fun x hx => Classical.byContradiction (fun ne => hx (supp x ne)))]
  apply le_trans (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (fun x _ => bd x))
  rw [Real.volume_real_Icc_of_le (by linarith)]
  exact le_of_eq (by ring)

/-- The eighth-power bound controls the integrand. Integrating two
short intervals leaves a sixth power of decay. -/
theorem pieceBound (hj : 0 < J) (hu : 0 < U) (hv : 0 < V) (hr : 0 < R)
    (hc : 0 ≤ C) (lu : R ≤ C * stretch p u J) (lv : R ≤ C * stretch p v J) :
    ‖piece g h p u v j a b‖ ≤
      1024 * g.pay * h.pay * C^2 * U^2 / (2^j:ℝ)^6 * (J^4 / R^2) := by
  let d := C*(U*2^j)/R
  let Z := 256 * (g.pay*h.pay) * J^4 / (2^j:ℝ)^8
  have dp : 0 ≤ d := by unfold d; positivity
  have inner (η : ℝ) : ‖∫ ξ : ℝ, cell g h p u v j a b η ξ‖ ≤ Z * (2*d) :=
    intervalBound (c := center p v b.1 b.2) dp
      (fun _ z => (cellSupport hu hv z).2.1.interval hr hc lv) (fun _ => cellBound hj hu)
  apply le_trans (intervalBound (c := center p u a.1 a.2) dp _ inner)
  · unfold Z d
    exact le_of_eq (by field_simp; ring)
  · intro η hx
    by_contra outside
    have z (ξ : ℝ) : cell g h p u v j a b η ξ = 0 := by
      by_contra hn
      exact outside ((cellSupport hu hv hn).1.1.interval hr hc lu)
    exact hx (by simp [z])

def raw (p : Frame) (u v : Row) (a b : Key) : Lattice.Raw :=
  ⟨p.x,p.y,u.z,v.z,u.i,v.i,a.1,a.2,b.1,b.2⟩

structure Matches (box : Trace.Box) (p : Frame) (u v : Row) : Prop where
  base : box.b = p.b
  first : box.m = u.m
  second : box.n = v.m
  r : box.r = u.r
  s : box.s = v.r

/-- Every nonzero grouped contribution has the actual signed raw
representatives and the required ordered pair of difference bounds. -/
theorem pieceWithin {box : Trace.Box} (hj : 0 < J) (hu : 0 < U) (hv : 0 < V)
    (f : Matches box p u v)
    (su : Sized p u J (U*2^j) (V*2^j) box.H box.K)
    (sv : Sized p v J (U*2^j) (V*2^j) box.H box.K)
    (hit : piece g h p u v j a b ≠ 0) :
    Lattice.Within box (Lattice.code box (raw p u v a b)) := by
  have nonzero : ∃ η ξ, cell g h p u v j a b η ξ ≠ 0 := by
    by_contra! nz
    exact hit (by simp [piece,nz])
  obtain ⟨η,ξ,non⟩ := nonzero
  obtain ⟨⟨hu₁,hu₂⟩,⟨hv₁,hv₂⟩⟩ := cellSupport hu hv non
  obtain ⟨r₁,r₂,r₃⟩ := hu₁.bounds hj (by positivity) hu₂ su
  obtain ⟨s₁,s₂,s₃⟩ := hv₁.bounds hj (by positivity) hv₂ sv
  simp only [Lattice.Within,Lattice.code,raw,f.base,f.first,f.second,f.r,f.s]
  exact ⟨⟨r₁,s₁⟩,⟨r₂,s₂⟩,r₃,s₃⟩

end Gap287.G41.Shift
end G41ShiftIntegral
