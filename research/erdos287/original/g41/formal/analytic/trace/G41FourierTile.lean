import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import G41DivisorDensity

noncomputable section G41Detect

/-! The two variables of a Kloosterman sum retain one common unit.
Keep the signs from complex conjugation in the physical pairing. -/
namespace Gap287.G41.Detector
open Finset
open scoped Classical
set_option maxHeartbeats 2100000

def e (v : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))

theorem add (u v : ℝ) : e (u+v) = e u * e v := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem neg (u : ℝ) : star (e u) = e (-u) := by
  unfold e
  rw [Complex.star_def,← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring

theorem std {q : ℕ} [NeZero q] (u : ℤ) :
    ZMod.stdAddChar (u : ZMod q) = e ((u:ℝ) / q) := by
  rw [ZMod.stdAddChar_coe,e]
  congr 1
  push_cast
  ring

theorem detect {q : ℕ} [NeZero q] (u : ℤ) :
    (∑ i : ZMod q, e ((i.val:ℝ)*u/q)) / (q:ℂ) = if (q:ℤ) ∣ u then 1 else 0 := by
  have s (i : ZMod q) :
      e ((i.val:ℝ)*u/q) = ZMod.stdAddChar (i * (u:ZMod q)) := by
    have a := std (q:=q) ((i.val:ℤ)*u)
    push_cast at a
    rw [ZMod.natCast_zmod_val] at a
    exact a.symm
  simp only [s,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
    ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.card]
  by_cases h : (q:ℤ) ∣ u <;> simp [h,NeZero.ne q]

def units (q : ℕ) [NeZero q] (n m : ℤ) :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar
    ((n : ZMod q) * (u : ZMod q) + (m : ZMod q) * (↑u⁻¹ : ZMod q))

theorem openUnits (q : ℕ) [NeZero q] (n m : ℤ) :
    star (units q n m) =
    ∑ u : (ZMod q)ˣ,
      e ((n:ℝ)*(u : ZMod q).val/q) * e ((m:ℝ)*(↑u⁻¹ : ZMod q).val/q) := by
  rw [units,star_sum]
  apply Fintype.sum_equiv (Equiv.neg _)
  intro u
  change _ = e ((n:ℝ)*(-u : (ZMod q)ˣ).val.val/q) *
    e ((m:ℝ)*((-u)⁻¹ : (ZMod q)ˣ).val.val/q)
  have h (v : (ZMod q)ˣ) (j : ℤ) :
      star (ZMod.stdAddChar ((j:ZMod q) * (v : ZMod q))) =
        e ((j:ℝ)*(-v : (ZMod q)ˣ).val.val/q) := by
    have w := std (q:=q) (-(j*((-v : (ZMod q)ˣ).val.val:ℤ)))
    push_cast at w
    rw [ZMod.natCast_zmod_val,mul_neg,neg_neg] at w
    rw [w,neg,neg_div,neg_neg]
    rfl
  rw [AddChar.map_add_eq_mul,star_mul,inv_neg,h,h,mul_comm]

/-- Local data for one ordered pair of inside products. The factor
G is stripped from the determinant and its modulus together. -/
structure Block where
  x : ℕ
  y : ℕ
  b : ℕ
  q : ℕ
  D : ℕ
  G : ℕ
  M : ℕ
  a : ℤ
  xp : 0 < x
  yp : 0 < y
  bp : 0 < b
  qp : 0 < q
  dp : 0 < D
  gp : 0 < G
  mp : 0 < M
  gcd : G = x.gcd y
  unit : G.Coprime D
  level : G*M = x*y*b

namespace Block

variable (s : Block)

def det (h l : ℤ) : ℤ := h*s.y-l*s.x
def output (h l : ℤ) : ℤ := s.a*(s.det h l / ((s.G:ℤ)*s.D))
def phase (z i : ℕ) : ℝ :=
  ((s.a:ℝ)*z)/(s.x*s.y*s.b*s.D:ℝ) + (i:ℝ)/(s.q*s.D:ℝ)

def active (h l : ℤ) : Prop := ((s.q*s.D:ℕ):ℤ) ∣ s.det h l

theorem natural (h l : ℤ) (p : s.active h l) :
    s.output h l * s.G * s.D = s.a * s.det h l := by
  have a : s.G ∣ s.y := by rw [s.gcd]; exact Nat.gcd_dvd_right _ _
  have b : s.G ∣ s.x := by rw [s.gcd]; exact Nat.gcd_dvd_left _ _
  have c : (s.G : ℤ) ∣ s.det h l := dvd_sub
    (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr a) _)
    (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr b) _)
  have d : (s.D : ℤ) ∣ s.det h l :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_left s.D s.q)) p
  have u : IsCoprime (s.G:ℤ) s.D := by
    exact s.unit.isCoprime
  have t := u.mul_dvd c d
  rw [output,mul_assoc,mul_assoc,Int.ediv_mul_cancel t]

theorem outputValue (h l : ℤ) (p : s.active h l) :
    (s.output h l:ℝ) = s.a * (s.det h l:ℝ)/(s.G*s.D:ℝ) := by
  have gp := s.gp
  have dp := s.dp
  rw [eq_div_iff (by positivity : (s.G*s.D:ℝ) ≠ 0),← mul_assoc]
  exact_mod_cast s.natural h l p

theorem openPhase (h l : ℤ) (p : s.active h l) (z : ℕ) :
    ((s.output h l:ℝ)*z/s.M) = s.det h l * ((s.a:ℝ)*z/(s.x*s.y*s.b*s.D:ℝ)) := by
  have gp := s.gp
  have dp := s.dp
  have mp := s.mp
  have eq : (s.G:ℝ)*s.M = s.x*s.y*s.b := by exact_mod_cast s.level
  rw [outputValue s h l p,← eq]
  field_simp

local instance : NeZero (s.q*s.D) := ⟨(Nat.mul_pos s.qp s.dp).ne'⟩

/-- Extend the amplitude off the congruence by the real determinant.
This equality is before taking absolute values. -/
theorem rotate (h l : ℤ) (z : ℕ) (W : ℝ → ℂ) :
    (if s.active h l then W (s.output h l) * e ((s.output h l:ℝ)*z/s.M) else 0) =
      (∑ i : ZMod (s.q*s.D), W (s.a * (s.det h l:ℝ)/(s.G*s.D:ℝ)) *
        e ((s.det h l:ℝ)*s.phase z i.val)) / ((s.q*s.D:ℕ):ℂ) := by
  have v (i : ZMod (s.q*s.D)) : e ((s.det h l:ℝ)*s.phase z i.val) =
      e ((s.det h l:ℝ) * (s.a*z/(s.x*s.y*s.b*s.D:ℝ))) *
        e ((i.val:ℝ)*s.det h l/((s.q*s.D:ℕ):ℝ)) := by
    rw [← add,phase]
    congr 1
    push_cast
    ring
  simp_rw [v,← mul_assoc]
  conv_rhs => rw [← mul_sum,mul_div_assoc,detect]
  by_cases p : s.active h l
  · rw [ite_eq_left p,ite_eq_left (show ((s.q*s.D:ℕ):ℤ) ∣ s.det h l from p),
      mul_one,openPhase s h l p,outputValue s h l p]
  rw [ite_eq_right p,ite_eq_right (show ¬ ((s.q*s.D:ℕ):ℤ) ∣ s.det h l from p),mul_zero]
end Block
open Block

end Gap287.G41.Detector
end G41Detect

noncomputable section G41DetectColumn

/-! A rectangle of actual integer amplitudes, at one unit in a
Kloosterman sum. After opening both congruences each side is one
integral in the shifted phase. The identities precede any triangle
inequality. The output window is allowed to vanish at zero and to
select just one sign via the sign of a. -/
namespace Gap287.G41.Detector
open Finset MeasureTheory
open scoped Classical
set_option maxHeartbeats 2100000

structure Weight where
  a : ℝ → ℂ
  int : Integrable a

def Weight.W (w : Weight) (r : ℝ) := ∫ η : ℝ, e (r*η) * w.a η

theorem Weight.existsAt (w : Weight) (r : ℝ) :
    Integrable fun η : ℝ => e (r*η) * w.a η := by
  apply w.int.mono
  · exact (show Continuous fun η : ℝ => e (r*η) from by unfold e; fun_prop).aestronglyMeasurable.mul
      w.int.aestronglyMeasurable
  filter_upwards with η
  rw [norm_mul,show ‖e (r*η)‖ = 1 from Complex.norm_exp_I_mul_ofReal _,one_mul]

structure Rectangle where
  I : Finset ℤ
  K : Finset ℤ
  f : ℤ → ℂ
  g : ℤ → ℂ

namespace Block
variable (s : Block) (B : Rectangle) (w : Weight) (T : ℝ) (z : ℕ)

def freq (i : ℕ) (η : ℝ) : ℝ := s.phase z i + η * (s.a/(s.G*s.D*T:ℝ))

def term (i : ℕ) (η : ℝ) :=
  (∑ h ∈ B.I, B.f h * e ((h:ℝ) * (s.y * s.freq T z i η))) *
  (∑ l ∈ B.K, B.g l * e ((l:ℝ) * (-(s.x * s.freq T z i η)))) * w.a η

def r (h l : ℤ) := s.a * (s.det h l:ℝ)/(s.G*s.D:ℝ) / T

def piece (i : ℕ) (h l : ℤ) (η : ℝ) :=
  (B.f h * B.g l * e ((s.det h l:ℝ)*s.phase z i)) * (e (s.r T h l*η) * w.a η)

theorem expand (i : ℕ) (η : ℝ) :
    s.term B w T z i η = ∑ h ∈ B.I, ∑ l ∈ B.K, s.piece B w T z i h l η := by
  rw [term,sum_mul,sum_mul]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  have eq : e ((h:ℝ) * (s.y * s.freq T z i η)) * e ((l:ℝ) * (-(s.x * s.freq T z i η))) =
      e ((s.det h l:ℝ)*s.phase z i) * e (s.r T h l*η) := by
    rw [← add,← add,r,freq,det]
    congr 1
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  unfold piece
  linear_combination B.f h * B.g l * w.a η * eq

theorem integrablePiece (i : ℕ) (h l : ℤ) :
    Integrable (s.piece B w T z i h l) :=
  (w.existsAt _).const_mul _

theorem openIntegral (i : ℕ) :
    (∫ η : ℝ, s.term B w T z i η) =
    ∑ h ∈ B.I, ∑ l ∈ B.K, B.f h * B.g l *
       (w.W (s.r T h l) * e ((s.det h l:ℝ)*s.phase z i)) := by
  simp_rw [expand]
  rw [integral_finsetSum B.I (fun h _ => integrable_finsetSum B.K fun l _ =>
    s.integrablePiece B w T z i h l)]
  refine sum_congr rfl fun h _ => ?_
  rw [integral_finsetSum B.K (fun l _ => s.integrablePiece B w T z i h l)]
  refine sum_congr rfl fun l _ => ?_
  unfold piece
  rw [integral_const_mul,Weight.W]
  ring

local instance actNe : NeZero (s.q*s.D) := ⟨(Nat.mul_pos s.qp s.dp).ne'⟩

def raw :=
  ∑ h ∈ B.I, ∑ l ∈ B.K, B.f h * B.g l *
    if s.active h l then w.W (s.output h l / T) * e ((s.output h l:ℝ)*z/s.M) else 0

/-- Averaging over the detector imposes the full multiple qD. -/
theorem column :
    s.raw B w T z =
      (∑ i : ZMod (s.q*s.D), ∫ η : ℝ, s.term B w T z i.val η) / ((s.q*s.D:ℕ):ℂ) := by
  simp_rw [openIntegral]
  conv_rhs => rw [sum_comm,sum_div]
  refine sum_congr rfl fun h _ => ?_
  conv_rhs => rw [sum_comm,sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [rotate s h l z (fun r => w.W (r/T))]
  conv_rhs => rw [← mul_sum,mul_div_assoc]
  rfl
end Block
open Block

end Gap287.G41.Detector
end G41DetectColumn

noncomputable section G41DetectPair

/-! Recover the actual positive Kloosterman coefficient before
any estimates. Both detector sums retain the same unit, and the
inverse unit is attached to the second determinant. -/
namespace Gap287.G41.Detector
open Finset MeasureTheory
open scoped Classical
set_option maxHeartbeats 2400000

structure Data where
  s : Block
  B : Rectangle
  w : Weight
  T : ℝ

namespace Data
variable (d : Data)

def row (h l : ℤ) :=
  d.B.f h * d.B.g l * d.w.W (d.s.output h l/d.T)

def vec (n : ℕ) :=
  ∑ h ∈ d.B.I, ∑ l ∈ d.B.K,
    if d.s.active h l ∧ d.s.output h l = (n:ℤ) then d.row h l else 0

def Supported (I : Finset ℕ) : Prop :=
  ∀ h ∈ d.B.I, ∀ l ∈ d.B.K, d.s.active h l → d.row h l ≠ 0 →
    ∃ n ∈ I, d.s.output h l = (n:ℤ)

def wave (z : ℕ) := d.s.raw d.B d.w d.T z

theorem wave_eq {I : Finset ℕ} (hp : d.Supported I) (z : ℕ) :
    ∑ n ∈ I, d.vec n * e ((n:ℝ)*z/d.s.M) = d.wave z := by
  simp only [vec,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  by_cases p : d.s.active h l
  · simp only [p,true_and,ite_true,ite_mul,zero_mul]
    by_cases r : d.row h l = 0
    · rw [← mul_assoc]
      change _ = d.row h l * _
      simp [r]
    obtain ⟨n,hn,en⟩ := hp h hh l hl p r
    rw [← mul_assoc]
    change _ = d.row h l * _
    simp only [en,Int.ofNat_inj,Int.cast_natCast,sum_ite_eq,ite_eq_left hn]
  simp [p]

local instance dataNe : NeZero (d.s.q*d.s.D) := ⟨(Nat.mul_pos d.s.qp d.s.dp).ne'⟩

theorem detectWave (z : ℕ) :
    d.wave z = (∑ i : ZMod (d.s.q*d.s.D), ∫ η : ℝ, d.s.term d.B d.w d.T z i.val η) /
      ((d.s.q*d.s.D:ℕ):ℂ) := d.s.column d.B d.w d.T z

end Data
open Gap287.G41.Detector.Data

variable (M : ℕ) [NeZero M]

def panel (I : Finset ℕ) (f g : ℕ → ℂ) :=
  ∑ n ∈ I, ∑ m ∈ I, g m * f n * (star (units M (n:ℤ) (m:ℤ)) / (M:ℂ))

def fired (I : Finset ℕ) (f : ℕ → ℂ) (z : ℕ) :=
  ∑ n ∈ I, f n * e ((n:ℝ)*z/M)

theorem split (I : Finset ℕ) (f g : ℕ → ℂ) :
    panel M I f g = ∑ u : (ZMod M)ˣ,
      fired M I f (u : ZMod M).val * fired M I g (↑u⁻¹ : ZMod M).val / (M:ℂ) := by
  unfold panel
  simp only [openUnits,Int.cast_natCast,sum_div,mul_sum]
  conv_rhs =>
    enter [2,u]
    rw [fired,fired,sum_mul,sum_div]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  -- The same unit is used in both expansions.
  rw [sum_comm]
  conv_rhs =>
    enter [2,u]
    rw [mul_sum,sum_div]
  refine sum_congr rfl fun u _ => ?_
  refine sum_congr rfl fun n _ => ?_
  ring

theorem panel_eq {I : Finset ℕ} {d b : Data}
    (pd : d.Supported I) (pb : b.Supported I) (dm : d.s.M=M) (bm : b.s.M=M) :
    panel M I d.vec b.vec = ∑ u : (ZMod M)ˣ,
      d.wave (u : ZMod M).val * b.wave (↑u⁻¹ : ZMod M).val / (M:ℂ) := by
  rw [split]
  refine sum_congr rfl fun u _ => ?_
  have h := d.wave_eq pd (u : ZMod M).val
  have t := b.wave_eq pb (↑u⁻¹ : ZMod M).val
  rw [dm] at h
  rw [bm] at t
  unfold fired
  rw [h,t]

namespace Data
variable (d : Data)
local instance nz : NeZero (d.s.q*d.s.D) := ⟨(Nat.mul_pos d.s.qp d.s.dp).ne'⟩
def den : ℕ := d.s.q*d.s.D
def value (z : ℕ) (i : ZMod (d.s.q*d.s.D)) : ℂ :=
  ∫ η : ℝ, d.s.term d.B d.w d.T z i.val η
end Data

variable (a b : Data)
local instance neA : NeZero (a.s.q*a.s.D) := ⟨(Nat.mul_pos a.s.qp a.s.dp).ne'⟩
def expanded :=
  ∑ u : (ZMod M)ˣ, ∑ i : ZMod (a.s.q*a.s.D), ∑ j : ZMod (b.s.q*b.s.D),
    a.value (u : ZMod M).val i * b.value (↑u⁻¹ : ZMod M).val j /
    ((M:ℂ)*a.den*b.den)

theorem bridge {I : Finset ℕ}
    (pa : a.Supported I) (pb : b.Supported I) (am : a.s.M=M) (bm : b.s.M=M) :
    panel M I a.vec b.vec = expanded M a b := by
  rw [panel_eq M pa pb am bm,expanded]
  refine sum_congr rfl fun u _ => ?_
  rw [a.detectWave,b.detectWave,div_mul_div_comm,div_div,sum_mul,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  unfold Data.den Data.value
  ring

variable {ι κ : Type} (S : Finset ι) (T : Finset κ) (A : ι → Data) (B : κ → Data)
    (c : ι → ℂ) (d : κ → ℂ)

def series (n : ℕ) := ∑ i ∈ S, c i * (A i).vec n

theorem combine {I : Finset ℕ} (ha : ∀ i ∈ S, (A i).Supported I ∧ (A i).s.M=M)
    (hb : ∀ j ∈ T, (B j).Supported I ∧ (B j).s.M=M) :
    panel M I (series S A c) (series T B d) =
      ∑ i ∈ S, ∑ j ∈ T, c i*d j*expanded M (A i) (B j) := by
  have one (i) (hi : i ∈ S) (j) (hj : j ∈ T) :=
    bridge M (A i) (B j) (ha i hi).1 (hb j hj).1 (ha i hi).2 (hb j hj).2
  symm
  calc
    _ = ∑ i ∈ S, ∑ j ∈ T, c i*d j*panel M I (A i).vec (B j).vec := by
      exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [one i hi j hj]
    _ = _ := by
      unfold series panel
      simp only [mul_sum,sum_mul]
      rw [sum_comm]
      conv_lhs =>
        enter [2,j]
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      conv_lhs =>
        enter [2,j]
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      refine sum_congr rfl fun i _ => ?_
      ring

end Gap287.G41.Detector
end G41DetectPair

noncomputable section G41DetectAtom

/-! Join the opened positive Kloosterman coefficient to the translated
phase estimates. The representation is at one factorisation per level.
The inverse unit and both rotation residues are kept. -/
namespace Gap287.G41.Detector
open Finset MeasureTheory
open scoped Classical
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

theorem Block.actual (s : Block) : Trace.level s.x s.y s.b = s.M := by
  apply Nat.eq_of_mul_eq_mul_left s.gp
  rw [s.level,mul_comm s.G,s.gcd,Bridge.reducedModulus]

namespace Data
variable (d : Data)
def rowAt (z i : ℕ) : Shift.Row :=
  ⟨d.s.q,d.s.D,z,i,d.s.a,d.s.qp,d.s.dp⟩

structure Here (p : Shift.Frame) : Prop where
  x : p.x = d.s.x
  y : p.y = d.s.y
  b : p.b = d.s.b
  g : p.G = d.s.G
  t : p.T = d.T

structure Regular (J U V M N P : ℝ) : Prop where
  first : Shift.Window d.B.I d.B.f J U M
  second : Shift.Window d.B.K d.B.g J U N
  frequency : ∀ η : ℝ, Shift.Decay (d.w.a η) P (|η| / V)

variable {d} {J U V M N P : ℝ} {p : Shift.Frame}

theorem freq_eq (h : d.Here p) (z i : ℕ) (η : ℝ) :
    d.s.freq d.T z i η = Shift.angle p (d.rowAt z i) η := by
  unfold Block.freq Block.phase Shift.angle Shift.base Shift.Row.slope Bridge.phase
  simp only [rowAt,h.x,h.y,h.b,h.g,h.t]
  push_cast
  rfl

def Regular.kernel (h : d.Regular J U V M N P) : Shift.Kernel J U V :=
  ⟨false,d.B.I,d.B.K,d.B.f,d.B.g,d.w.a,M,N,P,h.first,h.second,h.frequency⟩

theorem exactTerm (h : d.Here p) (k : d.Regular J U V M N P) (z i : ℕ) (η : ℝ) :
    d.s.term d.B d.w d.T z i η = k.kernel.term p (d.rowAt z i) η := by
  unfold Block.term Shift.Kernel.term Shift.left Shift.right
  rw [h.x,h.y,freq_eq h]
  rfl

theorem occupied (h : d.Here p) {c l : ℤ}
    (ch : |(c:ℝ)| ≤ 2*J) (lh : |(l:ℝ)| ≤ 2*J) (p₀ : d.s.active c l)
    (u : 1 ≤ |(d.s.output c l:ℝ)/d.T|) (z i : ℕ) :
    Shift.Occupied p (d.rowAt z i) J := by
  refine ⟨c,l,ch,lh,?_⟩
  rw [d.s.outputValue c l p₀] at u
  have eq : ((p.y:ℝ)*c - p.x*l) * (d.rowAt z i).slope p =
      d.s.a * (d.s.det c l:ℝ)/(d.s.G*d.s.D:ℝ) / d.T := by
    simp only [rowAt,Shift.Row.slope,h.g,h.t,h.x,h.y,Block.det]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [eq]
  exact u
end Data
open Gap287.G41.Detector.Data

variable {a b : Data} {J U V m₁ m₂ m₃ n₁ n₂ n₃ : ℝ} {p : Shift.Frame} {box : Trace.Box}

structure Link (box : Trace.Box) (p : Shift.Frame) (a b : Data) : Prop where
  left : a.Here p
  right : b.Here p
  base : box.b = p.b
  first : box.m = a.den
  second : box.n = b.den
  r : box.r = a.s.q*a.s.a
  s : box.s = b.s.q*b.s.a

def pack (p : Shift.Frame) (h : a.Regular J U V m₁ m₂ m₃)
    (k : b.Regular J U V n₁ n₂ n₃) (C : ℝ) (w : ℂ) (z t i j : ℕ) :
    Shift.Atom J U V :=
  ⟨p,a.rowAt z i,b.rowAt t j,h.kernel,k.kernel,w,C⟩

variable (h : a.Regular J U V m₁ m₂ m₃) (k : b.Regular J U V n₁ n₂ n₃)

theorem matchPack (s : Link box p a b) (C : ℝ) (w : ℂ) (z t i j : ℕ) :
    let d := pack p h k C w z t i j
    Shift.Matches box d.p d.u d.v := ⟨s.base,s.first,s.second,s.r,s.s⟩

theorem denom (s : Link box p a b) (C : ℝ) (w : ℂ) (z t i j : ℕ) :
    let d := pack p h k C w z t i j
    Shift.Atom.divisor box (d.code ((0,0),(0,0))) =
      (a.s.M:ℂ)*a.den*b.den := by
  change ((box.m*box.n*Trace.level p.x p.y box.b:ℕ):ℂ) = _
  rw [s.base,s.first,s.second,s.left.x,s.left.y,s.left.b,a.s.actual]
  push_cast
  ring

local instance ne : NeZero (a.s.q*a.s.D) := ⟨(Nat.mul_pos a.s.qp a.s.dp).ne'⟩

theorem packed (s : Link box p a b) (C : ℝ) (w : ℂ) (z t : ℕ)
    (i : ZMod (a.s.q*a.s.D)) (j : ZMod (b.s.q*b.s.D)) :
    (pack p h k C w z t i.val j.val).value box =
      w * (a.value z i * b.value t j / ((a.s.M:ℂ)*a.den*b.den)) := by
  rw [Shift.Atom.value,denom h k s]
  unfold Data.value
  simp_rw [exactTerm s.left h,exactTerm s.right k]
  change w / _ * ((∫ η, h.kernel.term p (a.rowAt z i.val) η) *
    ∫ ξ, k.kernel.term p (b.rowAt t j.val) ξ) = _
  ring

theorem genuine (s : Link box p a b) {M : ℕ} [NeZero M] (ma : a.s.M = M)
    (mb : b.s.M = M) {I : Finset ℕ} (sa : a.Supported I) (sb : b.Supported I)
    (C : ℝ) (w : ℂ) :
    w * panel M I a.vec b.vec =
      ∑ u : (ZMod M)ˣ, ∑ i : ZMod (a.s.q*a.s.D), ∑ j : ZMod (b.s.q*b.s.D),
        (pack p h k C w (u:ZMod M).val (↑u⁻¹:ZMod M).val i.val j.val).value box := by
  rw [bridge M a b sa sb ma mb,expanded]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [packed h k s C w _ _ i j,ma]

end Gap287.G41.Detector
end G41DetectAtom
