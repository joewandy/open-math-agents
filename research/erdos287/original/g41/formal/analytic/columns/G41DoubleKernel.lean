import Erdos287.RootDistributionReduction.GammaDispersion.MixedSymmetry
import Erdos287.RootDistributionReduction.GammaDispersion.Nonzero
import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.PairTail
import Erdos287.RootDistributionReduction.PrefixZeroMode.FixedShortAverage
import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioSchur

/-! The first square with independent, possibly overlapping moving moduli.
The common target is required only modulo the shared part. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

/-- A labelled inside modulus. The auxiliary and main factors are both included in r. -/
structure Atom where
  s : ℕ
  r : ℕ
  c : ℕ
  sp : 0 < s
  rp : 0 < r
  unit : c.Coprime (s*r)

def Atom.q (x : Atom) := x.s * x.r
theorem Atom.qp (x : Atom) : 0 < x.q := Nat.mul_pos x.sp x.rp
instance Atom.nz (x : Atom) : NeZero x.q := ⟨x.qp.ne'⟩

def delta (x y : Atom) := Nat.gcd x.r y.r
def common (x y : Atom) := Nat.gcd x.q y.q
def period (x y : Atom) := Nat.lcm x.q y.q
theorem deltaPos (x y : Atom) : 0 < delta x y := Nat.gcd_pos_of_pos_left y.r x.rp
theorem commonPos (x y : Atom) : 0 < common x y := Nat.gcd_pos_of_pos_left y.q x.qp
theorem periodPos (x y : Atom) : 0 < period x y := Nat.lcm_pos x.qp y.qp
instance commonNZ (x y : Atom) : NeZero (common x y) := ⟨(commonPos x y).ne'⟩
instance periodNZ (x y : Atom) : NeZero (period x y) := ⟨(periodPos x y).ne'⟩

/-- The long majorant after extending over all integer points. -/
structure Window where
  ψ : 𝓢(ℝ, ℂ)
  Y : ℕ
  M : ℝ
  C : ℝ
  mp : 0 < M
  cp : 1 ≤ C
  size : (Y:ℝ) ≤ M * C
  supp : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0
  real : ∀ x : ℝ, star (ψ x) = ψ x
  pos : ∀ u ∈ Icc 0 Y, 0 ≤ (ψ u).re
  bounded : ∀ u ∈ Icc 0 Y, ‖ψ u‖ ≤ 1
  mass : (∫ x : ℝ, ‖ψ x‖) ≤ M * C
  deriv : M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * C

def Window.vol (w : Window) : ℂ := ∫ x : ℝ, w.ψ x
theorem Window.volume (w : Window) : ‖w.vol‖ ≤ w.M*w.C :=
  (norm_integral_le_integral_norm _).trans w.mass
theorem Window.c0 (w : Window) : 0 ≤ w.C := zero_le_one.trans w.cp

def Hit (x : Atom) (u n : ℕ) := u * n ≡ x.c [MOD x.q]

def Match (x y : Atom) (m n : ℕ) : Prop :=
  m.Coprime x.q ∧ n.Coprime y.q ∧ x.c*n ≡ y.c*m [MOD common x y]

def ratio (x y : Atom) : (ZMod (common x y))ˣ :=
  rootRatioClass (common x y) x.c y.c (x.unit.of_dvd_right (Nat.gcd_dvd_left x.q y.q))
    (y.unit.of_dvd_right (Nat.gcd_dvd_right x.q y.q))

variable {x y : Atom} {m n u : ℕ}

theorem commonEq (e : x.s = y.s) : common x y = x.s * delta x y := by
  rw [common,Atom.q,Atom.q,← e,Nat.gcd_mul_left,delta]

theorem periodEq (e : x.s = y.s) : period x y * delta x y = x.s * x.r * y.r := by
  apply Nat.eq_of_mul_eq_mul_left x.sp
  have p := Nat.gcd_mul_lcm x.q y.q
  change common x y * period x y = x.q * y.q at p
  rw [commonEq e,Atom.q,Atom.q,← e] at p
  exact (by ring : x.s * (period x y * delta x y) = x.s * delta x y * period x y).trans
    (p.trans (by ring))

theorem hitUnits (h : Hit x u n) : u.Coprime x.q ∧ n.Coprime x.q := by
  have a : (u:ZMod x.q) * (n:ZMod x.q) = (x.c:ZMod x.q) := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have b : IsUnit ((u:ZMod x.q) * (n:ZMod x.q)) := a.symm ▸
    (ZMod.isUnit_iff_coprime x.c x.q).mpr x.unit
  exact ⟨(ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left b),
    (ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_right b)⟩

theorem hitsMatch (h : Hit x u m) (k : Hit y u n) : Match x y m n := by
  refine ⟨(hitUnits h).2,(hitUnits k).2,?_⟩
  have p := (Nat.ModEq.of_dvd (Nat.gcd_dvd_left x.q y.q) h).symm.mul_right n
  have q := (Nat.ModEq.of_dvd (Nat.gcd_dvd_right x.q y.q) k).mul_right m
  rw [Nat.mul_right_comm u m n] at p
  exact p.trans q

theorem matchInverse (a : m.Coprime x.q) (b : n.Coprime y.q) :
    (longInverseResidue x.q x.c m ≡ longInverseResidue y.q y.c n [MOD common x y]) ↔
      x.c*n ≡ y.c*m [MOD common x y] :=
  inverse_compatibility_iff_cross _ _ _ _ _ _ x.unit y.unit a b

theorem matchClass (e : x.s = y.s) (p : x.c ≡ y.c [MOD x.s]) (h : Match x y m n) :
    n ≡ m [MOD x.s] := by
  have t := Nat.ModEq.of_dvd (show x.s ∣ common x y by rw [commonEq e]; exact dvd_mul_right _ _) h.2.2
  have u : x.c.Coprime x.s := x.unit.of_dvd_right (dvd_mul_right _ _)
  exact Nat.ModEq.cancel_left_of_coprime u.symm.gcd_eq_one (t.trans (p.symm.mul_right m))

def column (N : ℕ) (β : ℕ → ℂ) (x : Atom) (u : ℕ) : ℂ :=
  unitShortColumn (Icc 1 N) β x.q x.c u

theorem columnEq (N : ℕ) (β : ℕ → ℂ) (x : Atom) (u : ℕ) :
    column N β x u = ∑ n ∈ Icc 1 N, β n * ((if Hit x u n then 1 else 0) -
      (x.q.totient:ℂ)⁻¹ * (if u.Coprime x.q ∧ n.Coprime x.q then 1 else 0)) := by
  unfold column unitShortColumn
  apply sum_congr rfl
  intro n _
  have t : (u : ZMod x.q) * (n : ZMod x.q) = (x.c : ZMod x.q) ↔ Hit x u n := by
    rw [← Nat.cast_mul]
    exact ZMod.natCast_eq_natCast_iff _ _ _
  have b : IsUnit ((u : ZMod x.q) * (n : ZMod x.q)) ↔ u.Coprime x.q ∧ n.Coprime x.q := by
    rw [← Nat.cast_mul,ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_left]
  simp only [typeIResidueTest,Int.cast_natCast,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast,t,b,apply_ite,Complex.ofReal_one,Complex.ofReal_zero]
  split_ifs <;> rfl

def product (N : ℕ) (β : ℕ → ℂ) (K : ℕ → ℕ → ℂ) :=
  ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, β m * star (β n) * K m n

def pair (w : Window) (N : ℕ) (β : ℕ → ℂ) (x y : Atom) : ℂ :=
  ∑ u ∈ Icc 0 w.Y, w.ψ u * (column N β x u * star (column N β y u))

def main (w : Window) (N : ℕ) (β : ℕ → ℂ) (x y : Atom) : ℂ :=
  (period x y:ℂ)⁻¹ * w.vol * ratioError (Icc 1 N) (Icc 1 N)
    (coprimeCoefficient x.q β) (coprimeCoefficient y.q (fun n => star (β n)))
    (common x y) (ratio x y)

def freq (w : Window) (x y : Atom) (m n : ℕ) (h : ℤ) :=
  pairDispersionFrequency (true,true) w.ψ x.q y.q x.c y.c m n h

def omitted (w : Window) (x y : Atom) (m n : ℕ) (b : Bool × Bool) :=
  ∑' h : ℤ, if h = 0 then 0 else pairDispersionFrequency b w.ψ x.q y.q x.c y.c m n h

def rounding (w : Window) (x y : Atom) (m n : ℕ) :=
  -omitted w x y m n (true,false) - omitted w x y m n (false,true) +
    omitted w x y m n (false,false)

def actual (w : Window) (x y : Atom) (m n : ℕ) :=
  omitted w x y m n (true,true)

def shortFreq (w : Window) (H : ℝ) (x y : Atom) (m n : ℕ) :=
  ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊, if h = 0 then 0 else freq w x y m n h

#print axioms periodEq
#print axioms matchClass
#print axioms columnEq
end Gap287.G41.Double
