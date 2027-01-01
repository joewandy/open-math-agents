import G41DoublePoisson
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationCRT

/-! A common short divisor need not be prime or squarefree. Split every
prime power to a side on which the reduced short argument is invertible.
This keeps the exact first Poisson character at a dilated modulus. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000


theorem allocate (m g : ℕ) (gp : 0 < g) :
    ∃ a b : ℕ, a*b = g ∧ a.Coprime b ∧ a.Coprime m ∧ ∀ n, m.Coprime n → b.Coprime n := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases e : g = 1
    · exact ⟨1,1,by simp [e]⟩
    obtain ⟨p,pp,t,d⟩ := Nat.exists_prime_and_dvd e
    have tp : 0 < t := Nat.pos_of_mul_pos_left (d ▸ gp : 0 < p*t)
    have lt : t < g := by
      rw [d]
      simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt tp
    obtain ⟨a,b,f,c,u,v⟩ := ih t lt tp
    by_cases zm : p ∣ m
    · have xa := u.of_dvd_right zm
      exact ⟨a,p*b,by rw [mul_left_comm,f,d],Nat.coprime_mul_iff_right.mpr ⟨xa,c⟩,u,
        fun n mn => Nat.coprime_mul_iff_left.mpr ⟨mn.of_dvd_left zm,v n mn⟩⟩
    have pm := pp.coprime_iff_not_dvd.mpr zm
    exact ⟨p*a,b,by rw [mul_assoc,f,d],Nat.coprime_mul_iff_left.mpr ⟨(v p pm.symm).symm,c⟩,
      Nat.coprime_mul_iff_left.mpr ⟨pm,u⟩,v⟩

/-- The split of a fixed g depends only on the first reduced short index.
It is independent of the second index and of every modulus and label. -/
structure Fragments (g l : ℕ) where
  a : ℕ
  b : ℕ
  ab : a*b = g
  disjoint : a.Coprime b
  left : a.Coprime l
  every : ∀ n, l.Coprime n → b.Coprime n

theorem fragmentsExist (g l : ℕ) (gp : 0 < g) : Nonempty (Fragments g l) := by
  obtain ⟨a,b,f,c,u,v⟩ := allocate l g gp
  exact ⟨⟨a,b,f,c,u,v⟩⟩

def fragments (g l : ℕ) (gp : 0 < g) := Classical.choice (fragmentsExist g l gp)

/-- All chosen factors depend only on the original two short indices. -/
structure Split (m n : ℕ) where
  g : ℕ
  a : ℕ
  b : ℕ
  l : ℕ
  r : ℕ
  gp : 0 < g
  gcd : g = Nat.gcd m n
  ab : a*b = g
  disjoint : a.Coprime b
  left : a.Coprime l
  right : b.Coprime r
  first : g*l = m
  second : g*r = n
  primitive : l.Coprime r

variable {x y : Atom} {m n : ℕ}

theorem existsSplit (p : 0 < m) (n : ℕ) : Nonempty (Split m n) := by
  have gp := Nat.gcd_pos_of_pos_left n p
  have c := Nat.coprime_div_gcd_div_gcd gp
  let h := fragments _ (m/Nat.gcd m n) gp
  exact ⟨⟨_,h.a,h.b,_,_,gp,rfl,h.ab,h.disjoint,h.left,h.every _ c,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),c⟩⟩

def splitAt (m n : ℕ) (p : 0 < m) : Split m n :=
  Classical.choice (existsSplit p n)

def residue (z : Match x y m n) :=
  mergedRootResidue x.q y.q (longInverseResidue x.q x.c m)
    (longInverseResidue y.q y.c n) ((matchInverse z.1 z.2.1).mpr z.2.2)

theorem rootHits (z : Match x y m n) :
    Hit x (residue z) m ∧ Hit y (residue z) n := by
  have a := mergedRootResidue_spec x.q y.q (longInverseResidue x.q x.c m)
    (longInverseResidue y.q y.c n) ((matchInverse z.1 z.2.1).mpr z.2.2)
  exact ⟨(a.1.mul_right _).trans (longInverseResidue_spec _ _ _ x.unit z.1),
    (a.2.mul_right _).trans (longInverseResidue_spec _ _ _ y.unit z.2.1)⟩

namespace Split
variable (p : Split m n)
instance nz : NeZero p.g := ⟨p.gp.ne'⟩

theorem units (z : Match x y m n) :
    p.g.Coprime (period x y) ∧ p.l.Coprime x.q ∧ p.r.Coprime y.q := by
  have u := z.1
  have v := z.2.1
  rw [← p.first,Nat.coprime_mul_iff_left] at u
  rw [← p.second,Nat.coprime_mul_iff_left] at v
  have a : p.g.Coprime (x.q*y.q) := Nat.coprime_mul_iff_right.mpr ⟨u.1,v.1⟩
  exact ⟨a.of_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)),u.2,v.2⟩

theorem compatible (z : Match x y m n) : Match x y p.l p.r := by
  have a := z.1
  have b := z.2.1
  have c := z.2.2
  rw [← p.first,Nat.coprime_mul_iff_left] at a
  rw [← p.second,Nat.coprime_mul_iff_left] at b
  have raw : x.c * (p.g*p.r) ≡ y.c * (p.g*p.l) [MOD common x y] := by
    rw [p.first,p.second]
    exact c
  rw [mul_left_comm x.c,mul_left_comm y.c] at raw
  have e := a.1.of_dvd_right (Nat.gcd_dvd_left x.q y.q)
  exact ⟨a.2,b.2,Nat.ModEq.cancel_left_of_coprime e.symm.gcd_eq_one raw⟩

theorem separate (z : Match x y m n) (ne : m ≠ n)
    (eq : x.s = y.s) (base : x.c ≡ y.c [MOD x.s]) :
    p.l ≠ p.r ∧ p.r ≡ p.l [MOD x.s] ∧ x.c*p.r ≡ y.c*p.l [MOD x.s*delta x y] := by
  have k := p.compatible z
  exact ⟨fun h => ne (p.first.symm.trans ((congrArg (p.g * ·) h).trans p.second)),
    matchClass eq base k,by rw [← commonEq eq]; exact k.2.2⟩

def phases (x y : Atom) (u : ℕ) :=
  Hit x u p.l ∧ Hit y u p.r ∧ u*p.l ≡ 0 [MOD p.a] ∧ u*p.r ≡ 0 [MOD p.b]

theorem lifted (z : Match x y m n) :
    p.phases x y (p.g * residue z) := by
  have h := rootHits z
  refine ⟨?_,?_,Nat.modEq_zero_iff_dvd.mpr ?_,Nat.modEq_zero_iff_dvd.mpr ?_⟩
  · unfold Hit
    rw [mul_comm p.g,mul_assoc,p.first]
    exact h.1
  · unfold Hit
    rw [mul_comm p.g,mul_assoc,p.second]
    exact h.2
  · rw [← p.ab]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  rw [← p.ab]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

theorem phasesIff (z : Match x y m n) (u : ℕ) :
    p.phases x y u ↔ u ≡ p.g * residue z [MOD p.g * period x y] := by
  have h := p.lifted z
  obtain ⟨fg,l,r⟩ := p.units z
  constructor
  · intro q
    have a := Nat.ModEq.cancel_right_of_coprime p.left.gcd_eq_one
      (q.2.2.1.trans h.2.2.1.symm)
    have b := Nat.ModEq.cancel_right_of_coprime p.right.gcd_eq_one
      (q.2.2.2.trans h.2.2.2.symm)
    have d := (Nat.modEq_and_modEq_iff_modEq_mul p.disjoint).mp ⟨a,b⟩
    rw [p.ab] at d
    exact (Nat.modEq_and_modEq_iff_modEq_mul fg).mp ⟨d,Nat.mod_lcm
      (Nat.ModEq.cancel_right_of_coprime l.symm.gcd_eq_one (q.1.trans h.1.symm))
      (Nat.ModEq.cancel_right_of_coprime r.symm.gcd_eq_one (q.2.1.trans h.2.1.symm))⟩
  intro q
  obtain ⟨g,k⟩ := (Nat.modEq_and_modEq_iff_modEq_mul fg).mpr q
  have f := (k.of_dvd (Nat.dvd_lcm_left x.q y.q)).mul_right p.l
  have t := (k.of_dvd (Nat.dvd_lcm_right x.q y.q)).mul_right p.r
  have da : p.a ∣ p.g := p.ab ▸ dvd_mul_right _ _
  have db : p.b ∣ p.g := p.ab ▸ dvd_mul_left _ _
  exact ⟨f.trans h.1,t.trans h.2.1,
    ((g.of_dvd da).mul_right _).trans h.2.2.1,((g.of_dvd db).mul_right _).trans h.2.2.2⟩

theorem phaseEq (z : Match x y m n) (h : ℤ) :
    pairedCRTPhase x.q y.q x.c y.c m n h =
      ZMod.stdAddChar ((h : ZMod (p.g*period x y)) *
        ((p.g * residue z : ℕ) : ZMod (p.g*period x y))) :=
  pairedCRTPhase_dilate p.g x.q y.q x.c y.c m n z.1 z.2.1
    ((matchInverse z.1 z.2.1).mpr z.2.2) h

theorem frequency (z : Match x y m n) (w : Window) (h : ℤ) :
    freq w x y m n h =
      (period x y:ℂ)⁻¹ * (𝓕 w.ψ) ((h:ℝ) / period x y) *
        ZMod.stdAddChar ((h : ZMod (p.g*period x y)) *
          ((p.g * residue z : ℕ) : ZMod (p.g*period x y))) := by
  rw [freqEq,p.phaseEq z]

#print axioms existsSplit
#print axioms compatible
#print axioms separate
#print axioms phasesIff
#print axioms frequency
end Split
end Gap287.G41.Double
