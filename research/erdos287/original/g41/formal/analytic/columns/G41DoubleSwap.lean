import G41DoubleDesign

/-! Rebuild an admissible short pair after varying the two chosen
products. At the moving intersection retain the two original targets,
even if they differ. No assumption about a new CRT solution is needed. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open Gap287.G41.Projection
universe u v o₀ a₀ b₀ k₀
variable {I : Type u} {J : Type v} {O : Type o₀} {A₁ : Type a₀} {A₂ : Type b₀}
    {Label : Type k₀} {f : Family I J} {D N : ℕ} {W M : ℝ} {α : ℤ}
    {z : Allocation f D α} {β : ℕ → ℂ} {C : Finset ℕ}

variable {b : Blueprint z N O A₁ A₂}


theorem natClear {x y : ℕ} (h : IsCoprime (x:ℤ) (y:ℤ)) : x.Coprime y := by
  simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp h

namespace Seed
variable (s : Seed f D N) (z : Allocation f D α)

def left := (s.strip z).b₁*(s.strip z).d₁
def right := (s.strip z).b₂*(s.strip z).d₂
def overlap := delta (f.fst s.i) (f.snd s.i)
def core₁ := (f.fst s.i).s * (s.overlap * s.left z)
def core₂ := (f.snd s.i).s * (s.overlap * s.right z)

theorem one : (f.fst s.i).q = s.core₁ z * (s.strip z).a₁ := by
  rw [Atom.q,(s.strip z).left,core₁,left,overlap]
  ring

theorem two : (f.snd s.i).q = s.core₂ z * (s.strip z).a₂ := by
  rw [Atom.q,(s.strip z).right,core₂,right,overlap]
  ring

theorem separate : (s.left z).Coprime (s.right z) := by
  have a : s.left z ∣ (f.fst s.i).q := by
    rw [s.one z]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  have b : s.right z ∣ (s.strip z).other := by
    exact ⟨(s.strip z).a₂,by unfold right Stripped.other Stripped.rightMain; ring⟩
  exact ((s.strip z).original.of_dvd_left a).of_dvd_right b

theorem rotations :
    (s.params z).R = (((s.strip z).q*s.overlap*((s.strip z).d₁*(s.strip z).d₂)*s.g:ℕ):ℤ) := by
  change (((s.strip z).q:ℤ)*(s.overlap:ℤ)) *
    (((s.strip z).d₁*Stripped.extra₁ s.active:ℕ):ℤ) *
    (((s.strip z).d₂*Stripped.extra₂ s.active:ℕ):ℤ) = _
  rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul]
  congr 1
  calc
    _ = (s.strip z).q*s.overlap*((s.strip z).d₁*(s.strip z).d₂) *
        (Stripped.extra₁ s.active*Stripped.extra₂ s.active) := by ring
    _ = _ := by rw [Stripped.addExtras]

theorem fromUnit {x : ℕ} (h : IsCoprime (s.params z).R (x:ℤ)) :
    x.Coprime (s.strip z).d₁ ∧ x.Coprime (s.strip z).d₂ ∧ x.Coprime s.g := by
  rw [s.rotations z] at h
  have a := Nat.coprime_mul_iff_right.mp (natClear h.symm)
  have b := Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp a.1).2
  exact ⟨b.1,b.2,a.2⟩

/-- A candidate replacing only the chosen factors. The last two
congruences preserve both targets on the old common modulus. -/
structure Swap (k : Index I J) (x y : ℕ) : Prop where
  mem : k ∈ f.indices
  first : (f.fst k).s = (f.fst s.i).s
  second : (f.snd k).s = (f.snd s.i).s
  lhs : (f.fst k).r = s.overlap * (s.left z * x)
  rhs : (f.snd k).r = s.overlap * (s.right z * y)
  leftTarget : (f.fst k).c ≡ (f.fst s.i).c [MOD common (f.fst s.i) (f.snd s.i)]
  rightTarget : (f.snd k).c ≡ (f.snd s.i).c [MOD common (f.fst s.i) (f.snd s.i)]

namespace Swap
variable {s z} {x y : ℕ} {k : Index I J} (a : s.Swap z k x y)
include a

theorem deltaEq (u : x.Coprime y) (l : (s.left z).Coprime y)
    (r : (s.right z).Coprime x) :
    delta (f.fst k) (f.snd k) = s.overlap := by
  have c : (s.left z * x).Coprime (s.right z * y) :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨s.separate z,l⟩,
      Nat.coprime_mul_iff_right.mpr ⟨r.symm,u⟩⟩
  rw [delta,a.lhs,a.rhs,Nat.gcd_mul_left,c.gcd_eq_one,mul_one]

theorem commonEq' (e : delta (f.fst k) (f.snd k) = s.overlap) :
    common (f.fst k) (f.snd k) = common (f.fst s.i) (f.snd s.i) := by
  have m := (s.strip z).same
  have n := a.first.trans (m.trans a.second.symm)
  rw [commonEq n,commonEq m,e,a.first,overlap]

theorem preserves (e : delta (f.fst k) (f.snd k) = s.overlap)
    (ux : (s.g*s.l).Coprime x) (uy : (s.g*s.r).Coprime y) :
    Active D (f.fst k) (f.snd k) s.g s.l s.r := by
  have m := s.active
  refine ⟨m.gp,m.small,e.trans_le m.delt,m.distinct,m.primitive,?_,?_,?_⟩
  · have cp := m.compatible.1
    rw [s.one z] at cp
    rw [Atom.q,a.first,a.lhs,← mul_assoc _ _ x,← mul_assoc _ _ x]
    exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_right.mp cp).1,ux⟩
  · have cp := m.compatible.2.1
    rw [s.two z] at cp
    rw [Atom.q,a.second,a.rhs,← mul_assoc _ _ y,← mul_assoc _ _ y]
    exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_right.mp cp).1,uy⟩
  rw [a.commonEq' e]
  exact (a.leftTarget.mul_right _).trans
    (m.compatible.2.2.trans (a.rightTarget.mul_right _).symm)

theorem admitting (ux : IsCoprime (s.params z).R (x:ℤ))
    (uy : IsCoprime (s.params z).R (y:ℤ))
    (cross : x.Coprime y)
    (xl : IsCoprime (x:ℤ) (s.params z).n) (yr : IsCoprime (y:ℤ) (s.params z).m)
    (xb : IsCoprime (x:ℤ) (s.params z).b₂) (yb : IsCoprime (y:ℤ) (s.params z).b₁) :
    Active D (f.fst k) (f.snd k) s.g s.l s.r := by
  obtain ⟨_,xd,xg⟩ := s.fromUnit z ux
  obtain ⟨yd,_,yg⟩ := s.fromUnit z uy
  have u : x.Coprime (s.right z) := Nat.coprime_mul_iff_right.mpr
    ⟨natClear xb,xd⟩
  have v : y.Coprime (s.left z) := Nat.coprime_mul_iff_right.mpr
    ⟨natClear yb,yd⟩
  exact a.preserves (a.deltaEq cross v.symm u.symm)
    (Nat.coprime_mul_iff_right.mpr ⟨xg,natClear xl⟩).symm
    (Nat.coprime_mul_iff_right.mpr ⟨yg,natClear yr⟩).symm

#print axioms admitting
end Swap

def update {k : Index I J} (mem : k ∈ f.indices)
    (act : Active D (f.fst k) (f.snd k) s.g s.l s.r) : Seed f D N :=
  ⟨k,s.g,s.l,s.r,mem,s.gm,s.lm,s.rm,act⟩

theorem rebuild {d : Panel A₁ A₂} {k : Index I J} {i : A₁} {j : A₂}
    (al : Aligned (s.params z) d.p) (hi : i ∈ d.left) (hj : j ∈ d.right)
    (a : s.Swap z k (d.one i) (d.two j)) (own : d.Own (s.params z) i j) :
    Active D (f.fst k) (f.snd k) s.g s.l s.r := by
  have x := d.unit₁ i hi
  have y := d.unit₂ j hj
  rw [← al.period] at x y
  exact a.admitting x y (d.cross _ hi _ hj) own.1 own.2.1 own.2.2.1 own.2.2.2

#print axioms rebuild
end Seed
end Gap287.G41.Double
