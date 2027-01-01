import G41DoubleDet
import G41DoubleColour
import Erdos287.RoughMoebius.ForbiddenPrimes

/-! Fresh colours are imposed only on the chosen stripped factors.
Use their componentwise greatest common divisors in the next square. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open Gap287.G41.Projection
universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

universe κ₀
variable {W : ℝ} {α : ℤ} {K : Type κ₀} {z : Allocation f D α}

namespace Stripped
variable {x y : Atom} (b : Stripped x y α)

theorem oneDiv : b.a₁ ∣ x.q := by
  rw [b.first]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem twoDiv : b.a₂ ∣ b.other :=
  dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem onePos : 0 < b.a₁ := Nat.pos_of_dvd_of_pos b.oneDiv x.qp

theorem twoPos : 0 < b.a₂ := Nat.pos_of_dvd_of_pos (b.twoDiv.trans b.remaining) y.qp

theorem separated : b.a₁.Coprime b.a₂ :=
  (b.original.of_dvd_left b.oneDiv).of_dvd_right b.twoDiv

theorem deltaSeparated : (delta x y).Coprime b.a₂ :=
  (b.original.of_dvd_left (show delta x y ∣ x.q from
    (Nat.gcd_dvd_left x.r y.r).trans (dvd_mul_left _ _))).of_dvd_right b.twoDiv

theorem cost :
    (2:ℕ)^(b.a₁.primeFactors ∪ b.a₂.primeFactors).card ≤ (period x y).divisors.card := by
  have nz := (periodPos x y).ne'
  have m := Nat.primeFactors_mono (b.oneDiv.trans (Nat.dvd_lcm_left x.q y.q)) nz
  have n := Nat.primeFactors_mono ((b.twoDiv.trans b.remaining).trans
    (Nat.dvd_lcm_right x.q y.q)) nz
  exact (Nat.pow_le_pow_right (by decide)
    (card_le_card (union_subset m n))).trans
    (Erdos287.RoughMoebius.two_pow_primeFactors_card_le nz)

end Stripped

namespace Event
variable (t u : Event f D N W) (b : Allocation f D α)

def red := (t.strip b).a₁.primeFactors
def blue := (t.strip b).a₂.primeFactors

def allowed (C : Finset ℕ) := Colour.permits (t.red b) (t.blue b) C

theorem disjoint : Disjoint (t.red b) (t.blue b) :=
  (t.strip b).separated.disjoint_primeFactors

theorem feeBound (a : Layout w f D F H U P S R) :
    ‖Colour.fee (t.red b) (t.blue b)‖ ≤ P := by
  have h := (Nat.cast_le (α:=ℝ)).mpr (t.strip b).cost
  rw [Colour.fee,norm_pow,Complex.norm_ofNat]
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact h.trans (a.periods _ t.mem.1)

theorem coloured {C : Finset ℕ} (ht : t.allowed b C) (hu : u.allowed b C) :
    IsCoprime (t.row b).a₁ (u.row b).a₂ := by
  apply intCoprime
  apply (Nat.disjoint_primeFactors (t.strip b).onePos.ne' (u.strip b).twoPos.ne').mp
  exact Disjoint.mono_left ht.1 hu.2.symm

def parts :=
  gcdParts (t.strip b).a₁ (t.strip b).a₂ (u.strip b).a₁ (u.strip b).a₂

theorem factors : Factors (t.parts u b) (t.row b) (u.row b) :=
  partsSpec (t.strip b).twoPos (u.strip b).twoPos rfl rfl rfl rfl

#print axioms factors
#print axioms feeBound
end Event

theorem Grouping.clear (a : Grouping z N W K) {t u : Event f D N W} {k : K}
    (ht : t ∈ a.fibre k) (hu : u ∈ a.fibre k) {C : Finset ℕ}
    (ct : t.allowed z C) (cu : u.allowed z C) :
    IsCoprime ((t.parts u z).U (a.plane k)) (t.parts u z).V := by
  have m : IsCoprime (t.exterior z).Δ (t.row z).a₂ := intCoprime (t.strip z).deltaSeparated
  have n : IsCoprime (u.exterior z).Δ (u.row z).a₂ := intCoprime (u.strip z).deltaSeparated
  rw [a.planeEq ht] at m
  rw [a.planeEq hu] at n
  exact splitCoprime (t.factors u z) (((m.mul_right n).mul_left
    ((t.coloured t z ct ct).mul_right (t.coloured u z ct cu))).mul_left
    ((u.coloured t z cu ct).mul_right (u.coloured u z cu cu)))

#print axioms Grouping.clear
end Gap287.G41.Double
