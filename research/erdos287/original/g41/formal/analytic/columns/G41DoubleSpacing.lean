import G41DoubleSplit

/-! Concrete determinant data for the existing spacing and trace theorems.
The two extra dilation factors enter the product D. -/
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

namespace Event
variable (t u : Event f D N W) (b : Allocation f D α)

def product : ℕ := (t.strip b).a₁ * (t.strip b).a₂

def aux : ℕ := (t.strip b).d₁ * (t.strip b).d₂ * t.g

theorem productPos : 0 < t.product b :=
  Nat.mul_pos (t.strip b).onePos (t.strip b).twoPos

theorem productInt : (t.row b).a = ((t.product b:ℕ):ℤ) := (Nat.cast_mul _ _).symm

theorem auxInt : (t.exterior b).d₁*(t.exterior b).d₂ = ((t.aux b:ℕ):ℤ) := by
  change (((t.strip b).d₁*Stripped.extra₁ t.active:ℕ):ℤ) *
    (((t.strip b).d₂*Stripped.extra₂ t.active:ℕ):ℤ) = _
  unfold aux
  rw [← Nat.cast_mul]
  congr 1
  calc
    _ = (t.strip b).d₁ * (t.strip b).d₂ *
        (Stripped.extra₁ t.active * Stripped.extra₂ t.active) := by ring
    _ = _ := by rw [Stripped.addExtras]

theorem commonPos : 0 < (t.parts u b).G := by
  have a := Nat.gcd_pos_of_pos_left (u.strip b).a₁ (t.strip b).onePos
  have c := Nat.gcd_pos_of_pos_left (u.strip b).a₂ (t.strip b).twoPos
  unfold Projection.Split.G parts
  exact mul_pos (Int.natCast_pos.mpr a) (Int.natCast_pos.mpr c)

theorem commonGcd {C : Finset ℕ} (ct : t.allowed b C) (cu : u.allowed b C) :
    (t.row b).a.gcd (u.row b).a = (t.parts u b).G.natAbs := by
  have f := t.factors u b
  apply commonFactor f
  · exact intCoprime (Nat.coprime_div_gcd_div_gcd
      (Nat.gcd_pos_of_pos_left (u.strip b).a₁ (t.strip b).onePos))
  · exact intCoprime (Nat.coprime_div_gcd_div_gcd
      (Nat.gcd_pos_of_pos_left (u.strip b).a₂ (t.strip b).twoPos))
  · have a := t.coloured u b ct cu
    rw [f.a₁,f.a₂'] at a
    exact a.of_mul_left_right.of_mul_right_right
  have a := (u.coloured t b cu ct).symm
  rw [f.a₂,f.a₁'] at a
  exact a.of_mul_left_right.of_mul_right_right

theorem shiftNonzero : (t.exterior b).t ≠ 0 := by
  intro e
  have h := (t.supplies b).1.diff
  rw [e,mul_zero,sub_eq_zero] at h
  exact t.active.distinct (Int.ofNat_inj.mp h)

theorem shiftBound :
    ((f.fst t.i).s:ℤ) * |(t.exterior b).t| ≤ (N/t.g:ℕ) := by
  have h := (t.supplies b).1.diff
  have l := (mem_Icc.mp t.mem.2.2.1).2
  have r := (mem_Icc.mp t.mem.2.2.2.1).2
  have s : (t.exterior b).S = ((f.fst t.i).s:ℤ) :=
    (Nat.cast_mul _ _).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) (t.strip b).shared.symm)
  rw [s] at h
  rw [← abs_of_nonneg (Int.natCast_nonneg (f.fst t.i).s),← abs_mul,← h]
  change |(t.l:ℤ)-t.r| ≤ ((N/t.g:ℕ):ℤ)
  rw [abs_le]
  constructor <;> omega

#print axioms commonGcd
#print axioms shiftBound
end Event

namespace Grouping
variable (a : Grouping z N W K) {k : K} {t u : Event f D N W} {C : Finset ℕ}

theorem spacing (ht : t ∈ a.fibre k) (hu : u ∈ a.fibre k)
    (ct : t.allowed z C) (cu : u.allowed z C) (az : α ≠ 0)
    (hn : (t.row z).h*(u.row z).a - (u.row z).h*(t.row z).a ≠ 0) :
    let p := a.plane k
    let s := t.parts u z
    let x := t.product z
    let y := u.product z
    let det₀ := s.det (t.row z) (u.row z)
    Spacing.Eqn (Spacing.a₀ (x,y)) (Spacing.b₀ (x,y)) det₀ ⟨t.h,u.h,t.aux z⟩ ∧
      det₀ ≠ 0 ∧ p.q*p.Δ ∣ det₀ ∧ x ∣ (s.U p*s.V).natAbs ∧ y ∣ (s.U p*s.V).natAbs ∧
      p.t.natAbs ∣ (p.α*p.t*det₀).natAbs ∧ (p.α*p.t*det₀).natAbs ≠ 0 := by
  have e₁ := t.kept z
  have e₂ := u.kept z
  have e₃ := t.nonzero z
  have au := t.auxInt z
  have hα : (t.exterior z).α*(t.exterior z).t ≠ 0 := mul_ne_zero az (t.shiftNonzero z)
  have unit := t.unit z
  rw [a.planeEq ht] at e₁ e₃ au hα unit
  rw [a.planeEq hu] at e₂
  rw [(pieces (t.factors u z)).1] at unit
  exact Bridge.toSpacing e₁ e₂ (t.factors u z) (t.productInt z) (u.productInt z)
    au e₃ unit.of_mul_right_left (t.commonPos u z) (t.commonGcd u z ct cu) hn hα

theorem modulus (ht : t ∈ a.fibre k)
    (ct : t.allowed z C) (cu : u.allowed z C) (b : ℕ) :
    ((Trace.level (t.product z) (u.product z) (delta (f.fst t.i) (f.snd t.i)*b):ℕ):ℤ) =
      (t.parts u z).U (a.plane k)*(t.parts u z).V*b := by
  rw [← a.planeEq ht]
  exact Bridge.actualModulus (t.factors u z) (t.productInt z) (u.productInt z)
    (t.commonPos u z) (t.commonGcd u z ct cu) (Nat.cast_mul _ _)

#print axioms spacing
#print axioms modulus
end Grouping
end Gap287.G41.Double
