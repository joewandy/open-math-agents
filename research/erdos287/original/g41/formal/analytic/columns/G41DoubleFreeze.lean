import G41Bridge
import Erdos287.DivisorTuples

/-! Build the integer projection data canonically. All auxiliary correction
coefficients and the exterior inverse are functions of the exterior data.
The choice of frozen residue uses only the frequency, the product of the
inner factors and the exterior modulus. -/
noncomputable section
namespace Gap287.G41.Double
open Gap287.G41.Projection
open scoped Classical
set_option maxHeartbeats 2400000

def chooseResidue (n Q t : ℤ) :=
  (if h : IsCoprime n Q then Classical.choose (Projection.solve h t) else 0) % Q

theorem chooseSpec {n Q : ℤ} (h : IsCoprime n Q) (t : ℤ) :
    n * chooseResidue n Q t ≡ t [ZMOD Q] := by
  rw [chooseResidue,dite_eq_left h]
  let C := Classical.choose (Projection.solve h t)
  have e : C % Q ≡ C [ZMOD Q] := Int.emod_emod_of_dvd C (dvd_refl Q)
  exact (e.mul_left n).trans (Classical.choose_spec (Projection.solve h t))

theorem chooseBounds (n Q t : ℤ) (p : 0 < Q) :
    0 ≤ chooseResidue n Q t ∧ chooseResidue n Q t < Q :=
  ⟨Int.emod_nonneg _ p.ne',Int.emod_lt_of_pos _ p⟩

def frozen (p : Base) (r : Row) := chooseResidue r.a p.R r.h

def corrected (p : Base) (j : ℤ) : Base :=
  {p with j := j
          C₁ := chooseResidue (p.n*p.Y*p.d₂) p.P (p.β-p.α)
          C₂ := chooseResidue (p.m*p.Y*p.P) p.d₂ (p.γ-p.α)
          I := chooseResidue (p.Δ*p.d₁*p.z) (p.d₂*p.c) 1}

def projectedRow (p : Base) (r : Row) (j : ℤ) : Row :=
  {r with J := chooseResidue (A p r*p.m) (B p r*p.n) 1
          k := (r.h - j*r.a) / (p.d₁*p.d₂)}

def innerInverse (p : Base) (r : Row) :=
  chooseResidue (p.Δ*r.a₁*p.z) (r.a₂*p.c) 1

structure Unfrozen (p : Base) (r : Row) : Prop where
  diff : p.n-p.m = p.S*p.t
  nz : L p r*p.n ≠ 0
  clear₁ : IsCoprime (p.s*p.b₁*r.a₁) p.P
  clear₂ : IsCoprime (p.b₂*r.a₂) p.d₂
  cross : IsCoprime (p.S*A p r) (B p r)
  left : IsCoprime p.n (p.S*A p r)
  right : IsCoprime p.m (B p r)
  coprime : IsCoprime p.n p.m
  main₁ : p.n*r.x ≡ p.α [ZMOD p.s*p.b₁*r.a₁]
  main₂ : p.m*r.x ≡ p.α [ZMOD p.b₂*r.a₂]
  aux₁ : p.n*r.x ≡ p.β [ZMOD p.P]
  aux₂ : p.m*r.x ≡ p.γ [ZMOD p.d₂]

namespace Unfrozen
variable {p : Base} {r : Row} (u : Unfrozen p r)

theorem X (p : Base) (r : Row) : p.S*A p r = p.s*p.b₁*r.a₁*p.P := by
  unfold Base.S A Base.P
  ring

theorem Y (p : Base) (r : Row) : B p r = p.b₂*r.a₂*p.d₂ := by
  unfold B
  ring

include u

theorem inverse : IsCoprime (A p r*p.m) (B p r*p.n) :=
  (u.cross.of_mul_left_right.mul_right u.left.of_mul_right_right.symm).mul_left
    (u.right.mul_right u.coprime.symm)

theorem exterior : IsCoprime (p.Δ*p.d₁*p.z) (p.d₂*p.c) := by
  have e := u.inverse
  rw [show A p r*p.m = r.a₁*(p.Δ*p.d₁*p.z) by unfold A Base.z; ring,
    show B p r*p.n = r.a₂*(p.d₂*p.c) by unfold B Base.c; ring] at e
  exact e.of_mul_left_right.of_mul_right_right

theorem inner : IsCoprime (p.Δ*r.a₁*p.z) (r.a₂*p.c) := by
  have e := u.inverse
  rw [show A p r*p.m = p.d₁*(p.Δ*r.a₁*p.z) by unfold A Base.z; ring,
    show B p r*p.n = p.d₂*(r.a₂*p.c) by unfold B Base.c; ring] at e
  exact e.of_mul_left_right.of_mul_right_right

theorem crossing : IsCoprime (p.s*p.b₁*r.a₁*p.P) (p.b₂*r.a₂*p.d₂) := by
  rw [← X,← Y]
  exact u.cross

theorem unitL : IsCoprime (p.n*p.Y*p.d₂) p.P := by
  have l := u.left
  rw [X] at l
  have d := u.crossing.of_mul_left_right.symm
  exact (l.of_mul_right_right.mul_left
    (u.clear₁.of_mul_left_left.mul_left d.of_mul_left_left.of_mul_left_left)).mul_left
      d.of_mul_left_right

theorem unitR : IsCoprime (p.m*p.Y*p.P) p.d₂ := by
  have l := u.right
  rw [Y] at l
  have d := u.crossing.of_mul_right_right
  exact (l.of_mul_right_right.mul_left
    (d.of_mul_left_left.of_mul_left_left.mul_left u.clear₂.of_mul_left_left)).mul_left
      d.of_mul_left_right

theorem unitA : IsCoprime r.a p.R := by
  have a := u.crossing
  exact (u.clear₁.of_mul_left_right.mul_right
    a.of_mul_left_left.of_mul_left_right.of_mul_right_right).mul_left
    (a.of_mul_left_right.of_mul_right_left.of_mul_right_right.symm.mul_right
      u.clear₂.of_mul_left_right)

theorem frozenSpec : r.h ≡ frozen p r*r.a [ZMOD p.R] := by
  rw [mul_comm]
  exact (chooseSpec u.unitA r.h).symm

theorem shared (j : ℤ) : Shared (corrected p j) :=
  ⟨u.diff,chooseSpec u.unitL _,chooseSpec u.unitR _,chooseSpec u.exterior _⟩

theorem legal {j : ℤ} (fr : r.h ≡ j*r.a [ZMOD p.R]) :
    Legal (corrected p j) (projectedRow p r j) := by
  refine ⟨u.nz,u.clear₁,u.clear₂,u.cross.of_mul_left_left.symm.mul_left
      u.left.of_mul_right_left,u.main₁,u.main₂,u.aux₁,u.aux₂,fr,chooseSpec u.inverse 1,?_⟩
  have dv : p.d₁*p.d₂ ∣ p.R := ⟨p.q*p.Δ,by unfold Base.R Base.P; ring⟩
  have a := Int.modEq_iff_dvd.mp fr.symm
  change r.h = j*r.a + p.d₁*p.d₂*((r.h-j*r.a)/(p.d₁*p.d₂))
  rw [Int.mul_ediv_cancel' (dv.trans a)]
  ring

theorem phase {j : ℤ} (fr : r.h ≡ j*r.a [ZMOD p.R]) :
    Same (input p r) (outside (corrected p j) +
      Bridge.inner (corrected p j) (projectedRow p r j) p.c (innerInverse p r)) :=
  Bridge.removeExterior (u.shared j) (u.legal fr) (chooseSpec u.inner 1)

#print axioms phase
end Unfrozen
end Gap287.G41.Double
