import G41DoubleMount
import G41DoubleRanks

/-! Rank accounting for the exact label type used in the determinant
sheet. The sign, three small deleted factors and optional rectangle
bucket accompany four ordinary selected-factor ranks. -/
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


universe r₁ r₂ u₁
variable {B₁ : Type r₁} {B₂ : Type r₂} {Bucket : Type u₁}
  {s : I → ℕ} {A : Type a₀} {B : Type b₀}

namespace Seed
variable (u : Seed f D N) (z : Allocation f D α)

theorem sharedShift :
    (u.l:ℤ)-u.r = ((f.fst u.i).s:ℤ) * (u.params z).t := by
  have h : (u.l:ℤ)-u.r = (u.params z).S * (u.params z).t := (u.strip z).shift u.active
  rw [(u.strip z).shared,Nat.cast_mul]
  exact h

theorem nonzero : (u.params z).t ≠ 0 := by
  intro e
  have h := u.sharedShift z
  rw [e,mul_zero] at h
  exact u.active.distinct (Int.ofNat_inj.mp (sub_eq_zero.mp h))

#print axioms nonzero
end Seed

namespace Stamp
def Good (t : Stamp Bucket) (D : ℕ) :=
  t.Δ ∈ Icc 1 D ∧ t.δ₁ ∈ Icc 1 D ∧ t.δ₂ ∈ Icc 1 D ∧ t.t ≠ 0

theorem eq {x y : Stamp Bucket} (a : x.q = y.q) (b : x.t.natAbs = y.t.natAbs)
    (c : x.aux = y.aux) (d : decide (x.t < 0) = decide (y.t < 0))
    (m : x.Δ = y.Δ) (n : x.δ₁ = y.δ₁) (o : x.δ₂ = y.δ₂)
    (p : x.bucket = y.bucket) : x = y := by
  have t : x.t = y.t := by
    by_cases hx : x.t < 0 <;> by_cases hy : y.t < 0 <;> simp [hx,hy] at d <;> omega
  cases x
  cases y
  rw [Stamp.mk.injEq]
  exact ⟨a,m,c,t,n,o,p⟩
end Stamp

namespace Plans
variable (p : Plans f α A₁ B₁ A₂ B₂) (a : Atlas Bucket)

theorem good {t : Stamp Bucket} (h : t ∈ p.labels a D N) : t.Good D := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  let u := x.seed
  have d : 0 < u.overlap := deltaPos _ _
  have l : u.overlap ≤ D := u.active.delt
  change ((u.overlap:ℤ).natAbs ∈ Icc 1 D) ∧ (p.del₁ u ∈ Icc 1 D) ∧
    (p.del₂ u ∈ Icc 1 D) ∧ (u.params (p.allocation D)).t ≠ 0
  rw [Int.natAbs_natCast]
  exact ⟨mem_Icc.mpr ⟨d,l⟩,mem_Icc.mpr
    ⟨p.delPos₁ _,(Nat.le_of_dvd d (p.drop₁ _)).trans l⟩,mem_Icc.mpr
      ⟨p.delPos₂ _,(Nat.le_of_dvd d (p.drop₂ _)).trans l⟩,u.nonzero _⟩
end Plans

namespace Tally
variable {S : Finset (Stamp Bucket)} {P : Stamp Bucket → Panel A₁ A₂}

abbrev slots (d : Panel A₁ A₂) := d.left ×ˢ d.right ×ˢ d.left ×ˢ d.right

abbrev Item (S : Finset (Stamp Bucket)) (P : Stamp Bucket → Panel A₁ A₂) :=
  Σ k : {k // k ∈ S}, {u // u ∈ slots (P k.val)}

def names (x : Item S P) :=
  let d := P x.1.val
  let z := x.2.val
  (d.p.q.natAbs,d.p.t.natAbs,(d.p.d₁*d.p.d₂).natAbs,
    d.one z.1,d.two z.2.1,d.one z.2.2.1,d.two z.2.2.2)

theorem item {x y : Item S P} (t : x.1.val = y.1.val) (v : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨⟨x,hx⟩,⟨u,hu⟩⟩
  rcases y with ⟨⟨y,hy⟩,⟨v',hv⟩⟩
  change x = y at t
  change u = v' at v
  subst y v'
  rfl

def cost (D K m n : ℕ) := 2*(D*(D*(D*(K*(m*(n*(m*n)))))))

def rangeOf [Fintype Bucket] (D m n : ℕ) :=
  (univ : Finset Bool) ×ˢ Icc 1 D ×ˢ Icc 1 D ×ˢ Icc 1 D ×ˢ
    (univ : Finset Bucket) ×ˢ range m ×ˢ range n ×ˢ range m ×ˢ range n

theorem size [Fintype Bucket] (D m n : ℕ) :
    (rangeOf (Bucket:=Bucket) D m n).card = cost D (Fintype.card Bucket) m n := by
  simp [rangeOf,cost]

def serial (r : A₁ → ℕ) (s : A₂ → ℕ) (x : Item S P) :=
  let t := x.1.val
  let z := x.2.val
  (decide (t.t < 0),t.Δ,t.δ₁,t.δ₂,t.bucket,r z.1,s z.2.1,r z.2.2.1,s z.2.2.2)

#print axioms size
end Tally
end Gap287.G41.Double
