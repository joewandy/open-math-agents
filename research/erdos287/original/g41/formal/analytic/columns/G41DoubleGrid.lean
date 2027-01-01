import G41DoubleReplace

/-! Fixed label grids. One optional finite bucket chooses the true
smooth rectangle. Panel labels need only the product of the effective
auxiliaries. The unsquared exterior still retains both. -/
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

structure Grid where
  C : Finset ℤ
  Z : Finset ℤ
  cnz : ∀ c ∈ C, c ≠ 0
  smooth : ℤ → ℤ → ℝ
  pos : ∀ c ∈ C, ∀ z ∈ Z, 0 ≤ smooth c z

structure Atlas (Bucket : Type u₁) where
  name : Base → Bucket
  grid : Bucket → Grid

structure Stamp (Bucket : Type u₁) where
  q : ℕ
  Δ : ℕ
  aux : ℕ
  t : ℤ
  δ₁ : ℕ
  δ₂ : ℕ
  bucket : Bucket
  positive : 0 < q * Δ * aux

def Plate.stamp (o : Plate I B₁ B₂) (a : Atlas Bucket) : Stamp Bucket where
  q := o.base.q.natAbs
  Δ := o.base.Δ.natAbs
  aux := (o.base.d₁ * o.base.d₂).natAbs
  t := o.base.t
  δ₁ := o.δ₁
  δ₂ := o.δ₂
  bucket := a.name o.base
  positive := by
    have h := o.pos
    rw [Base.R,Base.P,mul_assoc _ o.base.d₁] at h
    simpa only [Int.natAbs_mul] using Int.natAbs_pos.mpr h.ne'

namespace Stamp
variable (t : Stamp Bucket)

def base (α : ℤ) : Base :=
  ⟨1,1,1,t.q,t.Δ,t.aux,1,1,1,α,0,0,t.t,0,0,0,0⟩

theorem pos (α : ℤ) : 0 < (t.base α).R := by
  simp only [base,Base.R,Base.P,mul_one]
  exact_mod_cast t.positive

end Stamp

namespace Recipe
variable (r : Recipe f α s A B)

def quotient (d : ℕ) (x : A) := r.a x / d

def filter (d : ℕ) (R : ℤ) (test : Finset ℕ → Prop) :=
  r.selected.filter fun x =>
    d ∣ r.a x ∧ test (r.quotient d x).primeFactors ∧ IsCoprime R (r.quotient d x:ℤ)

theorem ok {d : ℕ} {R : ℤ} {test : Finset ℕ → Prop} {x : A}
    (h : x ∈ r.filter d R test) :
    x ∈ r.selected ∧ r.a x = d*r.quotient d x ∧
      test (r.quotient d x).primeFactors ∧ IsCoprime R (r.quotient d x:ℤ) := by
  obtain ⟨a,b,c,e⟩ := mem_filter.mp h
  exact ⟨a,(Nat.mul_div_cancel' b).symm,c,e⟩

theorem quotientPos {d : ℕ} {R : ℤ} {test : Finset ℕ → Prop} (x : A)
    (h : x ∈ r.filter d R test) : 0 < r.quotient d x := by
  obtain ⟨a,b,_⟩ := r.ok h
  exact Nat.pos_of_mul_pos_left (b ▸ r.positive x a)

end Recipe

namespace Plans
variable (p : Plans f α A₁ B₁ A₂ B₂)
variable {u : Seed f D N}

def leftSlots (C : Finset ℕ) (t : Stamp Bucket) :=
  p.left.filter t.δ₁ (t.base α).R (fun x => Tags.Left x C)

def rightSlots (C : Finset ℕ) (t : Stamp Bucket) :=
  p.right.filter t.δ₂ (t.base α).R (fun x => Tags.Right x C)

def panel (a : Atlas Bucket) (C : Finset ℕ) (t : Stamp Bucket) : Panel A₁ A₂ where
  p := t.base α
  positive := t.pos _
  left := p.leftSlots C t
  right := p.rightSlots C t
  one := p.left.quotient t.δ₁
  two := p.right.quotient t.δ₂
  weight i j := p.left.ρ i * star (p.right.ρ j)
  onePos := p.left.quotientPos
  twoPos := p.right.quotientPos
  unit₁ _ h := (p.left.ok h).2.2.2
  unit₂ _ h := (p.right.ok h).2.2.2
  cross := Panel.crossOfTags (C:=C) (p.left.quotientPos) (p.right.quotientPos)
    (fun _ h => (p.left.ok h).2.2.1) (fun _ h => (p.right.ok h).2.2.1)
  C := (a.grid t.bucket).C
  Z := (a.grid t.bucket).Z
  cnz := (a.grid t.bucket).cnz
  smooth := (a.grid t.bucket).smooth
  pos := (a.grid t.bucket).pos

theorem align (u : Seed f D N) (a : Atlas Bucket) :
    Aligned (u.params (p.allocation D)) (((p.plate u).stamp a).base α) := by
  constructor
  · change ((p.q u.i.1:ℤ)) = (((p.q u.i.1:ℤ).natAbs:ℕ):ℤ)
    rw [Int.natAbs_natCast]
  · change (u.overlap:ℤ) = (((u.overlap:ℤ).natAbs:ℕ):ℤ)
    rw [Int.natAbs_natCast]
  · change _ = (((u.params (p.allocation D)).d₁ *
      (u.params (p.allocation D)).d₂).natAbs:ℤ)*1
    rw [mul_one,Int.natCast_natAbs,abs_of_nonneg]
    unfold Seed.params Stripped.parameters
    positivity
  · rfl
  rfl

theorem parts (u : Seed f D N) (a : Atlas Bucket) (C : Finset ℕ) :
    (u.strip (p.allocation D)).a₁ =
        (p.panel a C ((p.plate u).stamp a)).one (p.one u) ∧
      (u.strip (p.allocation D)).a₂ =
        (p.panel a C ((p.plate u).stamp a)).two (p.two u) :=
  ⟨rfl,rfl⟩

theorem units (u : Seed f D N) :
    IsCoprime (u.params (p.allocation D)).R ((u.strip (p.allocation D)).a₁:ℤ) ∧
      IsCoprime (u.params (p.allocation D)).R ((u.strip (p.allocation D)).a₂:ℤ) := by
  have h := ((u.strip (p.allocation D)).raw u.active (mem_Icc.mp u.lm).1 0).unitA.symm
  exact ⟨h.of_mul_right_left,h.of_mul_right_right⟩

#print axioms panel
#print axioms align
#print axioms units
end Plans
end Gap287.G41.Double
