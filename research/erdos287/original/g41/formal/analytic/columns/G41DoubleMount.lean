import G41DoubleReseat

/-! The old two-sided complex coefficient and fresh colour masks give
an actual Design for every realization of the fresh colours. -/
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

namespace Plans
variable (p : Plans f α A₁ B₁ A₂ B₂)


variable (a : Atlas Bucket) (C : Finset ℕ)

def labels (D N : ℕ) : Finset (Stamp Bucket) :=
  univ.image (fun t : Event f D N 1 => (p.plate t.seed).stamp a)

theorem labelsMem (u : Seed f D N) : (p.plate u).stamp a ∈ p.labels a D N := by
  have h : (1:ℤ) ∈ frequencies 1 := by
    norm_num [frequencies,DIPoisson.finiteFrequencies]
  exact mem_image.mpr ⟨u.event h,mem_univ _,rfl⟩

def multiplier (D N : ℕ) (o : Plate I B₁ B₂) :=
  if Tags.Outer ((p.blueprint D N).external o).primeFactors C then
    p.left.fixedWeight o.row o.first * star (p.right.fixedWeight o.row o.second) else 0

variable (u : Seed f D N)
theorem outerIf (h : p.multiplier C D N (p.plate u) ≠ 0) :
    Tags.Outer (u.external (p.allocation D)).primeFactors C := by
  rw [multiplier,(p.blueprint D N).externalOf (s:=u) (o:=p.plate u) rfl] at h
  exact of_not_not fun e => h (ite_eq_right e)

theorem priced (ok : u.permitted (p.allocation D) C) :
    f.factor u.i = p.multiplier C D N (p.plate u) *
      (p.face a C u).weight (p.one u) (p.two u) := by
  have e := (Tags.accept.mp ok).2.2
  rw [multiplier,(p.blueprint D N).externalOf (s:=u) (o:=p.plate u) rfl,ite_eq_left e]
  obtain ⟨hi,hj,hk⟩ := f.mem.mp u.mem
  rw [Family.factor,p.left.weight _ hi _ hj,p.right.weight _ hi _ hk,star_mul]
  change (p.left.fixedWeight u.i.1 (p.fix₁ u) * p.left.ρ (p.one u)) *
    (star (p.right.ρ (p.two u)) * star (p.right.fixedWeight u.i.1 (p.fix₂ u))) =
    p.left.fixedWeight u.i.1 (p.fix₁ u) * star (p.right.fixedWeight u.i.1 (p.fix₂ u)) *
      (p.left.ρ (p.one u) * star (p.right.ρ (p.two u)))
  ring

theorem enter (ok : u.permitted (p.allocation D) C) :
    p.one u ∈ (p.face a C u).left ∧ p.two u ∈ (p.face a C u).right := by
  obtain ⟨l,r,_⟩ := Tags.accept.mp ok
  obtain ⟨m,n⟩ := p.units u
  rw [(p.align u a).period] at m n
  exact ⟨mem_filter.mpr ⟨(p.valid₁ u).1,Nat.gcd_dvd_right _ _,l,m⟩,
    mem_filter.mpr ⟨(p.valid₂ u).1,Nat.gcd_dvd_right _ _,r,n⟩⟩

theorem restore {i : A₁} {j : A₂}
    (hi : i ∈ (p.face a C u).left) (hj : j ∈ (p.face a C u).right)
    (hm : p.multiplier C D N (p.plate u) ≠ 0) (hw : (p.face a C u).weight i j ≠ 0)
    (h : (p.face a C u).Own (u.params (p.allocation D)) i j) :
    ∃ t : Seed f D N, p.plate t = p.plate u ∧ p.one t = i ∧ p.two t = j ∧
      t.live (p.allocation D) C := by
  obtain ⟨t,e,k,l,m⟩ := p.reseat a C u hi hj (p.outerIf C u hm) h
  refine ⟨t,e,k,l,m,?_⟩
  rw [p.priced a C t m,k,l,face,e]
  exact mul_ne_zero hm hw

def design (D N : ℕ) : Design (p.blueprint D N) C (Stamp Bucket) where
  labels := p.labels a D N
  tag o := o.stamp a
  panel := p.panel a C
  multiplier := p.multiplier C D N
  present _ ho := by
    obtain ⟨t,rfl⟩ := ho
    exact p.labelsMem a t
  align _ ho := by
    obtain ⟨t,rfl⟩ := ho
    exact p.align t a
  input t ht := ⟨(p.enter a C t ht.1).1,(p.enter a C t ht.1).2,
    (p.parts t a C).1,(p.parts t a C).2,p.priced a C t ht.1⟩
  rebuild _ ho := by
    obtain ⟨t,rfl⟩ := ho
    intro d i hi j hj hm hw h
    exact p.restore a C t hi hj hm hw h

#print axioms priced
#print axioms restore
#print axioms design
end Plans
end Gap287.G41.Double
