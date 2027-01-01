import G41DoubleSeed

/-! A carrier decomposition needs no dependence on the signed frequency.
Attach the canonical rotation after choosing its two labels, with the
same gcd on each exterior fibre. -/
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

structure Blueprint (z : Allocation f D α) (N : ℕ) (O : Type o₀)
    (A₁ : Type a₀) (A₂ : Type b₀) where
  out : Seed f D N → O
  i : Seed f D N → A₁
  j : Seed f D N → A₂
  params : O → Base
  dilation : O → ℕ
  frame : ∀ s, s.params z = params (out s)
  shrink : ∀ s, s.g = dilation (out s)
  unique : ∀ s t, out s = out t → i s = i t → j s = j t → s = t

namespace Blueprint
variable (b : Blueprint z N O A₁ A₂)

def Live (o : O) := ∃ s, b.out s = o

def groups (W : ℝ) : Grouping z N W (O × ℤ) where
  key t := (b.out t.seed,t.seed.rotation z t.h)
  plane k := corrected (b.params k.1) k.2
  eq t := by rw [t.plane z,b.frame]

def idx (t : Event f D N W) := (b.i t.seed,b.j t.seed,t.h)

def external (o : O) := (Event.face (b.params o)).natAbs / b.dilation o

def shorts (o : O) (β : ℕ → ℂ) :=
  β (b.dilation o * (b.params o).n.toNat) * star (β (b.dilation o * (b.params o).m.toNat))

variable {t u : Event f D N W} {k : O × ℤ}

theorem fibre (ht : t ∈ (b.groups W).fibre k) :
    b.out t.seed = k.1 ∧ t.seed.rotation z t.h = k.2 :=
  Prod.mk.inj (show (b.out t.seed,t.seed.rotation z t.h) = (k.1,k.2) from
    (mem_filter.mp ht).2)

theorem live (hk : k ∈ (b.groups W).outer) : b.Live k.1 := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp hk
  exact ⟨t.seed,rfl⟩

theorem sameGcd (W : ℝ) : (b.groups W).KeepsGcd := by
  intro k _ t ht u hu
  change u.seed.g = t.seed.g
  rw [b.shrink u.seed,b.shrink t.seed,(b.fibre hu).1,(b.fibre ht).1]

theorem distinct (ht : t ∈ (b.groups W).fibre k) (hu : u ∈ (b.groups W).fibre k)
    (e : b.idx t = b.idx u) : t = u := by
  have a := Prod.mk.inj e
  have c := Prod.mk.inj a.2
  exact Seed.seed_ext
    (b.unique _ _ ((b.fibre ht).1.trans (b.fibre hu).1.symm) a.1 c.1) c.2

theorem externalEq (ht : t ∈ (b.groups W).fibre k) :
    b.external k.1 = t.seed.external z := by
  have e : Event.face (t.seed.params z) = ((t.external z:ℤ)*t.g) :=
    (t.externalFace z).symm
  rw [external,← (b.fibre ht).1,← b.frame,← b.shrink,e,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast]
  exact Nat.mul_div_cancel _ t.active.gp

theorem shortsEq (ht : t ∈ (b.groups W).fibre k) (β : ℕ → ℂ) :
    b.shorts k.1 β = t.seed.shortWeight β := by
  rw [shorts,← (b.fibre ht).1,← b.frame,← b.shrink]
  change β (t.seed.g * (t.seed.l:ℤ).toNat) * star (β (t.seed.g * (t.seed.r:ℤ).toNat)) = _
  rw [Int.toNat_natCast,Int.toNat_natCast,Seed.shortWeight]

theorem rotationBound (hk : k ∈ (b.groups W).outer) :
    k.2 ∈ Ico 0 (b.params k.1).R := by
  obtain ⟨t,ht,h⟩ := mem_image.mp hk
  have a := b.fibre (t:=t) (k:=k) (mem_filter.mpr ⟨ht,h⟩)
  rw [← a.1,← b.frame,← a.2,← t.rotation z]
  exact mem_Ico.mpr (t.exteriorBound z)

theorem outsideCount (W : ℝ) (U : Finset O)
    (all : ∀ o, b.Live o → o ∈ U) :
    (b.groups W).outer.card ≤ ∑ o ∈ U, ((b.params o).R.toNat) := by
  let S := U.sigma fun o => Ico 0 (b.params o).R
  have map : (b.groups W).outer ⊆ S.image (fun k => (k.1,k.2)) := by
    intro k hk
    exact mem_image.mpr ⟨⟨k.1,k.2⟩,mem_sigma.mpr ⟨all _ (b.live hk),b.rotationBound hk⟩,rfl⟩
  apply ((card_le_card map).trans card_image_le).trans_eq
  simp [S,card_sigma,Int.card_Ico]

#print axioms sameGcd
#print axioms outsideCount
end Blueprint

structure Aligned (p q : Base) : Prop where
  prime : p.q = q.q
  delta : p.Δ = q.Δ
  auxiliary : p.d₁*p.d₂ = q.d₁*q.d₂
  alpha : p.α = q.α
  shift : p.t = q.t

theorem Aligned.period {p q : Base} (a : Aligned p q) : p.R = q.R := by
  unfold Base.R Base.P
  rw [mul_assoc _ p.d₁,mul_assoc _ q.d₁,a.auxiliary,a.prime,a.delta]

#print axioms Aligned.period
end Gap287.G41.Double
