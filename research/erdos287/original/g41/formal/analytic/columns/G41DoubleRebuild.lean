import G41DoubleSwap

/-! A direct constructor for the reverse carrier condition in Design.
The extra hypotheses concern only the two original label maps, the
factorization, and the fresh colours. -/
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

theorem Seed.face (s : Seed f D N) (z : Allocation f D α) :
    Event.face (s.params z) = (s.external z:ℤ)*s.g := by
  have h : (1:ℤ) ∈ frequencies 1 := by
    norm_num [frequencies,DIPoisson.finiteFrequencies]
  exact ((s.event h).externalFace z).symm

namespace Blueprint
variable (b : Blueprint z N O A₁ A₂)

theorem externalOf {o : O} {s : Seed f D N} (e : b.out s = o) :
    b.external o = s.external z := by
  rw [external,← e,← b.frame,← b.shrink,s.face,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast]
  exact Nat.mul_div_cancel _ s.active.gp

/-- A replacement is performed on the original label pair, without a
short-unit or CRT hypothesis on the newly chosen index. The last clause
just requires the label maps to read those labels back. -/
def Available (o : O) (d : Panel A₁ A₂) (i : A₁) (j : A₂) :=
  ∀ s : Seed f D N, b.out s = o →
    ∃ k : Index I J, s.Swap z k (d.one i) (d.two j) ∧ f.factor k ≠ 0 ∧
      ∀ t : Seed f D N, t.i = k → t.g = s.g → t.l = s.l → t.r = s.r →
        b.out t = o ∧ b.i t = i ∧ b.j t = j ∧
          (t.strip z).a₁ = d.one i ∧ (t.strip z).a₂ = d.two j

theorem rebuild {o : O} (ho : b.Live o) {d : Panel A₁ A₂}
    (al : Aligned (b.params o) d.p)
    {i : A₁} {j : A₂} (hi : i ∈ d.left) (hj : j ∈ d.right)
    (left : Tags.Left (d.one i).primeFactors C)
    (right : Tags.Right (d.two j).primeFactors C)
    (outer : Tags.Outer (b.external o).primeFactors C)
    (raw : b.Available o d i j) (own : d.Own (b.params o) i j) :
    ∃ s : Seed f D N, b.out s = o ∧ b.i s = i ∧ b.j s = j ∧ s.live z C := by
  obtain ⟨s,e⟩ := ho
  obtain ⟨k,a,w,fixed⟩ := raw s e
  rw [← e,← b.frame] at al own
  let t := s.update a.mem (s.rebuild z al hi hj a own)
  obtain ⟨h,x,y,u,v⟩ := fixed t rfl rfl rfl rfl
  refine ⟨t,h,x,y,?_,w⟩
  rw [Seed.permitted,u,v,← b.externalOf h,Tags.accept]
  exact ⟨left,right,outer⟩

#print axioms externalOf
#print axioms rebuild
end Blueprint

namespace Panel
variable {left : Finset A₁} {right : Finset A₂}
  {one : A₁ → ℕ} {two : A₂ → ℕ}

theorem crossOfTags (lp : ∀ i ∈ left, 0 < one i) (rp : ∀ j ∈ right, 0 < two j)
    (red : ∀ i ∈ left, Tags.Left (one i).primeFactors C)
    (blue : ∀ j ∈ right, Tags.Right (two j).primeFactors C)
    (i : A₁) (hi : i ∈ left) (j : A₂) (hj : j ∈ right) :
    (one i).Coprime (two j) :=
  (Nat.disjoint_primeFactors (lp _ hi).ne' (rp _ hj).ne').mp
    (Tags.leftRight (red _ hi) (blue _ hj))

#print axioms crossOfTags
end Panel
end Gap287.G41.Double
