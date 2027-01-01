import G41DoubleGrid

/-! Every allowed combination at a fixed exterior address comes from the
original labelled column product. The four cross tests are exactly the
ones supplied by the free reciprocal phase. -/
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

theorem sides :
    (f.fst u.i).s * (u.overlap * u.left z) ∣ u.external z ∧
    (f.snd u.i).s * (u.overlap * u.right z) ∣ u.external z := by
  unfold left right external overlap
  rw [← (u.strip z).same]
  exact ⟨⟨(u.strip z).b₂*(u.strip z).d₂,by ring⟩,⟨(u.strip z).b₁*(u.strip z).d₁,by ring⟩⟩

theorem separateOne {x : ℕ} (xp : 0 < x) (h : x.primeFactors.image Tags.snd ⊆ C)
    (outer : Tags.Outer (u.external z).primeFactors C) : x.Coprime (u.external z) := by
  have nz : u.external z ≠ 0 := by
    intro e
    have a := u.productExternal z
    rw [e,mul_zero] at a
    exact (periodPos _ _).ne' a.symm
  exact (Nat.disjoint_primeFactors xp.ne' nz).mp (Tags.away h outer)

end Seed

namespace Plans
variable (p : Plans f α A₁ B₁ A₂ B₂)
variable (a : Atlas Bucket) (C : Finset ℕ)
variable (u : Seed f D N)

def face := p.panel a C ((p.plate u).stamp a)

theorem leftIn {i : A₁} (hi : i ∈ (p.face a C u).left) :
    i ∈ p.left.selected ∧ p.left.a i = p.del₁ u * (p.face a C u).one i ∧
      Tags.Left ((p.face a C u).one i).primeFactors C :=
  ⟨(p.left.ok hi).1,(p.left.ok hi).2.1,(p.left.ok hi).2.2.1⟩

theorem rightIn {j : A₂} (hj : j ∈ (p.face a C u).right) :
    j ∈ p.right.selected ∧ p.right.a j = p.del₂ u * (p.face a C u).two j ∧
      Tags.Right ((p.face a C u).two j).primeFactors C :=
  ⟨(p.right.ok hj).1,(p.right.ok hj).2.1,(p.right.ok hj).2.2.1⟩

theorem reseat {i : A₁} {j : A₂} (hi : i ∈ (p.face a C u).left)
    (hj : j ∈ (p.face a C u).right)
    (outer : Tags.Outer (u.external (p.allocation D)).primeFactors C)
    (own : (p.face a C u).Own (u.params (p.allocation D)) i j) :
    ∃ t : Seed f D N, p.plate t = p.plate u ∧ p.one t = i ∧ p.two t = j ∧
      t.permitted (p.allocation D) C := by
  let z := p.allocation D
  let d := p.face a C u
  obtain ⟨m,n,x⟩ := p.leftIn a C u hi
  obtain ⟨m',n',y⟩ := p.rightIn a C u hj
  have a₁ := u.separateOne z (d.onePos i hi) x.2 outer
  have a₂ := u.separateOne z (d.twoPos j hj) y.2 outer
  have b₁ := a₁.of_dvd_right (u.sides z).1
  have b₂ := a₂.of_dvd_right (u.sides z).2
  obtain ⟨g,h,k⟩ := f.mem.mp u.mem
  obtain ⟨l,hl,vl,fl,dl,rl,cl⟩ := p.left.swap g h (p.squarefree _ g _ h)
    (show u.overlap ∣ (f.fst u.i).r from Nat.gcd_dvd_left _ _) m n b₁
  obtain ⟨r,hr,vr,fr,dr,rr,cr⟩ := p.right.swap g k (p.squarefree _ g _ k)
    (show u.overlap ∣ (f.snd u.i).r from Nat.gcd_dvd_right _ _) m' n' b₂
  let q : Index I J := ⟨u.i.1,l,r⟩
  have swap : u.Swap z q (d.one i) (d.two j) := by
    refine ⟨f.mem.mpr ⟨g,hl,hr⟩,(p.shared _ g _ hl).trans (p.shared _ g _ h).symm,
      (p.shared _ g _ hr).trans (p.shared _ g _ k).symm,rl,rr,?_,?_⟩
    · rw [commonEq (u.strip z).same]
      exact cl
    rw [commonEq (u.strip z).same,(u.strip z).same]
    exact cr
  have v₁ : u.right z ∣ u.external z :=
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _).trans (u.sides z).2
  have v₂ : u.left z ∣ u.external z :=
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _).trans (u.sides z).1
  let t := u.update swap.mem (u.rebuild z (d:=d) (p.align u a) hi hj swap own)
  have eq : t.overlap = u.overlap := swap.deltaEq (d.cross i hi j hj)
    (a₂.of_dvd_right v₂).symm (a₁.of_dvd_right v₁).symm
  have q₁ : p.del₁ t = p.del₁ u := by rw [del₁,eq]; exact dl
  have q₂ : p.del₂ t = p.del₂ u := by rw [del₂,eq]; exact dr
  have e : p.plate t = p.plate u := p.fixed rfl fl fr rfl rfl rfl eq q₁ q₂
  have o : t.external z = u.external z := by
    have h₁ : (p.blueprint D N).out t = p.plate u := e
    exact ((p.blueprint D N).externalOf h₁).symm.trans
      ((p.blueprint D N).externalOf (s:=u) rfl)
  refine ⟨t,e,vl,vr,?_⟩
  have vr₁ : p.one t = i := vl
  have vr₂ : p.two t = j := vr
  have part := p.parts t a C
  rw [e,vr₁,vr₂] at part
  rw [Seed.permitted,part.1,part.2,Tags.accept]
  exact ⟨x,y,by rw [o]; exact outer⟩

#print axioms reseat
end Plans
end Gap287.G41.Double
