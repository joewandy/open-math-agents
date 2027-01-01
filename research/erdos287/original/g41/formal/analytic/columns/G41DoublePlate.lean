import G41DoublePlan

/-! Exterior labels retaining the true auxiliary split and the two old
targets but forgetting the two selected factors. -/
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

structure Plate (I : Type u) (B₁ : Type r₁) (B₂ : Type r₂) where
  row : I
  first : B₁
  second : B₂
  g : ℕ
  δ₁ : ℕ
  δ₂ : ℕ
  base : Base
  pos : 0 < base.R

namespace Plans
variable (p : Plans f α A₁ B₁ A₂ B₂)
variable {u t : Seed f D N}

def plate (u : Seed f D N) : Plate I B₁ B₂ where
  row := u.i.1
  first := p.fix₁ u
  second := p.fix₂ u
  g := u.g
  δ₁ := p.del₁ u
  δ₂ := p.del₂ u
  base := u.params (p.allocation D)
  pos := by
    obtain ⟨a,b⟩ := (u.strip (p.allocation D)).indexBound u.active 0
    exact a.trans_lt b

theorem samePlate (e : p.plate u = p.plate t) :
    u.i.1 = t.i.1 ∧ p.fix₁ u = p.fix₁ t ∧ p.fix₂ u = p.fix₂ t ∧
      u.g = t.g ∧ u.l = t.l ∧ u.r = t.r ∧ u.overlap = t.overlap ∧
        p.del₁ u = p.del₁ t ∧ p.del₂ u = p.del₂ t :=
  ⟨congrArg Plate.row e,congrArg Plate.first e,congrArg Plate.second e,
    congrArg Plate.g e,Int.ofNat_inj.mp (congrArg (fun x => x.base.n) e),
    Int.ofNat_inj.mp (congrArg (fun x => x.base.m) e),
    Int.ofNat_inj.mp (congrArg (fun x => x.base.Δ) e),
    congrArg Plate.δ₁ e,congrArg Plate.δ₂ e⟩

theorem sameIndex (e : p.plate u = p.plate t) (a : p.one u = p.one t)
    (b : p.two u = p.two t) : u.i = t.i := by
  obtain ⟨i,x,y,_⟩ := p.samePlate e
  have hw := f.mem.mp u.mem
  have hq := f.mem.mp t.mem
  unfold one at a
  unfold two at b
  unfold fix₁ at x
  unfold fix₂ at y
  rw [i] at x y a b
  have hj : u.i.2.1 ∈ f.inside t.i.1 := i ▸ hw.2.1
  have hk : u.i.2.2 ∈ f.inside t.i.1 := i ▸ hw.2.2
  have h₁ := p.left.unique _ hq.1 _ hj _ hq.2.1 a x
  have h₂ := p.right.unique _ hq.1 _ hk _ hq.2.2 b y
  exact Sigma.ext i (heq_of_eq (Prod.ext h₁ h₂))

theorem sameSeed (e : p.plate u = p.plate t) (a : p.one u = p.one t)
    (b : p.two u = p.two t) : u = t := by
  obtain ⟨_,_,_,g,l,r,_⟩ := p.samePlate e
  have h := p.sameIndex e a b
  cases u
  cases t
  simp only [Seed.mk.injEq]
  exact ⟨h,g,l,r⟩

def blueprint (D N : ℕ) :
    Blueprint (p.allocation D) N (Plate I B₁ B₂) A₁ A₂ where
  out := p.plate
  i := p.one
  j := p.two
  params := Plate.base
  dilation := Plate.g
  frame _ := rfl
  shrink _ := rfl
  unique _ _ := p.sameSeed

theorem sameExtra {x y x' y' : Atom} {g l r g' l' r' : ℕ}
    (a : Active D x y g l r) (b : Active D x' y' g' l' r')
    (hg : g = g') (hl : l = l') :
    Stripped.extra₁ a = Stripped.extra₁ b ∧ Stripped.extra₂ a = Stripped.extra₂ b := by
  subst g' l'
  exact ⟨rfl,rfl⟩

theorem sameMerged {x y k l u v : ℕ} (e : k = l) (f : u = v)
    (h : x ≡ y [MOD k]) : merged x k u = merged y l v := by
  subst l v
  unfold merged
  rw [show (x:ℤ)%k = (y:ℤ)%k from Int.natCast_modEq_iff.mpr h]

theorem sameThree {X Y Z R : Type*} (p : X → Y → Z → R)
    {x x' : X} {y y' : Y} {z z' : Z} (f : x=x') (g : y=y') (h : z=z') :
    p x y z = p x' y' z' := by rw [f,g,h]

theorem plateEq
    (i : u.i.1 = t.i.1) (x : p.fix₁ u = p.fix₁ t) (y : p.fix₂ u = p.fix₂ t)
    (g : u.g = t.g) (l : u.l = t.l) (r : u.r = t.r) (d : u.overlap = t.overlap)
    (s₁ : p.del₁ u = p.del₁ t) (s₂ : p.del₂ u = p.del₂ t)
    (b₁ : (f.fst u.i).c ≡ (f.fst t.i).c [MOD (u.strip (p.allocation D)).firstMod])
    (b₂ : (f.snd u.i).c ≡ (f.snd t.i).c [MOD (u.strip (p.allocation D)).d₂]) :
    p.plate u = p.plate t := by
  have m : (f.fst u.i).s = (f.fst t.i).s := by
    rw [(u.strip (p.allocation D)).shared,(t.strip (p.allocation D)).shared]
    change p.s u.i.1*p.q u.i.1 = p.s t.i.1*p.q t.i.1
    rw [i]
  have a : (u.strip (p.allocation D)).s = (t.strip (p.allocation D)).s := congrArg p.s i
  have q : (u.strip (p.allocation D)).q = (t.strip (p.allocation D)).q := congrArg p.q i
  have b : (u.strip (p.allocation D)).b₁ = (t.strip (p.allocation D)).b₁ :=
    sameThree (p.left.un) i x d
  have c : (u.strip (p.allocation D)).b₂ = (t.strip (p.allocation D)).b₂ :=
    sameThree (p.right.un) i y d
  have h : (u.strip (p.allocation D)).d₁ = (t.strip (p.allocation D)).d₁ :=
    sameThree (p.left.aux) i x d
  have j : (u.strip (p.allocation D)).d₂ = (t.strip (p.allocation D)).d₂ :=
    sameThree (p.right.aux) i y d
  have e : (u.strip (p.allocation D)).firstMod = (t.strip (p.allocation D)).firstMod := by
    unfold Seed.overlap at d
    rw [Stripped.firstMod,Stripped.firstMod,q,d,h]
  obtain ⟨f₁,f₂⟩ := sameExtra u.active t.active g l
  have k := sameMerged e f₁ b₁
  have z := sameMerged j f₂ b₂
  have eq : u.params (p.allocation D) = t.params (p.allocation D) := by
    unfold Seed.overlap at d
    unfold Seed.params Stripped.parameters
    rw [k,z,f₁,f₂,l,r,m,a,q,d,b,c,h,j]
  simp only [plate,Plate.mk.injEq]
  exact ⟨i,x,y,g,s₁,s₂,eq⟩

#print axioms blueprint
#print axioms plateEq
end Plans
end Gap287.G41.Double
