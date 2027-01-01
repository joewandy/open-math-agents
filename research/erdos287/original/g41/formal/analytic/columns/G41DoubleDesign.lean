import G41DoubleBlueprint
import G41DoublePanelSigned

/-! Frequency-free sufficient conditions for actual coefficient
separation. The reverse direction only asks for original short/label
pairs and four simple cross tests, before any additive character occurs. -/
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

namespace Panel
variable (d : Panel A₁ A₂)
def fee (i : A₁) (j : A₂) :=
  Colour.fee (d.one i).primeFactors (d.two j).primeFactors ^ 2

def charged : Panel A₁ A₂ :=
  {d with weight := fun i j => d.fee i j * d.weight i j / d.x i j}

def Own (p : Base) (i : A₁) (j : A₂) : Prop :=
  IsCoprime (d.one i:ℤ) p.n ∧ IsCoprime (d.two j:ℤ) p.m ∧
    IsCoprime (d.one i:ℤ) p.b₂ ∧ IsCoprime (d.two j:ℤ) p.b₁

theorem own {p : Base} (i : A₁) (j : A₂)
    (h : IsCoprime (d.p.Δ*(d.one i:ℤ)*p.z) ((d.two j:ℤ)*p.c)) :
    d.Own p i j :=
  ⟨h.of_mul_left_left.of_mul_left_right.of_mul_right_right.of_mul_right_left,
    h.of_mul_left_right.of_mul_right_left.of_mul_left_left.symm,
    h.of_mul_left_left.of_mul_left_right.of_mul_right_right.of_mul_right_right,
    h.of_mul_left_right.of_mul_right_left.of_mul_left_right.symm⟩

end Panel

def Seed.live (s : Seed f D N) (z : Allocation f D α) (C : Finset ℕ) :=
  s.permitted z C ∧ f.factor s.i ≠ 0

structure Design (b : Blueprint z N O A₁ A₂) (C : Finset ℕ) (Label : Type k₀) where
  labels : Finset Label
  tag : O → Label
  panel : Label → Panel A₁ A₂
  multiplier : O → ℂ
  present : ∀ o, b.Live o → tag o ∈ labels
  align : ∀ o, b.Live o → Aligned (b.params o) (panel (tag o)).p
  input : ∀ s : Seed f D N, s.live z C →
    let d := panel (tag (b.out s))
    b.i s ∈ d.left ∧ b.j s ∈ d.right ∧
      (s.strip z).a₁ = d.one (b.i s) ∧ (s.strip z).a₂ = d.two (b.j s) ∧
      f.factor s.i = multiplier (b.out s) * d.weight (b.i s) (b.j s)
  rebuild : ∀ o, b.Live o →
    let d := panel (tag o)
    ∀ i ∈ d.left, ∀ j ∈ d.right,
      multiplier o ≠ 0 → d.weight i j ≠ 0 → d.Own (b.params o) i j →
      ∃ s : Seed f D N, b.out s = o ∧ b.i s = i ∧ b.j s = j ∧ s.live z C

namespace Design
variable (d : Design b C Label)
def view (o : O) := d.panel (d.tag o)

def outside (M : ℝ) (β : ℕ → ℂ) (o : O) :=
  d.multiplier o * b.shorts o β * ((M:ℂ)/b.external o) *
    Tags.outside (b.external o).primeFactors

def site (k : O × ℤ) : Address Label :=
  ⟨d.tag k.1,(b.params k.1).c,(b.params k.1).z,k.2⟩

def envelope (M : ℝ) (β : ℕ → ℂ) (W : ℝ) : Envelope (O × ℤ) Label (A₁ × A₂ × ℤ) where
  labels := d.labels
  box a := (d.panel a).charged.packet W
  loc := d.site
  multiplier k := d.outside M β k.1

variable {s : Seed f D N} {o : O} {t : Event f D N W} {k : O × ℤ}

theorem inputAt (ok : s.live z C) (e : b.out s = o) :
    b.i s ∈ (d.view o).left ∧ b.j s ∈ (d.view o).right ∧
      (s.strip z).a₁ = (d.view o).one (b.i s) ∧
      (s.strip z).a₂ = (d.view o).two (b.j s) ∧
      f.factor s.i = d.multiplier o * (d.view o).weight (b.i s) (b.j s) :=
  e ▸ d.input s ok

theorem xEq (ok : s.live z C) (e : b.out s = o) :
    s.product z = (d.view o).x (b.i s) (b.j s) := by
  obtain ⟨_,_,x,y,_⟩ := d.inputAt ok e
  rw [Seed.product,x,y,Panel.x]

theorem rotation (ok : s.live z C) (e : b.out s = o) (h : ℤ) :
    s.rotation z h = (d.view o).rotation (b.i s) (b.j s) h := by
  rw [Seed.rotation,d.xEq ok e,b.frame,e,(d.align _ ⟨s,e⟩).period]
  rfl

theorem fee (ok : s.live z C) (e : b.out s = o) :
    s.paid z = (d.view o).fee (b.i s) (b.j s) * Tags.outside (s.external z).primeFactors := by
  obtain ⟨_,_,x,y,_⟩ := d.inputAt ok e
  rw [s.price,x,y,Panel.fee]

theorem ready (ok : s.live z C) (e : b.out s = o) :
    let p := b.params o
    let a := d.view o
    IsCoprime (a.p.Δ*(a.one (b.i s):ℤ)*p.z) ((a.two (b.j s):ℤ)*p.c) := by
  obtain ⟨_,_,x,y,_⟩ := d.inputAt ok e
  have p := s.ready z
  rw [x,y,b.frame,e,(d.align _ ⟨s,e⟩).delta] at p
  exact p

theorem live {t : Event f D N W} (nz : baseColour z M β C t ≠ 0) : t.seed.live z C := by
  rw [t.baseEq] at nz
  constructor
  · exact of_not_not fun e => nz (ite_eq_right e)
  intro e
  apply nz
  simp [e]

theorem price (ht : t ∈ (b.groups W).fibre k) (ok : t.seed.live z C)
    (M : ℝ) (β : ℕ → ℂ) :
    baseColour z M β C t =
      d.outside M β k.1 * (d.view k.1).charged.weight (b.i t.seed) (b.j t.seed) := by
  have e := (b.fibre ht).1
  obtain ⟨_,_,_,_,f₀⟩ := d.inputAt ok e
  rw [t.baseEq,ite_eq_left ok.1,d.fee ok e,f₀,d.xEq ok e,
    outside,b.shortsEq ht,b.externalEq ht]
  unfold Panel.charged
  dsimp only
  ring

#print axioms rotation
#print axioms ready
#print axioms price
end Design
end Gap287.G41.Double
