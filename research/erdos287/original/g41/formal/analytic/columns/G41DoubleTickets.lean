import G41DoubleTally

/-! A single finite rank per attached sheet cell, directly compatible
with the seven arithmetic coordinates of the determinant estimates. -/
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

open Tally
variable (a : Atlas Bucket) (C : Finset ℕ) (S : Finset (Stamp Bucket))

def sheet (t : Stamp Bucket) := (p.panel a C t).charged

abbrev Ticket := Tally.Item S (p.sheet a C)

def firstRank := Multiplicity.rank p.left.selected p.left.a
def secondRank := Multiplicity.rank p.right.selected p.right.a

theorem picked (x : p.Ticket a C S) :
    x.2.val.1 ∈ p.left.selected ∧ x.2.val.2.1 ∈ p.right.selected ∧
      x.2.val.2.2.1 ∈ p.left.selected ∧ x.2.val.2.2.2 ∈ p.right.selected := by
  have h : x.2.val ∈ p.leftSlots C x.1.val ×ˢ p.rightSlots C x.1.val ×ˢ
      p.leftSlots C x.1.val ×ˢ p.rightSlots C x.1.val := x.2.property
  simp only [mem_product] at h
  exact ⟨(mem_filter.mp h.1).1,(mem_filter.mp h.2.1).1,
    (mem_filter.mp h.2.2.1).1,(mem_filter.mp h.2.2.2).1⟩

theorem coded (x : p.Ticket a C S) :
    names x = (x.1.val.q,x.1.val.t.natAbs,x.1.val.aux,
      p.left.quotient x.1.val.δ₁ x.2.val.1,p.right.quotient x.1.val.δ₂ x.2.val.2.1,
      p.left.quotient x.1.val.δ₁ x.2.val.2.2.1,p.right.quotient x.1.val.δ₂ x.2.val.2.2.2) := by
  simp only [names,sheet,Panel.charged,panel,Stamp.base,mul_one,Int.natAbs_natCast]

theorem original (x : p.Ticket a C S) :
    p.left.a x.2.val.1 = x.1.val.δ₁ * p.left.quotient x.1.val.δ₁ x.2.val.1 ∧
    p.right.a x.2.val.2.1 = x.1.val.δ₂ * p.right.quotient x.1.val.δ₂ x.2.val.2.1 ∧
    p.left.a x.2.val.2.2.1 = x.1.val.δ₁ * p.left.quotient x.1.val.δ₁ x.2.val.2.2.1 ∧
    p.right.a x.2.val.2.2.2 = x.1.val.δ₂ * p.right.quotient x.1.val.δ₂ x.2.val.2.2.2 := by
  have h : x.2.val ∈ p.leftSlots C x.1.val ×ˢ p.rightSlots C x.1.val ×ˢ
      p.leftSlots C x.1.val ×ˢ p.rightSlots C x.1.val := x.2.property
  simp only [mem_product] at h
  exact ⟨(p.left.ok h.1).2.1,(p.right.ok h.2.1).2.1,
    (p.left.ok h.2.2.1).2.1,(p.right.ok h.2.2.2).2.1⟩

theorem ticketUnique (x y : p.Ticket a C S) (e : names x = names y)
    (s : serial p.firstRank p.secondRank x = serial p.firstRank p.secondRank y) :
    x = y := by
  rw [p.coded,p.coded] at e
  simp only [serial,Prod.mk.injEq] at s
  simp only [Prod.mk.injEq] at e
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩ := e
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈,b₉⟩ := s
  have w := Stamp.eq a₁ a₂ a₃ b₁ b₂ b₃ b₄ b₅
  obtain ⟨x₁,x₂,x₃,x₄⟩ := p.picked a C S x
  obtain ⟨y₁,y₂,y₃,y₄⟩ := p.picked a C S y
  obtain ⟨u₁,u₂,u₃,u₄⟩ := p.original a C S x
  obtain ⟨v₁,v₂,v₃,v₄⟩ := p.original a C S y
  apply item w
  exact Prod.ext (Multiplicity.same (f:=p.left.a) x₁ y₁ (by rw [u₁,v₁,a₄,b₃]) b₆)
    (Prod.ext (Multiplicity.same (f:=p.right.a) x₂ y₂ (by rw [u₂,v₂,a₅,b₄]) b₇)
    (Prod.ext (Multiplicity.same (f:=p.left.a) x₃ y₃ (by rw [u₃,v₃,a₆,b₃]) b₈)
      (Multiplicity.same (f:=p.right.a) x₄ y₄ (by rw [u₄,v₄,a₇,b₄]) b₉)))

theorem tickets [Fintype Bucket] {m n : ℕ} (sub : S ⊆ p.labels a D N)
    (l : Multiplicity p.left.selected p.left.a m)
    (r : Multiplicity p.right.selected p.right.a n) :
    ∃ rank : p.Ticket a C S → Fin (Tally.cost D (Fintype.card Bucket) m n),
      ∀ x y, names x = names y → rank x = rank y → x = y := by
  refine compress names (serial p.firstRank p.secondRank)
    (Tally.size (Bucket:=Bucket) D m n) ?_ (p.ticketUnique a C S)
  intro x
  obtain ⟨d,u,v,_⟩ := p.good a (sub x.1.property)
  obtain ⟨a₁,a₂,a₃,a₄⟩ := p.picked a C S x
  simp only [Tally.rangeOf,Tally.serial,mem_product,mem_range,mem_univ,true_and]
  exact ⟨d,u,v,l.lt a₁,r.lt a₂,l.lt a₃,r.lt a₄⟩

#print axioms ticketUnique
#print axioms tickets
end Plans
end Gap287.G41.Double
