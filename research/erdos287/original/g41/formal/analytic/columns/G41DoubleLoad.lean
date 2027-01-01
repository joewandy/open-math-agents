import G41DoubleRoute

/-! Bound the overlap at a rectangle point via the two divisors labelling
the short variables. The address already contains the rotation. -/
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

theorem Seed.blocks (s : Seed f D N) (z : Allocation f D α) :
    (s.strip z).b₁ ≠ 0 ∧ (s.strip z).b₂ ≠ 0 := by
  have h := s.productExternal z
  have t := (periodPos (f.fst s.i) (f.snd s.i)).ne'
  constructor <;> intro e <;> apply t <;> rw [← h] <;> simp [Seed.external,e]

namespace Design
variable (d : Design b C Label) {k : O × ℤ}

def hits (W : ℝ) (x : Address Label) :=
  (b.groups W).outer.filter fun k => d.site k = x

def pair (b : Blueprint z N O A₁ A₂) (k : O × ℤ) :=
  ((b.params k.1).n.natAbs,(b.params k.1).m.natAbs)

def divisors (x : Address Label) :=
  x.2.1.natAbs.divisors ×ˢ x.2.2.1.natAbs.divisors

theorem pairMem {x : Address Label} (hk : k ∈ d.hits W x) :
    pair b k ∈ divisors x := by
  obtain ⟨h,rfl⟩ := mem_filter.mp hk
  obtain ⟨s,e⟩ := b.live h
  simp only [pair,divisors,site,Base.c,Base.z,Int.natAbs_mul,mem_product]
  rw [← e,← b.frame]
  constructor
  · change (s.l:ℤ).natAbs ∈ ((s.l:ℤ).natAbs * ((s.strip z).b₂:ℤ).natAbs).divisors
    rw [Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,
      mul_ne_zero (show 0 < s.l from (mem_Icc.mp s.lm).1).ne' (s.blocks z).2⟩
  change (s.r:ℤ).natAbs ∈ ((s.r:ℤ).natAbs * ((s.strip z).b₁:ℤ).natAbs).divisors
  rw [Int.natAbs_natCast,Int.natAbs_natCast]
  exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,
    mul_ne_zero (show 0 < s.r from (mem_Icc.mp s.rm).1).ne' (s.blocks z).1⟩

/-- L is the multiplicity charge at fixed address and fixed original reduced
short pair. V is a joint divisor ceiling on occupied addresses. E bounds
the norm of the complete exterior multiplier before squaring. -/
structure Geometry (M : ℝ) (β : ℕ → ℂ) (W L V E : ℝ) : Prop where
  lp : 0 ≤ L
  vp : 0 ≤ V
  inside : ∀ k ∈ (b.groups W).outer,
    (b.params k.1).c ∈ (d.view k.1).C ∧ (b.params k.1).z ∈ (d.view k.1).Z
  smooth : ∀ k ∈ (b.groups W).outer, d.outside M β k.1 ≠ 0 →
    (d.view k.1).smooth (b.params k.1).c (b.params k.1).z = 1
  price : ∀ k ∈ (b.groups W).outer, ‖d.outside M β k.1‖ ≤ E
  cap : ∀ k ∈ (b.groups W).outer, ((divisors (d.site k)).card:ℝ) ≤ V
  fibres : ∀ x : Address Label, ∀ y ∈ divisors x,
    (∑ k ∈ d.hits W x, mark (pair b k = y)) ≤ L

variable {d} {L V E : ℝ}
namespace Geometry
variable (g : d.Geometry M β W L V E)
include g

theorem insideSite (hk : k ∈ (b.groups W).outer) :
    d.site k ∈ (d.envelope M β W).sites := by
  have l := b.live hk
  have m := g.inside _ hk
  have u := b.rotationBound hk
  rw [(d.align _ l).period] at u
  exact mem_sigma.mpr ⟨d.present _ l,mem_product.mpr ⟨m.1,mem_product.mpr ⟨m.2,u⟩⟩⟩

theorem hitCount {x : Address Label} (hx : (d.hits W x).Nonempty) :
    ((d.hits W x).card:ℝ) ≤ L*V := by
  obtain ⟨k,hk⟩ := hx
  have v := g.cap k (mem_filter.mp hk).1
  rw [(mem_filter.mp hk).2] at v
  have bound := sumMapped (T:=d.hits W x) (divisors x) (pair b)
    (fun _ => 1) (fun _ hu => d.pairMem hu) (fun _ _ => zero_le_one) (g.fibres x)
  simp only [sum_const,nsmul_eq_mul,mul_one] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left v g.lp)

theorem overlap (x : Address Label) (hx : x ∈ (d.envelope M β W).sites) :
    (d.envelope M β W).load (b.groups W).outer x ≤
      (L*V*E^2) * (d.envelope M β W).major x := by
  have h : (d.envelope M β W).load (b.groups W).outer x =
      ∑ k ∈ d.hits W x, ‖d.outside M β k.1‖^2 := by
    rw [hits,sum_filter,Envelope.load]
    apply sum_congr rfl
    intro k _
    unfold envelope
    dsimp only
    split_ifs <;> rfl
  rw [h]
  by_cases p : ∃ k ∈ d.hits W x, d.outside M β k.1 ≠ 0
  · obtain ⟨k,hk,nz⟩ := p
    have a : (d.envelope M β W).major x = 1 := by
      rw [← (mem_filter.mp hk).2]
      exact g.smooth _ (mem_filter.mp hk).1 nz
    rw [a,mul_one]
    apply sumCap (g.hitCount ⟨k,hk⟩) (sq_nonneg _)
    exact fun _ hu => pow_le_pow_left₀ (norm_nonneg _) (g.price _ (mem_filter.mp hu).1) _
  have empty : (∑ k ∈ d.hits W x, ‖d.outside M β k.1‖^2) = 0 := by
    apply sum_eq_zero
    intro k hk
    have e : d.outside M β k.1 = 0 := of_not_not fun nz => p ⟨k,hk,nz⟩
    simp [e]
  rw [empty]
  apply mul_nonneg (mul_nonneg (mul_nonneg g.lp g.vp) (sq_nonneg E))
  have t := mem_product.mp (mem_sigma.mp hx).2
  exact ((d.envelope M β W).box x.1).pos _ t.1 _ (mem_product.mp t.2).1

def template : Template (b.groups W) M β C Label (A₁ × A₂ × ℤ) where
  e := d.envelope M β W
  P := L*V*E^2
  r := d.route M β W
  sameH := d.sameH M β W
  inside _ hk := g.insideSite hk
  overlap := g.overlap

theorem cost (l : ℕ → ℂ) (H : ℤ → ℂ) :
    g.template.cost l H =
      ((b.groups W).outer.card:ℝ) * ((L*V*E^2) *
        ∑ a ∈ d.labels, ((d.panel a).charged.signed W l H).re) := by
  unfold Template.cost Envelope.mass
  change _ * ((L*V*E^2) * ∑ a ∈ d.labels,
    (((d.panel a).charged.packet W).twist l H).signed.re) = _
  simp only [Panel.signedEq]

#print axioms insideSite
#print axioms overlap
#print axioms cost
end Geometry
end Design
end Gap287.G41.Double
