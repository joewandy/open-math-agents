import G41DoubleMass
import G41DoublePanels

/-! Direct arithmetic and scalar interface for the first square under
the marked-height budgets. The complete determinant input is an absolute
bound on the sum of the real, nonnegative signed packet totals. -/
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

variable {w : Window} {F H U : ℕ} {P S R X Y Q K : ℝ}

variable {A B L V T : ℝ}

namespace Design
variable (d : Design b C Label)

/-- Exterior ranges, multiplicities and weights before any short
coefficient, period normalization or colour correction. -/
structure Provision (M : ℝ) (β : ℕ → ℂ) (W L V K : ℝ) : Prop where
  lp : 0 ≤ L
  vp : 0 ≤ V
  inside : ∀ k ∈ (b.groups W).outer,
    (b.params k.1).c ∈ (d.view k.1).C ∧ (b.params k.1).z ∈ (d.view k.1).Z
  smooth : ∀ k ∈ (b.groups W).outer, d.outside M β k.1 ≠ 0 →
    (d.view k.1).smooth (b.params k.1).c (b.params k.1).z = 1
  multiplier : ∀ o, b.Live o → ‖d.multiplier o‖ ≤ K
  cap : ∀ k ∈ (b.groups W).outer, ((divisors (d.site k)).card:ℝ) ≤ V
  fibres : ∀ x : Address Label, ∀ y ∈ divisors x,
    (∑ k ∈ d.hits W x, mark (pair b k = y)) ≤ L

theorem readyPrice (r : d.Provision w.M β W L V K) (g : Layout w f D F H U P S R)
    (size : ∀ s : Seed f D N, (s.product z:ℝ) ≤ A)
    (bd : ∀ n ∈ Icc 1 N, ‖β n‖ ≤ B) :
    d.Geometry w.M β W L V (outsideCost w.M P S R B K A D) :=
  ⟨r.lp,r.vp,r.inside,r.smooth,d.outsidePrice g r.multiplier size bd,r.cap,r.fibres⟩

def realSum (W : ℝ) (l : ℕ → ℂ) (H : ℤ → ℂ) :=
  ∑ a ∈ d.labels, ((d.panel a).charged.signed W l H).re

theorem realSumNonneg (W : ℝ) (l : ℕ → ℂ) (H : ℤ → ℂ) :
    0 ≤ d.realSum W l H :=
  sum_nonneg fun _ _ => Panel.positiveSigned _ _ _ _

#print axioms readyPrice
#print axioms realSumNonneg
end Design

/-- These bounds are required on the original labels and the unrotated
exterior keys. The two auxiliary factors here precede the g dilation. -/
structure Inventory (b : Blueprint z N O A₁ A₂) (W X Q Y A : ℝ) : Prop where
  xp : 0 ≤ X
  qp : 0 ≤ Q
  yp : 0 ≤ Y
  labels : ∀ t ∈ Census.records f.outside D N, ((b.occupants W t).card:ℝ) ≤ X
  q : ∀ s : Seed f D N, ((s.strip z).q:ℝ) ≤ Q
  aux : ∀ s : Seed f D N, (((s.strip z).d₁*(s.strip z).d₂:ℕ):ℝ) ≤ Y
  prod : ∀ s : Seed f D N, (s.product z:ℝ) ≤ A

theorem Inventory.priced (r : Inventory b W X Q Y A) (g : Layout w f D F H U P S R)
    {d : Design b C Label} (h : d.Provision w.M β W L V K)
    {l : ℕ → ℂ} {G : ℤ → ℂ}
    (signed : d.realSum W l G ≤ T)
    {Z : ℝ} (bp : 0 < B) (zp : 0 < Z)
    (price : panelCharge P B X Q Y L V K A T Z D ≤ R^4*(N:ℝ)^2) :
    ((b.groups W).outer.card:ℝ) * (L*V*outsideCost w.M P S R B K A D ^ 2 *
      d.realSum W l G) ≤ (reference N w.M S * (1/(4*B)) / Z)^2 := by
  have k := b.rotationCount g r.xp r.qp r.yp r.labels r.q r.aux
  have p := mul_nonneg (mul_nonneg h.lp h.vp) (sq_nonneg (outsideCost w.M P S R B K A D))
  exact (mul_le_mul k (mul_le_mul_of_nonneg_left signed p)
    (mul_nonneg p (d.realSumNonneg W l G))
    ((Nat.cast_nonneg _).trans k)).trans (pay bp zp g.spos g.rpos price)

#print axioms Inventory.priced

namespace Rates
open Real
variable {v₀ : ℝ} {γ : ℕ → ℂ} {ω : ℤ → ℂ}

theorem ofPricing (v : Height v₀) (m : 1 ≤ M)
    (g : layout (window m) f v₀ S R F U)
    (su : ∀ i ∈ f.outside, (g.shared i:ℝ) ≤ weights v₀*S)
    (s : prepared v₀ S F U N γ)
    (sn : S*tolerance v₀ ≤ N) (qm : S*R*guard v₀ ≤ M) (mu : M ≤ exp (3*v₀))
    (nl : log N ≤ 2*v₀) (targets : Targets g)
    (h : Hits (window m) f N (weights v₀) (truncate (cutoff v₀) γ))
    (b : I → ℕ → ℂ) (support : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 (window m).Y,
      b i u ≠ 0 → M ≤ u ∧ (u:ℝ) ≤ 4*M)
    (e : ∀ i ∈ f.outside, (∑ u ∈ Icc 0 (window m).Y, ‖b i u‖ ^ 2) ≤ M*weights v₀)
    (a : |(α:ℝ)| ≤ exp (v₀^(0.1:ℝ)))
    (plan : Allocation f (discard v₀) α)
    (taper : Taper (height v₀ S R M) ω)
    (assign : Blueprint plan N O A₁ A₂)
    (d : ∀ C ∈ (Grouping.fresh plan N (3*height v₀ S R M)).powerset,
      Design assign C Label)
    (r : Inventory assign (3*height v₀ S R M) X Q Y A)
    (hgeo : ∀ C, ∀ hc : C ∈ (Grouping.fresh plan N (3*height v₀ S R M)).powerset,
      (d C hc).Provision M (truncate (cutoff v₀) γ) (3*height v₀ S R M) L V K)
    (signed : ∀ G : ℤ → ℂ, SmoothFactor (height v₀ S R M) (smoothScale v₀) G →
      ∀ l : ℕ → ℂ, Stages.UnitMask l →
      ∀ C, ∀ hc : C ∈ (Grouping.fresh plan N (3*height v₀ S R M)).powerset,
        (d C hc).realSum (3*height v₀ S R M) l (fun h => ω h * G h) ≤ T)
    (price : panelCharge (weights v₀) (cutoff v₀) X Q Y L V K A T
      (allowance v₀) (discard v₀) ≤ R^4*(N:ℝ)^2) :
    ‖f.weighted (window m) N (truncate (cutoff v₀) γ) b‖ ≤
      M*N*(Real.sqrt (Real.sqrt (cutoff v₀)))⁻¹ := by
  apply ofPanels v m g su s sn qm mu nl targets h b support e a plan taper assign d
    (fun C hc => (d C hc).readyPrice (hgeo C hc) g r.prod s.bounded)
  intro G hg l hl C hc
  exact r.priced g (hgeo C hc) (signed G hg l hl C hc) (zero_lt_one.trans_le (cutoffOne v))
    (exp_pos _) price

#print axioms ofPricing
end Rates
end Gap287.G41.Double
