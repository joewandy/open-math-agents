import G41DoubleTaperCost
import G41DoubleSpacing
import G41DoubleSeparate

/-! Apply the separated taper on the exact events of the original two
columns. The common shift of the short variables has its own multiplier
in the auxiliary product. We recover it before splitting the Fourier scale. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open Gap287.G41.Projection
universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

universe κ₀
variable {W : ℝ} {α : ℤ} {K : Type κ₀} {z : Allocation f D α}

namespace Family
variable (f : Family I J)

theorem taperEvents (w : Window) (D N : ℕ) (W : ℝ) (α : ℤ) (ω : ℤ → ℂ) (β : ℕ → ℂ) :
    taperedSum w f D N W α ω β =
      ∑ t ∈ f.retained D N (3*W), ω t.2.2.2.2 * f.slotTerm w D α β t := by
  rw [taperedSum,collect,retained,sum_filter,slots,sum_product]
  apply sum_congr rfl
  intro i _
  rw [sum_sigma,taperedMoving,mul_sum]
  apply sum_congr rfl
  intro g _
  rw [sum_product,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [sum_product,mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [admitted,slotTerm,slotWeight,taperedSignal]
  by_cases a : Active D (f.fst i) (f.snd i) g l r
  · simp only [dite_eq_left a,mul_sum]
    apply sum_congr rfl
    intro h _
    by_cases z : h = 0
    · simp [z]
    simp only [z,ne_eq,not_false_eq_true,and_true,a,ite_true,ite_false]
    erw [dite_eq_left a]
    ring
  simp [a]

end Family

namespace Event
variable (t : Event f D N W) (b : Allocation f D α)

/-- External part of the undilated period, including the common intersection. -/
def external : ℕ :=
  (f.fst t.i).s * delta (f.fst t.i) (f.snd t.i) *
    (t.strip b).b₁ * (t.strip b).b₂ * (t.strip b).d₁ * (t.strip b).d₂

theorem productExternal : t.product b * t.external b = period (f.fst t.i) (f.snd t.i) := by
  rw [(t.strip b).total,Atom.q,(t.strip b).left]
  unfold product external Stripped.other Stripped.rightMain
  ring

theorem externalPos : 0 < t.external b := by
  by_contra h
  have u := t.productExternal b
  rw [Nat.eq_zero_of_not_pos h,mul_zero] at u
  exact (periodPos _ _).ne' u.symm

def face (p : Base) : ℤ := p.S * p.Δ * p.b₁ * p.b₂ * (p.d₁*p.d₂)

theorem externalFace : (t.external b:ℤ)*t.g = face (t.exterior b) := by
  have s : (t.exterior b).S = ((f.fst t.i).s:ℤ) :=
    (Nat.cast_mul _ _).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) (t.strip b).shared.symm)
  rw [face,s,t.auxInt]
  change _ = _ * (delta (f.fst t.i) (f.snd t.i):ℤ) *
    ((t.strip b).b₁:ℤ) * ((t.strip b).b₂:ℤ) * ((t.aux b:ℕ):ℤ)
  simp only [external,aux,Nat.cast_mul]
  ring

theorem externalEq {u : Event f D N W}
    (hg : u.g = t.g) (hp : u.exterior b = t.exterior b) :
    u.external b = t.external b := by
  apply Int.ofNat_inj.mp
  apply mul_right_cancel₀ (show (t.g:ℤ) ≠ 0 from (Int.natCast_pos.mpr t.active.gp).ne')
  rw [t.externalFace,← hg,u.externalFace,hp]

def bare (M : ℝ) (β : ℕ → ℂ) :=
  f.slotWeight β t.val * ((M:ℂ)/(period (f.fst t.i) (f.snd t.i):ℂ))

def signed (M : ℝ) (β : ℕ → ℂ) (ω : ℤ → ℂ) :=
  wave (outside (t.exterior b)) * (t.bare M β * ω t.h * wave (t.inner b))

theorem scaled {M : ℝ} (m : 1 ≤ M) (β : ℕ → ℂ) :
    t.amplitudeAt (Rates.window m) β = t.bare M β *
      Stages.transform Rates.order (M/((t.product b * t.external b:ℕ):ℝ)) t.h := by
  unfold amplitudeAt bare physicalScale Stages.transform Rates.window
  rw [phiWindowFourier,t.productExternal,
    show M*((t.h:ℝ)/period (f.fst t.i) (f.snd t.i)) =
        M/(period (f.fst t.i) (f.snd t.i):ℝ)*t.h by ring]
  ring

theorem taperedTerm {M : ℝ} (m : 1 ≤ M) (β : ℕ → ℂ) (ω : ℤ → ℂ) :
    ω t.h * f.slotTerm (Rates.window m) D α β t.val =
      t.signed b M β ω *
        Stages.transform Rates.order (M/((t.product b * t.external b:ℕ):ℝ)) t.h := by
  rw [t.term b,t.scaled b m]
  unfold signed
  ring

/-- The only nontrivial frequency multiplier still needed after separation
is a product of the taper and a smooth factor independent of the event. -/
def weighted (M : ℝ) (β : ℕ → ℂ) (ω G : ℤ → ℂ) (L R : ℕ → ℂ) :=
  t.bare M β * L (t.product b) * R (t.external b) * (ω t.h * G t.h)

theorem weightedTerm (M : ℝ) (β : ℕ → ℂ) (ω G : ℤ → ℂ) (L R : ℕ → ℂ) :
    L (t.product b) * R (t.external b) * (t.signed b M β ω * G t.h) =
      wave (outside (t.exterior b)) * (t.weighted b M β ω G L R * wave (t.inner b)) := by
  unfold weighted signed
  ring

#print axioms productExternal
#print axioms externalEq
#print axioms scaled
#print axioms weightedTerm
end Event

namespace Allocation
variable (b : Allocation f D α)

theorem taperedEvents {M : ℝ} (m : 1 ≤ M) (N : ℕ) (W : ℝ) (ω : ℤ → ℂ) (β : ℕ → ℂ) :
    taperedSum (Rates.window m) f D N W α ω β =
      ∑ t : Event f D N (3*W), t.signed b M β ω *
        Stages.transform Rates.order (M/((t.product b * t.external b:ℕ):ℝ)) t.h := by
  rw [f.taperEvents,← sum_attach]
  change (∑ t ∈ (f.retained D N (3*W)).attach, _) =
    ∑ t ∈ (f.retained D N (3*W)).attach, _
  exact sum_congr rfl fun t _ => Event.taperedTerm t b m β ω

#print axioms taperedEvents
end Allocation
end Gap287.G41.Double
