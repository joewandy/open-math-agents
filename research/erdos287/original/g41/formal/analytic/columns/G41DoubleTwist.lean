import G41DoublePanel
import G41DoubleRepresent
import G41DoubleTaperEvents

/-! Transfer the modulation of the two inner factors and frequency through
an ordinary unmodulated coefficient representation. No new representation
is requested for any Fourier increment or binary sign choice. -/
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
universe a₀ b₀
variable {Label : Type a₀} {SlotId : Type b₀}
variable {M : ℝ} {ω G : ℤ → ℂ} {L₀ R₀ : ℕ → ℂ}


namespace Packet

theorem twistCoefficient (p : Packet SlotId) (l : ℕ → ℂ) (H : ℤ → ℂ)
    (x : Point) (i : SlotId) :
    (p.twist l H).coefficient x i =
      p.coefficient x i * l (p.row i).a.natAbs * H (p.row i).h := by
  unfold twist coefficient
  simp only
  split <;> simp

#print axioms twistCoefficient
end Packet

namespace Envelope
def twist (e : Envelope K Label SlotId) (l : ℕ → ℂ) (H : ℤ → ℂ) :
    Envelope K Label SlotId :=
  {e with box := fun b => (e.box b).twist l H}
end Envelope

def modulated (z : Allocation f D α) (weight : Event f D N W → ℂ)
    (l : ℕ → ℂ) (H : ℤ → ℂ) (t : Event f D N W) :=
  weight t * l (t.product z) * H t.h

namespace Representation
variable {a : Grouping z N W K} {weight : Event f D N W → ℂ}
    {e : Envelope K Label SlotId} (r : Representation a weight e)

/-- The generic representation identified k in the inner phase. This extra
property records that the slot really has the signed frequency h as well. -/
def PreservesH : Prop :=
  ∀ k ∈ a.outer, ∀ t ∈ a.fibre k, weight t ≠ 0 → t.h = ((e.packet k).row (r.idx t)).h

theorem product {k : K} (hk : k ∈ a.outer) {t : Event f D N W} (ht : t ∈ a.fibre k)
    (hw : weight t ≠ 0) : t.product z = ((e.packet k).row (r.idx t)).a.natAbs := by
  have c := r.coordinates k hk t ht hw
  have eq : (t.row z).a = ((e.packet k).row (r.idx t)).a := by
    rw [Row.a,c.one,c.two,Row.a]
  rw [← eq,t.productInt,Int.natAbs_natCast]

def twist (h : r.PreservesH) (l : ℕ → ℂ) (H : ℤ → ℂ) :
    Representation a (modulated z weight l H) (e.twist l H) where
  idx := r.idx
  mem := by
    intro k hk t ht m
    exact r.mem k hk t ht (fun u => m (by simp [modulated,u]))
  coordinates := by
    intro k hk t ht m
    exact r.coordinates k hk t ht (fun u => m (by simp [modulated,u]))
  coefficients := by
    intro k hk i hi
    change _ = e.multiplier k * ((e.packet k).twist l H).coefficient (e.point k) i
    rw [Packet.twistCoefficient,← mul_assoc,← mul_assoc,← r.coefficients k hk i hi,
      sum_mul,sum_mul]
    apply sum_congr rfl
    intro t ht
    by_cases e₁ : r.idx t = i
    · subst i
      by_cases e₂ : weight t = 0
      · simp [modulated,e₂]
      simp only [ite_true,modulated,r.product hk ht e₂,h k hk t ht e₂]
    simp [e₁]

theorem twistEstimate (h : r.PreservesH) (l : ℕ → ℂ) (H : ℤ → ℂ)
    (P : ℝ) (inside : ∀ k ∈ a.outer, e.loc k ∈ e.sites)
    (overlap : ∀ x ∈ e.sites, e.load a.outer x ≤ P*e.major x) :
    (a.dispersion (modulated z weight l H)).re ≤ P*(e.twist l H).mass := by
  rw [← a.identity]
  exact (e.twist l H).enlarge _ _ P inside overlap fun _ hk => (r.twist h l H).factor hk

#print axioms twist
#print axioms twistEstimate
end Representation

namespace Grouping
variable (a : Grouping z N W K)

def KeepsGcd : Prop :=
  ∀ k ∈ a.outer, ∀ t ∈ a.fibre k, ∀ u ∈ a.fibre k, u.g = t.g

def withGcd (z : Allocation f D α) (N : ℕ) (W : ℝ) : Grouping z N W (Base × ℕ) where
  key t := (t.exterior z,t.g)
  plane k := k.1
  eq _ := rfl

theorem keptGcd (z : Allocation f D α) (N : ℕ) (W : ℝ) : (withGcd z N W).KeepsGcd := by
  intro k _ t ht u hu
  exact congrArg Prod.snd ((mem_filter.mp hu).2.trans (mem_filter.mp ht).2.symm)

theorem removeOuter (gc : a.KeepsGcd) (weight : Event f D N W → ℂ)
    (r : ℕ → ℂ) (hr : Stages.UnitMask r) :
    ‖a.sum (fun t => weight t * r (t.external z))‖^2 ≤
      (a.outer.card:ℝ) * (a.dispersion weight).re := by
  apply (a.cauchy _).trans
  rw [← a.identity,← a.identity]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro k hk
  obtain ⟨t,ht,he⟩ := mem_image.mp hk
  have m : t ∈ a.fibre k := mem_filter.mpr ⟨ht,he⟩
  have eq : a.rowSum (fun u => weight u * r (u.external z)) k =
      a.rowSum weight k * r (t.external z) := by
    unfold rowSum
    rw [sum_mul]
    apply sum_congr rfl
    intro u hu
    dsimp only
    rw [t.externalEq z (gc k hk t m u hu) ((a.planeEq hu).trans (a.planeEq m).symm)]
    ring
  rw [eq,norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (norm_nonneg _) (hr _)) _

#print axioms keptGcd
#print axioms removeOuter
end Grouping
end Gap287.G41.Double
