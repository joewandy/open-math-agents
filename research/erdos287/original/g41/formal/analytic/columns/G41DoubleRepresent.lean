import G41DoubleEnvelope
import G41DoubleTrace

/-! Separate the row coefficients before the second square. The remaining
input is an equality of ordinary finite coefficient fibres. No bound on an
oscillatory sum is included in the representation data. -/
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

namespace Packet
variable (p : Packet SlotId)

def coefficient (x : Point) (i : SlotId) : ℂ :=
  if x.2.2 = p.rotation i ∧ IsCoprime (p.p.Δ*(p.row i).a₁*x.2.1) ((p.row i).a₂*x.1)
  then p.weight i else 0

def angle (x : Point) (i : SlotId) :=
  Bridge.inner p.p (p.row i) x.1
    (chooseResidue (p.p.Δ*(p.row i).a₁*x.2.1) ((p.row i).a₂*x.1) 1)

theorem pointSum (x : Point) :
    p.atPoint x = ∑ i ∈ p.slots, p.coefficient x i * wave (p.angle x i) := by
  unfold atPoint line
  apply sum_congr rfl
  intro i _
  unfold term individual coefficient angle
  by_cases j : x.2.2 = p.rotation i
  · by_cases h : IsCoprime (p.p.Δ*(p.row i).a₁*x.2.1) ((p.row i).a₂*x.1)
    · simp [j,h]
    simp [j,h]
  simp [j]

end Packet

structure Coordinates (p : Base) (r : Row) (q : Base) (s : Row) (x : Packet.Point) : Prop where
  c : p.c = x.1
  z : p.z = x.2.1
  alpha : p.α = q.α
  t : p.t = q.t
  delta : p.Δ = q.Δ
  one : r.a₁ = s.a₁
  two : r.a₂ = s.a₂
  k : r.k = s.k

theorem Event.angleEq (t : Event f D N W) (b : Allocation f D α)
    (p : Packet SlotId) (x : Packet.Point) (i : SlotId)
    (h : Coordinates (t.exterior b) (t.row b) p.p (p.row i) x) :
    t.inner b = p.angle x i := by
  let a := t.exterior b
  let j := t.row b
  change Bridge.inner a j a.c (chooseResidue (a.Δ*j.a₁*a.z) (j.a₂*a.c) 1) = _
  unfold a j Packet.angle Bridge.inner
  rw [h.c,h.z,h.alpha,h.t,h.delta,h.one,h.two,h.k]

namespace Envelope
variable (e : Envelope K Label SlotId)

def packet (k : K) := e.box (e.loc k).1

def point (k : K) := (e.loc k).2

end Envelope

structure Representation (a : Grouping z N W K) (weight : Event f D N W → ℂ)
    (e : Envelope K Label SlotId) where
  idx : Event f D N W → SlotId
  mem : ∀ k ∈ a.outer, ∀ t ∈ a.fibre k, weight t ≠ 0 → idx t ∈ (e.packet k).slots
  coordinates : ∀ k ∈ a.outer, ∀ t ∈ a.fibre k, weight t ≠ 0 →
    Coordinates (t.exterior z) (t.row z) (e.packet k).p ((e.packet k).row (idx t)) (e.point k)
  coefficients : ∀ k ∈ a.outer, ∀ i ∈ (e.packet k).slots,
    (∑ t ∈ a.fibre k, if idx t = i then weight t else 0) =
      e.multiplier k * (e.packet k).coefficient (e.point k) i

namespace Representation
variable {a : Grouping z N W K} {weight : Event f D N W → ℂ}
    {e : Envelope K Label SlotId} (r : Representation a weight e)
include r

theorem factor {k : K} (hk : k ∈ a.outer) :
    a.rowSum weight k = e.multiplier k * e.atSite (e.loc k) := by
  change _ = e.multiplier k * (e.packet k).atPoint (e.point k)
  rw [Packet.pointSum,mul_sum]
  calc
    _ = ∑ i ∈ (e.packet k).slots,
        (∑ t ∈ a.fibre k, if r.idx t = i then weight t else 0) *
          wave ((e.packet k).angle (e.point k) i) := by
      simp only [sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      unfold Grouping.rowSum
      apply sum_congr rfl
      intro t ht
      by_cases y : weight t = 0
      · simp [y]
      have u := t.angleEq z (e.packet k) (e.point k) _ (r.coordinates k hk t ht y)
      simp [r.mem k hk t ht y,u]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [r.coefficients k hk i hi,mul_assoc]

theorem estimate (P : ℝ) (inside : ∀ k ∈ a.outer, e.loc k ∈ e.sites)
    (overlap : ∀ x ∈ e.sites, e.load a.outer x ≤ P*e.major x) :
    ‖a.sum weight‖^2 ≤ (a.outer.card:ℝ)*(P*e.mass) := by
  have h := a.cauchy weight
  rw [← a.identity] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (e.enlarge _ _ P inside overlap (fun _ hk => r.factor hk)) (Nat.cast_nonneg _))

#print axioms factor
#print axioms estimate
end Representation
end Gap287.G41.Double
