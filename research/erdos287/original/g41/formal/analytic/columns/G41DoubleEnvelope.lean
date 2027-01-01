import G41DoubleRectangle

/-! Enlarge the nonnegative square before using the complete rectangular
identity. The overlap ceiling sums the squared norm of all original
multipliers landing at a given outer label, rotation and free point. -/
noncomputable section
namespace Gap287.G41.Double
open Gap287.G41.Projection
open scoped Classical
set_option maxHeartbeats 2400000

open Finset
universe u v w
variable {K : Type u} {B : Type v} {T : Type w}

theorem stretch [DecidableEq B] (A : Finset K) (D : Finset B) (loc : K → B)
    (m : K → ℂ) (g : B → ℂ) (price : B → ℝ)
    (inside : ∀ k ∈ A, loc k ∈ D)
    (overlap : ∀ b ∈ D, (∑ k ∈ A, if loc k = b then ‖m k‖^2 else 0) ≤ price b) :
    (∑ k ∈ A, ‖m k * g (loc k)‖^2) ≤ ∑ b ∈ D, price b * ‖g b‖^2 := by
  calc
    _ = ∑ b ∈ D, (∑ k ∈ A, if loc k = b then ‖m k‖^2 else 0) * ‖g b‖^2 := by
      simp only [sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      simp [inside k hk,mul_pow]
    _ ≤ _ := sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (overlap b hb) (sq_nonneg _)

namespace Packet
abbrev Point := ℤ × ℤ × ℤ
variable (p : Packet T)

def points := p.C ×ˢ p.Z ×ˢ Ico 0 p.p.R

def atPoint (x : Point) := p.line x.2.2 x.1 x.2.1

def major (x : Point) := p.smooth x.1 x.2.1

theorem pointCost :
    (∑ x ∈ p.points, p.major x * ‖p.atPoint x‖^2) = p.signed.re := by
  rw [← p.costEq]
  simp only [points,sum_product,major,atPoint,cost,value,mul_sum]

end Packet

abbrev Address (B : Type v) := Σ _ : B, Packet.Point

structure Envelope (K : Type u) (B : Type v) (T : Type w) where
  labels : Finset B
  box : B → Packet T
  loc : K → Address B
  multiplier : K → ℂ

namespace Envelope
variable (e : Envelope K B T)

def sites := e.labels.sigma fun b => (e.box b).points

def atSite (x : Address B) := (e.box x.1).atPoint x.2

def major (x : Address B) := (e.box x.1).major x.2

def load (A : Finset K) (x : Address B) :=
  ∑ k ∈ A, if e.loc k = x then ‖e.multiplier k‖^2 else 0

def mass := ∑ b ∈ e.labels, (e.box b).signed.re

theorem enlarge (A : Finset K) (row : K → ℂ) (P : ℝ)
    (inside : ∀ k ∈ A, e.loc k ∈ e.sites)
    (overlap : ∀ x ∈ e.sites, e.load A x ≤ P*e.major x)
    (rep : ∀ k ∈ A, row k = e.multiplier k*e.atSite (e.loc k)) :
    (∑ k ∈ A, ‖row k‖^2) ≤ P*e.mass := by
  calc
    _ = ∑ k ∈ A, ‖e.multiplier k*e.atSite (e.loc k)‖^2 := by
      exact sum_congr rfl fun k hk => by rw [rep k hk]
    _ ≤ ∑ x ∈ e.sites, P*e.major x*‖e.atSite x‖^2 :=
      stretch A e.sites e.loc e.multiplier e.atSite (fun x => P*e.major x) inside overlap
    _ = _ := by
      rw [sites,sum_sigma,mass,mul_sum]
      apply sum_congr rfl
      intro b _
      simp only [major,atSite,mul_assoc,← mul_sum]
      rw [(e.box b).pointCost]

#print axioms stretch
#print axioms enlarge
end Envelope
end Gap287.G41.Double
