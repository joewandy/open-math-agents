import G41DoubleFibre

/-! The support on a smooth grid matters only where both reduced short
coefficients survive. The artificial dilation is included in both. -/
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

variable {w : Window} {F H U : ℕ} {P S R X₁ X₂ Y₁ Y₂ L₁ L₂ K₁ K₂ : ℝ}
  {m n : ℕ} {u t : Seed f D N}



variable (a : Atlas Bucket) (C : Finset ℕ)

def place (u : Seed f D N) := a.grid (a.name (u.params (p.allocation D)))

structure Fits (D N : ℕ) (β : ℕ → ℂ) (V : ℝ) : Prop where
  vp : 0 ≤ V
  inside : ∀ u : Seed f D N, (u.params (p.allocation D)).c ∈ (p.place a u).C ∧
    (u.params (p.allocation D)).z ∈ (p.place a u).Z
  smooth : ∀ u : Seed f D N, β (u.g*u.l) ≠ 0 → β (u.g*u.r) ≠ 0 →
    (p.place a u).smooth (u.params (p.allocation D)).c (u.params (p.allocation D)).z = 1
  cap : ∀ u : Seed f D N,
    ((u.params (p.allocation D)).c.natAbs.divisors.card:ℝ) *
      (u.params (p.allocation D)).z.natAbs.divisors.card ≤ V

theorem multiplierBound (h : p.left.Size X₁ Y₁ L₁ K₁ m)
    (h' : p.right.Size X₂ Y₂ L₂ K₂ n) (u : Seed f D N) :
    ‖p.multiplier C D N (p.plate u)‖ ≤ K₁*K₂ := by
  have hi := (f.mem.mp u.mem).1
  unfold multiplier
  split
  · rw [norm_mul,norm_star]
    exact mul_le_mul (h.weight _ hi _ (p.valid₁ u).2)
      (h'.weight _ hi _ (p.valid₂ u).2) (norm_nonneg _) h.kp
  rw [norm_zero]
  exact mul_nonneg h.kp h'.kp

theorem support (u : Seed f D N)
    (nz : (p.design a C D N).outside M β (p.plate u) ≠ 0) :
    β (u.g*u.l) ≠ 0 ∧ β (u.g*u.r) ≠ 0 := by
  have a₁ : (p.blueprint D N).shorts (p.plate u) β =
      β (u.g*u.l) * star (β (u.g*u.r)) := by
    change β (u.g*(u.l:ℤ).toNat) * star (β (u.g*(u.r:ℤ).toNat)) = _
    rw [Int.toNat_natCast,Int.toNat_natCast]
  have k : (p.blueprint D N).shorts (p.plate u) β ≠ 0 := by
    intro h
    exact nz (by rw [Design.outside,h,mul_zero,zero_mul,zero_mul])
  rw [a₁] at k
  exact ⟨left_ne_zero_of_mul k,fun e => k (by rw [e,star_zero,mul_zero])⟩

theorem provision {V : ℝ} (g : Layout w f D F H U P S R)
    (h : p.left.Size X₁ Y₁ L₁ K₁ m) (h' : p.right.Size X₂ Y₂ L₂ K₂ n)
    (r : p.Fits a D N β V) (W : ℝ) :
    (p.design a C D N).Provision M β W (fibreCost D m n P) V (K₁*K₂) := by
  have q := g.p0
  refine ⟨by unfold fibreCost; positivity,r.vp,?_,?_,?_,?_,fun x y _ => p.fibre a C g h h' N W x y⟩
  · intro k hk
    obtain ⟨u,e⟩ := (p.blueprint D N).live hk
    rw [← e]
    exact r.inside u
  · intro k hk nz
    obtain ⟨u,e⟩ := (p.blueprint D N).live hk
    rw [← e] at nz ⊢
    obtain ⟨l,b⟩ := p.support a C u nz
    exact r.smooth u l b
  · intro o ho
    obtain ⟨u,rfl⟩ := ho
    exact p.multiplierBound C h h' u
  intro k hk
  obtain ⟨u,e⟩ := (p.blueprint D N).live hk
  rw [Design.divisors,Design.site,card_product,Nat.cast_mul]
  dsimp only
  rw [← e]
  exact r.cap u

#print axioms support
#print axioms provision
end Plans
end Gap287.G41.Double
