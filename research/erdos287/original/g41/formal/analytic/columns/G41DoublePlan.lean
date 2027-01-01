import G41DoubleSlots

/-! A deterministic allocation from the two original recipes, with all
common parts computed by gcd. -/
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


include p in
theorem free {k : Index I J} (hk : k ∈ f.indices) :
    Squarefree (period (f.fst k) (f.snd k)) := by
  have h₁ : Squarefree (f.fst k).q :=
    p.squarefree _ (f.mem.mp hk).1 _ (f.mem.mp hk).2.1
  have h₂ : Squarefree (f.snd k).q :=
    p.squarefree _ (f.mem.mp hk).1 _ (f.mem.mp hk).2.2
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero h₁.ne_zero h₂.ne_zero)
  intro a
  rw [Nat.factorization_lcm h₁.ne_zero h₂.ne_zero]
  exact max_le (h₁.natFactorization_le_one a) (h₂.natFactorization_le_one a)

def strip (i : Index I J) (h : i ∈ f.indices) : Stripped (f.fst i) (f.snd i) α where
  s := p.s i.1
  q := p.q i.1
  a₁ := p.left.x i.1 i.2.1 (delta (f.fst i) (f.snd i))
  a₂ := p.right.x i.1 i.2.2 (delta (f.fst i) (f.snd i))
  b₁ := p.left.un i.1 (p.left.fixed i.1 i.2.1) (delta (f.fst i) (f.snd i))
  b₂ := p.right.un i.1 (p.right.fixed i.1 i.2.2) (delta (f.fst i) (f.snd i))
  d₁ := p.left.aux i.1 (p.left.fixed i.1 i.2.1) (delta (f.fst i) (f.snd i))
  d₂ := p.right.aux i.1 (p.right.fixed i.1 i.2.2) (delta (f.fst i) (f.snd i))
  shared := p.shared _ (f.mem.mp h).1 _ (f.mem.mp h).2.1
  same := (p.shared _ (f.mem.mp h).1 _ (f.mem.mp h).2.1).trans
    (p.shared _ (f.mem.mp h).1 _ (f.mem.mp h).2.2).symm
  agree := by
    rw [Family.fst,p.shared _ (f.mem.mp h).1 _ (f.mem.mp h).2.1]
    exact p.agree _ (f.mem.mp h).1 _ (f.mem.mp h).2.1 _ (f.mem.mp h).2.2
  left := p.left.strip (f.mem.mp h).1 (f.mem.mp h).2.1
    (p.squarefree _ (f.mem.mp h).1 _ (f.mem.mp h).2.1) (Nat.gcd_dvd_left _ _)
  right := p.right.strip (f.mem.mp h).1 (f.mem.mp h).2.2
    (p.squarefree _ (f.mem.mp h).1 _ (f.mem.mp h).2.2) (Nat.gcd_dvd_right _ _)
  squarefree := p.free h
  target₁ := p.left.target (f.mem.mp h).1 (f.mem.mp h).2.1 _
  target₂ := (p.right.target (f.mem.mp h).1 (f.mem.mp h).2.2
    (delta (f.fst i) (f.snd i))).of_dvd (Int.natCast_dvd_natCast.mpr
      (Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_refl _)))

def allocation (D : ℕ) : Allocation f D α where
  choose i h _ := p.strip i h

def one (u : Seed f D N) := p.left.chosen u.i.1 u.i.2.1
def two (u : Seed f D N) := p.right.chosen u.i.1 u.i.2.2
def fix₁ (u : Seed f D N) := p.left.fixed u.i.1 u.i.2.1
def fix₂ (u : Seed f D N) := p.right.fixed u.i.1 u.i.2.2
def del₁ (u : Seed f D N) := p.left.part u.i.1 u.i.2.1 u.overlap
def del₂ (u : Seed f D N) := p.right.part u.i.1 u.i.2.2 u.overlap

variable (u : Seed f D N)

theorem valid₁ : p.one u ∈ p.left.selected ∧ p.fix₁ u ∈ p.left.remaining u.i.1 :=
  p.left.mem _ (f.mem.mp u.mem).1 _ (f.mem.mp u.mem).2.1

theorem valid₂ : p.two u ∈ p.right.selected ∧ p.fix₂ u ∈ p.right.remaining u.i.1 :=
  p.right.mem _ (f.mem.mp u.mem).1 _ (f.mem.mp u.mem).2.2

theorem recover₁ :
    p.del₁ u * p.left.key u.i.1 (p.fix₁ u) = u.overlap * u.left (p.allocation D) := by
  obtain ⟨hi,hj,_⟩ := f.mem.mp u.mem
  exact p.left.recover hi hj (p.squarefree _ hi _ hj) (Nat.gcd_dvd_left _ _)

theorem recover₂ :
    p.del₂ u * p.right.key u.i.1 (p.fix₂ u) = u.overlap * u.right (p.allocation D) := by
  obtain ⟨hi,_,hj⟩ := f.mem.mp u.mem
  exact p.right.recover hi hj (p.squarefree _ hi _ hj) (Nat.gcd_dvd_right _ _)

theorem drop₁ : p.del₁ u ∣ u.overlap := Nat.gcd_dvd_left _ _
theorem drop₂ : p.del₂ u ∣ u.overlap := Nat.gcd_dvd_left _ _

theorem delPos₁ : 0 < p.del₁ u := Nat.gcd_pos_of_pos_left _ (deltaPos _ _)
theorem delPos₂ : 0 < p.del₂ u := Nat.gcd_pos_of_pos_left _ (deltaPos _ _)

theorem oneEq :
    p.del₁ u * (u.strip (p.allocation D)).a₁ = p.left.a (p.one u) :=
  Slice.take _ _

theorem twoEq :
    p.del₂ u * (u.strip (p.allocation D)).a₂ = p.right.a (p.two u) :=
  Slice.take _ _

#print axioms strip
#print axioms recover₁
#print axioms recover₂
end Plans
end Gap287.G41.Double
