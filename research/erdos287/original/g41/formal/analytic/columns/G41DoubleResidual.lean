import G41DoubleInventory

/-! Residual multiplicity at a fixed two-dimensional address. It is
enough to retain the old outside index, the common short gcd, the rank
of one divisor of the pre-dilation auxiliary product, and the ranks of
the two complementary labels within their product fibres. -/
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



def firstAux (o : Plate I B₁ B₂) := p.left.aux o.row o.first o.base.Δ.natAbs
def secondAux (o : Plate I B₁ B₂) := p.right.aux o.row o.second o.base.Δ.natAbs
def bundle (o : Plate I B₁ B₂) := p.firstAux o * p.secondAux o

def position (o : Plate I B₁ B₂) :=
  Multiplicity.rank (p.bundle o).divisors (fun _ => 0) (p.firstAux o)

def residual (o : Plate I B₁ B₂) :=
  (o.row,o.g,p.position o,
    Multiplicity.rank (p.left.remaining o.row) (p.left.key o.row) o.first,
    Multiplicity.rank (p.right.remaining o.row) (p.right.key o.row) o.second)

theorem raw₁ (u : Seed f D N) :
    p.firstAux (p.plate u) = (u.strip (p.allocation D)).d₁ := by
  change p.left.aux u.i.1 (p.fix₁ u) (u.overlap:ℤ).natAbs =
    p.left.aux u.i.1 (p.fix₁ u) u.overlap
  rw [Int.natAbs_natCast]

theorem raw₂ (u : Seed f D N) :
    p.secondAux (p.plate u) = (u.strip (p.allocation D)).d₂ := by
  change p.right.aux u.i.1 (p.fix₂ u) (u.overlap:ℤ).natAbs =
    p.right.aux u.i.1 (p.fix₂ u) u.overlap
  rw [Int.natAbs_natCast]

theorem expanded (u : Seed f D N) (a : Atlas Bucket) :
    ((p.plate u).stamp a).aux = p.bundle (p.plate u) * u.g := by
  rw [bundle,p.raw₁,p.raw₂]
  change ((((u.strip (p.allocation D)).d₁*Stripped.extra₁ u.active:ℕ):ℤ) *
    (((u.strip (p.allocation D)).d₂*Stripped.extra₂ u.active:ℕ):ℤ)).natAbs = _
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  calc
    _ = (u.strip (p.allocation D)).d₁*(u.strip (p.allocation D)).d₂ * (Stripped.extra₁ u.active * Stripped.extra₂ u.active) := by ring
    _ = _ := by rw [Stripped.addExtras]

theorem bundlePos (u : Seed f D N) : 0 < p.bundle (p.plate u) := by
  have e := u.slots (p.allocation D)
  have hp : 0 < (u.params (p.allocation D)).R := (p.plate u).pos
  have h : 0 < (u.params (p.allocation D)).R.toNat := by omega
  rw [e] at h
  rw [bundle,p.raw₁,p.raw₂]
  exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h)

theorem divides (u : Seed f D N) :
    p.bundle (p.plate u) ∣ period (f.fst u.i) (f.snd u.i) := by
  rw [bundle,p.raw₁,p.raw₂,← u.productExternal (p.allocation D)]
  apply dvd_mul_of_dvd_right
  rw [Seed.external,mul_assoc _ _ (u.strip (p.allocation D)).d₂]
  exact dvd_mul_left _ _

theorem member (u : Seed f D N) :
    p.firstAux (p.plate u) ∈ (p.bundle (p.plate u)).divisors :=
  Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(p.bundlePos u).ne'⟩

theorem positionLt (g : Layout w f D F H U P S R) (u : Seed f D N) :
    p.position (p.plate u) < ⌊P⌋₊ := by
  have h : (((p.bundle (p.plate u)).divisors.card):ℝ) ≤ P :=
    tau_of_dvd (periodPos _ _) (p.divides u) (g.periods _ u.mem)
  have b : Multiplicity (p.bundle (p.plate u)).divisors (fun _ => 0) ⌊P⌋₊ :=
    fun _ => (card_filter_le _ _).trans (Nat.le_floor h)
  exact b.lt (p.member u)

theorem sameRaw (h : p.bundle (p.plate u) = p.bundle (p.plate t))
    (s : p.position (p.plate u) = p.position (p.plate t)) :
    (u.strip (p.allocation D)).d₁ = (t.strip (p.allocation D)).d₁ ∧
    (u.strip (p.allocation D)).d₂ = (t.strip (p.allocation D)).d₂ := by
  have j := p.member u
  unfold position at s
  rw [h] at j s
  have k := Multiplicity.same j (p.member t) (f:=fun _ => 0) rfl s
  have a : 0 < p.firstAux (p.plate t) := Nat.pos_of_mul_pos_right (p.bundlePos t)
  rw [bundle,bundle,k] at h
  rw [← p.raw₁,← p.raw₁,← p.raw₂,← p.raw₂]
  exact ⟨k,Nat.eq_of_mul_eq_mul_left a h⟩

#print axioms expanded
#print axioms positionLt
#print axioms sameRaw
end Plans
end Gap287.G41.Double
