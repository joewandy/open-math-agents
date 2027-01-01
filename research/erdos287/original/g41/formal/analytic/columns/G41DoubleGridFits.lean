import G41DoubleWidths

/-! The clamped logarithmic bins cover every admissible reduced address
and, on the actual nonzero short support, attain exactly one. -/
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

open Dyads
variable {B₀ T₁ T₂ U₁ U₂ : ℝ} {j k : ℕ}

variable {w : Window} {P S R V : ℝ} {F H U : ℕ}

namespace Edges
variable {p} (e : p.Edges N β B₀ T₁ U₁ T₂ U₂)
include e

theorem fits (g : Layout w f D F H U P S R) (j k : ℕ)
    (room : ∀ _ : Seed f D N, N*U < 2^k)
    (cap : ∀ n ∈ Icc 1 (N*U), (n.divisors.card:ℝ) ≤ V) :
    p.Fits (board k j (lower D B₀ T₁) (lower D B₀ T₂)) D N β (V^2) := by
  let z := p.allocation D
  let A := lower D B₀ T₁
  let B' := lower D B₀ T₂
  refine ⟨sq_nonneg _,?_,?_,?_⟩
  · intro u
    change (u.params z).c ∈ axis (scale B' (tag k (u.params z).c.natAbs)) ∧
      (u.params z).z ∈ axis (scale A (tag k (u.params z).z.natAbs))
    rw [u.cEq,u.zEq,Int.natAbs_natCast,Int.natAbs_natCast]
    exact ⟨inside _ (u.cPos z) ((u.cBound z g).trans_lt (room u)),
      inside _ (u.zPos z) ((u.zBound z g).trans_lt (room u))⟩
  · intro u h q
    change pad j (scale A (tag k (u.params z).z.natAbs))
      (scale B' (tag k (u.params z).c.natAbs)) (u.params z).c (u.params z).z = 1
    rw [u.cEq,u.zEq,Int.natAbs_natCast,Int.natAbs_natCast,pad,
      phi j (u.cPos z) ((u.cBound z g).trans_lt (room u)) (e.cLow u h),
      phi j (u.zPos z) ((u.zBound z g).trans_lt (room u)) (e.zLow u q),one_mul]
  intro u
  rw [u.cEq,u.zEq,Int.natAbs_natCast,Int.natAbs_natCast,pow_two]
  have a := cap _ (mem_Icc.mpr ⟨u.cPos z,u.cBound z g⟩)
  have b := cap _ (mem_Icc.mpr ⟨u.zPos z,u.zBound z g⟩)
  exact mul_le_mul a b (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans a)

open Real Rates
variable {v₀ : ℝ}

theorem gridFits (v : Height v₀) (m : 1 ≤ M)
    (g : layout (window m) f v₀ S R F U)
    (mu : M ≤ exp (3*v₀)) (nl : log N ≤ 2*v₀)
    (cap : ∀ n ∈ Icc 1 (N*U), (n.divisors.card:ℝ) ≤ V) (j : ℕ) :
    p.Fits (board (bits v₀) j (lower (discard v₀) B₀ T₁) (lower (discard v₀) B₀ T₂))
      (discard v₀) N β (V^2) := by
  refine e.fits g j (bits v₀) ?_ cap
  intro u
  have hu := (f.mem.mp u.mem).1
  have a : (U:ℝ) ≤ M := (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (g.sp.trans (g.low _ hu))).trans (g.maxLong _ hu)
  have b : (N:ℝ) ≤ exp (3*v₀) := by
    have pn : 0 < (N:ℝ) := by
      exact_mod_cast (show 1 ≤ N from (mem_Icc.mp (shortIndex u.lm u.active.gp)).1.trans
        (mem_Icc.mp (shortIndex u.lm u.active.gp)).2)
    exact (log_le_iff_le_exp pn).mp (nl.trans (by linarith only [v.one]))
  have total : ((N*U:ℕ):ℝ) ≤ exp (3*v₀)^2 := by
    rw [Nat.cast_mul,pow_two]
    exact mul_le_mul b (a.trans mu) (Nat.cast_nonneg _) (exp_pos _).le
  exact lt_trans (Nat.lt_succ_self _) (enoughBits v (exp_pos _) le_rfl total)

#print axioms fits
#print axioms gridFits
end Edges
end Plans
end Gap287.G41.Double
