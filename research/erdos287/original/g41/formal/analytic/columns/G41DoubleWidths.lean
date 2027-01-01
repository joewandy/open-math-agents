import G41DoubleAxes

/-! Spectral widths in terms of the original complementary main bins.
Removing the intersection and the common short gcd costs at most the
square of the small discard threshold. -/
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


structure Edges (N : ℕ) (β : ℕ → ℂ) (B₀ T₁ U₁ T₂ U₂ : ℝ) : Prop where
  bp : 0 ≤ B₀
  bn : B₀ ≤ N
  short : ∀ n ∈ Icc 1 N, β n ≠ 0 → B₀ ≤ n
  first : ∀ i ∈ f.outside, ∀ x ∈ p.left.remaining i,
    T₁ ≤ p.left.b i x ∧ (p.left.b i x:ℝ) ≤ U₁
  second : ∀ i ∈ f.outside, ∀ x ∈ p.right.remaining i,
    T₂ ≤ p.right.b i x ∧ (p.right.b i x:ℝ) ≤ U₂

namespace Edges
variable {p} (e : p.Edges N β B₀ T₁ U₁ T₂ U₂)
include e

theorem cLow (u : Seed f D N) (nz : β (u.g*u.l) ≠ 0) :
    lower D B₀ T₂ ≤ u.rowC (p.allocation D) := by
  have a := e.short _ (shortIndex u.lm u.active.gp) nz
  rw [Nat.cast_mul] at a
  exact lowerBound (d:=u.overlap) (deltaPos _ _) u.active.delt (mem_Icc.mp u.gm).2 e.bp a
    (e.second _ (f.mem.mp u.mem).1 _ (p.valid₂ u).2).1

theorem zLow (u : Seed f D N) (nz : β (u.g*u.r) ≠ 0) :
    lower D B₀ T₁ ≤ u.rowZ (p.allocation D) := by
  have a := e.short _ (shortIndex u.rm u.active.gp) nz
  rw [Nat.cast_mul] at a
  exact lowerBound (d:=u.overlap) (deltaPos _ _) u.active.delt (mem_Icc.mp u.gm).2 e.bp a
    (e.first _ (f.mem.mp u.mem).1 _ (p.valid₁ u).2).1

omit e in
theorem upper {x d n D : ℕ} {U T : ℝ}
    (dp : 0 < D) (b : 0 ≤ B₀) (bn : B₀ ≤ N) (l : T ≤ x) (r : (x:ℝ) ≤ U)
    (u : n ≤ N) :
    lower D B₀ T ≤ (N:ℝ)*U ∧ ((n*Slice.rest d x:ℕ):ℝ) ≤ (N:ℝ)*U := by
  have z := (Nat.cast_nonneg _).trans r
  constructor
  · have q : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from dp)
    rw [lower,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (l.trans r) b).trans
      ((mul_le_mul_of_nonneg_right bn z).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ q)))
  rw [Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr u) ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans r)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem range {t : Stamp (Bins k)}
    (h : t ∈ p.labels (board k j (lower D B₀ T₁) (lower D B₀ T₂)) D N) :
    scale (lower D B₀ T₁) t.bucket.1 ≤ (N:ℝ)*U₁ ∧
    scale (lower D B₀ T₂) t.bucket.2 ≤ (N:ℝ)*U₂ := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  let u := x.seed
  let z := p.allocation D
  have d : 0 < D := u.active.gp.trans_le (mem_Icc.mp u.gm).2
  obtain ⟨a,b⟩ := e.first _ (f.mem.mp u.mem).1 _ (p.valid₁ u).2
  obtain ⟨m,n⟩ := e.second _ (f.mem.mp u.mem).1 _ (p.valid₂ u).2
  have l := upper (d:=u.overlap) d e.bp e.bn a b
    ((mem_Icc.mp u.rm).2.trans (Nat.div_le_self _ _))
  have r := upper (d:=u.overlap) d e.bp e.bn m n
    ((mem_Icc.mp u.lm).2.trans (Nat.div_le_self _ _))
  change scale (lower D B₀ T₁) (tag k (u.params z).z.natAbs) ≤ (N:ℝ)*U₁ ∧
    scale (lower D B₀ T₂) (tag k (u.params z).c.natAbs) ≤ (N:ℝ)*U₂
  rw [u.zEq,u.cEq,Int.natAbs_natCast,Int.natAbs_natCast]
  exact ⟨scaleHigh _ _ (u.zPos z) l.1 l.2,scaleHigh _ _ (u.cPos z) r.1 r.2⟩

#print axioms cLow
#print axioms zLow
#print axioms range
end Edges
end Plans
end Gap287.G41.Double
