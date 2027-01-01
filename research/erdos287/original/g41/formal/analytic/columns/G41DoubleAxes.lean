import G41DoubleDyads
import G41DoubleAtlas

/-! A concrete atlas with finite positive axes and the product cutoff
used in the signed transform. -/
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

namespace Dyads

def rectangle (j : ℕ) (D C : ℝ) : Grid where
  C := axis C
  Z := axis D
  cnz _ h := (lt_of_lt_of_le Int.zero_lt_one (mem_Icc.mp h).1).ne'
  smooth := pad j D C
  pos _ _ _ _ := mul_nonneg (DICutoff.phi_bounds _ _).1 (DICutoff.phi_bounds _ _).1

def board (k j : ℕ) (L₁ L₂ : ℝ) : Atlas (Bins k) where
  name x := (tag k x.z.natAbs,tag k x.c.natAbs)
  grid b := rectangle j (scale L₁ b.1) (scale L₂ b.2)

def lower (D : ℕ) (B A : ℝ) := B*A/(D:ℝ)^2

theorem lowerBound {r d g b : ℕ} {B A : ℝ}
    (dp : 0 < d) (du : d ≤ D) (gu : g ≤ D)
    (bp : 0 ≤ B) (bl : B ≤ (g:ℝ)*r) (al : A ≤ b) :
    lower D B A ≤ ((r*Slice.rest d b:ℕ):ℝ) := by
  have a : 0 < D := dp.trans_le du
  have x : B ≤ (D:ℝ)*r :=
    bl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr gu) (Nat.cast_nonneg _))
  have y : A ≤ (D:ℝ)*Slice.rest d b := by
    rw [← Nat.cast_mul]
    apply al.trans
    exact Nat.cast_le.mpr ((Slice.take d b).ge.trans
      (Nat.mul_le_mul_right _ ((Nat.le_of_dvd dp (Nat.gcd_dvd_left d b)).trans du)))
  rw [lower,div_le_iff₀ (by positivity),Nat.cast_mul]
  calc
    _ ≤ B*((D:ℝ)*Slice.rest d b) := mul_le_mul_of_nonneg_left y bp
    _ ≤ ((D:ℝ)*r)*((D:ℝ)*Slice.rest d b) := mul_le_mul_of_nonneg_right x (by positivity)
    _ = _ := by ring

#print axioms lowerBound
end Dyads

namespace Seed
variable (u : Seed f D N) (z : Allocation f D α)

def rowC := u.l * (u.strip z).b₂
def rowZ := u.r * (u.strip z).b₁
theorem cEq : (u.params z).c = (u.rowC z:ℤ) := by rw [rowC,Nat.cast_mul]; rfl
theorem zEq : (u.params z).z = (u.rowZ z:ℤ) := by rw [rowZ,Nat.cast_mul]; rfl
theorem cPos : 0 < u.rowC z := Nat.mul_pos (mem_Icc.mp u.lm).1 (Nat.pos_of_ne_zero (u.blocks z).2)
theorem zPos : 0 < u.rowZ z := Nat.mul_pos (mem_Icc.mp u.rm).1 (Nat.pos_of_ne_zero (u.blocks z).1)

variable {w : Window} {F H U : ℕ} {P S R : ℝ}

theorem cBound (g : Layout w f D F H U P S R) : u.rowC z ≤ N*U := by
  apply Nat.mul_le_mul ((mem_Icc.mp u.lm).2.trans (Nat.div_le_self _ _))
  have v : (u.strip z).b₂ ∣ (f.snd u.i).r := by
    rw [(u.strip z).right]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  exact (Nat.le_of_dvd (f.snd u.i).rp v).trans
    (g.bound _ (f.mem.mp u.mem).1 _ (f.mem.mp u.mem).2.2)

theorem zBound (g : Layout w f D F H U P S R) : u.rowZ z ≤ N*U := by
  apply Nat.mul_le_mul ((mem_Icc.mp u.rm).2.trans (Nat.div_le_self _ _))
  have v : (u.strip z).b₁ ∣ (f.fst u.i).r := by
    rw [(u.strip z).left]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  exact (Nat.le_of_dvd (f.fst u.i).rp v).trans
    (g.bound _ (f.mem.mp u.mem).1 _ (f.mem.mp u.mem).2.1)

#print axioms cBound
#print axioms zBound
end Seed
end Gap287.G41.Double
