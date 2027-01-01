import G41DoubleResidual

/-! Equality of the detector address and the two reduced shorts fixes
the shared numerical modulus. With the residual ranks it recovers the
complete exterior label, including all root data. -/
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

namespace Recipe
variable (r : Recipe f α s A B)

theorem read {i j : I} {x y : B} {d d' k k' b b' w w' : ℕ}
    (hx : x ∈ r.remaining i) (hy : y ∈ r.remaining j)
    (e : i = j) (dp : 0 < d) (d₀ : d = d') (k₀ : k = k') (b₀ : b = b') (w₀ : w = w')
    (a : d * r.key i x = k * (b * w)) (c : d' * r.key j y = k' * (b' * w'))
    (h : Multiplicity.rank (r.remaining i) (r.key i) x =
      Multiplicity.rank (r.remaining j) (r.key j) y) : x = y := by
  subst j d' k' b' w'
  exact Multiplicity.same hx hy (Nat.eq_of_mul_eq_mul_left dp (a.trans c.symm)) h

end Recipe


namespace Plans
variable (p : Plans f α A₁ B₁ A₂ B₂)

variable {w : Window} {F H U : ℕ} {P S R X₁ X₂ Y₁ Y₂ L₁ L₂ K₁ K₂ : ℝ}
  {m n : ℕ} {u t : Seed f D N}



structure Seen (a : Atlas Bucket) (u t : Seed f D N) : Prop where
  label : (p.plate u).stamp a = (p.plate t).stamp a
  c : (u.params (p.allocation D)).c = (t.params (p.allocation D)).c
  z : (u.params (p.allocation D)).z = (t.params (p.allocation D)).z
  l : u.l = t.l
  r : u.r = t.r

namespace Seen
variable {p} {a : Atlas Bucket} (e : p.Seen a u t)
include e

theorem shared (g : Layout w f D F H U P S R) : g.shared u.i.1 = g.shared t.i.1 := by
  have l := u.sharedShift (p.allocation D)
  have r := t.sharedShift (p.allocation D)
  have h : (u.params (p.allocation D)).t = (t.params (p.allocation D)).t :=
    congrArg Stamp.t e.label
  have x : (f.fst u.i).s = g.shared u.i.1 :=
    (g.valid _ (f.mem.mp u.mem).1 _ (f.mem.mp u.mem).2.1).1
  have y : (f.fst t.i).s = g.shared t.i.1 :=
    (g.valid _ (f.mem.mp t.mem).1 _ (f.mem.mp t.mem).2.1).1
  rw [x,e.l,e.r,h] at l
  rw [y] at r
  exact Int.ofNat_inj.mp (mul_right_cancel₀ (t.nonzero _) (l.symm.trans r))

theorem un₁ :
    (u.strip (p.allocation D)).b₁ = (t.strip (p.allocation D)).b₁ := by
  have h : (u.r:ℤ)*((u.strip (p.allocation D)).b₁:ℤ) =
    (t.r:ℤ)*((t.strip (p.allocation D)).b₁:ℤ) := e.z
  rw [e.r] at h
  have pos : 0 < t.r := (mem_Icc.mp t.rm).1
  exact Int.ofNat_inj.mp (mul_left_cancel₀ (show (t.r:ℤ) ≠ 0 by positivity) h)

theorem un₂ :
    (u.strip (p.allocation D)).b₂ = (t.strip (p.allocation D)).b₂ := by
  have h : (u.l:ℤ)*((u.strip (p.allocation D)).b₂:ℤ) =
    (t.l:ℤ)*((t.strip (p.allocation D)).b₂:ℤ) := e.c
  rw [e.l] at h
  have pos : 0 < t.l := (mem_Icc.mp t.lm).1
  exact Int.ofNat_inj.mp (mul_left_cancel₀ (show (t.l:ℤ) ≠ 0 by positivity) h)

theorem read (r : p.residual (p.plate u) = p.residual (p.plate t)) :
    p.plate u = p.plate t := by
  simp only [residual,Prod.mk.injEq] at r
  obtain ⟨i,g,j,k,l⟩ := r
  change u.g = t.g at g
  have q := congrArg Stamp.aux e.label
  rw [p.expanded,p.expanded,g] at q
  obtain ⟨x,y⟩ := p.sameRaw (Nat.eq_of_mul_eq_mul_right t.active.gp q) j
  have d : (u.overlap:ℤ).natAbs = (t.overlap:ℤ).natAbs := congrArg Stamp.Δ e.label
  rw [Int.natAbs_natCast,Int.natAbs_natCast] at d
  have m : p.del₁ u = p.del₁ t := congrArg Stamp.δ₁ e.label
  have n : p.del₂ u = p.del₂ t := congrArg Stamp.δ₂ e.label
  have a₁ := p.left.read (p.valid₁ u).2 (p.valid₁ t).2 i (p.delPos₁ u) m d e.un₁ x
    (p.recover₁ u) (p.recover₁ t) k
  have a₂ := p.right.read (p.valid₂ u).2 (p.valid₂ t).2 i (p.delPos₂ u) n d e.un₂ y
    (p.recover₂ u) (p.recover₂ t) l
  exact p.fixed i a₁ a₂ g e.l e.r d m n

#print axioms shared
#print axioms read
end Seen
end Plans
end Gap287.G41.Double
