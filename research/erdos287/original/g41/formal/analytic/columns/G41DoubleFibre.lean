import G41DoubleReadback

/-! Count the actual fibres at fixed stamp, c, z, rotation and reduced
short pair. In particular no divisor bound at a variable spectral
modulus is needed for the first rank. -/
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



open Design
variable (a : Atlas Bucket) (C : Finset ℕ)
variable {x : Address (Stamp Bucket)} {y : ℕ × ℕ} {k v : Plate I B₁ B₂ × ℤ}

def classAt (D N : ℕ) (W : ℝ) (x : Address (Stamp Bucket)) (y : ℕ × ℕ) :=
  ((p.design a C D N).hits W x).filter fun k => Design.pair (p.blueprint D N) k = y

theorem prior (hk : k ∈ p.classAt a C D N W x y) :
    ∃ u : Seed f D N, p.plate u = k.1 :=
  (p.blueprint D N).live (mem_filter.mp (mem_filter.mp hk).1).1

theorem located (hk : k ∈ p.classAt a C D N W x y) (hv : v ∈ p.classAt a C D N W x y)
    (e : p.plate u = k.1) (h : p.plate t = v.1) :
    p.Seen a u t ∧ k.2 = v.2 := by
  have b := ((mem_filter.mp (mem_filter.mp hk).1).2).trans
    ((mem_filter.mp (mem_filter.mp hv).1).2).symm
  have q := (mem_filter.mp hk).2.trans (mem_filter.mp hv).2.symm
  have m : k.1.stamp a = v.1.stamp a := congrArg Sigma.fst b
  have n : k.1.base.c = v.1.base.c := congrArg (fun d => d.2.1) b
  have l : k.1.base.z = v.1.base.z := congrArg (fun d => d.2.2.1) b
  have i : k.1.base.n.natAbs = v.1.base.n.natAbs := congrArg Prod.fst q
  have j : k.1.base.m.natAbs = v.1.base.m.natAbs := congrArg Prod.snd q
  rw [← e,← h] at m n l i j
  change (u.l:ℤ).natAbs = (t.l:ℤ).natAbs at i
  change (u.r:ℤ).natAbs = (t.r:ℤ).natAbs at j
  rw [Int.natAbs_natCast,Int.natAbs_natCast] at i j
  exact ⟨⟨m,n,l,i,j⟩,congrArg (fun d => d.2.2.2) b⟩

def fibreCost (D m n : ℕ) (P : ℝ) := P*(D*(P*(m*(n:ℝ))))

theorem fibre (g : Layout w f D F H U P S R) (h : p.left.Size X₁ Y₁ L₁ K₁ m)
    (h' : p.right.Size X₂ Y₂ L₂ K₂ n) (N : ℕ) (W : ℝ)
    (x : Address (Stamp Bucket)) (y : ℕ × ℕ) :
    (∑ k ∈ (p.design a C D N).hits W x, mark (Design.pair (p.blueprint D N) k = y)) ≤
      fibreCost D m n P := by
  rw [marks]
  let A := p.classAt a C D N W x y
  have pp := g.p0
  by_cases ne : A.Nonempty
  · obtain ⟨v,hv⟩ := ne
    obtain ⟨t,ht⟩ := p.prior a C hv
    let U := f.outside.filter (fun i => g.shared i = g.shared t.i.1)
    let T := U ×ˢ Icc 1 D ×ˢ range ⌊P⌋₊ ×ˢ range m ×ˢ range n
    have card : A.card ≤ T.card := by
      apply card_le_card_of_injOn (fun k => p.residual k.1)
      · intro k hk
        obtain ⟨u,hu⟩ := p.prior a C hk
        have w := (p.located a C hk hv hu ht).1.shared g
        have hi := (f.mem.mp u.mem).1
        change p.residual k.1 ∈ T
        rw [← hu]
        simp only [residual,T,mem_product,mem_range]
        exact ⟨mem_filter.mpr ⟨hi,w⟩,u.gm,p.positionLt g u,(h.mult _ hi).lt (p.valid₁ u).2,
          (h'.mult _ hi).lt (p.valid₂ u).2⟩
      intro k hk y hy same
      obtain ⟨u,hu⟩ := p.prior a C hk
      obtain ⟨t,ht⟩ := p.prior a C hy
      obtain ⟨q,r⟩ := p.located a C hk hy hu ht
      change p.residual k.1 = p.residual y.1 at same
      rw [← hu,← ht] at same
      exact Prod.ext (hu.symm.trans ((q.read same).trans ht)) r
    have lim : (U.card:ℝ) ≤ P := by simpa only [marks] using g.labels (g.shared t.i.1)
    apply ((Nat.cast_le (α:=ℝ)).mpr card).trans
    simp only [T,card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range,Nat.cast_mul,fibreCost]
    exact mul_le_mul lim (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.floor_le pp) (by positivity)) (by positivity))
      (by positivity) pp
  change (A.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
  unfold fibreCost
  positivity

#print axioms located
#print axioms fibre
end Plans
end Gap287.G41.Double
