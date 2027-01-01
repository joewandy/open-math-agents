import G41DoubleBlueprint
import G41DoubleCensus

/-! Apply the exterior census with all the actual dilation rotations
and both of the moving auxiliaries. -/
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

variable {b : Blueprint z N O A₁ A₂}

variable {w : Window} {F H U : ℕ} {P S R X Y Q K : ℝ}

namespace Seed
variable (s : Seed f D N)

def record : Census.Record I := ⟨s.i.1,⟨s.g,s.l,s.r⟩⟩

theorem recordMem : s.record ∈ Census.records f.outside D N :=
  mem_sigma.mpr ⟨(f.mem.mp s.mem).1,mem_sigma.mpr ⟨s.gm,mem_product.mpr ⟨s.lm,s.rm⟩⟩⟩

theorem relation (g : Layout w f D F H U P S R) :
    Census.matchShort (g.shared s.i.1) s.l s.r := by
  have e : (f.fst s.i).s = g.shared s.i.1 :=
    (g.valid _ (f.mem.mp s.mem).1 _ (f.mem.mp s.mem).2.1).1
  rw [← e]
  exact ⟨s.active.distinct,(s.active.intersection (g.same s.mem) (g.sameClass s.mem)).1⟩

theorem slots (z : Allocation f D α) :
    (s.params z).R.toNat =
      (s.strip z).q * delta (f.fst s.i) (f.snd s.i) *
        ((s.strip z).d₁*(s.strip z).d₂) * s.g := by
  have e : (s.params z).R =
      (((s.strip z).q * delta (f.fst s.i) (f.snd s.i) *
        ((s.strip z).d₁*(s.strip z).d₂) * s.g : ℕ):ℤ) := by
    change (((s.strip z).q:ℤ) * (delta (f.fst s.i) (f.snd s.i):ℤ)) *
      (((s.strip z).d₁*Stripped.extra₁ s.active:ℕ):ℤ) *
      (((s.strip z).d₂*Stripped.extra₂ s.active:ℕ):ℤ) = _
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul]
    congr 1
    calc
      _ = (s.strip z).q * delta (f.fst s.i) (f.snd s.i) *
        ((s.strip z).d₁*(s.strip z).d₂) *
        (Stripped.extra₁ s.active * Stripped.extra₂ s.active) := by ring
      _ = _ := by rw [Stripped.addExtras]
  rw [e,Int.toNat_natCast]

theorem charge (qp : 0 ≤ Q) (_yp : 0 ≤ Y)
    (sq : ((s.strip z).q:ℝ) ≤ Q)
    (sy : (((s.strip z).d₁*(s.strip z).d₂:ℕ):ℝ) ≤ Y) :
    ((s.params z).R.toNat:ℝ) ≤ Q*D*Y*s.g := by
  rw [s.slots,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul sq (Nat.cast_le.mpr s.active.delt) (Nat.cast_nonneg _) qp)
      sy (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
end Seed

namespace Blueprint
variable (b : Blueprint z N O A₁ A₂)

/-- A candidate exterior key, with its two main labels and its frequency
forgotten. Only the shared upstream index and reduced pair stay fixed. -/
def origin (t : Census.Record I) (o : O) :=
  ∃ s : Seed f D N, s.record = t ∧ b.out s = o

def occupants (W : ℝ) (t : Census.Record I) :=
  ((b.groups W).outer.image Prod.fst).filter (b.origin t)

def request (t : Census.Record I) (k : O × ℤ) := b.origin t k.1

theorem range {t : Census.Record I} (W : ℝ) :
    (∑ k ∈ (b.groups W).outer, mark (b.request t k)) ≤
      ∑ o ∈ b.occupants W t, ((b.params o).R.toNat:ℝ) := by
  rw [marks,← Nat.cast_sum]
  apply Nat.cast_le.mpr
  let V := (b.occupants W t).sigma fun o => Ico 0 (b.params o).R
  have e : ((b.groups W).outer.filter (b.request t)) ⊆ V.image (fun k => (k.1,k.2)) := by
    intro k hk
    obtain ⟨m,a⟩ := mem_filter.mp hk
    exact mem_image.mpr ⟨⟨k.1,k.2⟩,mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_image_of_mem Prod.fst m,a⟩,b.rotationBound m⟩,rfl⟩
  apply ((card_le_card e).trans card_image_le).trans_eq
  simp [V,card_sigma,Int.card_Ico]

theorem count (g : Layout w f D F H U P S R)
    (kp : 0 ≤ K)
    (cost : ∀ t ∈ Census.records f.outside D N,
      (∑ o ∈ b.occupants W t, ((b.params o).R.toNat:ℝ)) ≤ K*t.2.1) :
    ((b.groups W).outer.card:ℝ) ≤ 2*P*K*(N:ℝ)^2*(1+Real.log D) := by
  apply le_trans _ (Census.total N g.shared g.spos kp g.dp g.low g.outer)
  apply Census.cover _ _ b.request
  · intro k hk
    obtain ⟨s,e⟩ := b.live hk
    exact ⟨s.record,s.recordMem,s,rfl,e⟩
  intro t ht
  apply (b.range W).trans
  by_cases e : (b.occupants W t).Nonempty
  · obtain ⟨o,ho⟩ := e
    obtain ⟨s,rfl,_⟩ := (mem_filter.mp ho).2
    have eq : Census.matchShort (g.shared s.record.1) s.record.2.2.1 s.record.2.2.2 :=
      s.relation g
    rw [Census.cost,mark,ite_eq_left eq,one_mul]
    exact cost _ ht
  rw [not_nonempty_iff_eq_empty.mp e,sum_empty]
  exact mul_nonneg (mark0 _) (mul_nonneg kp (Nat.cast_nonneg _))

theorem rotationCount (g : Layout w f D F H U P S R)
    (xp : 0 ≤ X) (qp : 0 ≤ Q) (yp : 0 ≤ Y)
    (num : ∀ t ∈ Census.records f.outside D N, ((b.occupants W t).card:ℝ) ≤ X)
    (sq : ∀ s : Seed f D N, ((s.strip z).q:ℝ) ≤ Q)
    (sy : ∀ s : Seed f D N, (((s.strip z).d₁*(s.strip z).d₂:ℕ):ℝ) ≤ Y) :
    ((b.groups W).outer.card:ℝ) ≤ 2*P*(X*(Q*D*Y))*(N:ℝ)^2*(1+Real.log D) := by
  apply b.count g (by positivity)
  intro t ht
  rw [mul_assoc X]
  apply sumCap (num _ ht) (by positivity)
  intro o ho
  obtain ⟨s,rfl,rfl⟩ := (mem_filter.mp ho).2
  rw [← b.frame]
  exact s.charge qp yp (sq s) (sy s)

#print axioms Seed.slots
#print axioms count
#print axioms rotationCount
end Blueprint
end Gap287.G41.Double
