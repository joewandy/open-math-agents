import G41DoubleTickets
import G41DoublePricing

/-! Inventory before rotating h. At a fixed original outside index and
fixed reduced short record only the two complementary labels and three
small deleted factors remain to be counted. -/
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

structure Size (r : Recipe f α s A B) (X Y L K : ℝ) (m : ℕ) : Prop where
  xp : 0 ≤ X
  yp : 0 ≤ Y
  lp : 0 ≤ L
  kp : 0 ≤ K
  mult : ∀ i ∈ f.outside, Multiplicity (r.remaining i) (r.key i) m
  range : ∀ i ∈ f.outside, ∀ b ∈ r.remaining i, 0 < r.key i b ∧ (r.key i b:ℝ) ≤ X
  aux : ∀ i ∈ f.outside, ∀ b ∈ r.remaining i, (r.d i b:ℝ) ≤ Y
  scale : ∀ x ∈ r.selected, (r.a x:ℝ) ≤ L
  weight : ∀ i ∈ f.outside, ∀ b ∈ r.remaining i, ‖r.fixedWeight i b‖ ≤ K

namespace Size
variable {r : Recipe f α s A B} {X Y L K : ℝ} {m : ℕ} (h : r.Size X Y L K m)
include h

theorem count {i : I} (hi : i ∈ f.outside) :
    ((r.remaining i).card:ℝ) ≤ X*m :=
  (h.mult _ hi).total h.xp (fun _ hx => (h.range _ hi _ hx).1)
    (fun _ hx => (h.range _ hi _ hx).2)

theorem stripped {i : I} {b : B} (hi : i ∈ f.outside)
    (hb : b ∈ r.remaining i) (d : ℕ) :
    (r.aux i b d:ℝ) ≤ Y :=
  (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (h.aux _ hi _ hb)

theorem selected {i : I} {j : J} (hi : i ∈ f.outside)
    (hj : j ∈ f.inside i) (d : ℕ) :
    (r.x i j d:ℝ) ≤ L :=
  (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (h.scale _ (r.mem _ hi _ hj).1)
end Size
end Recipe

namespace Plans
variable (p : Plans f α A₁ B₁ A₂ B₂)
variable {X₁ X₂ Y₁ Y₂ L₁ L₂ K₁ K₂ Q : ℝ} {m n : ℕ}
variable {t : Census.Record I} {o v : Plate I B₁ B₂}

def shortCode (o : Plate I B₁ B₂) :=
  (o.first,o.second,o.base.Δ.natAbs,o.δ₁,o.δ₂)

theorem uniqueShort (ho : (p.blueprint D N).origin t o)
    (hv : (p.blueprint D N).origin t v) (e : shortCode o = shortCode v) : o = v := by
  obtain ⟨u,a,rfl⟩ := ho
  obtain ⟨w,b,rfl⟩ := hv
  have recEq := a.trans b.symm
  change (p.fix₁ u,p.fix₂ u,(u.overlap:ℤ).natAbs,p.del₁ u,p.del₂ u) =
    (p.fix₁ w,p.fix₂ w,(w.overlap:ℤ).natAbs,p.del₁ w,p.del₂ w) at e
  simp only [Prod.mk.injEq,Int.natAbs_natCast] at e
  obtain ⟨k,l,d,i,j⟩ := e
  exact p.fixed (congrArg (fun y : Census.Record I => y.1) recEq) k l (congrArg (fun x : Census.Record I => x.2.1) recEq)
    (congrArg (fun x : Census.Record I => x.2.2.1) recEq) (congrArg (fun x : Census.Record I => x.2.2.2) recEq) d i j

def choices (D : ℕ) (i : I) :=
  p.left.remaining i ×ˢ p.right.remaining i ×ˢ Icc 1 D ×ˢ Icc 1 D ×ˢ Icc 1 D

theorem shortMem (ho : (p.blueprint D N).origin t o) :
    shortCode o ∈ p.choices D t.1 := by
  obtain ⟨u,rfl,rfl⟩ := ho
  have d : 0 < u.overlap := deltaPos _ _
  have l : u.overlap ≤ D := u.active.delt
  change (p.fix₁ u,p.fix₂ u,(u.overlap:ℤ).natAbs,p.del₁ u,p.del₂ u) ∈ p.choices D u.i.1
  simp only [choices,mem_product,Int.natAbs_natCast,mem_Icc]
  exact ⟨(p.valid₁ u).2,(p.valid₂ u).2,⟨d,l⟩,
    ⟨p.delPos₁ _,(Nat.le_of_dvd d (p.drop₁ _)).trans l⟩,
    ⟨p.delPos₂ _,(Nat.le_of_dvd d (p.drop₂ _)).trans l⟩⟩

def firstCost (D m n : ℕ) (X₁ X₂ : ℝ) := (X₁*m)*((X₂*n)*(D*(D*(D:ℝ))))

theorem shortCount (h : p.left.Size X₁ Y₁ L₁ K₁ m)
    (k : p.right.Size X₂ Y₂ L₂ K₂ n) (ht : t ∈ Census.records f.outside D N) (W : ℝ) :
    (((p.blueprint D N).occupants W t).card:ℝ) ≤ firstCost D m n X₁ X₂ := by
  have e : ((p.blueprint D N).occupants W t).card ≤ (p.choices D t.1).card := by
    apply card_le_card_of_injOn shortCode
    · exact fun _ ho => p.shortMem (mem_filter.mp ho).2
    exact fun _ ho _ hv => p.uniqueShort (mem_filter.mp ho).2 (mem_filter.mp hv).2
  have a := (Nat.cast_le (α:=ℝ)).mpr e
  have hi : t.1 ∈ f.outside := (mem_sigma.mp ht).1
  apply a.trans
  simp only [choices,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,firstCost]
  have b := h.xp
  have c := k.xp
  gcongr
  · exact h.count hi
  exact k.count hi

theorem inventory (h : p.left.Size X₁ Y₁ L₁ K₁ m)
    (k : p.right.Size X₂ Y₂ L₂ K₂ n) (qp : 0 ≤ Q) (hq : ∀ i ∈ f.outside, (p.q i:ℝ) ≤ Q)
    (D N : ℕ) (W : ℝ) :
    Inventory (p.blueprint D N) W (firstCost D m n X₁ X₂) Q (Y₁*Y₂) (L₁*L₂) := by
  have b := h.xp
  have c := k.xp
  refine ⟨by unfold firstCost; positivity,qp,mul_nonneg h.yp k.yp,
    fun _ ht => p.shortCount h k ht W,fun u => hq _ (f.mem.mp u.mem).1,?_,?_⟩
  · intro u
    have hi := (f.mem.mp u.mem).1
    rw [Nat.cast_mul]
    exact mul_le_mul (h.stripped hi (p.valid₁ u).2 u.overlap)
      (k.stripped hi (p.valid₂ u).2 u.overlap) (Nat.cast_nonneg _) h.yp
  intro u
  obtain ⟨hi,hj,hk⟩ := f.mem.mp u.mem
  rw [Seed.product,Nat.cast_mul]
  exact mul_le_mul (h.selected hi hj u.overlap)
    (k.selected hi hk u.overlap) (Nat.cast_nonneg _) h.lp

#print axioms uniqueShort
#print axioms shortCount
#print axioms inventory
end Plans
end Gap287.G41.Double
