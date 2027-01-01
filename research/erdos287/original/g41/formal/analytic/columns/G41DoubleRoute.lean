import G41DoubleDesign

/-! Recover the frequency-labelled rows using the canonical quotient and
one occupied carrier per label. No phase estimate is used in the transfer. -/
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

namespace Design
variable (d : Design b C Label)
variable {s : Seed f D N} {o : O} {t : Event f D N W} {k : O × ℤ}
  {i : A₁} {j : A₂} {h : ℤ}


theorem sectionEq (ht : t ∈ (b.groups W).fibre k) :
    t.seed.params z = b.params k.1 := (b.frame _).trans (congrArg b.params (b.fibre ht).1)

theorem routable (ht : t ∈ (b.groups W).fibre k)
    (ok : t.seed.live z C) (M : ℝ) (β : ℕ → ℂ) :
    b.idx t ∈ ((d.envelope M β W).packet k).slots := by
  obtain ⟨a,c,_⟩ := d.inputAt ok (b.fibre ht).1
  exact (d.view k.1).slot a c t.hm

theorem coordinates (ht : t ∈ (b.groups W).fibre k) (ok : t.seed.live z C)
    (M : ℝ) (β : ℕ → ℂ) :
    Coordinates (t.exterior z) (t.row z) ((d.envelope M β W).packet k).p
      (((d.envelope M β W).packet k).row (b.idx t)) ((d.envelope M β W).point k) := by
  have e := (b.fibre ht).1
  obtain ⟨_,_,x,y,_⟩ := d.inputAt ok e
  have u := d.align _ ⟨t.seed,e⟩
  have q := sectionEq ht
  rw [t.plane z,q]
  refine ⟨rfl,rfl,u.alpha,u.shift,u.delta,
    congrArg ((↑) : ℕ → ℤ) x,congrArg ((↑) : ℕ → ℤ) y,?_⟩
  rw [t.slotQuotient,d.rotation ok e,d.xEq ok e,q,u.auxiliary]
  rfl

theorem coefficient (ht : t ∈ (b.groups W).fibre k) (ok : t.seed.live z C)
    (M : ℝ) (β : ℕ → ℂ) :
    baseColour z M β C t = (d.envelope M β W).multiplier k *
      ((d.envelope M β W).packet k).coefficient ((d.envelope M β W).point k) (b.idx t) := by
  have e := (b.fibre ht).1
  have q := (b.fibre ht).2.symm.trans (d.rotation ok e t.h)
  rw [d.price ht ok M β,Packet.coefficient,ite_eq_left ⟨q,d.ready ok e⟩]
  rfl

theorem rebuildEvent (hk : k ∈ (b.groups W).outer)
    (hi : i ∈ (d.view k.1).left) (hj : j ∈ (d.view k.1).right) (hh : h ∈ frequencies W)
    (gate : k.2 = (d.view k.1).rotation i j h ∧
        IsCoprime ((d.view k.1).p.Δ*((d.view k.1).one i:ℤ)*(b.params k.1).z)
          (((d.view k.1).two j:ℤ)*(b.params k.1).c))
    (nz : d.outside M β k.1 * (d.view k.1).charged.weight i j ≠ 0) :
    ∃ t ∈ (b.groups W).fibre k, b.idx t = (i,j,h) ∧ t.seed.live z C := by
  have om : d.multiplier k.1 ≠ 0 := fun h => nz (by simp [outside,h])
  have im : (d.view k.1).weight i j ≠ 0 := fun h => nz (by simp [Panel.charged,h])
  obtain ⟨s,e,x,y,live⟩ :=
    d.rebuild _ (b.live hk) _ hi _ hj om im ((d.view k.1).own i j gate.2)
  refine ⟨s.event hh,mem_filter.mpr ⟨mem_univ _,?_⟩,?_,live⟩
  · change (b.out s,s.rotation z h) = k
    rw [d.rotation live e h,e,x,y,← gate.1]
  change (b.i s,b.j s,h) = _
  rw [x,y]

theorem rebuildSlot (hk : k ∈ (b.groups W).outer)
    {r : A₁ × A₂ × ℤ} (hr : r ∈ ((d.envelope M β W).packet k).slots)
    (nz : (d.envelope M β W).multiplier k *
      ((d.envelope M β W).packet k).coefficient ((d.envelope M β W).point k) r ≠ 0) :
    ∃ t ∈ (b.groups W).fibre k, b.idx t = r ∧ t.seed.live z C := by
  obtain ⟨i,j,h⟩ := r
  change (i,j,h) ∈ (d.view k.1).left ×ˢ (d.view k.1).right ×ˢ frequencies W at hr
  simp only [mem_product] at hr
  change d.outside M β k.1 *
    (if k.2 = (d.view k.1).rotation i j h ∧
        IsCoprime ((d.view k.1).p.Δ*((d.view k.1).one i:ℤ)*(b.params k.1).z)
          (((d.view k.1).two j:ℤ)*(b.params k.1).c)
      then (d.view k.1).charged.weight i j else 0) ≠ 0 at nz
  split at nz
  · rename_i gate
    exact d.rebuildEvent hk hr.1 hr.2.1 hr.2.2 gate nz
  exact (nz (mul_zero _)).elim

theorem fibreEq (hk : k ∈ (b.groups W).outer)
    {r : A₁ × A₂ × ℤ} (hr : r ∈ ((d.envelope M β W).packet k).slots) :
    (∑ t ∈ (b.groups W).fibre k, if b.idx t = r then baseColour z M β C t else 0) =
      (d.envelope M β W).multiplier k *
        ((d.envelope M β W).packet k).coefficient ((d.envelope M β W).point k) r := by
  by_cases q : (d.envelope M β W).multiplier k *
      ((d.envelope M β W).packet k).coefficient ((d.envelope M β W).point k) r = 0
  · rw [q]
    apply sum_eq_zero
    intro t ht
    by_cases e : b.idx t = r
    · rw [ite_eq_left e]
      by_contra nz
      exact nz ((d.coefficient ht (live nz) M β).trans
        (by rw [e]; exact q))
    exact ite_eq_right e
  obtain ⟨t,ht,e,v⟩ := d.rebuildSlot hk hr q
  rw [sum_eq_single_of_mem t ht,ite_eq_left e,← e]
  · exact d.coefficient ht v M β
  intro u hu ne
  exact ite_eq_right (fun h => ne (b.distinct hu ht (h.trans e.symm)))

def route (M : ℝ) (β : ℕ → ℂ) (W : ℝ) :
    Representation (b.groups W) (baseColour z M β C) (d.envelope M β W) where
  idx := b.idx
  mem _ _ _ ht nz := d.routable ht (live nz) M β
  coordinates _ _ _ ht nz := d.coordinates ht (live nz) M β
  coefficients _ hk _ hr := d.fibreEq hk hr

theorem sameH (M : ℝ) (β : ℕ → ℂ) (W : ℝ) :
    (d.route M β W).PreservesH := fun _ _ _ _ _ => rfl

#print axioms route
#print axioms sameH
end Design
end Gap287.G41.Double
