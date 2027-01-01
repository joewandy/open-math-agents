import G41GroupWide
import G41ClassicalStage
import G41SheetHorizon
import G41HBBlendReturn

noncomputable section G41DetectBatching

/-! Assumptions shared by the direct and reversed requests. A split
only chooses two positive auxiliary factors whose product is the
original modulus. It may depend on the entire assignment. -/
namespace Gap287.G41.Slot.Grouping
open Finset Real Rosser HB Deal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {m l n h : ℕ} {f : Input m} {w : Raw} {T : Finset Raw}
    {q d : PartSize} {p : Coord m l} {E : Roots.Assignment} {s : List ℕ}

structure Legal (f : Input m) : Prop where
  genuine : Setup.Genuine f.a.b f.v
  hi : f.i ∈ f.a.test.labels
  hj : f.j ∈ f.a.test.labels
  ne : f.i ≠ f.j
  scale : Center.Scale f.a.b.k f.a.v f.x (Setup.F f.a.b f.i) (f.a.b.T f.i f.a.b.r)
  valid : ∀ E ∈ f.F, Roots.Valid f.a f.v f.i f.j E
  length : ∀ t ∈ f.J, t.length = m
  allow : ∀ {l : ℕ} (p : Coord m l), primes p ∈ f.J →
    Term.Allowed f.a f.v (f.request p) (primes p).toFinset
  combine : ∀ {l : ℕ} (A : Finset (Record m l)) (p : Coord m l),
    (∀ t ∈ A, primes t.2 ∈ f.J) → (∀ k, ∃ t ∈ A, p k = t.2 k) → primes p ∈ f.J
  up : f.adapt = true → f.up = true
  size : 0.45 ≤ f.b ∧ f.b ≤ 0.57158
  marked : m ≤ 5

def Split (f : Input m) (q d : PartSize) := ∀ E ∈ f.F, q E*d E = Smooth.auxMod E

def Input.terms (f : Input m) (n h l : ℕ) := Blend.Batch f.pool n h l

theorem prior (g : w ∈ f.pool) :
    w.1 ∈ f.F ∧ w.2.2.1 ∈ f.J ∧ w.2.1 ∈ shortWords f := by
  obtain ⟨E,s,t,r⟩ := w
  obtain ⟨a,b,_,_,c,_⟩ := Blend.mem_pool.mp g
  exact ⟨a,b,(mem_filter.mp (mem_product.mp c).1).1⟩

theorem data (g : w ∈ f.terms n h l) :
    w ∈ f.pool ∧ w.1.card = n ∧ w.2.1.length = h ∧ w.2.2.2.length = l :=
  Blend.mem_batch.mp g

variable (a : Legal f) (s₀ : Split f q d)
include a in
theorem lengths (g : w ∈ f.terms n h l) :
    w.2.2.1.length = m ∧ w.2.2.2.length = l :=
  ⟨a.length _ (prior (data g).1).2.1,(data g).2.2.2⟩

include a in
theorem recover (q d : PartSize) (g : w ∈ f.terms n h l) :
    back f (encodeAt m l q d w) = w :=
  inverse f q d w (prior (data g).1).2.2 (lengths a g).1 (lengths a g).2

include a in
theorem kept (q d : PartSize) (g : w ∈ f.terms n h l) :
    f.accepts w.1 w.2.1 (coord m l q d w) := by
  have e := membership f (coord m l q d w) w.1 w.2.1
  rw [coord_marks _ _ _ _ (lengths a g).1,coord_late _ _ _ _ (lengths a g).2] at e
  exact (e.mp (data g).1).2.2

theorem Legal.vp (a : Legal f) : 0 < f.a.v := zero_lt_one.trans_le a.scale.height.vp

include a s₀ in
theorem original (g : w ∈ f.terms n h l) :
    (∀ i, 1 ≤ coord m l q d w i ∧ (coord m l q d w i:ℝ) ≤ f.x) ∧
    Holds (f.tests l) (coord m l q d w) ∧ cheap f.x (Setup.F f.a.b f.i) n h m l := by
  have pw := prior (data g).1
  have mark : primes (coord m l q d w) ∈ f.J := by
    rw [coord_marks _ _ _ _ (lengths a g).1];exact pw.2.1
  have e := retained a.genuine a.hi (a.valid _ pw.1) a.vp a.scale.one (a.allow _ mark)
    (s₀ _ pw.1) rfl (kept a q d g)
  rw [(data g).2.1,(data g).2.2.1] at e
  exact e

end Gap287.G41.Slot.Grouping
end G41DetectBatching
