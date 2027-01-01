import G41SheetRanksBase
import G41SheetTable

/-! On the shared side, a representative assignment may be chosen
nonuniquely. Only the scaled root class on q is stored. On the remaining
side, d and its prime labels recover the entire assignment in that row. -/
noncomputable section
namespace Gap287.G41.Slot.Deal
open Finset Double Real Setup
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {m l k : ℕ} {V : ℝ}

open Roster

namespace BlockRank
abbrev Table (m l : ℕ) :=
  Roster.Data (Coord m l) (Coord m l) (Coord m l) (Coord m l) Roots.Assignment

def Divides (x : Roster.Part (Coord m l)) :=
  ∀ u ∈ x.set, ∀ w, u w ∣ x.size u

structure Facts (z : Table m l) (a : Main.Data) (r i j : ℕ)
    (b : Roots.Assignment → ℕ) (V : ℝ) : Prop where
  height : Marked.Height a.b.k V
  marks : m ≤ 5
  words : l ≤ 10^12
  genuine : Genuine a.b r
  label : i ∈ a.test.labels
  valid : ∀ E ∈ z.aux, Roots.Valid a r i j E
  cls : ∀ E ∈ z.aux, Smooth.AuxClass a i j E (b E)
  split : ∀ E ∈ z.aux, z.q E*z.d E = Smooth.auxMod E
  base : ∀ E ∈ z.aux, z.base E = a.b.c i*b E
  tau : ∀ u ∈ z.outside, ∀ t ∈ z.inside u,
    ((z.common u*z.rest t).divisors.card:ℝ) ≤ exp (V^(0.031:ℝ))
  common : Divides z.s
  right : Divides z.a
  once : Divides z.b
  last : Divides z.c

namespace Facts
variable {a : Main.Data} {r i j : ℕ} {z : Table m l} {b : Roots.Assignment → ℕ}
    (g : Facts z a r i j b V)
    {u : RowAt m l} {t : Section m l} {E F : Roots.Assignment}
include g

theorem limit (hu : u ∈ z.outside) (ht : t ∈ z.inside u) :
    Limit V (z.common u*z.rest t) :=
  ⟨Nat.pos_of_ne_zero (Roster.Data.sq ht).ne_zero,g.tau _ hu _ ht⟩

theorem leftLimit (hu : u ∈ z.outside) : Limit V (z.common u) := by
  obtain ⟨t,ht⟩ := Roster.Data.full hu
  exact (g.limit hu ht).ofDvd (dvd_mul_right _ _)

theorem rightLimit (hu : u ∈ z.outside) (ht : t ∈ z.inside u) :
    Limit V (z.rest t) := (g.limit hu ht).ofDvd (dvd_mul_left _ _)

theorem signature (x : E ∈ z.aux) (y : F ∈ z.aux) (q : z.q E = z.q F)
    (agree : ∀ p ∈ (z.q E).primeFactors, LabelCount.index E p = LabelCount.index F p) :
    z.sig E = z.sig F := by
  have h₁ : z.q E ∣ Smooth.auxMod E := by
    rw [← g.split _ x]
    exact dvd_mul_right _ _
  have h₂ : z.q E ∣ Smooth.auxMod F := by
    rw [q,← g.split _ y]
    exact dvd_mul_right _ _
  have eq := LabelCount.sameBase (g.valid _ x) (g.valid _ y) (g.cls _ x) (g.cls _ y)
    h₁ h₂ agree
  rw [← g.base _ x,← g.base _ y] at eq
  change z.base E % z.q E = z.base F % z.q E at eq
  rw [Roster.Data.sig,Roster.Data.sig,← q,eq]

theorem fill {key : ℕ × ℕ} (x : E ∈ z.aux) (y : F ∈ z.aux)
    (sx : z.sig E = key) (sy : z.sig F = key) (d : z.d E = z.d F)
    (agree : ∀ p ∈ (z.d E).primeFactors, LabelCount.index E p = LabelCount.index F p) :
    E = F := by
  have q : z.q E = z.q F := congrArg Prod.fst (sx.trans sy.symm)
  have base : z.base E % z.q E = z.base F % z.q F := congrArg Prod.snd (sx.trans sy.symm)
  rw [← q,g.base _ x,g.base _ y] at base
  refine LabelCount.sameAssignment g.genuine g.label (g.valid _ x) (g.valid _ y)
    (g.cls _ x) (g.cls _ y) (g.split _ x).symm ?_ base agree
  rw [q,d,g.split _ y]

theorem out : Multiplicity z.outside z.common (LabelCount.m V) := by
  have seen : ∀ u ∈ z.outside, ∃ E ∈ z.aux, z.sig E = u.2 :=
    fun _ hu => mem_image.mp (mem_product.mp (mem_filter.mp hu).1).2
  choose! e valid key using seen
  refine counted g.height g.marks g.words (fun u => (u.1,neutral,neutral))
    (fun u => u.2.1) (fun u => LabelCount.index (e u)) (fun _ hu => g.leftLimit hu)
    ?_ (fun _ hu => LabelCount.index_le (g.valid _ (valid _ hu))) ?_
  · intro u hu
    refine ⟨⟨?_,fun _ => one_dvd _,fun _ => one_dvd _⟩,dvd_mul_left _ _⟩
    intro w
    exact dvd_mul_of_dvd_left (g.common _ (Roster.Data.row hu) w) _
  intro u hu v hv _ marks q₀ agree
  have q₁ : z.q (e u) = u.2.1 := congrArg Prod.fst (key _ hu)
  have q₂ : z.q (e v) = v.2.1 := congrArg Prod.fst (key _ hv)
  have label : z.sig (e u) = z.sig (e v) := by
    apply g.signature (valid _ hu) (valid _ hv) (q₁.trans (q₀.trans q₂.symm))
    intro p hp
    rw [q₁] at hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact agree p (Nat.mem_primeFactors.mpr
      ⟨pr,dvd_mul_of_dvd_right dv _,(g.leftLimit hu).1.ne'⟩)
  exact Prod.ext (congrArg (fun t : Triple m l => t.1) marks) ((key _ hu).symm.trans (label.trans (key _ hv)))

/-- Generic remaining tuple, accommodating all three choices of
which other factors are retained in the row. -/
theorem residual {X : Type} {S : Finset X} {f : X → ℕ} (key : ℕ × ℕ)
    (view : X → Triple m l) (e : X → Roots.Assignment)
    (fin : ∀ x ∈ S, Limit V (f x)) (fits : ∀ x ∈ S, Fits (view x) (f x))
    (aux : ∀ x ∈ S, e x ∈ z.aux ∧ z.sig (e x) = key ∧ z.d (e x) ∣ f x)
    (sep : ∀ x y, view x = view y → e x = e y → x = y) :
    Multiplicity S f (LabelCount.m V) := by
  refine counted g.height g.marks g.words view (fun x => z.d (e x))
    (fun x => LabelCount.index (e x)) fin (fun _ hx => ⟨fits _ hx,(aux _ hx).2.2⟩)
    (fun _ hx => LabelCount.index_le (g.valid _ (aux _ hx).1)) ?_
  intro x hx y hy _ same extra agree
  obtain ⟨h₁,q₁,dv⟩ := aux x hx
  obtain ⟨h₂,q₂,_⟩ := aux y hy
  apply sep x y same
  apply g.fill h₁ h₂ q₁ q₂ extra
  intro p hp
  obtain ⟨pr,dp,_⟩ := Nat.mem_primeFactors.mp hp
  exact agree p (Nat.mem_primeFactors.mpr ⟨pr,dp.trans dv,(fin _ hx).1.ne'⟩)

#print axioms signature
#print axioms fill
#print axioms out
#print axioms residual
end Facts
end BlockRank
end Gap287.G41.Slot.Deal
end
