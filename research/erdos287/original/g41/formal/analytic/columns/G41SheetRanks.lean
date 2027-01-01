import G41SheetRanksViews

/-! The actual projected roster satisfies the six multiplicity bounds
from the divisor cutoff on occupied complete moduli alone. -/
noncomputable section
namespace Gap287.G41.Slot.Deal
open Finset Double Real Setup
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {m l k : ℕ} {V : ℝ}

variable {a : Main.Data} {r i j : ℕ}

theorem counts (D : Deal m l) (A : Finset (Record m l))
    (q d : Roots.Assignment → ℕ) (w : Pos m l → ℕ → ℂ) (c : Roots.Assignment → ℂ)
    (b : Roots.Assignment → ℕ) (α : ℤ)
    (root : Coord m l → Coord m l → Coord m l → Coord m l → Roots.Assignment → ℕ)
    (h : Marked.Height a.b.k V) (hm : m ≤ 5) (hl : l ≤ 10^12)
    (s : Genuine a.b r) (hi : i ∈ a.test.labels)
    (valid : ∀ E ∈ A.image Prod.fst, Roots.Valid a r i j E)
    (cls : ∀ E ∈ A.image Prod.fst, Smooth.AuxClass a i j E (b E))
    (split : ∀ E ∈ A.image Prod.fst, q E*d E = Smooth.auxMod E)
    (tau : let z := D.roster A q d w c (fun E => a.b.c i*b E) α root
           ∀ u ∈ z.outside, ∀ t ∈ z.inside u,
             ((z.common u*z.rest t).divisors.card:ℝ) ≤ exp (V^(0.031:ℝ))) :
    (D.roster A q d w c (fun E => a.b.c i*b E) α root).Counts (LabelCount.m V) := by
  let z := D.roster A q d w c (fun E => a.b.c i*b E) α root
  have p (xs : List (Pos m l)) : BlockRank.Divides (sectionAt A w xs) :=
    fun _ hx => BlockRank.position (A:=A) (xs:=xs) hx
  have f : BlockRank.Facts z a r i j b V :=
    ⟨h,hm,hl,s,hi,valid,cls,split,fun _ _ => rfl,tau,p D.common,p D.right,p D.once,p D.last⟩
  exact f.all

#print axioms counts
end Gap287.G41.Slot.Deal
end
