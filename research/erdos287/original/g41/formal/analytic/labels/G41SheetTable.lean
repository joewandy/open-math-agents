import G41SheetFactors

noncomputable section G41DetectTable

/-! From an actual finite set of marked tuples take the four separate
projections. Keep the full auxiliary assignment. The first auxiliary
residue is the only auxiliary information on the shared side. -/
namespace Gap287.G41.Slot.Deal
open Finset Roster
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

abbrev Coord (m l : ℕ) := Pos m l → ℕ
abbrev Record (m l : ℕ) := Roots.Assignment × Coord m l
abbrev Section (m l : ℕ) := Col (Coord m l) (Coord m l) (Coord m l) Roots.Assignment
abbrev RowAt (m l : ℕ) := Row (Coord m l)

variable {m l : ℕ} (D : Deal m l) (A : Finset (Record m l)) (q d : Roots.Assignment → ℕ)
  (w : Pos m l → ℕ → ℂ) (c : Roots.Assignment → ℂ)

def sectionAt (A : Finset (Record m l)) (w : Pos m l → ℕ → ℂ) (xs : List (Pos m l)) :
    Roster.Part (Coord m l) :=
  ⟨project A xs,fun p => value p xs,fee w xs⟩

def roster (base : Roots.Assignment → ℕ) (α : ℤ)
    (root : Coord m l → Coord m l → Coord m l → Coord m l → Roots.Assignment → ℕ) :
    Roster.Data (Coord m l) (Coord m l) (Coord m l) (Coord m l) Roots.Assignment where
  s := sectionAt A w D.common
  a := sectionAt A w D.right
  b := sectionAt A w D.once
  c := sectionAt A w D.last
  aux := A.image Prod.fst
  q := q
  d := d
  base := base
  coeff E := (w .shared (q E) * w .extra (d E)) * c E
  α := α
  value := root

variable (base : Roots.Assignment → ℕ) (α : ℤ)
    (root : Coord m l → Coord m l → Coord m l → Coord m l → Roots.Assignment → ℕ)

theorem weight (hw : ∀ i a, ‖w i a‖ ≤ 1) (hc : ∀ E ∈ A.image Prod.fst, ‖c E‖ ≤ 1) :
    (D.roster A q d w c base α root).Fees := by
  refine ⟨fun u _ => fee_le hw _ u,fun u _ => fee_le hw _ u,fun u _ => fee_le hw _ u,
    fun u _ => fee_le hw _ u,fun h hh => ?_⟩
  exact Roster.Data.cheap (Roster.Data.cheap (hw _ _) (hw _ _)) (hc _ hh)

end Gap287.G41.Slot.Deal
end G41DetectTable
