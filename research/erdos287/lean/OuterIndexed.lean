import OuterCover
import OuterEnergy

/-!
Assemble the two large residue sets and the surviving product rectangle.
The multipliers need satisfy their bounds only on the surviving cells.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real Rect Flex Five
open scoped Classical

variable {A B E Y : Finset ℕ} {D : Finset Cell} {L u : ℝ} {p : ℕ}
    {l : Family L u} {m : Cell → ℕ} (s : Five.Scale L u)

theorem grid_disjoint (ab : Disjoint A B) : Disjoint (grid l A D) (grid l B D) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  exact disjoint_left.mp ab (mem_product.mp (mem_sdiff.mp hi).1).1
    (mem_product.mp (mem_sdiff.mp hj).1).1

theorem bank_union (ab : Disjoint A B) (ea : A ⊆ Y.erase p) (eb : B ⊆ Y.erase p)
    (small : choices u m (grid l (Y.erase p) D)) :
    choices u m (grid l A D) ∧ choices u m (grid l B D) ∧
    Disjoint (grid l (kept L u A E D) D) (grid l (kept L u B E D) D) :=
  ⟨fun i hi => small i (grid_mono ea hi),fun i hi => small i (grid_mono eb hi),
    grid_disjoint (ab.mono sdiff_subset sdiff_subset)⟩

include s

theorem indexed [Fact p.Prime] (big : bound L u < p) (lg : log p ≤ L)
    (inside : Y ⊆ wide L) (count : 10*L/ell L ≤ #Y) (l : Family L u)
    (limitD : (#D:ℝ) ≤ tolerance L u) (small : choices u m (grid l (Y.erase p) D)) (t : ZMod p) :
    ∃ V ⊆ grid l (Y.erase p) D, ∑ i ∈ V, term p (changed m) i = t := by
  obtain ⟨E,ok⟩ := ready s l
  obtain ⟨A,B,R,ea,eb,er,ab,ar,ca,cb,cr⟩ := banks s count p
  have inc : Y.erase p ⊆ (wide L).erase p := fun _ hj =>
    mem_erase.mpr ⟨(mem_erase.mp hj).1,inside (mem_erase.mp hj).2⟩
  obtain ⟨sa,sb,separate⟩ := bank_union (E := E) ab ea eb small
  have lo := bank_wave s big lg ok ⟨ea.trans inc,ca⟩ limitD sa
  have hi := bank_wave s big lg ok ⟨eb.trans inc,cb⟩ limitD sb
  have arr := as_grid (D := D) (A := R) l
  have en := bank_energy s big lg ⟨er.trans inc,cr⟩ limitD
    (fun i hi => small i (grid_mono er (arr hi)))
  have sub : grid l (kept L u A E D) D ∪ grid l (kept L u B E D) D ⊆ grid l (A ∪ B) D :=
    union_subset (grid_mono (sdiff_subset.trans subset_union_left))
      (grid_mono (sdiff_subset.trans subset_union_right))
  have disj := (grid_disjoint ar).mono sub arr
  obtain ⟨W,ws,eq⟩ := combined_cover separate disj (depth_pos s) lo hi en t
  exact ⟨W,ws.trans (union_subset (sub.trans (grid_mono (union_subset ea eb)))
    (arr.trans (grid_mono er))),eq⟩

#print axioms grid_disjoint
#print axioms bank_union
#print axioms indexed
end Gap287.G23.Outer
end
