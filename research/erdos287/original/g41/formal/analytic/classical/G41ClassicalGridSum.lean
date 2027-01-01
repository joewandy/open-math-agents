import G41ClassicalMerge

/-! Exact reindexing of the accepted box by its three projections,
without any multiplicity factor for a projected tuple. -/
noncomputable section
namespace Gap287.G41.Slot.Cut
open Finset Real
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {m l : ℕ} {A : Box m l} {N : ℝ} {tests : List (Test (Pos m l))}
  {E : Roots.Assignment} {v u p : Pos m l → ℕ} (C : Cut m l)

def grid (A : Box m l) :=
  (A.image Prod.fst) ×ˢ (project A C.rows ×ˢ project A C.cols)

def expose (t : Roots.Assignment × (Pos m l → ℕ)) :=
  (t.1,trim C.rows t.2,trim C.cols t.2)

def restore (x : Roots.Assignment × (Pos m l → ℕ) × (Pos m l → ℕ)) :=
  (x.1,C.merge x.1 x.2.1 x.2.2)

theorem mem_grid {x} : x ∈ C.grid A ↔ x.1 ∈ A.image Prod.fst ∧
    x.2.1 ∈ project A C.rows ∧ x.2.2 ∈ project A C.cols := by
  simp only [grid,mem_product]

theorem expose_mem {t} (ht : t ∈ A) : C.expose t ∈ C.grid A :=
  (C.mem_grid).mpr ⟨mem_image_of_mem _ ht,mem_project.mpr ⟨t,ht,rfl⟩,
    mem_project.mpr ⟨t,ht,rfl⟩⟩

theorem expose_restore {x} (hx : x ∈ C.grid A) : C.expose (C.restore x) = x := by
  obtain ⟨_,hv,hu⟩ := C.mem_grid.mp hx
  simp only [expose,restore,C.trim_merge_row _ hv,C.trim_merge_col _ _ hu]

theorem merge_i (E : Roots.Assignment) (v u : Pos m l → ℕ) :
    C.i (C.merge E v u) = C.i v := by
  unfold Cut.i value
  exact congrArg List.prod (List.map_congr_left fun _ h => C.merge_row E v u h)

theorem merge_c (E : Roots.Assignment) (v u : Pos m l → ℕ) :
    C.c (C.merge E v u) = C.c u := by
  unfold Cut.c value
  exact congrArg List.prod (List.map_congr_left fun _ h => C.merge_col E v u h)

variable {C}

theorem Replete.restore_expose (h : C.Replete A tests N) {t} (ht : t ∈ A) :
    C.restore (C.expose t) = t := by
  simp only [restore,expose,C.merge_trim _ _ (h.coeffs _ ht)]

theorem Replete.grid_sum (h : C.Replete A tests N)
    (F : Roots.Assignment × (Pos m l → ℕ) → ℂ) :
    (∑ t ∈ A, F t) =
      ∑ E ∈ A.image Prod.fst, ∑ v ∈ project A C.rows, ∑ u ∈ project A C.cols,
        if Holds tests (C.merge E v u) ∧ (Smooth.auxMod E).Coprime (C.i v * C.c u)
        then F (E,C.merge E v u) else 0 := by
  calc
    _ = ∑ x ∈ C.grid A with C.restore x ∈ A, F (C.restore x) := by
      refine sum_bij' (fun t _ => C.expose t) (fun x _ => C.restore x)
        (fun t ht => mem_filter.mpr ⟨C.expose_mem ht,by rw [h.restore_expose ht];exact ht⟩)
        (fun _ h => (mem_filter.mp h).2) (fun _ ht => h.restore_expose ht)
        (fun _ hx => C.expose_restore (mem_filter.mp hx).1) ?_
      exact fun t ht => congrArg F (h.restore_expose ht).symm
    _ = _ := by
      rw [sum_filter,grid,sum_product]
      refine sum_congr rfl fun E he => ?_
      rw [sum_product]
      refine sum_congr rfl fun v hv => sum_congr rfl fun u hu => ?_
      exact if_congr (h.full E (by simpa only [mem_image] using he) v hv u hu) rfl rfl

#print axioms expose_restore
#print axioms merge_i
#print axioms Replete.grid_sum
end Gap287.G41.Slot.Cut
end
