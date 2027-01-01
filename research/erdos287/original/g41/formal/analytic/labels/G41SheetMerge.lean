import G41SheetTable

noncomputable section G41DetectRows

/-! Inverse maps between the independent projections and the full
tuple, including the two auxiliary coordinates. -/
namespace Gap287.G41.Slot.Deal
open Finset Roster
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {m l : ℕ} (D : Deal m l) (q d : Roots.Assignment → ℕ)
  {A : Finset (Record m l)}
  (u : Coord m l) (y : Section m l) (p : Coord m l) (E : Roots.Assignment)

def fill (u : Coord m l) (y : Section m l) (i : Pos m l) :=
  if i = .shared then q y.2.2.2 else
  if i = .extra then d y.2.2.2 else
  if i = .short then y.2.2.1 i else
  match D.role i with
  | .share => u i
  | .both => y.1 i
  | .once => y.2.1 i
  | .outside => y.2.2.1 i

def cut (E : Roots.Assignment) (p : Coord m l) : Section m l :=
  (trim D.right p,trim D.once p,trim D.last p,E)

theorem fill_q : D.fill q d u y .shared = q y.2.2.2 := by simp [fill]
theorem fill_d : D.fill q d u y .extra = d y.2.2.2 := by simp [fill]

theorem on_common {i : Pos m l} (hi : i ∈ D.common) : D.fill q d u y i = u i := by
  rw [D.mem_common,slots_mem] at hi
  simp [fill,hi.1.1,hi.1.2.1,hi.1.2.2,hi.2]

theorem on_right {i : Pos m l} (hi : i ∈ D.right) : D.fill q d u y i = y.1 i := by
  rw [D.mem_right,slots_mem] at hi
  simp [fill,hi.1.1,hi.1.2.1,hi.1.2.2,hi.2]

theorem on_once {i : Pos m l} (hi : i ∈ D.once) : D.fill q d u y i = y.2.1 i := by
  rw [D.mem_once,slots_mem] at hi
  simp [fill,hi.1.1,hi.1.2.1,hi.1.2.2,hi.2]

theorem on_last {i : Pos m l} (hi : i ∈ D.last) : D.fill q d u y i = y.2.2.1 i := by
  rw [D.mem_last,slots_mem] at hi
  rcases hi with rfl|hi
  · simp [fill]
  simp [fill,hi.1.1,hi.1.2.1,hi.1.2.2,hi.2]

theorem recover (a : p .shared = q E) (b : p .extra = d E) :
    D.fill q d (trim D.common p) (D.cut E p) = p := by
  funext i
  by_cases h : i = .shared
  · subst i
    exact (D.fill_q ..).trans a.symm
  by_cases k : i = .extra
  · subst i
    exact (D.fill_d ..).trans b.symm
  by_cases l : i = .short
  · have s := (D.mem_last i).mpr (Or.inl l)
    exact (D.on_last _ _ _ _ s).trans (trim_in _ s)
  have g := (slots_mem i).mpr ⟨h,k,l⟩
  cases t : D.role i with
  | share =>
    have s := (D.mem_common i).mpr ⟨g,t⟩
    exact (D.on_common _ _ _ _ s).trans (trim_in _ s)
  | both =>
    have s := (D.mem_right i).mpr ⟨g,t⟩
    exact (D.on_right _ _ _ _ s).trans (trim_in _ s)
  | once =>
    have s := (D.mem_once i).mpr ⟨g,t⟩
    exact (D.on_once _ _ _ _ s).trans (trim_in _ s)
  | outside =>
    have s := (D.mem_last i).mpr (Or.inr ⟨g,t⟩)
    exact (D.on_last _ _ _ _ s).trans (trim_in _ s)

def rows (A : Finset (Record m l)) := project A D.common
def cols (A : Finset (Record m l)) := project A D.right ×ˢ project A D.once ×ˢ
  project A D.last ×ˢ A.image Prod.fst

theorem exact_rows (hu : u ∈ D.rows A) : trim D.common (D.fill q d u y) = u :=
  (trim_congr (fun _ h => D.on_common _ _ _ _ h)).trans (trim_fixed hu)

theorem exact_cols (hy : y ∈ D.cols A) : D.cut y.2.2.2 (D.fill q d u y) = y := by
  simp only [cols,mem_product] at hy
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact (trim_congr (fun _ h => D.on_right _ _ _ _ h)).trans (trim_fixed hy.1)
  · exact (trim_congr (fun _ h => D.on_once _ _ _ _ h)).trans (trim_fixed hy.2.1)
  exact (trim_congr (fun _ h => D.on_last _ _ _ _ h)).trans (trim_fixed hy.2.2.1)

end Gap287.G41.Slot.Deal
end G41DetectRows
