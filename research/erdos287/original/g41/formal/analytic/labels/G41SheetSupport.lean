import G41SheetMerge
import G41ClassicalMerge

noncomputable section G41DetectOrigin

/-! Every slot in a recombined tuple has an original occurrence.
The within-slot length controls and individual arithmetic restrictions
therefore survive changes to all other slots. -/
namespace Gap287.G41.Slot.Deal
open Finset Roster
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {m l : ℕ} {D : Deal m l} {A : Finset (Record m l)}
  {q d : Roots.Assignment → ℕ} {u : Coord m l} {y : Section m l}
  {p r : Coord m l}

def Aligned (A : Finset (Record m l)) (q d : Roots.Assignment → ℕ) :=
  ∀ t ∈ A, t.2 .shared = q t.1 ∧ t.2 .extra = d t.1

theorem origin (h : Aligned A q d) (hu : u ∈ D.rows A) (hy : y ∈ D.cols A)
    (i : Pos m l) : ∃ t ∈ A, D.fill q d u y i = t.2 i := by
  have use_aux := (mem_product.mp (mem_product.mp (mem_product.mp hy).2).2).2
  obtain ⟨t,ht,e⟩ := mem_image.mp use_aux
  by_cases a : i = .shared
  · rw [a,fill_q,← e]
    exact ⟨t,ht,(h _ ht).1.symm⟩
  by_cases b : i = .extra
  · rw [b,fill_d,← e]
    exact ⟨t,ht,(h _ ht).2.symm⟩
  have sub {xs : List (Pos m l)} {v : Coord m l} (hv : v ∈ project A xs)
      (hi : i ∈ xs) (hh : D.fill q d u y i = v i) :
      ∃ t ∈ A, D.fill q d u y i = t.2 i := by
    obtain ⟨r,hr,e⟩ := mem_project.mp hv
    exact ⟨r,hr,hh.trans (by rw [← e,trim_in _ hi])⟩
  simp only [cols,mem_product] at hy
  by_cases c : i = .short
  · have k := (D.mem_last i).mpr (.inl c)
    exact sub hy.2.2.1 k (D.on_last _ _ _ _ k)
  have f := (slots_mem i).mpr ⟨a,b,c⟩
  cases g : D.role i with
  | share =>
    have k := (D.mem_common i).mpr ⟨f,g⟩
    exact sub hu k (D.on_common _ _ _ _ k)
  | both =>
    have k := (D.mem_right i).mpr ⟨f,g⟩
    exact sub hy.1 k (D.on_right _ _ _ _ k)
  | once =>
    have k := (D.mem_once i).mpr ⟨f,g⟩
    exact sub hy.2.1 k (D.on_once _ _ _ _ k)
  | outside =>
    have k := (D.mem_last i).mpr (.inr ⟨f,g⟩)
    exact sub hy.2.2.1 k (D.on_last _ _ _ _ k)

theorem inherited (h : Aligned A q d) (hu : u ∈ D.rows A) (hy : y ∈ D.cols A)
    (f : ∀ t ∈ A, Within p t.2) :
    Within p (D.fill q d u y) := by
  intro i
  obtain ⟨t,ht,a⟩ := origin h hu hy i
  rw [a]
  exact f t ht i

theorem valid_coords (h : Aligned A q d) (hu : u ∈ D.rows A) (hy : y ∈ D.cols A)
    {N : ℝ} (f : ∀ t ∈ A, ∀ i, 0 < t.2 i ∧ (t.2 i:ℝ) ≤ N) :
    (∀ i, 1 ≤ D.fill q d u y i) ∧ (∀ i, (D.fill q d u y i:ℝ) ≤ N) := by
  constructor
  · intro i
    obtain ⟨t,ht,a⟩ := origin h hu hy i
    rw [a]
    exact (f t ht i).1
  intro i
  obtain ⟨t,ht,a⟩ := origin h hu hy i
  rw [a]
  exact (f t ht i).2

theorem reindex (D : Deal m l) (h : Aligned A q d) (f : Record m l → ℂ) :
    (∑ t ∈ A, f t) =
      ∑ u ∈ D.rows A, ∑ y ∈ D.cols A,
        if (y.2.2.2,D.fill q d u y) ∈ A then f (y.2.2.2,D.fill q d u y) else 0 := by
  symm
  rw [← sum_product',← sum_filter]
  refine sum_bij (fun t _ => (t.2.2.2.2,D.fill q d t.1 t.2)) ?_ ?_ ?_ ?_
  · exact fun _ ht => (mem_filter.mp ht).2
  · intro a ha b hb e
    obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp ha).1
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hb).1
    obtain ⟨c,g⟩ := Prod.mk.inj e
    refine Prod.ext ((D.exact_rows q d a.1 a.2 u).symm.trans ?_) ((D.exact_cols q d a.1 a.2 v).symm.trans ?_)
    · rw [g,D.exact_rows q d b.1 b.2 x]
    rw [c,g,D.exact_cols q d b.1 b.2 y]
  · intro t ht
    have eq := D.recover q d t.2 t.1 (h _ ht).1 (h _ ht).2
    refine ⟨(trim D.common t.2,D.cut t.1 t.2),mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · simp only [rows,cols,cut,mem_product]
      exact ⟨mem_project.mpr ⟨_,ht,rfl⟩,mem_project.mpr ⟨_,ht,rfl⟩,mem_project.mpr ⟨_,ht,rfl⟩,
        mem_project.mpr ⟨_,ht,rfl⟩,mem_image_of_mem _ ht⟩
    · change (t.1,D.fill q d (trim D.common t.2) (D.cut t.1 t.2)) ∈ A
      rw [eq]
      exact ht
    exact Prod.ext rfl eq
  intros
  rfl

end Gap287.G41.Slot.Deal
end G41DetectOrigin
