import G41ClassicalTrim
import G41ClassicalActual

/-! The two projections and auxiliary assignment determine one
ordered tuple. Every projected coordinate retains its own bounds. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset Real
open scoped Classical
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

abbrev Box (m l : ℕ) := Finset (Roots.Assignment × (Pos m l → ℕ))

theorem mem_project {m l : ℕ} {A : Box m l} {xs : List (Pos m l)} {p : Pos m l → ℕ} :
    p ∈ project A xs ↔ ∃ t ∈ A, trim xs t.2 = p := by
  simp only [project,mem_image]

namespace Cut
variable {m l : ℕ} {A : Box m l} {N : ℝ} {tests : List (Test (Pos m l))}
  {E : Roots.Assignment} {v u p : Pos m l → ℕ} {k : Pos m l} (C : Cut m l)

def merge (E : Roots.Assignment) (v u : Pos m l → ℕ) (k : Pos m l) :=
  if k = .shared then Smooth.auxMod E else if k = .extra then 1
  else if k ∈ C.rows then v k else u k

structure Replete (A : Box m l) (tests : List (Test (Pos m l))) (N : ℝ) : Prop where
  large : 10^30 ≤ N
  bounded : Bounded tests N
  bounds : ∀ t ∈ A, ∀ k, 1 ≤ t.2 k ∧ (t.2 k:ℝ) ≤ N
  coeffs : ∀ t ∈ A, t.2 .shared = Smooth.auxMod t.1 ∧ t.2 .extra = 1
  full : ∀ E ∈ A.image Prod.fst, ∀ v ∈ project A C.rows, ∀ u ∈ project A C.cols,
    (E,C.merge E v u) ∈ A ↔ Holds tests (C.merge E v u) ∧
      (Smooth.auxMod E).Coprime (C.i v * C.c u)

theorem cover (k : Pos m l) : k = .shared ∨ k = .extra ∨ k ∈ C.rows ∨ k ∈ C.cols := by
  by_cases sh : k = .shared
  · exact Or.inl sh
  by_cases ex : k = .extra
  · exact Or.inr (Or.inl ex)
  refine Or.inr (Or.inr ?_)
  by_cases ss : k = .short
  · exact Or.inr (by simp [cols,ss])
  have h := (slots_mem k).mpr ⟨sh,ex,ss⟩
  cases e : C.flag k <;> simp [rows,cols,h,e]

theorem merge_row (E : Roots.Assignment) (v u : Pos m l → ℕ) (h : k ∈ C.rows) :
    C.merge E v u k = v k := by
  obtain ⟨a,b,_⟩ := (slots_mem _).mp (List.mem_filter.mp h).1
  rw [merge,ite_eq_right a,ite_eq_right b,ite_eq_left h]

theorem merge_col (E : Roots.Assignment) (v u : Pos m l → ℕ) (h : k ∈ C.cols) :
    C.merge E v u k = u k := by
  rcases List.mem_cons.mp h with rfl|h
  · simp [merge,rows,slots_mem]
  obtain ⟨hs,b⟩ := List.mem_filter.mp h
  obtain ⟨a,c,_⟩ := (slots_mem _).mp hs
  have ne : k ∉ C.rows := by
    intro hk
    have d := (List.mem_filter.mp hk).2
    simp [d] at b
  rw [merge,ite_eq_right a,ite_eq_right c,ite_eq_right ne]

theorem merge_shared (E : Roots.Assignment) (v u : Pos m l → ℕ) :
    C.merge E v u .shared = Smooth.auxMod E := by simp [merge]

theorem merge_extra (E : Roots.Assignment) (v u : Pos m l → ℕ) :
    C.merge E v u .extra = 1 := by simp [merge]

theorem merge_trim (E : Roots.Assignment) (p : Pos m l → ℕ)
    (e : p .shared = Smooth.auxMod E ∧ p .extra = 1) :
    C.merge E (trim C.rows p) (trim C.cols p) = p := by
  funext i
  rcases C.cover i with rfl|rfl|h|h
  · rw [merge_shared,e.1]
  · rw [merge_extra,e.2]
  · rw [C.merge_row _ _ _ h,trim_in _ h]
  rw [C.merge_col _ _ _ h,trim_in _ h]

theorem trim_merge_row (E : Roots.Assignment) (hv : v ∈ project A C.rows) (u : Pos m l → ℕ) :
    trim C.rows (C.merge E v u) = v :=
  (trim_congr fun _ h => C.merge_row E v u h).trans (trim_fixed hv)

theorem trim_merge_col (E : Roots.Assignment) (v : Pos m l → ℕ) (hu : u ∈ project A C.cols) :
    trim C.cols (C.merge E v u) = u :=
  (trim_congr fun _ h => C.merge_col E v u h).trans (trim_fixed hu)

variable {C}

theorem Replete.interior (h : C.Replete A tests N)
    (he : E ∈ A.image Prod.fst) (hv : v ∈ project A C.rows) (hu : u ∈ project A C.cols) :
    ∀ k, 1 ≤ C.merge E v u k ∧ (C.merge E v u k:ℝ) ≤ N := by
  intro k
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  obtain ⟨a,ha,rfl⟩ := mem_project.mp hv
  obtain ⟨b,hb,rfl⟩ := mem_project.mp hu
  rcases C.cover k with rfl|rfl|m|m
  · rw [merge_shared,← (h.coeffs _ ht).1]
    exact h.bounds _ ht _
  · rw [merge_extra]
    have ht' := h.bounds _ ht .extra
    rw [(h.coeffs _ ht).2] at ht'
    exact ht'
  · rw [C.merge_row _ _ _ m,trim_in _ m]
    exact h.bounds _ ha _
  rw [C.merge_col _ _ _ m,trim_in _ m]
  exact h.bounds _ hb _

theorem fee_product (w : Pos m l → ℕ → ℂ) (C : Cut m l) (p : Pos m l → ℕ) :
    (∏ k, w k (p k)) = fee w C.rows p * fee w C.cols p *
      (w .shared (p .shared) * w .extra (p .extra)) := by
  rw [← fee_all]
  have e := fee_partition w p (slots m l) C.flag
  rw [all,rows,cols]
  simp only [fee,List.map_append,List.map_cons,List.map_nil,List.prod_append,
    List.prod_cons,List.prod_nil] at *
  rw [← e]
  ring

theorem merge_fee (w : Pos m l → ℕ → ℂ) (C : Cut m l)
    (E : Roots.Assignment) (v u : Pos m l → ℕ) :
    (∏ k, w k (C.merge E v u k)) = fee w C.rows v * fee w C.cols u *
      (w .shared (Smooth.auxMod E) * w .extra 1) := by
  have r : fee w C.rows (C.merge E v u) = fee w C.rows v := by
    rw [← fee_trim w C.rows (C.merge E v u),
      trim_congr (p:=C.merge E v u) (q:=v) (xs:=C.rows) (fun _ h => C.merge_row _ _ _ h),
      fee_trim]
  have c : fee w C.cols (C.merge E v u) = fee w C.cols u := by
    rw [← fee_trim w C.cols (C.merge E v u),
      trim_congr (p:=C.merge E v u) (q:=u) (xs:=C.cols) (fun _ h => C.merge_col _ _ _ h),
      fee_trim]
  rw [fee_product w C,r,c,C.merge_shared,C.merge_extra]

#print axioms merge_trim
#print axioms Replete.interior
#print axioms merge_fee
end Cut
end Gap287.G41.Slot
end
