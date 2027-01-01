import G41ClassicalGridSum
import G41ClassicalWords

/-! Passing from coordinatewise closure to the three Cartesian
factors. Each marked prime retains its prescribed fine cell. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {m l : ℕ} {A : Box m l} {p : Pos m l → ℕ}
  {V N b z : ℝ} {y s : List ℕ} {tests : List (Test (Pos m l))}
  {a : Main.Data} {v : ℕ} {early u adapt : Bool} {E : Roots.Assignment}

theorem recombine_marks (hs : ∀ t ∈ A, primes t.2 ∈ LogSwap.lists V y)
    (pick : ∀ k, ∃ t ∈ A, p k = t.2 k) (len : m = y.length) :
    primes p ∈ LogSwap.lists V y := by
  subst m
  have spec (q : Pos y.length l → ℕ) :
      primes q ∈ LogSwap.lists V y ↔ ∀ i, q (.mark i) ∈ LogSwap.atom V (y.get i) := by
    simpa only [List.ofFn_get] using marks_spec V y.get q
  refine (spec p).mpr fun i => ?_
  obtain ⟨t,ht,e⟩ := pick (.mark i)
  rw [e]
  exact (spec _).mp (hs _ ht) i

theorem long_support (vp : 0 < a.v)
    (hw : (s,late p) ∈ Term.words a v (request a.v b z early u adapt p) E) :
    ∀ r, p (.long r) ∈ Partner.L a v z :=
  (late_spec _ _).mp (large_end vp (mem_product.mp hw).2)

theorem Cut.replete (C : Cut m l) (large : 10^30 ≤ N) (bounded : Bounded tests N)
    (bounds : ∀ t ∈ A, ∀ k, 1 ≤ t.2 k ∧ (t.2 k:ℝ) ≤ N)
    (coeffs : ∀ t ∈ A, t.2 .shared = Smooth.auxMod t.1 ∧ t.2 .extra = 1)
    (closed : ∀ E ∈ A.image Prod.fst, ∀ p : Pos m l → ℕ,
      p .shared = Smooth.auxMod E → p .extra = 1 →
      (∀ k, ∃ t ∈ A, p k = t.2 k) →
      ((E,p) ∈ A ↔ Holds tests p ∧
        (Smooth.auxMod E).Coprime (p .short * (late p).prod * (primes p).prod))) :
    C.Replete A tests N := by
  refine ⟨large,bounded,bounds,coeffs,?_⟩
  intro d hd v hv u hu
  have pick (k) : ∃ t ∈ A, C.merge d v u k = t.2 k := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hv
    obtain ⟨z,hz,rfl⟩ := mem_project.mp hu
    rcases C.cover k with rfl|rfl|h|h
    · exact ⟨e,he,(C.merge_shared ..).trans (coeffs e he).1.symm⟩
    · exact ⟨e,he,(C.merge_extra ..).trans (coeffs e he).2.symm⟩
    · exact ⟨x,hx,(C.merge_row _ _ _ h).trans (trim_in _ h)⟩
    exact ⟨z,hz,(C.merge_col _ _ _ h).trans (trim_in _ h)⟩
  have g := closed d (by simpa only [mem_image] using hd) _
    (C.merge_shared _ _ _) (C.merge_extra _ _ _) pick
  rw [← C.product,C.merge_i,C.merge_c] at g
  exact g

#print axioms recombine_marks
#print axioms long_support
#print axioms Cut.replete
end Gap287.G41.Slot
end
