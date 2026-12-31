import G40Rows
import Mathlib.Data.Finset.Powerset

open Finset
namespace Gap287.G40
set_option maxHeartbeats 2000000

/-- The orientation has a bit only on contacts internal to T. A left
    endpoint in E must be chosen. Ordinary selections W are fixed. -/
def contacts (m N : ℕ) (T : Finset ℕ) :=
  (Ico m N).filter fun n => n ∈ T ∧ n+1 ∈ T

def pick (T W E : Finset ℕ) (n : ℕ) :=
  if n ∈ W ∨ (n+1 ∉ T ∧ n+1 ∉ W) ∨ n ∈ E then n else n+1

def demands (m N : ℕ) (T W E : Finset ℕ) :=
  ({m,N} ∪ (Ico m N).image (pick T W E)) \ W

/-- Row masks are sets of sites, so repeated demands cost only one term. -/
def masks (B : ℕ) (T D : Finset ℕ) (p : ℕ) : Finset (Finset ℕ) :=
  (row T p).powerset.filter fun C => row D p ⊆ C ∧ p ∣ rowCode B C p

/-- Boolean convolution stores the distinct attainable exponents at each step. -/
def support (B : ℕ) (T D : Finset ℕ) : List ℕ → Finset ℕ
  | [] => {0}
  | p::ps => (masks B T D p).biUnion fun C =>
      (support B T D ps).image fun b => rowCode B C p / p + b

variable {m N P B b : ℕ} {T S W Y E D : Finset ℕ}

/-- Every word supplies a permitted orientation including all crossing edges. -/
theorem orient (w : Word m N (W ∪ Y)) (hy : Y ⊆ T) :
    ∃ E ⊆ contacts m N T, demands m N T W E ⊆ Y := by
  let A := contacts m N T ∩ Y
  have good (n : ℕ) (hn : n ∈ Ico m N) : pick T W A n ∈ W ∪ Y := by
    have hit := w.hits n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2
    rw [pick]
    split
    · rename_i h
      rcases h with h | ⟨out,off⟩ | h
      · exact mem_union.mpr (Or.inl h)
      · exact hit.resolve_right fun k => (mem_union.mp k).elim off (fun t => out (hy t))
      · exact mem_union.mpr (Or.inr (mem_inter.mp h).2)
    · rename_i h
      rcases hit with l | v
      · have y := (mem_union.mp l).resolve_left fun k => h (Or.inl k)
        by_cases z : n+1 ∈ W
        · exact mem_union.mpr (Or.inl z)
        have t : n+1 ∈ T := by
          by_contra out
          exact h (Or.inr (Or.inl ⟨out,z⟩))
        exact False.elim (h (Or.inr (Or.inr (mem_inter.mpr
          ⟨mem_filter.mpr ⟨hn,hy y,t⟩,y⟩))))
      · exact v
  refine ⟨A, inter_subset_left, ?_⟩
  intro n hn
  obtain ⟨on,off⟩ := mem_sdiff.mp hn
  apply Or.resolve_left _ off
  apply mem_union.mp
  rcases mem_union.mp on with endpoint | edge
  · simp only [mem_insert, mem_singleton] at endpoint
    rcases endpoint with rfl | rfl
    · exact w.first
    · exact w.last
  obtain ⟨i,hi,rfl⟩ := mem_image.mp edge
  exact good i hi

theorem wordOfDemands (hw : W ⊆ Icc m N) (hy : Y ⊆ Icc m N)
    (sub : demands m N T W E ⊆ Y) : Word m N (W ∪ Y) := by
  have chosen : {m,N} ∪ (Ico m N).image (pick T W E) ⊆ W ∪ Y := by
    intro n hn
    by_cases h : n ∈ W
    · exact mem_union.mpr (Or.inl h)
    exact mem_union.mpr (Or.inr (sub (mem_sdiff.mpr ⟨hn,h⟩)))
  refine ⟨union_subset hw hy, chosen (by simp), chosen (by simp),?_⟩
  intro n lo hi
  have h := chosen (mem_union.mpr (Or.inr
    (mem_image_of_mem (pick T W E) (mem_Ico.mpr ⟨lo,hi⟩))))
  rw [pick] at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Membership has a single simultaneous choice function. The empty product
    contributes just zero, and an empty row catalogue kills the support. -/
theorem supportMasks {ps : List ℕ} (nd : ps.Nodup) :
    b ∈ support B T D ps ↔ ∃ f : ℕ → Finset ℕ,
      (∀ p ∈ ps.toFinset, f p ∈ masks B T D p) ∧
      b = ∑ p ∈ ps.toFinset, rowCode B (f p) p / p := by
  induction ps generalizing b with
  | nil => simp [support]
  | cons p ps ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    have np : p ∉ ps.toFinset := by simpa using out
    rw [support, List.toFinset_cons]
    constructor
    · intro h
      obtain ⟨C,hC,e⟩ := mem_biUnion.mp h
      obtain ⟨a,ha,eq⟩ := mem_image.mp e
      obtain ⟨g,hg,ag⟩ := (ih tail).mp ha
      let f := fun q : ℕ => if q = p then C else g q
      have rest (q : ℕ) (hq : q ∈ ps.toFinset) : f q = g q :=
        if_neg (show q ≠ p from fun eq' => np (eq' ▸ hq))
      refine ⟨f, ?_, ?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · simpa [f] using hC
        rw [rest q hq]
        exact hg q hq
      rw [sum_insert np, show f p = C from if_pos rfl, ← eq, ag]
      exact congrArg (_ + ·) (sum_congr rfl (fun q hq => by rw [rest q hq]))
    · rintro ⟨f,hf,eq⟩
      rw [sum_insert np] at eq
      exact mem_biUnion.mpr ⟨f p, hf p (mem_insert_self ..), mem_image.mpr
        ⟨_, (ih tail).mpr ⟨f,fun q hq => hf q (mem_insert_of_mem hq),rfl⟩,eq.symm⟩⟩

/-- A support exponent is equivalent to one actual set of short sites
    satisfying the same demands, row arithmetic and total mass. -/
theorem supportIff (r : Rows m N P B T S) (hm : 0 < m) (hd : D ⊆ T) :
    b ∈ support B T D S.toList ↔
      ∃ Y ⊆ T, D ⊆ Y ∧ (∀ p ∈ S, p ∣ rowCode B Y p) ∧ (B : ℝ) * mass Y = b := by
  rw [supportMasks (nodup_toList S), toList_toFinset]
  constructor
  · rintro ⟨f,hf,eq⟩
    let Z := S.biUnion f
    have sub (p : ℕ) (hp : p ∈ S) := mem_powerset.mp (mem_filter.mp (hf p hp)).1
    have inside : Z ⊆ T := biUnion_subset.mpr fun p hp => (sub p hp).trans (filter_subset ..)
    have same (p : ℕ) (hp : p ∈ S) : row Z p = f p := by
      ext n
      constructor
      · intro h
        obtain ⟨z,v⟩ := mem_filter.mp h
        obtain ⟨q,hq,u⟩ := mem_biUnion.mp z
        have t := mem_filter.mp (sub q hq u)
        have e := r.unique n (r.inside t.1) p hp q hq v t.2
        exact e.symm ▸ u
      intro h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,h⟩,(mem_filter.mp (sub p hp h)).2⟩
    have codes (p : ℕ) (hp : p ∈ S) : rowCode B Z p = rowCode B (f p) p := by
      have e : row (f p) p = f p := by
        ext n
        exact ⟨fun h => (mem_filter.mp h).1,
          fun h => mem_filter.mpr ⟨h,(mem_filter.mp (sub p hp h)).2⟩⟩
      rw [rowCode,rowCode,same p hp,e]
    have ok (p : ℕ) (hp : p ∈ S) : p ∣ rowCode B Z p := by
      rw [codes p hp]
      exact (mem_filter.mp (hf p hp)).2.2
    refine ⟨Z,inside,?_,ok,?_⟩
    · intro n hn
      obtain ⟨p,hp,h⟩ := (r.cover n (r.inside (hd hn))).mp (hd hn)
      exact mem_biUnion.mpr ⟨p,hp,(mem_filter.mp (hf p hp)).2.1 (mem_filter.mpr ⟨hn,h⟩)⟩
    rw [rowsMass r hm inside ok, eq]
    exact congrArg Nat.cast (sum_congr rfl fun p hp => by rw [codes p hp])
  · rintro ⟨Z,inside,includes,ok,eq⟩
    have codes (p : ℕ) : rowCode B (row Z p) p = rowCode B Z p := by
      have e : row (row Z p) p = row Z p := by
        ext n
        simp [row]
      rw [rowCode,rowCode,e]
    refine ⟨row Z,?_,?_⟩
    · intro p hp
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,?_⟩
      · intro n hn
        obtain ⟨h,g⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨inside h,g⟩
      · intro n hn
        obtain ⟨h,g⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨includes h,g⟩
      rw [codes]
      exact ok p hp
    rw [rowsMass r hm inside ok] at eq
    have e : (∑ p ∈ S, rowCode B Z p / p) = b := Nat.cast_injective (R := ℝ) eq
    rw [← e]
    exact sum_congr rfl fun p _ => by rw [codes]

#print axioms orient
#print axioms wordOfDemands
#print axioms supportMasks
#print axioms supportIff
end Gap287.G40
