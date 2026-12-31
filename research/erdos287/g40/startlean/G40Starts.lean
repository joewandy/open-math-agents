import G40Core
import Mathlib.Data.Finset.Max

open Finset
namespace Gap287.G40.Starts

/-- A mask is one simultaneous choice on all retained sites of the full interval.
    Both reference endpoints lie off the retained rows. -/
structure Problem (l N : ℕ) where
  H : Finset ℕ
  masks : Finset (Finset ℕ)
  ordered : l ≤ N
  bounded : H ⊆ Icc l N
  leftOff : l ∉ H
  rightOff : N ∉ H
  legal : ∀ Y ∈ masks, Y ⊆ H
  empty : ∅ ∈ masks

variable {l N m P b C : ℕ} {X Y H : Finset ℕ}

/-- Each miss contributes the site just beyond its right end. -/
def cuts (l : ℕ) (H Y : Finset ℕ) : Finset ℕ :=
  insert l ((H.filter fun i => i+1 ∈ H ∧ i ∉ Y ∧ i+1 ∉ Y).image fun i => i+2)

def t (l : ℕ) (H Y : Finset ℕ) : ℕ :=
  (cuts l H Y).max' (insert_nonempty ..)

def f (N : ℕ) (Y : Finset ℕ) : ℕ :=
  (insert N Y).min' (insert_nonempty ..)

theorem cutBound : t l H Y ≤ m ↔
    l ≤ m ∧ ∀ i ∈ H, i+1 ∈ H → i ∉ Y → i+1 ∉ Y → i+2 ≤ m := by
  simp only [t, cuts, max'_le_iff]
  constructor
  · intro h
    refine ⟨h l (mem_insert_self ..), ?_⟩
    intro i hi hi1 z z1
    exact h (i+2) (mem_insert_of_mem (mem_image.mpr ⟨i,
      mem_filter.mpr ⟨hi,hi1,z,z1⟩, rfl⟩))
  · rintro ⟨lo,miss⟩ n hn
    rcases mem_insert.mp hn with e | h
    · exact e.symm ▸ lo
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨left,right,z,z1⟩ := mem_filter.mp hi
    exact miss _ left right z z1

theorem firstBound : m ≤ f N Y ↔ m ≤ N ∧ ∀ i ∈ Y, m ≤ i := by
  simp [f, le_min'_iff]

/-- After the last missed pair a further retained zero would give a later miss. -/
theorem cutSelected (off : l ∉ H) (on : t l H Y ∈ H) : t l H Y ∈ Y := by
  have h : t l H Y ∈ cuts l H Y := max'_mem _ _
  rcases mem_insert.mp h with e | h
  · exact (off (e ▸ on)).elim
  obtain ⟨i,hi,eq⟩ := mem_image.mp h
  obtain ⟨_,hi1,_,zero⟩ := mem_filter.mp hi
  by_contra absent
  have later := (cutBound.mp (le_refl (t l H Y))).2 (i+1) hi1
    (eq.symm ▸ on) zero (eq.symm ▸ absent)
  omega

/-- The retained test is stated at the actual start, independently of the cutoff. -/
structure LocalAt (d : Problem l N) (m : ℕ) (Y : Finset ℕ) : Prop where
  range : l ≤ m ∧ m ≤ N
  keep : Y ⊆ Icc m N
  first : m ∈ d.H → m ∈ Y
  last : N ∈ d.H → N ∈ Y
  hits : ∀ i, m ≤ i → i < N → i ∈ d.H → i+1 ∈ d.H → i ∈ Y ∨ i+1 ∈ Y

variable {d : Problem l N}

/-- A pair ending at m is ruled out by selection of the first site. -/
theorem localBounds (w : LocalAt d m Y) : t l d.H Y ≤ m ∧ m ≤ f N Y := by
  refine ⟨cutBound.mpr ⟨w.range.1, ?_⟩, firstBound.mpr
    ⟨w.range.2, fun _ hi => (mem_Icc.mp (w.keep hi)).1⟩⟩
  intro i hi hi1 zero zero1
  have right := (mem_Icc.mp (d.bounded hi1)).2
  have before : i < m := by
    by_contra! e
    exact (w.hits i e (by omega) hi hi1).elim zero zero1
  have ne : i+1 ≠ m := by
    rintro rfl
    exact zero1 (w.first hi1)
  omega

theorem localIff (hy : Y ∈ d.masks) :
    LocalAt d m Y ↔ t l d.H Y ≤ m ∧ m ≤ f N Y ∧ (m ∈ d.H → m ∈ Y) := by
  constructor
  · intro w
    exact ⟨(localBounds w).1, (localBounds w).2, w.first⟩
  rintro ⟨ht,hf,first⟩
  obtain ⟨lo,miss⟩ := cutBound.mp ht
  obtain ⟨hi,keep⟩ := firstBound.mp hf
  refine ⟨⟨lo,hi⟩,?_,first,fun h => (d.rightOff h).elim,?_⟩
  · intro i h
    exact mem_Icc.mpr ⟨keep i h, (mem_Icc.mp (d.bounded (d.legal _ hy h))).2⟩
  · intro i il _ ih ih1
    by_cases z : i ∈ Y
    · exact Or.inl z
    right
    by_contra z1
    have := miss i ih ih1 z z1
    omega

theorem atCut (hy : Y ∈ d.masks) (ok : t l d.H Y ≤ f N Y) :
    LocalAt d (t l d.H Y) Y :=
  (localIff hy).mpr ⟨le_rfl,ok,cutSelected d.leftOff⟩

def trials (d : Problem l N) : Finset (Finset ℕ) :=
  d.masks.filter fun Y => t l d.H Y ≤ f N Y

theorem emptyTrial (d : Problem l N) : ∅ ∈ trials d := by
  refine mem_filter.mpr ⟨d.empty, firstBound.mpr ⟨?_, by simp⟩⟩
  refine cutBound.mpr ⟨d.ordered, ?_⟩
  intro i _ hi1 _ _
  have h := (mem_Icc.mp (d.bounded hi1)).2
  have ne : i+1 ≠ N := fun e => d.rightOff (e ▸ hi1)
  omega

def T (d : Problem l N) : ℕ :=
  ((trials d).image (t l d.H)).min' ((show (trials d).Nonempty from
    ⟨∅, emptyTrial d⟩).image _)

def Feasible (d : Problem l N) (m : ℕ) : Prop :=
  ∃ Y ∈ d.masks, LocalAt d m Y

/-- The same mask supplies the minimum, its first bit and its last miss. -/
theorem earliest (d : Problem l N) : IsLeast {m | Feasible d m} (T d) := by
  constructor
  · have h : T d ∈ (trials d).image (t l d.H) := min'_mem _ _
    obtain ⟨Y,hy,eq⟩ := mem_image.mp h
    obtain ⟨legal,ok⟩ := mem_filter.mp hy
    exact ⟨Y,legal,eq ▸ atCut legal ok⟩
  · rintro m ⟨Y,hy,w⟩
    obtain ⟨ht,hf⟩ := localBounds w
    have trial : Y ∈ trials d := mem_filter.mpr ⟨hy,ht.trans hf⟩
    exact le_trans (min'_le _ _ (mem_image_of_mem (t l d.H) trial)) ht

theorem searchThrough (d : Problem l N) (b : ℕ) :
    (∃ m ≤ b, Feasible d m) ↔ T d ≤ b := by
  constructor
  · rintro ⟨m,hm,h⟩
    exact ((earliest d).2 h).trans hm
  · exact fun h => ⟨T d,h,(earliest d).1⟩

/-- The input from row necessity refers to a grid selection in the full interval.
    It imposes no adjacency or endpoint hypothesis. -/
def Restricts (d : Problem l N) (P : ℕ) : Prop :=
  ∀ X ⊆ Icc l N, grid P X → X ∩ d.H ∈ d.masks

/-- The deletions supplied by the row construction are independent of the mask.
    Their neighbours are undeleted and outside all retained rows. -/
structure Deletions (H : Finset ℕ) (m N P : ℕ) (D : Finset ℕ) : Prop where
  interior : D ⊆ Ioo m N
  safe : ∀ i ∈ D, ∀ j, j+1 = i ∨ i+1 = j → j ∉ H ∧ j ∉ D
  integral : grid P ((Icc m N \ H) \ D)

structure Fills (d : Problem l N) (P b : ℕ) : Prop where
  masks : ∀ Y ∈ d.masks, grid P Y
  choices : ∀ m, l ≤ m → m ≤ b → m ≤ N → ∃ D, Deletions d.H m N P D

def GridCover (P m N : ℕ) : Prop := ∃ X, Word m N X ∧ grid P X

theorem project (r : Restricts d P) (lo : l ≤ m) (w : Word m N X) (g : grid P X) :
    Feasible d m := by
  have s : X ⊆ Icc l N := by
    intro i hi
    obtain ⟨a,c⟩ := mem_Icc.mp (w.span hi)
    exact mem_Icc.mpr ⟨lo.trans a,c⟩
  refine ⟨X ∩ d.H, r X s g, ⟨lo,(mem_Icc.mp (w.span w.first)).2⟩,
    inter_subset_left.trans w.span, fun h => mem_inter.mpr ⟨w.first,h⟩,
    fun h => mem_inter.mpr ⟨w.last,h⟩, ?_⟩
  intro i a c u v
  exact (w.hits i a c).imp (fun h => mem_inter.mpr ⟨h,u⟩)
    (fun h => mem_inter.mpr ⟨h,v⟩)

/-- The extension selects both endpoints and realizes exactly the original mask. -/
theorem complete (hy : Y ∈ d.masks) (w : LocalAt d m Y) (g : grid P Y)
    {D : Finset ℕ} (a : Deletions d.H m N P D) :
    ∃ X, Word m N X ∧ grid P X ∧ X ∩ d.H = Y := by
  let A := (Icc m N \ d.H) \ D
  let X := Y ∪ A
  have add (i : ℕ) (hi : i ∈ Icc m N) (off : i ∉ d.H) (safe : i ∉ D) : i ∈ X :=
    mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,off⟩,safe⟩))
  have keep : Y ⊆ X := subset_union_left
  have off (i : ℕ) (hi : i ∈ A) : i ∉ d.H := (mem_sdiff.mp (mem_sdiff.mp hi).1).2
  have dis : Disjoint Y A :=
    disjoint_left.mpr fun i ih ia => off i ia (d.legal Y hy ih)
  refine ⟨X, ⟨union_subset w.keep (sdiff_subset.trans sdiff_subset), ?_, ?_, ?_⟩,
    gridUnion dis g a.integral, ?_⟩
  · by_cases h : m ∈ d.H
    · exact keep (w.first h)
    exact add m (mem_Icc.mpr ⟨le_rfl,w.range.2⟩) h
      (fun hd => lt_irrefl _ (mem_Ioo.mp (a.interior hd)).1)
  · by_cases h : N ∈ d.H
    · exact keep (w.last h)
    exact add N (mem_Icc.mpr ⟨w.range.2,le_rfl⟩) h
      (fun hd => lt_irrefl _ (mem_Ioo.mp (a.interior hd)).2)
  · intro i lo hi
    have left : i ∈ Icc m N := mem_Icc.mpr ⟨lo,hi.le⟩
    have right : i+1 ∈ Icc m N := mem_Icc.mpr (by omega)
    by_cases z : i ∈ D
    · obtain ⟨u,v⟩ := a.safe i z (i+1) (Or.inr rfl)
      exact Or.inr (add _ right u v)
    by_cases z1 : i+1 ∈ D
    · obtain ⟨u,v⟩ := a.safe (i+1) z1 i (Or.inl rfl)
      exact Or.inl (add _ left u v)
    by_cases h : i ∈ d.H
    · by_cases h1 : i+1 ∈ d.H
      · exact (w.hits i lo hi h h1).imp (fun e => keep e) (fun e => keep e)
      exact Or.inr (add _ right h1 z1)
    exact Or.inl (add _ left h z)
  · ext i
    constructor
    · intro hi
      obtain ⟨ix,ih⟩ := mem_inter.mp hi
      exact (mem_union.mp ix).resolve_right (fun ha => off i ha ih)
    · exact fun hi => mem_inter.mpr ⟨keep hi, d.legal Y hy hi⟩

theorem earliestGrid (r : Restricts d P) (a : Fills d P b) (h : T d ≤ b) :
    IsLeast {m | l ≤ m ∧ GridCover P m N} (T d) := by
  constructor
  · obtain ⟨Y,hy,w⟩ := (earliest d).1
    obtain ⟨_,del⟩ := a.choices _ w.range.1 h w.range.2
    obtain ⟨X,word,g,_⟩ := complete hy w (a.masks _ hy) del
    exact ⟨w.range.1,X,word,g⟩
  · rintro m ⟨lo,X,w,g⟩
    exact (earliest d).2 (project r lo w g)

def ExactCover (m N : ℕ) : Prop := 0 < m ∧ ∃ X, Word m N X ∧ mass X = 1

theorem unitGrid (P : ℕ) (h : mass X = 1) : grid P X :=
  ⟨P, by rw [h,mul_one]⟩

open scoped Classical

/-- The upper test needs no hits or selection of the lower endpoint.
    It asks whether the maximum grid mass at this start is at least one. -/
noncomputable def massStarts (N P : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun u =>
    ∃ X ⊆ Icc u N, N ∈ X ∧ grid P X ∧ 1 ≤ mass X

theorem massCandidate (P : ℕ) (pos : 0 < m) (s : X ⊆ Icc m N) (last : N ∈ X)
    (one : mass X = 1) : m ∈ massStarts N P :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,(mem_Icc.mp (s last)).1⟩,
    X,s,last,unitGrid P one,one.ge⟩

noncomputable def U (u : (massStarts N P).Nonempty) : ℕ := (massStarts N P).max' u

/-- Only projection and the earlier exclusion enter the lower and upper bounds. -/
theorem exactRange (r : Restricts d P) (early : ∀ m, ExactCover m N → l ≤ m)
    (u : (massStarts N P).Nonempty) (h : ExactCover m N) : T d ≤ m ∧ m ≤ U u := by
  have lo := early m h
  obtain ⟨pos,X,w,one⟩ := h
  exact ⟨(earliest d).2 (project r lo w (unitGrid P one)),
    le_max' _ _ (massCandidate P pos w.span w.last one)⟩

/-- The missed pair may depend on the exact selection. Both inequalities are strict. -/
theorem gapOfUpper (r : Restricts d P) (early : ∀ m, ExactCover m N → l ≤ m)
    (u : (massStarts N P).Nonempty) (reject : U u < T d)
    (pos : 0 < m) (s : X ⊆ Icc m N) (first : m ∈ X) (last : N ∈ X) (one : mass X = 1) :
    ∃ i, m < i ∧ i+1 < N ∧ i ∉ X ∧ i+1 ∉ X := by
  by_contra none
  have w : Word m N X := by
    refine ⟨s,first,last,?_⟩
    intro i lo hi
    by_cases z : i ∈ X
    · exact Or.inl z
    right
    by_contra z1
    have a : m ≠ i := fun e => z (e ▸ first)
    have c : N ≠ i+1 := fun e => z1 (e ▸ last)
    exact none ⟨i,by omega,by omega,z,z1⟩
  obtain ⟨a,c⟩ := exactRange r early u (m := m) ⟨pos,X,w,one⟩
  exact reject.not_ge (a.trans c)

/-- The return to unit mass is assumed only through C, at the same endpoints.
    No preservation of the retained mask under the return is required. -/
theorem earliestExact (r : Restricts d P) (a : Fills d P b)
    (early : ∀ m, ExactCover m N → l ≤ m) (cb : C ≤ b)
    (lift : ∀ m, l ≤ m → m ≤ C → GridCover P m N → ExactCover m N)
    (accept : T d ≤ C) : IsLeast {m | ExactCover m N} (T d) := by
  have g := earliestGrid r a (accept.trans cb)
  constructor
  · exact lift _ g.1.1 accept g.1.2
  · intro m h
    have lo := early m h
    obtain ⟨_,X,w,one⟩ := h
    exact g.2 ⟨lo,X,w,unitGrid P one⟩

/-- In the remaining interval one must still decide existence at the actual mass. -/
theorem remaining (r : Restricts d P) (early : ∀ m, ExactCover m N → l ≤ m)
    (u : (massStarts N P).Nonempty) :
    (∃ m, ExactCover m N) ↔ ∃ m ∈ Icc (T d) (U u), ExactCover m N := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,mem_Icc.mpr (exactRange r early u h),h⟩
  · rintro ⟨m,_,h⟩
    exact ⟨m,h⟩

#print axioms cutBound
#print axioms firstBound
#print axioms cutSelected
#print axioms localBounds
#print axioms localIff
#print axioms atCut
#print axioms emptyTrial
#print axioms earliest
#print axioms searchThrough
#print axioms project
#print axioms complete
#print axioms earliestGrid
#print axioms unitGrid
#print axioms massCandidate
#print axioms exactRange
#print axioms gapOfUpper
#print axioms earliestExact
#print axioms remaining
end Gap287.G40.Starts
