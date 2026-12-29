import Completion
import Roadmap
import Mathlib.Data.Finset.Sort

/-!
Exact finite descent for the original gap problem. The numerical mass
margins and a central grid have to be supplied. The statements are uniform
in the modulus, the endpoint, the list, and the fixed exceptional sites.
-/

open Finset
namespace Gap287.Shrink

/-- An increasing list represented by its set. The endpoints are fixed.
Meeting each adjacent pair says that every step has size at most two. -/
structure Word (a b : ℕ) (s : Finset ℕ) : Prop where
  start : 1 < a
  nontrivial : a < b
  inside : s ⊆ Icc a b
  first : a ∈ s
  last : b ∈ s
  meet : ∀ i, a ≤ i → i < b → i ∈ s ∨ i+1 ∈ s

/-- The exceptional terms retained. -/
def pattern (Q : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter (fun n => ¬n ∣ Q)

/-- The central set and the other possible deletions are disjoint. Even
deleting both in full keeps the endpoints and never opens a gap. -/
structure Plan (Q a b : ℕ) (F B C : Finset ℕ) : Prop where
  inside : F ⊆ Icc a b
  avail : B ∪ C ⊆ F
  keep : Word a b (F \ (B ∪ C))
  sep : Disjoint B C
  div : ∀ n ∈ B ∪ C, n ∣ Q
  cover : CentralCoverage Q B
  small : ∀ n ∈ C, 1/(n:ℝ) ≤ mass B / 3
  low : mass B/3 ≤ mass F - 1
  high : mass F - 1 ≤ mass C + 2 * mass B/3

variable {a b M Q : ℕ} {F B C s t : Finset ℕ}

theorem Word.mono (word : Word a b s) (h : s ⊆ t) (top : t ⊆ Icc a b) :
    Word a b t :=
  ⟨word.start, word.nontrivial, top, h word.first, h word.last,
    fun i lo hi => (word.meet i lo hi).imp (fun u => h u) (fun u => h u)⟩

/-- A sorted word of mass one is a genuine counterexample to Safe. -/
theorem Word.unsafe (word : Word a b s) (hs : mass s = 1) : ¬Safe b := by
  intro safe
  let e := s.orderEmbOfFin rfl
  have hk : 2 ≤ s.card :=
    one_lt_card.mpr ⟨a,word.first,b,word.last,word.nontrivial.ne⟩
  have inside (i : Fin s.card) : a ≤ e i ∧ e i ≤ b :=
    mem_Icc.mp (word.inside (s.orderEmbOfFin_mem rfl i))
  have image : univ.image e = s := s.image_orderEmbOfFin_univ rfl
  have obtainIndex (n) (h : n ∈ s) : ∃ j, e j = n := by
    rw [← image] at h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact ⟨i,hi⟩
  have last : e ⟨s.card-1,by omega⟩ = b := by
    apply le_antisymm (inside _).2
    obtain ⟨i, hi⟩ := obtainIndex b word.last
    exact hi.ge.trans (e.monotone (Fin.le_def.mpr (by dsimp; omega)))
  have sum : ∑ i, 1/(e i:ℝ) = 1 := by
    have h : mass (univ.image e) = 1 := by rw [image,hs]
    rwa [mass, sum_image e.injective.injOn] at h
  have gap := safe s.card hk e e.strictMono (word.start.trans_le (inside _).1) sum last
  have small : Erdos287.max_gap s.card e ≤ 2 := by
    apply Finset.sup_le
    intro i _
    let l : Fin s.card := ⟨i.val,by omega⟩
    let r : Fin s.card := ⟨i.val+1,by omega⟩
    change e r - e l ≤ 2
    by_contra! bad
    have no (j : Fin s.card) (hl : e l < e j) (hr : e j < e r) : False := by
      have u : i.val < j.val := e.lt_iff_lt.mp hl
      have v : j.val < i.val+1 := e.lt_iff_lt.mp hr
      omega
    have left := (inside l).1
    have right := (inside r).2
    rcases word.meet (e l+1) (by omega) (by omega) with h|h
    · obtain ⟨j,hj⟩ := obtainIndex _ h
      exact no j (by omega) (by omega)
    · obtain ⟨j,hj⟩ := obtainIndex _ h
      exact no j (by omega) (by omega)
  omega

private theorem grid_sub {x y : ℝ} (hx : OnGrid Q x) (hy : OnGrid Q y) :
    OnGrid Q (x-y) := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨k,hk⟩ := hy
  exact ⟨j-k, by rw [mul_sub,hj,hk,Int.cast_sub]⟩

private theorem grid_add {x y : ℝ} (hx : OnGrid Q x) (hy : OnGrid Q y) :
    OnGrid Q (x+y) := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨k,hk⟩ := hy
  exact ⟨j+k, by rw [mul_add,hj,hk,Int.cast_add]⟩

private theorem grid_mass (h : ∀ n ∈ s, 0 < n ∧ n ∣ Q) : OnGrid Q (mass s) := by
  have one : OnGrid Q 1 := ⟨(Q:ℤ), by simp⟩
  simpa using grid_add (excess_on_grid h) one

/-- Keeping only exceptional terms gives the entire integrality test. -/
theorem grid_iff (hpos : ∀ n ∈ s, 0 < n) :
    OnGrid Q (mass s - 1) ↔ OnGrid Q (mass (pattern Q s)) := by
  let r := s.filter (fun n => n ∣ Q)
  have g : OnGrid Q (mass r - 1) := excess_on_grid (fun n hn =>
    ⟨hpos n (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
  have sum : mass r + mass (pattern Q s) = mass s :=
    sum_filter_add_sum_filter_not s (fun n => n ∣ Q) (fun n => 1/(n:ℝ))
  constructor
  · intro h
    rw [show mass (pattern Q s) = mass s - 1 - (mass r - 1) by linarith]
    exact grid_sub h g
  · intro h
    rw [show mass s - 1 = mass (pattern Q s) + (mass r - 1) by linarith]
    exact grid_add h g

/-- Coarse deletions can leave a remainder anywhere within one step
of the lower boundary. No density or continuity assumption is needed. -/
theorem sweep {u v x : ℝ} (step : ∀ n ∈ C, 1/(n:ℝ) ≤ v-u)
    (low : u ≤ x) (high : x ≤ mass C + v) :
    ∃ D ⊆ C, u ≤ x - mass D ∧ x - mass D ≤ v := by
  induction C using Finset.induction_on generalizing x with
  | empty =>
    simp only [mass, sum_empty, zero_add] at high
    exact ⟨∅,subset_rfl, by simpa [mass] using And.intro low high⟩
  | @insert n C hn ih =>
    by_cases h : x ≤ v
    · exact ⟨∅, empty_subset _, by simpa [mass] using And.intro low h⟩
    have hstep := step n (mem_insert_self ..)
    have eq : mass (insert n C) = 1/(n:ℝ) + mass C := by rw [mass,sum_insert hn,mass]
    obtain ⟨D,hd,hl,hu⟩ := ih (fun i hi => step i (mem_insert_of_mem hi))
      (x := x - 1/(n:ℝ)) (by linarith) (by linarith)
    refine ⟨insert n D, insert_subset_insert n hd, ?_⟩
    rw [mass, sum_insert (show n ∉ D from fun h => hn (hd h))]
    change u ≤ x - (1/(n:ℝ) + mass D) ∧ x - (1/(n:ℝ) + mass D) ≤ v
    constructor <;> linarith

private theorem positive (h : 1 < a) (inside : s ⊆ Icc a b) : ∀ n ∈ s, 0 < n :=
  fun _ hn => (Nat.zero_lt_one.trans h).trans_le (mem_Icc.mp (inside hn)).1

/-- Under the finite hypotheses the exceptional pattern is feasible
exactly when its reciprocal mass is on the grid. -/
theorem Plan.criterion (p : Plan Q a b F B C) :
    OnGrid Q (mass (pattern Q F)) ↔
      ∃ t, Word a b t ∧ mass t = 1 ∧ pattern Q t = pattern Q F := by
  constructor
  · intro target
    have pos := positive p.keep.start p.inside
    have grid := (grid_iff pos).mpr target
    obtain ⟨D,hd,lo,hi⟩ := sweep (C := C) (u := mass B/3) (v := 2*mass B/3)
      (fun n hn => by linarith [p.small n hn]) p.low p.high
    have gD := grid_mass (Q := Q) (s := D) (fun n hn => by
      have h : n ∈ B ∪ C := mem_union_right _ (hd hn)
      exact ⟨pos n (p.avail h), p.div n h⟩)
    obtain ⟨A,ha,matchMass⟩ := p.cover _ (grid_sub grid gD) lo hi
    have avail : A ∪ D ⊆ B ∪ C := union_subset_union ha hd
    have sep : Disjoint A D := p.sep.mono ha hd
    refine ⟨F \ (A ∪ D),p.keep.mono (sdiff_subset_sdiff subset_rfl avail)
      (sdiff_subset.trans p.inside),?_,?_⟩
    · have eq : mass (F \ (A ∪ D)) = mass F - (mass A + mass D) := by
        unfold mass
        rw [sum_sdiff_eq_sub (avail.trans p.avail), sum_union sep]
      linarith
    · ext n
      simp only [pattern, mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun x => h.2 (p.div _ (avail x))⟩,h.2⟩⟩
  · rintro ⟨t,ht,ht',he⟩
    rw [← he]
    apply (grid_iff (positive ht.start ht.inside)).mp
    exact ⟨0, by simp [ht']⟩

/-- A counterexample can be moved to the shorter interval with the
same exceptional positions. -/
theorem Plan.descend (p : Plan Q a b F B C) (old : Word a M s)
    (hs : mass s = 1) (same : pattern Q s = pattern Q F) :
    ∃ t, Word a b t ∧ mass t = 1 ∧ pattern Q t = pattern Q s := by
  rw [same]
  apply p.criterion.mp
  rw [← same]
  apply (grid_iff (positive old.start old.inside)).mp
  exact ⟨0, by simp [hs]⟩

/-- It suffices to delete a terminal segment of divisors of Q and then
fill all ordinary positions before doing the exact adjustment. -/
theorem Plan.cut (p : Plan Q a b F B C) (old : Word a M s) (hs : mass s = 1)
    (cut : ∀ n ∈ s, b < n → n ∣ Q)
    (filled : F = (s.filter (fun n => n ≤ b)) ∪ ((Icc a b).filter (fun n => n ∣ Q))) :
    ¬Safe b := by
  have same : pattern Q s = pattern Q F := by
    ext n
    simp only [pattern, filled, mem_filter, mem_union]
    constructor
    · rintro ⟨hn,h⟩
      exact ⟨Or.inl ⟨hn,le_of_not_gt (fun x => h (cut _ hn x))⟩,h⟩
    · rintro ⟨h,hd⟩
      exact ⟨h.elim And.left (fun k => (hd k.2).elim),hd⟩
  obtain ⟨t,w,unit,_⟩ := p.descend old hs same
  exact w.unsafe unit

/-- At a first failure, any such plan with earlier right endpoint
forces a specific obstruction in the part being cut. -/
theorem obstruction (p : Plan Q a b F B C) (old : Word a M s) (hs : mass s = 1)
    (filled : F = (s.filter (fun n => n ≤ b)) ∪ ((Icc a b).filter (fun n => n ∣ Q)))
    (earlier : ∀ n, n < M → Safe n) (lt : b < M) :
    ∃ n ∈ s, b < n ∧ ¬n ∣ Q := by
  by_contra! bad
  exact p.cut old hs bad filled (earlier _ lt)

/-- Conversely a failure of the original sequence statement gives a word. -/
theorem failure_iff : ¬Safe M ↔ ∃ a s, Word a M s ∧ mass s = 1 := by
  constructor
  · intro h
    by_contra! none
    apply h
    intro k hk u mono first unit last
    cases k with
    | zero => omega
    | succ r =>
      change u (Fin.last r) = M at last
      change 1 < u 0 at first
      by_contra! gap
      let A := univ.image u
      have hm (i) : u i ∈ A := mem_image_of_mem _ (mem_univ i)
      have inside : A ⊆ Icc (u 0) M := by
        intro n hn
        obtain ⟨i,_,rfl⟩ := mem_image.mp hn
        exact mem_Icc.mpr ⟨mono.monotone (Fin.zero_le _),
          (mono.monotone (Fin.le_last _)).trans last.le⟩
      have meet (i) (lo : u 0 ≤ i) (hi : i < M) : i ∈ A ∨ i+1 ∈ A := by
        by_contra! absent
        have holes (j) : u j ≠ i ∧ u j ≠ i+1 :=
          ⟨fun hj => absent.1 (hj ▸ hm j),fun hj => absent.2 (hj ▸ hm j)⟩
        have hi' : i+2 ≤ u (Fin.last r) := by have := holes (Fin.last r); omega
        have := above_holes u gap hi' holes 0
        omega
      have hlt : u 0 < M :=
        (mono (show (0 : Fin (r+1)) < Fin.last r from Fin.lt_def.mpr (by simp; omega))).trans_eq last
      apply none (u 0) A ⟨first,hlt,inside,hm 0,last ▸ hm (Fin.last r),meet⟩
      unfold mass A
      rw [sum_image mono.injective.injOn, unit]
  · rintro ⟨_,_,word,hs⟩
    exact word.unsafe hs

/-- A word of unit mass has an interior term. The largest one is at
distance one or two from the right endpoint. -/
theorem Word.penultimate (old : Word a M s) (unit : mass s = 1) :
    ∃ b ∈ s, a < b ∧ b < M ∧ M ≤ b+2 ∧ ∀ n ∈ s, b < n → n = M := by
  have mid : ∃ n ∈ s, a < n ∧ n < M := by
    by_contra! h
    have ends : s = {a,M} := by
      ext n
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hn
        have := mem_Icc.mp (old.inside hn)
        have := h n hn
        omega
      · rintro (rfl | rfl)
        · exact old.first
        · exact old.last
    have h : mass s = 1/(a:ℝ) + 1/(M:ℝ) := by
      rw [ends,mass,sum_insert (by simpa using old.nontrivial.ne),sum_singleton]
    have al : (2:ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a from old.start)
    have ml : (3:ℝ) ≤ M := by exact_mod_cast (show 3 ≤ M by have := old.nontrivial; have := old.start; omega)
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) al,
      one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) ml]
  obtain ⟨n,hn,lo,hi⟩ := mid
  by_cases yes : M-1 ∈ s
  · exact ⟨M-1,yes,by omega,by omega,by omega,fun i h _ => by
      have := mem_Icc.mp (old.inside h); omega⟩
  · have neu : M-2 ∈ s := by
      rcases old.meet (M-2) (by omega) (by omega) with h|h
      · exact h
      · exact False.elim (yes (by rwa [show M-1 = M-2+1 by omega]))
    have ne : n ≠ M-1 := fun h => yes (h ▸ hn)
    refine ⟨M-2,neu,by omega,by omega,by omega,?_⟩
    intro i h u
    have := mem_Icc.mp (old.inside h)
    have neq : i ≠ M-1 := fun hi => yes (hi ▸ h)
    omega

/-- The missing universal input asks for a common denominator containing
M and two usable sets for a shorter word. -/
def CanCut (a M : ℕ) (s : Finset ℕ) : Prop :=
  ∃ (b Q : ℕ) (B C : Finset ℕ), b < M ∧ M ≤ b+2 ∧ M ∣ Q ∧
    (∀ n ∈ s, b < n → n = M) ∧
    Plan Q a b ((s.filter (fun n => n ≤ b)) ∪ ((Icc a b).filter (fun n => n ∣ Q))) B C

theorem one_step (prior : ∀ n, n < M → Safe n)
    (supply : ∀ a s, Word a M s → mass s = 1 → CanCut a M s) : Safe M := by
  by_contra fail
  obtain ⟨a,s,w,unit⟩ := failure_iff.mp fail
  obtain ⟨b,Q,B,C,lt,_,dvd,cut,p⟩ := supply a s w unit
  obtain ⟨n,hn,big,off⟩ := obstruction p w unit rfl prior lt
  exact off (by rw [cut n hn big]; exact dvd)

#print axioms failure_iff
#print axioms Word.penultimate
#print axioms one_step
#print axioms Word.unsafe
#print axioms grid_iff
#print axioms sweep
#print axioms Plan.criterion
#print axioms Plan.descend
#print axioms Plan.cut
#print axioms obstruction
end Gap287.Shrink
