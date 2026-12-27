import LevelResidue

/-! Every new omission is an interior even site that does not divide
the current multiplier. Thus later levels can always use their divisors. -/

noncomputable section
namespace Gap287.G23.LevelClear
open Finset Five Real
open scoped Classical

variable {N D M : ℕ} {u : ℝ} {Z : ℕ → Prop} {S : Finset ℕ}

def filled (N : ℕ) (u : ℝ) (Z : ℕ → Prop) :=
  (interval N u).filter (fun n => ¬ Z n)

structure Extra (N D : ℕ) (u : ℝ) (Z : ℕ → Prop) (M i : ℕ) : Prop where
  interior : lo N u < i ∧ i < N
  even : 2 ∣ i
  free : ¬ short N D u i
  left : ¬ Z (i-1)
  right : ¬ Z (i+1)
  lost : ¬ i ∣ M

structure State (N D : ℕ) (u : ℝ) (Z : ℕ → Prop) (M : ℕ) (S : Finset ℕ) : Prop where
  inside : S ⊆ interval N u
  integral : grid M S
  omitted : ∀ n, Z n → n ∉ S
  other : ∀ n ∈ interval N u, n ∉ S → Z n ∨ Extra N D u Z M n

theorem start (b : Basis N D u) (data : Prescription N D u Z) :
    State N D u Z (enlarged N D u) (filled N u Z) := by
  have sub : filled N u Z ⊆ interval N u := filter_subset _ _
  refine ⟨sub,(b.start_iff sub ?_).mpr data.integral,
          fun _ hz hn => (mem_filter.mp hn).2 hz,?_⟩
  · intro n sh
    exact ⟨fun hn => (mem_filter.mp hn).2,
      fun h => mem_filter.mpr ⟨mem_Icc.mpr ⟨sh.1,sh.2.1⟩,h⟩⟩
  · intro n hn miss
    exact Or.inl (by_contra fun nz => miss (mem_filter.mpr ⟨hn,nz⟩))

theorem Extra.persists {i R : ℕ} (h : Extra N D u Z M i) (dvd : R ∣ M) :
    Extra N D u Z R i :=
  { h with lost := fun dv => h.lost (dv.trans dvd) }

namespace State

variable (s : State N D u Z M S)
include s

theorem stay {n : ℕ} (hn : n ∈ interval N u) (keep : ¬ Extra N D u Z M n) :
    n ∈ S ↔ ¬ Z n :=
  ⟨fun hs hz => s.omitted n hz hs,fun nz =>
    by_contra fun miss => keep ((s.other n hn miss).resolve_left nz)⟩

theorem available (data : Prescription N D u Z) {n : ℕ} (hn : n ∈ interval N u)
    (off : ¬ short N D u n) (dvd : n ∣ M) : n ∈ S :=
  (s.stay hn fun x => x.lost dvd).mpr fun hz => off (data.omitted n hz)

theorem meets (data : Prescription N D u Z) (n : ℕ) (left : lo N u ≤ n) (right : n+1 ≤ N) :
    n ∈ S ∨ n+1 ∈ S := by
  by_contra! miss
  have h := s.other n (mem_Icc.mpr ⟨left,by omega⟩) miss.1
  have k := s.other (n+1) (mem_Icc.mpr ⟨by omega,right⟩) miss.2
  rcases h with hx | hx <;> rcases k with hy | hy
  · exact (data.cover n (data.omitted n hx) (data.omitted _ hy)).elim
      (fun hn => hn hx) (fun hn => hn hy)
  · exact hy.left hx
  · exact hx.right hy
  · have x := hx.even
    have y := hy.even
    omega

theorem finish (data : Prescription N D u Z) (done : M = D) : Extension N D u Z S := by
  subst M
  refine ⟨s.inside,s.integral,s.meets data,?_,?_,?_⟩
  · intro n hn
    exact s.stay (mem_Icc.mpr ⟨hn.1,hn.2.1⟩) fun x => x.free hn
  · intro n hn endpt
    refine s.stay hn fun x => ?_
    have := x.interior
    omega
  · intro n hn keep
    exact s.stay hn fun x => keep.elim x.lost (fun odd => odd x.even)

end State

end Gap287.G23.LevelClear
end
