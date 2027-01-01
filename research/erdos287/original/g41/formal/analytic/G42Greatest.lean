import G41ExactCover
import G41ClosedReadout
import G41H2Positions

/-! The upper-bound premise of the G42 growth argument, discharged
using G41. Choose an actual integral list with greatest maximum and
then least first term. No growth theorem is assumed or asserted. -/
namespace Gap287.G42
open Finset G41 G41.Exact G41.Receipt
set_option maxHeartbeats 2800000

def Extremal (A M : ℕ) (S : Finset ℕ) : Prop :=
  Cover A M S ∧ Strip29.Candidate A M S ∧ M < cut ∧
  (∀ B T D, Cover B T D → T ≤ M) ∧
  (∀ B D, Cover B M D → A ≤ B)

theorem greatest {N : ℕ} (bad : ¬ G33.Safe N) :
    ∃ M, N ≤ M ∧ ∃ A S, Extremal A M S := by
  classical
  have bound (B : ℕ) (h : ¬ G33.Safe B) : B < cut := by
    exact lt_of_not_ge fun high => h (Closed.gap high).2
  let U := (range cut).filter (fun B => ¬ G33.Safe B)
  have u : U.Nonempty := ⟨N,mem_filter.mpr ⟨mem_range.mpr (bound N bad),bad⟩⟩
  let M := U.max' u
  have l : N ≤ M := le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (bound N bad),bad⟩)
  have high : ¬ G33.Safe M := (mem_filter.mp (U.max'_mem u)).2
  obtain ⟨a,D,c⟩ := exists_cover high
  let V := (Icc 2 M).filter (fun b => ∃ S, Cover b M S)
  have left {b S} (v : Cover b M S) : b ∈ V :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨v.first,(mem_Icc.mp (v.sub v.left)).2⟩,S,v⟩
  have v : V.Nonempty := ⟨a,left c⟩
  obtain ⟨S,r⟩ := (mem_filter.mp (V.min'_mem v)).2
  refine ⟨M,l,_,S,r,r.candidate,bound M high,?_,fun B _ h => min'_le V B (left h)⟩
  intro B T D w
  exact le_max' U T (mem_filter.mpr ⟨mem_range.mpr (bound T w.fails),w.fails⟩)

theorem assigned (bad : ¬ G33.Safe (Family.maximum 434)) :
    ∃ M, Family.maximum 434 ≤ M ∧ Z < M ∧ ∃ A S, Extremal A M S := by
  obtain ⟨M,l,w⟩ := greatest bad
  exact ⟨M,l,beforeCut.1.trans_le l,w⟩

/-- For an extremal cover either a larger maximum or a smaller start
at the same maximum would suffice. Both conclusions require a fresh
exact cover with its own two endpoints. -/
theorem advance {N : ℕ}
    (grow : ∀ M, N ≤ M → M < cut → ∀ A S, Cover A M S → Strip29.Candidate A M S →
      ∃ B T D, Cover B T D ∧ (M < T ∨ (T = M ∧ B < A))) :
    ∀ M, N ≤ M → G33.Safe M := by
  intro n lo
  by_contra bad
  obtain ⟨M,l,A,S,c,h,u,last,first⟩ := greatest bad
  obtain ⟨B,T,D,d,g⟩ := grow M (lo.trans l) u A S c h
  rcases g with a|⟨rfl,b⟩
  · exact a.not_ge (last B T D d)
  exact b.not_ge (first B D d)

#print axioms greatest
#print axioms assigned
#print axioms advance
end Gap287.G42
