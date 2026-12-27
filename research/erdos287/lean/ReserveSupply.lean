import ReserveFamily
import ReserveLabels

/-! Exact construction on the specified scale. -/

namespace Gap287.G23.Reserve
open Finset

theorem supply {N : ℕ} {u : ℝ} (s : Five.Scale (Real.log N) u) :
    ∃ A J, Supply N u A J := by
  obtain ⟨S,size,sites,rows⟩ := (log_numbers s).common
  refine ⟨S,labels (Real.log N),fun j hj => (label_spec s hj).1,
    label_product s,size,?_,fun n hn => (sites n hn).clear,?_⟩
  · intro n hn
    have h := sites n hn
    exact ⟨h.even,h.dvd,h.lo,h.hi⟩
  intro p hp
  obtain ⟨D,count,hit⟩ := rows p hp
  refine ⟨D,count,fun d hd => ?_⟩
  obtain ⟨dv,lo,all⟩ := hit d hd
  exact ⟨dv,lo,fun j hj => all j (label_spec s hj)⟩

#print axioms supply
end Gap287.G23.Reserve
