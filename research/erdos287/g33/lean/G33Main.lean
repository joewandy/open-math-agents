import G33Bridge
import G33Attain

namespace Gap287.G33
open Finset

set_option exponentiation.threshold 2000 in
/-- The single input at 2X suffices for a safe block and an actual
strictly increasing unit sum ending inside that same block. -/
theorem blockFromSieve {X : ℕ} (big : 2^1000 ≤ X) (input : SieveInput (2*X)) :
    ∃ l r : ℕ, X ≤ l ∧ l ≤ r ∧ r ≤ 2*X ∧ 4*X ≤ 100*(r-l+1) ∧
      (∀ M ∈ Icc l r, Safe M) ∧ ∃ m ∈ Icc l r, Attainable m ∧ Safe m := by
  have hx : 0 < X := lt_of_lt_of_le (by positivity) big
  obtain ⟨l,r,start,ord,stop,size,good⟩ := blockFromPlacement hx (placed input)
  obtain ⟨m,hm,att⟩ := inBlock big start stop size
  exact ⟨l,r,start,ord,stop,size,good,m,hm,att,good m hm⟩

#print axioms blockFromSieve
end Gap287.G33
