import Triple

/-!
Three successive contacts beyond the continuous range.
The gap conclusion is independent of all endpoint factorizations.
-/
namespace Gap287.G24.Contact
open G23 Finset

set_option exponentiation.threshold 80000
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def v₄ := 1 + (v₃-1)/11187*11186

theorem prime₄ : v₄.Prime := FinitePower.prime (e := 17000) (a := 113) (by decide +kernel)

theorem genuine : 5^24*2^16945 < lower ∧ lower < upper ∧ upper ≤ 2^34000 ∧
    v₁ < v₂ ∧ v₂ < v₄ ∧ v₄ < v₃ ∧
    (∀ p ∈ ({v₁,v₂,v₃,v₄} : Finset ℕ), 12190*p ≤ lower ∧ upper < 12244*p) := by
  simp only [mem_insert,mem_singleton]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro p h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem interval : LocalRange.Range lower upper := by
  intro M lo hi
  obtain ⟨a,b,_⟩ := sizes lo hi
  exact chain a b (.inl rfl) prime₁ prime₂ prime₃ prime₄
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fits lo hi (by decide +kernel)) (fits lo hi (by decide +kernel))
    (fits lo hi (by decide +kernel)) (fits lo hi (by decide +kernel))
    (inStrip (a := 6171) (b := 6170) lo hi (by decide +kernel))
    (inStrip (a := 10621) (b := 10620) lo hi (by decide +kernel))
    (inStrip (a := 11186) (b := 11187) lo hi (by decide +kernel))

theorem independent {M A : ℕ} (lo : lower ≤ M) (hi : M ≤ upper) (first : 2 ≤ A)
    (total : 1 ≤ ∑ n ∈ Icc A M, 1 / (n : ℝ)) : LocalRange.Independent A M :=
  (interval M lo hi).independent first total

#print axioms prime₄
#print axioms genuine
#print axioms interval
#print axioms independent
end Gap287.G24.Contact
