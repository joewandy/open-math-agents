import Day27Conclusion

/-! Fresh import. Expand the endpoints and the exact-list quantifiers. -/

open Gap287.G23.SLDay27

set_option maxRecDepth 150000
set_option exponentiation.threshold 40000

example : Gap287.Jump.Range 0 (1053741 * 2^16970 / 1000000) := continuous

example : (type_of% @Erdos287.erdos_287) ↔
    ∀ M : ℕ, 1053741 * 2^16970 / 1000000 < M →
      M < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) →
      ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
        StrictMono s → 1 < s ⟨0, by omega⟩ →
        ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
        s ⟨k-1, by omega⟩ = M → 3 ≤ Erdos287.max_gap k s :=
  original_iff

example (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0, by omega⟩)
    (mass : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (gap : Erdos287.max_gap k s < 3) :
    1053741 * 2^16970 / 1000000 < s ⟨k-1, by omega⟩ ∧
      s ⟨k-1, by omega⟩ < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) :=
  location k hk s mono first mass gap

example : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1.H4 ↔
    Gap287.G23.LocalRange.Remaining (1053741 * 2^16970 / 1000000) :=
  h4_iff

example : OMA.R_Erdos287_erdos_287_R1_H2_R3.H3 ↔
    Gap287.G23.LocalRange.Remaining (1053741 * 2^16970 / 1000000) :=
  sloan_iff

#print axioms OMA.solution
#print axioms Gap287.G23.FiniteAll.all_rows
#print axioms Gap287.G23.SLDay27.all_rows
#print axioms Gap287.G23.SLDay27.r16969
#print axioms Gap287.G23.SLDay27.cap11800
#print axioms Gap287.G23.FiniteRoot.small
#print axioms Gap287.G23.Continuous.safe
#print axioms Gap287.G21.upper
#print axioms Gap287.G21.independent_upper
#print axioms Gap287.G23.SLDay27.terminalP
#print axioms Gap287.G23.SLDay27.terminalQ
#print axioms Gap287.G23.SLDay27.floors
#print axioms Gap287.G23.SLDay27.adjacent
#print axioms Gap287.G23.SLDay27.size
#print axioms Gap287.G23.SLDay27.reach
#print axioms Gap287.G23.SLDay27.tail
#print axioms Gap287.G23.SLDay27.growth
#print axioms Gap287.G23.SLDay27.large
#print axioms Gap287.G23.SLDay27.dyadic
#print axioms Gap287.G23.SLDay27.good
#print axioms Gap287.G23.SLDay27.obstruction
#print axioms Gap287.G23.SLDay27.fixed
#print axioms Gap287.G23.SLDay27.independent
#print axioms Gap287.G23.SLDay27.continuous
#print axioms Gap287.G23.SLDay27.lower
#print axioms Gap287.G23.SLDay27.original_iff
#print axioms Gap287.G23.SLDay27.location
#print axioms Gap287.G23.SLDay27.extends_finite
#print axioms Gap287.G23.SLDay27.h4_iff
#print axioms Gap287.G23.SLDay27.sloan_iff
#print axioms Gap287.G23.SLDay27.middle_of_independent
#print axioms Gap287.G23.SLDay27.of_independent
