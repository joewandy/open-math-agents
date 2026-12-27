import Conclusion

/-! Fresh import with visible endpoints and an independent check of the direct statement. -/
open Gap287.G23.Continuous

example : OMA.R_Erdos287_erdos_287_R1_H2_R3.H2 := Gap287.G23.Continuous.finite

set_option maxRecDepth 150000 in
set_option exponentiation.threshold 30000 in
example (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ) (mono : StrictMono s)
    (first : 1 < s ⟨0, by omega⟩) (mass : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (small : s ⟨k-1, by omega⟩ ≤ 4770660693 * (1116544 * 2^13475 / 1000000)) :
    3 ≤ Erdos287.max_gap k s :=
  lower k hk s mono first mass (small.trans endpoints.1)

example : (type_of% @Erdos287.erdos_287) ↔
    ∀ M : ℕ, Gap287.G23.LocalBand.u31 < M →
      M < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) →
      ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
        StrictMono s → 1 < s ⟨0, by omega⟩ →
        ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
        s ⟨k-1, by omega⟩ = M → 3 ≤ Erdos287.max_gap k s :=
  original_iff

#print axioms OMA.solution
#print axioms Gap287.G23.FiniteAll.all_rows
#print axioms Gap287.G23.FiniteEnd.final
#print axioms Gap287.G23.LocalBand.step31
#print axioms Gap287.G21.upper
#print axioms Gap287.G21.independent_upper
#print axioms Gap287.G23.Continuous.endpoints
#print axioms Gap287.G23.Continuous.h4_iff
#print axioms Gap287.G23.Continuous.sloan_iff
#print axioms Gap287.G23.Continuous.middle_of_independent
#print axioms Gap287.G23.Continuous.dyadic
#print axioms Gap287.G23.Continuous.finite
#print axioms Gap287.G23.Continuous.fixed
#print axioms Gap287.G23.Continuous.independent
#print axioms Gap287.G23.Continuous.continuous
#print axioms Gap287.G23.Continuous.lower
#print axioms Gap287.G23.Continuous.original_iff
#print axioms Gap287.G23.Continuous.of_independent
#print axioms Gap287.G23.Continuous.location
