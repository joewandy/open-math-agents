import Assemble
import AllBands

/-! Complete certified lower range and exact remaining statements for Erdős 287. -/

namespace Gap287.G23.Continuous

/-- All complete dyadic intervals following the prefix. -/
theorem dyadic : OMA.R_Erdos287_erdos_287_R1_H2_R3_H2_R1.H2 :=
  FiniteBand.pred_lower FiniteAll.all_rows

/-- The finite branch of Sloan's reduction, including its last partial interval. -/
theorem finite : OMA.R_Erdos287_erdos_287_R1_H2_R3.H2 :=
  assemble FiniteAll.all_rows

/-- A fixed obstruction for every maximum in the extended range starting at 38. -/
theorem fixed : LocalRange.Range 38 U := extend finite

theorem independent {A M : ℕ} (lo : 38 ≤ M) (hi : M ≤ U)
    (first : 2 ≤ A) (mass : 1 ≤ ∑ n ∈ Finset.Icc A M, 1 / (n : ℝ)) :
    LocalRange.Independent A M :=
  fixed.independent lo hi first mass

/-- The full lower interval, including small maxima where no pair was requested. -/
theorem continuous : Jump.Range 0 U := through finite

/-- The original statement for all maximum denominators at most U. -/
theorem lower :
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ ≤ U →
      3 ≤ Erdos287.max_gap k s :=
  fun k hk s mono first mass hi =>
    continuous _ (Nat.zero_le _) hi k hk s mono first mass rfl

theorem original_iff : (type_of% @Erdos287.erdos_287) ↔ Middle :=
  reduce continuous

theorem of_independent (h : LocalRange.Remaining U) : type_of% @Erdos287.erdos_287 :=
  original_iff.mpr (middle_of_independent h)

/-- Any genuine counterexample must lie strictly between the two cutoffs. -/
theorem location (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0, by omega⟩)
    (mass : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (gap : Erdos287.max_gap k s < 3) :
    U < s ⟨k-1, by omega⟩ ∧ s ⟨k-1, by omega⟩ < (2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10))) :=
  ⟨lt_of_not_ge (fun h => gap.not_ge (lower k hk s mono first mass h)),
   lt_of_not_ge (fun h => gap.not_ge (G21.upper k hk s mono first mass h))⟩

#print axioms dyadic
#print axioms finite
#print axioms fixed
#print axioms independent
#print axioms continuous
#print axioms lower
#print axioms original_iff
#print axioms of_independent
#print axioms location
end Gap287.G23.Continuous
