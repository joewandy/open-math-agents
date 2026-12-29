import Resolution

/-! Fresh import. Expand the endpoints and the exact-list quantifiers. -/

open Gap287.G24

set_option maxRecDepth 150000
set_option exponentiation.threshold 40000

example : Gap287.Jump.Range 0 (5^24 * 2^16945) := continuous

example : (type_of% @Erdos287.erdos_287) ↔
    ∀ M : ℕ, 5^24 * 2^16945 < M →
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
    5^24 * 2^16945 < s ⟨k-1, by omega⟩ ∧
      s ⟨k-1, by omega⟩ < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) :=
  location k hk s mono first mass gap

example : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1.H4 ↔
    Gap287.G23.LocalRange.Remaining (5^24 * 2^16945) :=
  h4_iff

example : OMA.R_Erdos287_erdos_287_R1_H2_R3.H3 ↔
    Gap287.G23.LocalRange.Remaining (5^24 * 2^16945) :=
  sloan_iff

example : Gap287.G23.LocalRange.Range (1053741 * 2^16970 / 1000000)
    (5^24 * 2^16945) := extension

example : ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ ≤ 5^24 * 2^16945 →
      3 ≤ Erdos287.max_gap k s := lower

#print axioms Gap287.G24.half
#print axioms Gap287.G24.cross
#print axioms Gap287.G24.split_product
#print axioms Gap287.G24.eliminate
#print axioms Gap287.G24.whole_sum
#print axioms Gap287.G24.only_zero
#print axioms Gap287.G24.omitted
#print axioms Gap287.G24.reducePower
#print axioms Gap287.G24.orderDivisor
#print axioms Gap287.G24.checkedPrime
#print axioms Gap287.G24.blocked
#print axioms Gap287.G24.pair
#print axioms Gap287.G24.step
#print axioms Gap287.G24.d0cap
#print axioms Gap287.G24.e0cap
#print axioms Gap287.G24.c0sum
#print axioms Gap287.G24.firstLeft
#print axioms Gap287.G24.firstRight
#print axioms Gap287.G24.first
#print axioms Gap287.G24.step0
#print axioms Gap287.G24.step1
#print axioms Gap287.G24.step2
#print axioms Gap287.G24.step3
#print axioms Gap287.G24.step4
#print axioms Gap287.G24.step5
#print axioms Gap287.G24.step6
#print axioms Gap287.G24.step7
#print axioms Gap287.G24.step8
#print axioms Gap287.G24.step9
#print axioms Gap287.G24.step10
#print axioms Gap287.G24.step11
#print axioms Gap287.G24.step12
#print axioms Gap287.G24.step13
#print axioms Gap287.G24.step14
#print axioms Gap287.G24.step15
#print axioms Gap287.G24.step16
#print axioms Gap287.G24.step17
#print axioms Gap287.G24.step18
#print axioms Gap287.G24.step19
#print axioms Gap287.G24.step20
#print axioms Gap287.G24.step21
#print axioms Gap287.G24.step22
#print axioms Gap287.G24.series
#print axioms Gap287.G24.endpoints
#print axioms Gap287.G24.extension
#print axioms Gap287.G24.fixed
#print axioms Gap287.G24.independent
#print axioms Gap287.G24.continuous
#print axioms Gap287.G24.lower
#print axioms Gap287.G24.original_iff
#print axioms Gap287.G24.location
#print axioms Gap287.G24.h4_iff
#print axioms Gap287.G24.sloan_iff
#print axioms Gap287.G24.middle_of_independent
#print axioms Gap287.G23.SLDay27.continuous
#print axioms Gap287.G23.SLDay27.fixed
#print axioms Gap287.G23.SLDay27.terminalP
#print axioms Gap287.G23.SLDay27.terminalQ
#print axioms Gap287.G23.LocalPower.top_of_subsets
#print axioms Gap287.Jump.proves_prime
