import Day27Conclusion
import First
import Series

/-!
Join G24 directly to the authenticated G23 and G21 statements. The
classical conjecture is used by type only. The statements with independent
prime choices are reduced separately.
-/

namespace Gap287.G24
open G23

def U : ℕ := target 23

def Middle : Prop :=
  ∀ M : ℕ, U < M → M < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) → Jump.SafeAt M

set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

theorem endpoints : U = 5^24 * 2^16945 ∧
    2^17000 < U ∧ U < 2^17001 ∧
    10^5117 < U ∧ U < 10^5118 ∧
    1600000000 * SLDay27.X < U ∧ U < 1700000000 * SLDay27.X := by decide +kernel

theorem extension : LocalRange.Range SLDay27.X U :=
  LocalRange.Range.join first series (Nat.le_succ _)

theorem fixed : LocalRange.Range 38 U :=
  LocalRange.Range.join SLDay27.fixed extension (Nat.le_succ _)

theorem independent {A M : ℕ} (lo : 38 ≤ M) (hi : M ≤ U)
    (first : 2 ≤ A) (mass : 1 ≤ ∑ n ∈ Finset.Icc A M, 1 / (n : ℝ)) :
    LocalRange.Independent A M :=
  fixed.independent lo hi first mass

theorem continuous : Jump.Range 0 U :=
  Jump.Range.join (c := 38) FiniteRoot.small (fun _ lo hi =>
    Continuous.safe (fun _ first _ mass => independent lo hi first mass)) (by decide)

theorem lower :
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ ≤ U →
      3 ≤ Erdos287.max_gap k s :=
  fun k hk s mono first mass hi =>
    continuous _ (Nat.zero_le _) hi k hk s mono first mass rfl

theorem original_iff : (type_of% @Erdos287.erdos_287) ↔ Middle := by
  constructor
  · intro h _ _ _ k hk s mono first mass _
    exact h k hk s mono first mass
  · intro h k hk s mono first mass
    let M := s ⟨k-1, by omega⟩
    rcases le_or_gt M U with low | lo
    · exact lower k hk s mono first mass low
    rcases lt_or_ge M (2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10))) with hi | top
    · exact h M lo hi k hk s mono first mass rfl
    exact G21.upper k hk s mono first mass top

theorem location (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0, by omega⟩)
    (mass : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (gap : Erdos287.max_gap k s < 3) :
    U < s ⟨k-1, by omega⟩ ∧ s ⟨k-1, by omega⟩ < (2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10))) :=
  ⟨lt_of_not_ge (fun h => gap.not_ge (lower k hk s mono first mass h)),
   lt_of_not_ge (fun h => gap.not_ge (G21.upper k hk s mono first mass h))⟩

theorem h4_iff :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1.H4 ↔ LocalRange.Remaining U :=
  LocalRange.h4_iff (by decide +kernel)
    (fun _ lo hi => fixed _ (SLDay27.extends_finite.1.trans lo) hi)

theorem sloan_iff :
    OMA.R_Erdos287_erdos_287_R1_H2_R3.H3 ↔ LocalRange.Remaining U := by
  constructor
  · intro h A M f le lo _ mass
    exact h A M f le (LocalRange.above.mp ((by decide +kernel : LocalRange.endpoint ≤ U).trans_lt lo)) mass
  · intro h
    exact G21.sloan_of_middle (h4_iff.mpr h)

theorem middle_of_independent (h : LocalRange.Remaining U) : Middle :=
  fun M lo hi => Continuous.safe (fun A f le mass => h A M f le lo hi mass)

#print axioms endpoints
#print axioms extension
#print axioms fixed
#print axioms independent
#print axioms continuous
#print axioms lower
#print axioms original_iff
#print axioms location
#print axioms h4_iff
#print axioms sloan_iff
#print axioms middle_of_independent
end Gap287.G24
