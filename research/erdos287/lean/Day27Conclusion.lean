import Conclusion
import Day27Rows
import Day27End

/-!
A continuous lower interval for the original Erdős 287 statement.
Use the old prefix and full dyadic bands, then the additional Sloan
bands and final partial interval. Keep the G21 upper bound unchanged.
-/

namespace Gap287.G23.SLDay27

/-- The only maxima left for the original question. -/
def Middle : Prop :=
  ∀ M : ℕ, X < M → M < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) → Jump.SafeAt M

set_option maxRecDepth 150000 in
set_option exponentiation.threshold 40000 in
/-- Quantify the increase over the previous continuous proof. -/
theorem growth : 2^3462 * Continuous.U < X ∧ X < 2^3463 * Continuous.U := by
  refine ⟨(Nat.mul_le_mul_left (2^3462) Continuous.endpoints.2.le).trans_lt ?_,
    lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (2^3463) Continuous.endpoints.1)⟩ <;>
    decide +kernel

set_option maxRecDepth 150000 in
set_option exponentiation.threshold 40000 in
/-- A convenient numerical bound when working with natural logarithms. -/
theorem large {M : ℕ} (h : X < M) : 11762.7 < Real.log M := by
  have cmp : (2 : ℝ)^16970 ≤ M := by
    exact_mod_cast reach.1.trans h.le
  have bound := Real.log_le_log (by positivity : (0 : ℝ) < 2^16970) cmp
  rw [Real.log_pow] at bound
  norm_num at bound
  linarith only [bound, Real.log_two_gt_d9]

theorem dyadic : FiniteBand.Band 2202 16970 :=
  FiniteBand.join FiniteAll.all_rows all_rows

set_option maxRecDepth 150000 in
set_option exponentiation.threshold 40000 in
/-- No overlap estimate is needed at either integer boundary. -/
theorem good {M : ℕ} (lo : 38 ≤ M) (hi : M ≤ X) : FiniteBand.Good M := by
  rcases le_or_gt M (2^2202 - 1) with small | rest
  · exact OMA.solution M lo small
  rcases lt_or_ge M (2^16970) with below | final
  · exact FiniteBand.pred_lower dyadic M rest below
  · exact tail final hi

open OMA.R_Erdos287_erdos_287_R1_H2_R3_H2_R1 in
theorem obstruction {M : ℕ} (h : FiniteBand.Good M) : LocalRange.Fixed M := by
  obtain ⟨x, adjacentBound, ratio, row⟩ := h
  refine ⟨x, adjacentBound, harmonic (by omega) (by omega) (by omega), ?_⟩
  intro y hy
  obtain ⟨p, K, D, hp, hd, hb, hD, hc, hs⟩ := row y hy
  exact scale hp hd hb hc (no_subset hD hc hs)

theorem fixed : LocalRange.Range 38 X :=
  fun _ lo hi => obstruction (good lo hi)

theorem independent {A M : ℕ} (lo : 38 ≤ M) (hi : M ≤ X)
    (first : 2 ≤ A) (mass : 1 ≤ ∑ n ∈ Finset.Icc A M, 1 / (n : ℝ)) :
    LocalRange.Independent A M :=
  fixed.independent lo hi first mass

/-- From 38 on, the same list supplies a legal choice for every prime. -/
theorem continuous : Jump.Range 0 X :=
  Jump.Range.join (c := 38) FiniteRoot.small (fun _ lo hi =>
    Continuous.safe (fun _ first _ mass => independent lo hi first mass)) (by decide)

theorem lower :
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ ≤ X →
      3 ≤ Erdos287.max_gap k s :=
  fun k hk s mono first mass hi =>
    continuous _ (Nat.zero_le _) hi k hk s mono first mass rfl

/-- Use only the type of the original conjecture on the left. -/
theorem original_iff : (type_of% @Erdos287.erdos_287) ↔ Middle := by
  constructor
  · intro h _ _ _ k hk s mono first mass _
    exact h k hk s mono first mass
  · intro h k hk s mono first mass
    let M := s ⟨k-1, by omega⟩
    rcases le_or_gt M X with low | lo
    · exact lower k hk s mono first mass low
    rcases lt_or_ge M (2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10))) with hi | top
    · exact h M lo hi k hk s mono first mass rfl
    exact G21.upper k hk s mono first mass top

/-- A counterexample lies strictly above X and strictly below the G21 cutoff. -/
theorem location (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0, by omega⟩)
    (mass : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (gap : Erdos287.max_gap k s < 3) :
    X < s ⟨k-1, by omega⟩ ∧ s ⟨k-1, by omega⟩ < (2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10))) :=
  ⟨lt_of_not_ge (fun h => gap.not_ge (lower k hk s mono first mass h)),
   lt_of_not_ge (fun h => gap.not_ge (G21.upper k hk s mono first mass h))⟩

set_option maxRecDepth 150000 in
set_option exponentiation.threshold 40000 in
theorem extends_finite : 38 ≤ LocalRange.endpoint + 1 ∧ LocalRange.endpoint ≤ X := by
  decide +kernel

/-- The stronger independent-row question has the same new open interval. -/
theorem h4_iff :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1.H4 ↔ LocalRange.Remaining X :=
  LocalRange.h4_iff extends_finite.2
    (fun _ lo hi => fixed _ (extends_finite.1.trans lo) hi)

theorem sloan_iff :
    OMA.R_Erdos287_erdos_287_R1_H2_R3.H3 ↔ LocalRange.Remaining X := by
  constructor
  · intro h A M first le lo _ mass
    exact h A M first le (LocalRange.above.mp (extends_finite.2.trans_lt lo)) mass
  · intro h
    exact G21.sloan_of_middle (h4_iff.mpr h)

theorem middle_of_independent (h : LocalRange.Remaining X) : Middle :=
  fun M lo hi => Continuous.safe (fun A first le mass => h A M first le lo hi mass)

theorem of_independent (h : LocalRange.Remaining X) : type_of% @Erdos287.erdos_287 :=
  original_iff.mpr (middle_of_independent h)

#print axioms growth
#print axioms large
#print axioms dyadic
#print axioms good
#print axioms obstruction
#print axioms fixed
#print axioms independent
#print axioms continuous
#print axioms lower
#print axioms original_iff
#print axioms location
#print axioms extends_finite
#print axioms h4_iff
#print axioms sloan_iff
#print axioms middle_of_independent
#print axioms of_independent
end Gap287.G23.SLDay27
