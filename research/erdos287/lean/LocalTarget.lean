import LocalRange
import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3_H3_R1

/-!
Check the exact boundaries and quantifiers against the existing reduction
files. This optional interface is separate from the local arithmetic proof.
-/

section
namespace Gap287.G23.LocalRange

/-- The last maximum in the nested finite hypothesis. -/
def endpoint : ℕ := 1116544*2^13475/1000000

theorem at_most {M : ℕ} :
    M ≤ endpoint ↔ 1000000*M ≤ 1116544*2^13475 := by
  unfold endpoint
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 1000000), Nat.mul_comm M]

theorem above {M : ℕ} :
    endpoint < M ↔ 1116544*2^13475 < 1000000*M := by
  rw [← not_le, ← not_le, at_most]

theorem finite_iff :
    OMA.R_Erdos287_erdos_287_R1_H2_R3.H2 ↔ Range 38 endpoint :=
  ⟨fun h M lo hi => h M lo (at_most.mp hi),
    fun h M lo hi => h M lo (at_most.mpr hi)⟩

/-- The independent-choice condition strictly above U and strictly below
the original G21 threshold. -/
def Remaining (U : ℕ) : Prop :=
  ∀ A M : ℕ, 2 ≤ A → A ≤ M → U < M →
    M < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) →
    1 ≤ (∑ n ∈ Finset.Icc A M, 1 / (n : ℝ)) → Independent A M

/-- A covered band starting at the first maximum beyond the finite endpoint
can be removed from H4. The uncovered maxima remain hypotheses. -/
theorem h4_iff {U : ℕ} (extends_to : endpoint ≤ U)
    (band : Range (endpoint+1) U) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1.H4 ↔ Remaining U := by
  constructor
  · intro h A M left le lo hi mass
    exact h A M left le (above.mp (extends_to.trans_lt lo)) hi mass
  · intro h A M left le lo hi mass
    rcases le_or_gt M U with covered | rest
    · exact band.independent (Nat.add_one_le_iff.mpr ((above (M := M)).mpr lo)) covered left mass
    · exact h A M left le rest hi mass

#print axioms at_most
#print axioms above
#print axioms finite_iff
#print axioms h4_iff
end Gap287.G23.LocalRange
end
