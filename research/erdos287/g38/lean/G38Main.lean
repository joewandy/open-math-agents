import G38Defect
import G38Lengths
import G38Top

namespace Gap287.G38

/-- Every allowed start below the pointwise guarantee at this maximum. -/
theorem earlyFromSieve {M k R B : ℕ} (sample : SieveInput M R B) (hk : 2 ≤ k)
    (s : Fin k → ℕ) (mono : StrictMono s) (first : 1 < s ⟨0,by omega⟩)
    (one : (∑ i, 1 / (s i : ℝ)) = 1) (last : s ⟨k-1,by omega⟩ = M)
    (start : 1000*s ⟨0,by omega⟩ ≤ 332*M) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j :=
  earlyGap hk s mono first one last (pairFromSieve sample) start

/-- The same fixed arithmetic maximum occurs, and every list there has a gap.
    The arithmetic sample, with the indicated moment inequalities, is an input. -/
theorem familyFromSieve {r R B : ℕ} (hr : 0 < r) (sample : SieveInput (10*3181^r) R B) :
    (∃ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s ∧
      1 < s ⟨0,by omega⟩ ∧ (∑ i, 1 / (s i : ℝ)) = 1 ∧ s ⟨k-1,by omega⟩ = 10*3181^r) ∧
    (∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s →
      1 < s ⟨0,by omega⟩ → (∑ i, 1 / (s i : ℝ)) = 1 → s ⟨k-1,by omega⟩ = 10*3181^r →
      ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j) :=
  familyFromPair hr (pairFromSieve sample)

#print axioms earlyFromSieve
#print axioms familyFromSieve
end Gap287.G38
