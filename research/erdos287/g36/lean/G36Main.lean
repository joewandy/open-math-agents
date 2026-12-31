import G36Bridge

namespace Gap287.G36

/-- Every allowed start below the pointwise guarantee at this maximum. -/
theorem earlyFromSieve {M k : ℕ} (sample : SieveInput M) (hk : 2 ≤ k)
    (s : Fin k → ℕ) (mono : StrictMono s) (first : 1 < s ⟨0,by omega⟩)
    (one : (∑ i, 1 / (s i : ℝ)) = 1) (last : s ⟨k-1,by omega⟩ = M)
    (start : 1000*s ⟨0,by omega⟩ ≤ 139*M) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j :=
  earlyGap hk s mono first one last (pairFromSieve sample) start

/-- The same fixed arithmetic maximum occurs, and every list there has a gap.
    The arithmetic sample, with its three signed moment inequalities, is an input. -/
theorem familyFromSieve {r : ℕ} (hr : 0 < r) (sample : SieveInput (22*485432477^r)) :
    (∃ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s ∧
      1 < s ⟨0,by omega⟩ ∧ (∑ i, 1 / (s i : ℝ)) = 1 ∧ s ⟨k-1,by omega⟩ = 22*485432477^r) ∧
    (∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s →
      1 < s ⟨0,by omega⟩ → (∑ i, 1 / (s i : ℝ)) = 1 → s ⟨k-1,by omega⟩ = 22*485432477^r →
      ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j) :=
  familyFromPair hr (pairFromSieve sample)

#print axioms earlyFromSieve
#print axioms familyFromSieve
end Gap287.G36
