import G41Closed

/-! Statements in the list variables and integer endpoints of the problem.
The lower threshold is inclusive. The same two absent sites work for
every unit sum supported in [2,M]. -/
noncomputable section
namespace Gap287.G41.Readout
open Finset
set_option maxHeartbeats 3300000

-- Keep the tower symbolic when exposing its two definitions.
private theorem tower (r : ℕ) :
    Family.threshold r = (2 : ℕ) ^ (2 ^ r : ℕ) := rfl

private theorem index (j r : ℕ) :
    Family.exponent j r = 10000*j*(11*2^r)^2 := rfl

private theorem expand :
    Receipt.cut = (2 : ℕ) ^ (2 ^ (10000*4083*(11*2^4079)^2) : ℕ) :=
  (congrArg Family.threshold (index 4083 4079)).trans (tower _)

theorem ordered {M k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0,by omega⟩)
    (one : (∑ i, 1 / (s i : ℝ)) = 1)
    (last : s ⟨k-1,by omega⟩ = M)
    (big : (2 : ℕ) ^ (2 ^ (10000*4083*(11*2^4079)^2) : ℕ) ≤ M) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j := by
    rw [← expand] at big
    exact (Closed.gap big).2 hk s mono first one last

theorem universal {M : ℕ}
    (big : (2 : ℕ) ^ (2 ^ (10000*4083*(11*2^4079)^2) : ℕ) ≤ M) :
    ∃ z : ℕ, 29970*M < 80001*z ∧ z+1 ≤ M ∧
      ∀ A : Finset ℕ, A ⊆ Icc 2 M → (∑ n ∈ A, 1 / (n : ℝ)) = 1 →
        z ∉ A ∧ z+1 ∉ A := by
    rw [← expand] at big
    exact (Closed.gap big).1

theorem assigned (a : ℕ) (h : 8191 ≤ a) :
    (∃ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s ∧
      1 < s ⟨0,by omega⟩ ∧ (∑ i, 1 / (s i : ℝ)) = 1 ∧
      s ⟨k-1,by omega⟩ = 42*30^(2^(2^a : ℕ) : ℕ)) ∧
      G33.Safe (42*30^(2^(2^a : ℕ) : ℕ)) ∧
      Strip29.Clear (42*30^(2^(2^a : ℕ) : ℕ)) :=
  ⟨Family.ordered _,(Closed.family a h).2⟩

theorem upper :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔
    ∀ A B : ℕ, 2 ≤ A → A ≤ B → (1053741 * 2^16970 / 1000000) < B →
      B < (2 : ℕ) ^ (2 ^ (10000*4083*(11*2^4079)^2) : ℕ) →
      Receipt.Mass A B → ¬ Receipt.Candidate A B := by
    rw [← expand]
    exact Closed.receipt

#print axioms ordered
#print axioms universal
#print axioms assigned
#print axioms upper
end Gap287.G41.Readout
