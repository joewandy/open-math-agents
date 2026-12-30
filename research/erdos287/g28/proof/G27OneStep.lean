import G27Carry

namespace Gap287.G27

open Finset

/-- Clear a specified prime power with at most one new term, strictly below M.
When a term is required its p-adic exponent is exactly i. -/
theorem forceStep {p i M : ℕ} {r : ℚ} (hp : p.Prime) (hi : 0 < i)
    (hM : p ^ (i + 1) < M) (den : ¬ p ^ (i + 1) ∣ r.den) :
    ∃ C : Finset ℕ,
      (∀ n ∈ C, 2 ≤ n ∧ n < M ∧ p ^ i ∣ n ∧ ¬ p ^ (i + 1) ∣ n) ∧
      ¬ p ^ i ∣ (r + ∑ n ∈ C, 1 / (n : ℚ)).den := by
  by_cases hd : p ^ i ∣ r.den
  · have hval : r.den.factorization p = i := by
      rw [hp.pow_dvd_iff_le_factorization r.den_ne_zero] at hd den
      omega
    have hpi := dvd_pow_self p hi.ne'
    obtain ⟨h, hh, hlt, hclear⟩ := cancelLeadingPower hp (hpi.trans hd)
    rw [hval] at hclear
    refine ⟨{h * p ^ i}, ?_, by simpa using hclear⟩
    intro n hn
    obtain rfl := mem_singleton.mp hn
    have hpos : 0 < p ^ i := pow_pos hp.pos _
    refine ⟨?_, ?_, dvd_mul_left _ _, ?_⟩
    · exact (hp.two_le.trans (Nat.le_of_dvd hpos hpi)).trans
        (Nat.le_mul_of_pos_left _ hh)
    · rw [pow_succ'] at hM
      exact (Nat.mul_le_mul_right _ hlt.le).trans_lt hM
    · rw [pow_succ, mul_comm h]
      exact fun hdiv => Nat.not_dvd_of_pos_of_lt hh hlt ((Nat.mul_dvd_mul_iff_left hpos).mp hdiv)
  · exact ⟨∅, by simp, by simpa using hd⟩

#print axioms forceStep

end Gap287.G27
