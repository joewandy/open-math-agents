import RowPrimality

/- Adapted from Vasil Zakiev's JoinWindows.lean, version 1.9.0.
Retain a common pair of adjacent sites, both primality witnesses and
the two numerical bounds, independently of the subsequent use. -/
namespace LocalGap287

def Window (A B : ℕ) : Prop :=
  ∀ M : ℕ, A < M → M ≤ B → ∃ q r : ℕ,
    137 < q ∧ 0 < r ∧ q.Prime ∧ (2*q^r+1).Prime ∧
    2*q^r < M ∧ M ≤ 27182818283*q^r/5000000000

theorem Window.join {A B C : ℕ} (u : Window A B) (v : Window B C) : Window A C := by
  intro M lo hi
  rcases le_or_gt M B with h | h
  · exact u M lo h
  exact v M h hi

structure Row where
  q : ℕ
  r : ℕ
  a : ℕ
  f : Factors

def covers (A B : ℕ) : List Row → Bool
  | [] => decide (B ≤ A)
  | w :: tail =>
    decide (137 < w.q ∧ 0 < w.r ∧ 2 * w.q ^ w.r ≤ A ∧
            Root w.q w.a w.f ∧ tests w.q w.a w.f = true ∧ largeCheck w.q w.r = true) &&
      covers (27182818283 * w.q ^ w.r / 5000000000) B tail

theorem covers_sound {A B : ℕ} (rows : List Row)
    (hc : covers A B rows = true) : Window A B := by
  induction rows generalizing A with
  | nil =>
    rw [covers, decide_eq_true_eq] at hc
    intro M h₁ h₂
    exact (h₁.not_ge (h₂.trans hc)).elim
  | cons w tail ih =>
    rw [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hqbig, hr, hjoin, hroot, ht, hpow⟩, htail⟩ := hc
    have hq := smallCheck_prime hroot ht
    have hP := largeCheck_prime hq hqbig hroot.2.1 hr hpow
    refine Window.join ?_ (ih htail)
    intro M h₁ h₂
    exact ⟨w.q, w.r, hqbig, hr, hq, hP, hjoin.trans_lt h₁, h₂⟩

#print axioms Window.join
#print axioms covers_sound
end LocalGap287
