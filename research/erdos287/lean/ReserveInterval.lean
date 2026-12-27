import Progression
import ReserveLocal

/-! Two consecutive members of a progression guarantee a unit at p. -/

namespace Gap287.G23.Reserve
open Finset

variable {p M a z : ℕ} {X : ℝ}

theorem next_unit (hp : p.Prime) (mp : 0 < M) (cp : p.Coprime M)
    (small : a < M) (xp : 0 ≤ X) :
    ∃ t : ℕ, X < t ∧ (t:ℝ) ≤ X + 2*M ∧ t ≡ a [MOD M] ∧ p.Coprime t := by
  obtain ⟨c,lo,hi,res⟩ := Signs.next_parameter mp small ⌊X⌋₊
  have low : X < c := (Nat.floor_lt xp).mp lo
  have high : (c:ℝ) ≤ X + M := by
    have le := Nat.cast_le (α := ℝ) |>.mpr hi
    rw [Nat.cast_add] at le
    exact le.trans (add_le_add_left (Nat.floor_le xp) _)
  by_cases bad : p ∣ c
  · have good : ¬p ∣ c+M := by
      intro dv
      exact hp.coprime_iff_not_dvd.mp cp ((Nat.dvd_add_right bad).mp dv)
    refine ⟨c+M,?_,?_,?_,hp.coprime_iff_not_dvd.mpr good⟩
    · rw [Nat.cast_add]
      linarith only [low,Nat.cast_nonneg (α := ℝ) M]
    · rw [Nat.cast_add]
      linarith only [high]
    simpa using res
  exact ⟨c,low,by linarith only [high,Nat.cast_nonneg (α := ℝ) M],res,
    hp.coprime_iff_not_dvd.mpr bad⟩

theorem windows (hp : p.Prime) (mp : 1 < M) (cp : p.Coprime M)
    (xp : 0 ≤ X) (m : ℕ) :
    ∃ C : Finset ℕ, #C = m ∧ ∀ c ∈ C,
      X < c ∧ (c:ℝ) ≤ X + 2*M*m ∧ c.Coprime M ∧ p.Coprime c := by
  have pick (i : ℕ) := next_unit hp (Nat.zero_lt_of_lt mp) cp mp
    (show 0 ≤ X + 2*(M:ℝ)*i by positivity)
  choose f low high res unit using pick
  have before (i j : ℕ) (lt : i < j) : f i < f j := by
    have gap : (i:ℝ)+1 ≤ j := by exact_mod_cast lt
    have le := mul_le_mul_of_nonneg_left gap (by positivity : (0:ℝ) ≤ 2*M)
    exact Nat.cast_lt (α := ℝ) |>.mp (by linarith only [high i,low j,le])
  refine ⟨(range m).image f,?_,?_⟩
  · rw [card_image_of_injective _ (show StrictMono f from fun _ _ h => before _ _ h).injective,
      card_range]
  intro c hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  have gap : (i:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hi
  have le := mul_le_mul_of_nonneg_left gap (by positivity : (0:ℝ) ≤ 2*M)
  have hit : f i * 1 ≡ 1 [MOD M] := by rw [mul_one]; exact res i
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (low i),
    by linarith only [high i,le],Nat.coprime_of_mul_modEq_one 1 hit,unit i⟩

#print axioms next_unit
#print axioms windows
end Gap287.G23.Reserve
