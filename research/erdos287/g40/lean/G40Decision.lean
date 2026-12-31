import G40Lower
import G40Support

open Finset
namespace Gap287.G40
set_option maxHeartbeats 2000000

/-- Only an ordinary hole set, internal contact orientation and supported
    exponent are guessed here. Missing ordinary endpoints or edges produce
    a demand outside T and are rejected. -/
def Accept (m N P B : ℕ) (T S : Finset ℕ) (ε : ℝ) : Prop :=
  let J := ordinary m N T
  ∃ O ⊆ J, O.card ≤ ⌊ε * N⌋₊ ∧ grid P (J \ O) ∧
    ∃ E ⊆ contacts m N T,
      let D := demands m N T (J \ O) E
      D ⊆ T ∧ ∃ b ∈ support B T D S.toList,
        ((b : ℝ) = B * (1 - mass (J \ O)) ∨ B * (1 + ε - mass J) ≤ (b : ℝ))

variable {m N P B b : ℕ} {T S Y : Finset ℕ} {L ε : ℝ}

theorem threshold (hb : 0 < B) (sum : (B : ℝ) * mass Y = b) (x y : ℝ) :
    (x + mass Y = 1 ∨ 1 + ε ≤ y + mass Y) ↔
      ((b : ℝ) = B * (1 - x) ∨ B * (1 + ε - y) ≤ (b : ℝ)) := by
  have hp : (0 : ℝ) < B := by exact_mod_cast hb
  rw [← sum, mul_right_inj' hp.ne', mul_le_mul_iff_right₀ hp]
  exact or_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith)

/-- Boolean support and contact elimination are exact without the analytic inputs. -/
theorem elimination (r : Rows m N P B T S) (hm : 0 < m) (hb : 0 < B) :
    (∃ Y ⊆ T, Sparse m N P B T S Y ε) ↔ Accept m N P B T S ε := by
  constructor
  · rintro ⟨Z,hz,O,ho,small,g,ok,w,branch⟩
    obtain ⟨E,he,hd⟩ := orient w hz
    have total := rowsMass r hm hz ok
    refine ⟨O,ho,small,g,E,he,hd.trans hz,_,?_,(threshold hb total _ _).mp branch⟩
    exact (supportIff r hm (hd.trans hz)).mpr ⟨Z,hz,hd,ok,total⟩
  · rintro ⟨O,ho,small,g,E,_,hd,c,hc,branch⟩
    obtain ⟨Z,hz,allD,ok,total⟩ := (supportIff r hm hd).mp hc
    have w := wordOfDemands (sdiff_subset.trans sdiff_subset) (hz.trans r.inside) allD
    exact ⟨Z,hz,O,ho,small,g,ok,w,(threshold hb total _ _).mpr branch⟩

/-- Conditional equivalence for all short patterns together. No running-time
    bound, analytic input, or evaluation at a particular cap is asserted. -/
theorem decision (r : Rows m N P B T S) (hm : 0 < m) (hb : 0 < B)
    (big : 10^6 ≤ L) (margin : 5000 / L^11 < ε) (budget : LowBudget m N T ε)
    (prep : ∀ Z ⊆ T, Preparation m N P T Z L)
    (lift : ∀ Z ⊆ T, Lift m N P T Z L) :
    (∃ X, Word m N X ∧ mass X = 1) ↔ Accept m N P B T S ε := by
  rw [← elimination r hm hb]
  constructor
  · rintro ⟨X,w,eq⟩
    have hy : X ∩ T ⊆ T := inter_subset_right
    exact ⟨_,hy,sparseOfExact r hm big margin (prep _ hy) ⟨X,w,rfl,eq⟩⟩
  · rintro ⟨Z,hz,sp⟩
    obtain ⟨X,w,_,eq⟩ := exactOfSparse r hm hz margin (lowerOfBudget hm budget) (lift _ hz) sp
    exact ⟨X,w,eq⟩

#print axioms threshold
#print axioms elimination
#print axioms decision
end Gap287.G40
