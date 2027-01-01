import G41WordTotient

/-! Return the short independent-model expansion times the long and
marked factors as a sum of the signed reciprocal totients. -/
noncomputable section
namespace Gap287.G41.Word
open Finset Rosser
open scoped Classical
set_option maxHeartbeats 2400000

def entry (Q : Finset ℕ) (s l : List ℕ) (J : Finset ℕ) :=
  if Disjoint Q s.toFinset then sign s l / ((modulus Q s l J).totient:ℝ) else 0

variable {S L J : Finset ℕ} {A : Roots.Assignment}

theorem joint (b : Blocks S L J) (inj : Set.InjOn Prod.fst (↑A : Set (ℕ × ℕ)))
    (sub : A.image Prod.fst ⊆ S) (u v : Bool) (D E : ℝ) :
    (∑ H ∈ S.powerset, Odds.prob S Odds.prior H * Roots.mean A H * weight S u D (Odds.flag H)) *
        weight L v E Odds.prior * (∏ p ∈ J, Odds.prior p) =
      ∑ s ∈ rules S u D, ∑ l ∈ rules L v E, entry (A.image Prod.fst) s l J := by
  rw [block inj sub b.large u D,sum_mul,sum_mul]
  apply sum_congr rfl
  intro s hs
  rw [weight,mul_sum,sum_mul]
  apply sum_congr rfl
  intro l hl
  rw [entry]
  split
  next dis => exact totient b sub hs hl dis
  rw [zero_mul,zero_mul]

theorem noMarks (S L : Finset ℕ) (sp : Primes S) (lp : Primes L)
    (big : ∀ p ∈ S, 2 < p) (d : Disjoint S L) :
    Blocks S L ∅ :=
  ⟨sp,lp,fun p hp => False.elim (notMem_empty p hp),big,d,disjoint_empty_right _⟩

theorem noMarksEntry (Q : Finset ℕ) (s l : List ℕ) :
    entry Q s l ∅ =
      if Disjoint Q s.toFinset then
        sign s l / (((∏ p ∈ Q, p)*s.prod*l.prod).totient:ℝ)
      else 0 := by
  simp only [entry,modulus,prod_empty,mul_one]

#print axioms joint
#print axioms noMarks
#print axioms noMarksEntry
end Gap287.G41.Word
