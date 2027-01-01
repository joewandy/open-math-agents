import G41Fibre

/-! Switch from the exact arithmetic correction to unrestricted labelled
lists with the same sorted profiles and factorials as the continuum price. -/
noncomputable section
namespace Gap287.G41.Switched
open Finset Reverse Substitution
open scoped ENNReal
set_option maxHeartbeats 3200000

def weight (x : List ℕ) : ℝ := (Cells.correction x:ℝ)/(100000000 * repetition x)

def labelled (V : ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ negativeSet, weight x * (fibre V x n).card

theorem weightNonneg (x : List ℕ) : 0 ≤ weight x := by
  have h : (0:ℤ) ≤ Cells.correction x := le_max_left _ _
  exact div_nonneg (by exact_mod_cast h) (by positivity)

theorem sameWeight (x : List ℕ) : ENNReal.ofReal (weight x) = productWeight x := by
  have e : (loss Cells.table x:ℝ) = Cells.correction x := by exact_mod_cast signedLoss x
  rw [weight,productWeight,e]

theorem labelledNonneg (V : ℝ) (n : ℕ) : 0 ≤ labelled V n :=
  sum_nonneg (fun x _ => mul_nonneg (weightNonneg x) (by positivity))

variable {V l r : ℝ} {n : ℕ}

theorem rejected (h : ¬passes V n) : Test.reverse V n = 0 := by
  unfold passes at h
  rw [Test.reverse,Test.rough,if_neg h,zero_mul,zero_div]

theorem squarefree (vp : 0 < V) (lo : V ≤ Real.log (n:ℝ))
    (hi : Real.log (n:ℝ) ≤ (1+0.0000000001)*V) (sq : Squarefree n) :
    Test.reverse V n ≤ labelled V n := by
  by_cases ok : passes V n
  · unfold passes at ok
    rw [Test.reverse,Test.rough,if_pos ok,one_mul]
    by_cases neg : Cells.score (Test.profile V n) < 0
    · obtain ⟨x,m,p⟩ := selectProfile vp lo hi ok sq neg
      have a : (0:ℝ) < repetition x := by exact_mod_cast repeatPositive x
      have b : (repetition x:ℝ) ≤ (fibre V x n).card := by exact_mod_cast profileCount vp sq p
      calc
        _ = weight x * repetition x := by
          have e : Cells.correction (Test.profile V n) = Cells.correction x := by
            rw [Cells.correction,Cells.correction,scorePerm p]
          rw [e,weight]
          field_simp
        _ ≤ weight x * (fibre V x n).card := mul_le_mul_of_nonneg_left b (weightNonneg x)
        _ ≤ labelled V n := single_le_sum (f := fun y => weight y * (fibre V y n).card)
          (fun y _ => mul_nonneg (weightNonneg y) (by positivity)) m
    · have z : Cells.correction (Test.profile V n) = 0 := by rw [Cells.correction]; omega
      rw [z,Int.cast_zero,zero_div]
      exact labelledNonneg _ _
  · rw [rejected ok]
    exact labelledNonneg _ _

theorem labelledSum (V : ℝ) (lp : 0 ≤ l) (rp : 0 ≤ r) :
    (∑ n ∈ Ioc ⌊l⌋₊ ⌊r⌋₊, labelled V n) =
      ∑ x ∈ negativeSet, weight x * ((hits V x l r).card:ℝ) := by
  unfold labelled
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,← Nat.cast_sum,fibreSum V x lp rp]

theorem labelledMass (V : ℝ) (lp : 0 ≤ l) (rp : 0 ≤ r) :
    ENNReal.ofReal (∑ n ∈ Ioc ⌊l⌋₊ ⌊r⌋₊, labelled V n) =
      ∑ x ∈ profiles.toFinset, productWeight x * ((hits V x l r).card:ℝ≥0∞) := by
  rw [labelledSum V lp rp,ENNReal.ofReal_sum_of_nonneg
    (fun x _ => mul_nonneg (weightNonneg x) (Nat.cast_nonneg _)),negativeSet,sum_filter]
  apply sum_congr rfl
  intro x _
  rw [← sameWeight]
  split
  · rw [ENNReal.ofReal_mul (weightNonneg x),ENNReal.ofReal_natCast]
  · rename_i h
    have z : Cells.correction x = 0 := by rw [Cells.correction]; omega
    simp [weight,z]

#print axioms weightNonneg
#print axioms sameWeight
#print axioms labelledNonneg
#print axioms rejected
#print axioms squarefree
#print axioms labelledSum
#print axioms labelledMass
end Gap287.G41.Switched
