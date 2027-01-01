import G41DirectPrice

/-! Uniform error propagation over the signed table. The signs are
already inside the summed function, so every outer weight is nonnegative. -/
noncomputable section
namespace Gap287.G41.LogSwap
open Cells Price
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

def total (f : Row → List ℕ → ℝ) :=
  sumR signedRows (fun a => rate a * sumR (pieces a.bins) (f a))

private lemma numerator :
    signedRows.all (fun a => decide (a.numerator.natAbs ≤ 10000000000)) = true := by
  decide +kernel

private lemma count (xs : List ℕ) : sumR (pieces xs) (fun _ => 1) = (20:ℝ)^xs.length := by
  rw [← gridPieces]
  induction xs with
  | nil => simp [gridEmpty]
  | cons i xs ih =>
    rw [byLabel]
    simp only [ih,sumConst,List.length_range,List.length_cons,pow_succ',Nat.cast_ofNat]

theorem rateBounds {a : Row} (ha : a ∈ signedRows) :
    0 ≤ rate a ∧ rate a ≤ 100 := by
  have u := of_decide_eq_true (List.all_eq_true.mp numerator a ha)
  have v : (a.numerator.natAbs:ℝ) ≤ 10000000000 := by exact_mod_cast u
  have d := (shapeBounds (List.all_eq_true.mp shape a ha)).2.2.1
  have n : (1:ℝ) ≤ reps a.bins := by
    exact_mod_cast (Nat.pos_of_dvd_of_pos d (by decide))
  unfold rate
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by linarith only [n])]
  linarith only [n,v]

variable {f g : Row → List ℕ → ℝ} {C : ℝ}

theorem aggregateTight (cp : 0 ≤ C)
    (h : ∀ a ∈ signedRows, ∀ y ∈ pieces a.bins, f a y ≤ g a y + C) :
    total f ≤ total g + 10^12*C := by
  have row (a : Row) (ha : a ∈ signedRows) :
      rate a * sumR (pieces a.bins) (f a) ≤
        rate a * sumR (pieces a.bins) (g a) + 320000000*C := by
    have len := (shapeBounds (List.all_eq_true.mp shape a ha)).2.1
    have card : ((pieces a.bins).length:ℝ) ≤ 3200000 := by
      have e := count a.bins
      rw [sumConst,mul_one] at e
      rw [e]
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 20) len).trans (by norm_num)
    obtain ⟨p,u⟩ := rateBounds ha
    have step := mul_le_mul_of_nonneg_left (sumLe (h a ha)) p
    rw [sumAdd,sumConst,mul_add,← mul_assoc] at step
    exact step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((mul_le_mul u card (by positivity) (by norm_num)).trans (by norm_num)) cp))
  apply le_trans (sumLe row)
  rw [sumAdd,sumConst,dimensions.1]
  unfold total
  push_cast
  linarith only [cp]

theorem aggregateTightAbs (cp : 0 ≤ C)
    (h : ∀ a ∈ signedRows, ∀ y ∈ pieces a.bins, |f a y - g a y| ≤ C) :
    |total f - total g| ≤ 10^12*C := by
  have u : total f ≤ total g + 10^12*C :=
    aggregateTight cp (fun a ha y hy => by linarith only [(abs_le.mp (h a ha y hy)).2])
  have l : total g ≤ total f + 10^12*C :=
    aggregateTight cp (fun a ha y hy => by linarith only [(abs_le.mp (h a ha y hy)).1])
  rw [abs_le]
  constructor <;> linarith only [u,l]

theorem aggregateLe (cp : 0 ≤ C)
    (h : ∀ a ∈ signedRows, ∀ y ∈ pieces a.bins, f a y ≤ g a y + C) :
    sumR signedRows (fun a => rate a * sumR (pieces a.bins) (f a)) ≤
      sumR signedRows (fun a => rate a * sumR (pieces a.bins) (g a)) + 10^14*C :=
  (aggregateTight cp h).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) cp))

theorem aggregateAbs (cp : 0 ≤ C)
    (h : ∀ a ∈ signedRows, ∀ y ∈ pieces a.bins, |f a y - g a y| ≤ C) :
    |sumR signedRows (fun a => rate a * sumR (pieces a.bins) (f a)) -
      sumR signedRows (fun a => rate a * sumR (pieces a.bins) (g a))| ≤ 10^14*C :=
  (aggregateTightAbs cp h).trans (mul_le_mul_of_nonneg_right (by norm_num) cp)

#print axioms rateBounds
#print axioms aggregateTight
#print axioms aggregateTightAbs
#print axioms aggregateLe
#print axioms aggregateAbs
end Gap287.G41.LogSwap
