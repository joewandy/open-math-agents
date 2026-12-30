import G28Rows

/-! Uniform constraints on the base, including primes above the survey.
Only the lower bound requires finite computation. The checker deliberately
includes composite moduli coprime to K!. -/
namespace Gap287.G28
open Finset G27

private def screen (K : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    (decide (n+1 ≤ K) || !(Nat.gcd (n+1) K.factorial == 1) ||
      !rowExcluded (n+1) K.factorial (cutoff K+1) K K) && screen K n

private theorem fromScreen {K p n : ℕ} (loss : RowLoss K p) (h : screen K n = true) :
    n < p := by
  induction n with
  | zero => exact loss.prime.pos
  | succ n ih =>
    rw [screen,Bool.and_eq_true] at h
    have lower := ih h.2
    by_contra! le
    have eq : n+1 = p := by omega
    have q := h.1
    have g := (loss.prime.coprime_factorial_of_lt loss.cut).gcd_eq_one
    have t := loss.passed
    rw [test,Bool.and_eq_true] at t
    rw [eq,g,t.2] at q
    simp [not_le.mpr loss.cut] at q

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem verified {K : ℕ} (a : 16 ≤ K) (b : K ≤ 24) :
    screen K ((1181*K-1)/16) = true := by
  interval_cases K <;> decide +kernel

theorem lower_base {K p : ℕ} (a : 16 ≤ K) (b : K ≤ 24) (loss : RowLoss K p) :
    1181*K ≤ 16*p := by
  have := fromScreen loss (verified a b)
  omega

private theorem numerator :
    (∑ j ∈ Icc 1 24, 5354228880/j : ℕ) = 20217344325 := by
  decide +kernel

set_option exponentiation.threshold 20000 in
theorem upper_base {K p : ℕ} (b : K ≤ 24) (loss : RowLoss K p) :
    p < 2^35 := by
  have ht : 2^17000 ≤ K*p^17000 :=
    (Nat.pow_le_pow_left loss.prime.two_le _).trans (Nat.le_mul_of_pos_left _ loss.pos)
  obtain ⟨S,_,last,sub,h⟩ := attainable loss (by decide) ht
  have realOne : mass S = 1 := by
    unfold mass
    unfold rs at h
    have q := congrArg (fun v : ℚ => (v:ℝ)) h
    push_cast at q
    exact q
  obtain ⟨A,inc,anchor,_,legal⟩ := realRow loss.prime (by decide : 0 < 17000)
    last (fun n hn => ⟨lt_of_lt_of_le (by decide : 0 < 2) (sub n hn).1,(sub n hn).2⟩) realOne
  have ok : ∀ j ∈ Icc 1 24, j ∣ 5354228880 := by
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    interval_cases j <;> decide
  have larger : A ⊆ Icc 1 24 := inc.trans (Icc_subset_Icc le_rfl b)
  have pos : 0 < ∑ j ∈ A, 5354228880/j := by
    apply sum_pos _ ⟨K,anchor⟩
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp (larger hj)
    exact Nat.div_pos (by omega) lo
  have dv := legal 5354228880 fun j hj => ok j ((Icc_subset_Icc le_rfl b) hj)
  have hm := (Nat.le_of_dvd pos dv).trans (sum_le_sum_of_subset larger)
  rw [numerator] at hm
  exact hm.trans_lt (by decide)

#print axioms lower_base
#print axioms upper_base
end Gap287.G28
