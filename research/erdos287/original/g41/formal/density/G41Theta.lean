import G41BV
import G41Endpoint

/-! Theta discrepancy, with a uniform error from the smallest mark
upwards. Modulus one also controls subintervals of a bin. -/
noncomputable section
namespace Gap287.G41.PrimeMass
open Real Finset Marked Setup
set_option maxHeartbeats 2400000

structure High (V : ℝ) : Prop where
  vp : 1 ≤ V
  guard : 200000000 < log V

variable {x V : ℝ}

theorem base (b : Forms) {M : ℕ} (big : Family.threshold (Family.exponent 4083 4079) ≤ M) :
    High (Length.V b M) := by
  have k : (4:ℝ) ≤ b.k := by
    exact_mod_cast (show 4 ≤ b.k by rw [b.size]; exact le_trans (by decide : 4 ≤ 11) (Nat.le_mul_of_pos_right _ (by positivity)))
  exact ⟨(baseHeight b big).vp, by nlinarith only [k,workingLog b big]⟩

theorem uniform (v : High V) (cut : V/32 ≤ log x) :
    Height 2 (log x) ∧ 100 * log V ≤ 0.2 * (log x)^(0.1:ℝ) ∧ 100 * log V ≤ log x := by
  have vp := zero_lt_one.trans_le v.vp
  have large := log_le_self vp.le
  have lp : 1 ≤ log x := by linarith only [cut,v.guard,large]
  have sl : log V ≤ log 32 + log (log x) := by
    rw [← log_mul (by norm_num) (by linarith only [lp] : log x ≠ 0)]
    exact log_le_log vp (by linarith only [cut])
  have a := log_le_self (by norm_num : (0:ℝ) ≤ 32)
  have h : Height 2 (log x) := ⟨by norm_num,lp,by norm_num;linarith only [v.guard,sl,a]⟩
  have p := h.large
  have t := log_le_self (rpow_nonneg (zero_le_one.trans lp) (0.005:ℝ))
  rw [log_rpow (zero_lt_one.trans_le lp)] at t
  have l : 100 * log V ≤ 0.2 * (log x)^(0.1:ℝ) := by
    nlinarith only [sl,a,t,p,h.pay]
  exact ⟨h,l,by linarith only [l,h.small,rpow_nonneg (zero_le_one.trans lp) (0.1:ℝ)]⟩

theorem ample (v : High V) (xp : 0 < x) (cut : V/32 ≤ log x) :
    1 ≤ x/V^100 := by
  have vp := zero_lt_one.trans_le v.vp
  rw [one_le_div (by positivity),← log_le_log_iff (by positivity) xp,log_pow]
  exact_mod_cast (uniform v cut).2.2

theorem discrepancy (bv : BV.Input) (v : High V) (xp : 0 < x) (cut : V/32 ≤ log x) :
    |(∑ n ∈ Icc 0 ⌊x⌋₊, theta n) - x| ≤ x/V^100 := by
  obtain ⟨h,p,_⟩ := uniform v cut
  obtain ⟨E,ctl,cost⟩ := Endpoint.weighted h xp (BV.fromHeight bv xp h) 1
  have m : 1 ∈ moduli 1 x := memModuli.mpr
    ⟨⟨by decide,by rw [Nat.cast_one];exact one_le_exp_iff.mpr (mul_nonneg (by norm_num) (zero_le_one.trans h.vp))⟩,Or.inl rfl⟩
  have dev := (ctl 1 m).2 1 (by decide)
  have e : prior theta 1 1 x = ∑ n ∈ Icc 0 ⌊x⌋₊, theta n := by
    have one : classSet 1 1 x = Icc 1 ⌊x⌋₊ := by
      ext n
      simp [classSet,Nat.ModEq,Nat.mod_one]
    rw [prior,one]
    apply sum_subset
    · exact Icc_subset_Icc (by decide) le_rfl
    · intro n hn hn'
      simp only [mem_Icc] at hn hn'
      have f : n = 0 := by omega
      simp [f,theta]
  rw [e,Nat.totient_one,Nat.cast_one,div_one] at dev
  have c := (single_le_sum (f := fun q => loss 2 q * E q)
    (fun q hq => mul_nonneg (by unfold loss;positivity) (ctl _ hq).1) m).trans cost
  simp only [loss,Nat.divisors_one,card_singleton,Nat.cast_one,one_pow,one_mul] at c
  apply dev.trans (c.trans ?_)
  have vp := zero_lt_one.trans_le v.vp
  rw [allowance,← log_le_log_iff (by positivity) (by positivity),
    log_mul xp.ne' (exp_pos _).ne',log_exp,log_div xp.ne' (by positivity),log_pow]
  push_cast
  linarith only [p]

#print axioms base
#print axioms uniform
#print axioms ample
#print axioms discrepancy
end Gap287.G41.PrimeMass
