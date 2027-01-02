import G41Receipt
import G32Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Two of the tests in the receipt suffice for a contradiction once
a suitable pair is available. Neither membership of the endpoints
nor an exact mass on S is assumed. -/
namespace Gap287.G41.Receipt
open Finset Real
set_option maxHeartbeats 2200000

variable {A B M z p : ℕ}

theorem factorialRow (n : ℕ) :
    (∑ j ∈ Icc 1 n, (Icc 1 n).lcm id / j) ≤ n.factorial*n := by
  have h : (Icc 1 n).lcm id ∣ n.factorial := by
    apply Finset.lcm_dvd
    intro j hj
    exact Nat.dvd_factorial (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have cap := Nat.le_of_dvd (Nat.factorial_pos n) h
  calc
    _ ≤ ∑ _j ∈ Icc 1 n, n.factorial := sum_le_sum fun _ _ =>
      (Nat.div_le_self _ _).trans cap
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, Nat.mul_comm]

theorem rowSmall (hp : G32.GoodPrime B p) : Row B p < p :=
  (factorialRow _).trans_lt hp.2.2

theorem intervalMass (a : 2 ≤ A) (mass : Mass A B) :
    (1:ℝ) ≤ ∑ n ∈ Icc A B, 1 / (n:ℝ) := by
  let D := (Icc 2 B).lcm id
  have d : 0 < D := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro n hn
    have := (mem_Icc.mp hn).1
    change n ≠ 0
    omega
  have dp : (0:ℝ) < D := by exact_mod_cast d
  have real : (D:ℝ) ≤ ↑(∑ n ∈ Icc A B, D/n) := by
    exact_mod_cast (show D ≤ ∑ n ∈ Icc A B, D/n from mass)
  apply le_of_mul_le_mul_left _ dp
  rw [mul_one, Finset.mul_sum]
  rw [Nat.cast_sum] at real
  refine real.trans_eq (sum_congr rfl ?_)
  intro n hn
  obtain ⟨l,u⟩ := mem_Icc.mp hn
  have dv : n ∣ D := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨a.trans l,u⟩)
  have pos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [← mul_div_assoc, mul_one, eq_div_iff pos.ne']
  exact_mod_cast Nat.div_mul_cancel dv

private lemma harmonic {z m : ℕ} (hz : 0 < z) (hm : z ≤ m) :
    ∑ n ∈ Ioc z m, 1 / (n : ℝ) ≤ log m - log z := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm]
    have ha : (0 : ℝ) < m := by exact_mod_cast hz.trans_le hm
    have hb : (0 : ℝ) < ↑(m+1 : ℕ) := by positivity
    have h := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at h
    have eq : 1 / (↑(m+1 : ℕ) : ℝ) + ((m : ℝ) / ↑(m+1 : ℕ) - 1) = 0 := by
      push_cast
      field_simp
      ring
    linarith

theorem inside (a : 2 ≤ A) (mass : Mass A B) (right : z+1 ≤ B)
    (left : 1000*B ≤ 2718*z) : A ≤ z := by
  by_contra! bad
  have sub : Icc A B ⊆ Ioc z B := fun n hn =>
    mem_Ioc.mpr ⟨bad.trans_le (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩
  have pos : 0 < z := by omega
  have zp : (0:ℝ) < z := by exact_mod_cast pos
  have bp : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have cap : 1000*(B:ℝ) ≤ 2718*(z:ℝ) := by exact_mod_cast left
  apply (intervalMass a mass).not_gt
  apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans_lt
  apply (harmonic pos (by omega)).trans_lt
  rw [← log_div bp.ne' zp.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ zp]
  linarith only [cap, mul_lt_mul_of_pos_right exp_one_gt_d9 zp, zp]

theorem obstruction {q : ℕ} (a : 2 ≤ A) (mass : Mass A B)
    (left : 1000*B ≤ 2718*z) (right : z+1 ≤ B)
    (hp : G32.GoodPrime B p) (hq : G32.GoodPrime B q)
    (dz : p ∣ z) (dz' : q ∣ z+1) : ¬ Candidate A B := by
  rintro ⟨_,_,cover,rows,_⟩
  rcases cover z (inside a mass right left) right with l | r
  · exact (rowSmall hp).not_ge (rows z l p hp.1 dz)
  · exact (rowSmall hq).not_ge (rows (z+1) r q hq.1 dz')

#print axioms factorialRow
#print axioms rowSmall
#print axioms intervalMass
#print axioms inside
#print axioms obstruction
end Gap287.G41.Receipt
