import G41Incident
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Totient

/-! The wheel uses exactly the primes through the real cutoff with the
reserved prime omitted. Every prime of the common modulus survives in it. -/
noncomputable section
namespace Gap287.G41.Setup
open Real Finset
set_option maxHeartbeats 1500000

variable {k v p u i : ℕ} {h : ℕ → ℕ}

def Reserved (k v : ℕ) : Prop := v = 1 ∨ v.Prime ∧ 2*k < v
def bound (k : ℕ) := (2:ℝ)^((k:ℝ)^(3/2:ℝ))
def Z (k : ℕ) := ⌊bound k⌋₊
def wheel (k v : ℕ) := (Icc 2 (Z k)).filter fun p => p.Prime ∧ p ≠ v
def W (k v : ℕ) := ∏ p ∈ wheel k v, p

theorem sizeFacts (size : k = 11 * 2^4079) :
    10000 ≤ k ∧ 11 ∣ k ∧ 10^60 ≤ k ∧ log (k:ℝ) < 3000 := by
  have low : 10^60 ≤ k := by rw [size]; decide +kernel
  have high : k ≤ 2^4083 := by rw [size]; decide +kernel
  have kp : 0 < k := by omega
  refine ⟨by omega,by rw [size]; exact dvd_mul_right ..,low,?_⟩
  have upper := log_le_log (Nat.cast_pos.mpr kp) (show (k:ℝ) ≤ 2^4083 by exact_mod_cast high)
  rw [log_pow] at upper
  push_cast at upper
  linarith only [upper,log_two_lt_d9]

theorem belowZ (size : k = 11 * 2^4079) : k^(902*k) ≤ Z k := by
  obtain ⟨_,_,large,upper⟩ := sizeFacts size
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have low : (10:ℝ)^7 ≤ √(k:ℝ) := by
    rw [le_sqrt (by norm_num) kp.le]
    exact_mod_cast (show ((10:ℕ)^7)^2 ≤ k by omega)
  apply Nat.le_floor
  unfold bound
  push_cast
  rw [← log_le_log_iff (pow_pos kp _) (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _),log_pow,log_rpow (by norm_num),
    show (3/2:ℝ) = 1 + 1/2 by norm_num,rpow_add kp,rpow_one,← sqrt_eq_rpow]
  push_cast
  have c : 902*log (k:ℝ) ≤ √(k:ℝ)*log 2 := by
    apply le_trans _ (mul_le_mul low log_two_gt_d9.le (by norm_num) (sqrt_nonneg _))
    linarith only [upper]
  linarith only [mul_le_mul_of_nonneg_left c kp.le]

theorem wheelSpec : p ∈ wheel k v ↔ p.Prime ∧ (p:ℝ) ≤ bound k ∧ p ≠ v := by
  rw [wheel,mem_filter,mem_Icc,Z,Nat.le_floor_iff (by unfold bound; positivity)]
  exact ⟨fun r => ⟨r.2.1,r.1.2,r.2.2⟩,fun t => ⟨⟨t.1.two_le,t.2.1⟩,t.1,t.2.2⟩⟩

theorem wheelPos (k v : ℕ) : 0 < W k v :=
  prod_pos fun _ hp => (wheelSpec.mp hp).1.pos

theorem onWheel (pp : p.Prime) : p ∣ W k v ↔ p ∈ wheel k v := by
  refine ⟨fun dv => ?_,dvd_prod_of_mem (fun p => p)⟩
  obtain ⟨q,hq,d⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff (fun p => p)).mp dv
  have eq := (Nat.prime_dvd_prime_iff_eq pp (wheelSpec.mp hq).1).mp d
  exact eq.symm ▸ hq

theorem divisorWheel (size : k = 11 * 2^4079) (reserve : Reserved k v)
    (ok : Partial k v k h) (pr : p.Prime) (d : p ∣ D k h) : p ∣ W k v := by
  obtain ⟨hk,div,_⟩ := sizeFacts size
  refine (onWheel pr).mpr (mem_filter.mpr ?_)
  rcases mem_union.mp (onD pr d) with low|high
  · have s := (smallSpec low).2
    have t : 2*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
    have u := Nat.pow_le_pow_right (show 0 < k by omega) (show 2 ≤ 902*k by omega)
    refine ⟨mem_Icc.mpr ⟨pr.two_le, s.trans (t.trans (u.trans (belowZ size)))⟩,pr,?_⟩
    rcases reserve with e|⟨_,lt⟩
    · exact e.symm ▸ pr.ne_one
    exact (s.trans_lt lt).ne
  obtain ⟨e,he,hd⟩ := edgeAt high
  have b := edgeBound hk div le_rfl ok he
  exact ⟨mem_Icc.mpr ⟨pr.two_le, (Nat.le_of_dvd b.1 hd).trans (b.2.2.le.trans
    (belowZ size))⟩,pr,(largeInfo ok high).2⟩

#print axioms sizeFacts
#print axioms belowZ
#print axioms wheelSpec
#print axioms wheelPos
#print axioms onWheel
#print axioms divisorWheel
end Gap287.G41.Setup
