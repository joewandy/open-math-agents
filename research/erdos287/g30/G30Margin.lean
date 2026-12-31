import MassWindow

/-! Quantitative overlap from the intermediate witnesses of G21.
The construction and sieve that supply these witnesses are separate inputs. -/
namespace Gap287.G30
open Real

theorem overlap {a D n S M y d z : ℕ}
    (hs : 0 < S) (ha : a ≤ D) (hm : 10000 * D < M)
    (hd : 389999 * S ≤ 10000 * d) (high : 1000 * (D*n) ≤ 38999 * (S*M))
    (pos : d*(z+1) = D*n+a) (scale : 100000*M ≤ 100001*y) :
    389999 * (z+1) < 389991 * M ∧ z+1 < y := by
  have h := Nat.mul_le_mul_right (z+1) hd
  rw [mul_assoc, mul_assoc, pos] at h
  have hsmall : M ≤ S*M := Nat.le_mul_of_pos_left M hs
  have clear : S * (389999 * (z+1)) < S * (389991 * M) := by
    rw [mul_left_comm S 389999,mul_left_comm S 389991]
    omega
  have m := Nat.lt_of_mul_lt_mul_left clear
  exact ⟨m,by omega⟩

theorem usable {M z : ℕ} (h : 389970 * M < 1060001 * z) :
    (M:ℝ) < exp 1 * z := by
  have h' : (389970:ℝ)*M < 1060001*z := by exact_mod_cast h
  have hz : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  linarith only [h', hz, mul_lt_mul_of_pos_right exp_one_gt_d9 hz]

#print axioms overlap
#print axioms usable
end Gap287.G30
