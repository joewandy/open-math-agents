import G41Receipt

/-! Compare both endpoints symbolically. The comparison with Z uses
the numerical value for exact lists only. -/
noncomputable section
namespace Gap287.G41.Receipt
open Real Strip29.Display
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 50000

def Z : ℕ := 27182818283 * 10762645280393 ^ 509 / 5000000000

theorem lowerOrder : bottom < U ∧ U < Z ∧ Z < cut := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have aux (r : ℕ) (hr : 15 ≤ r) : Z < Family.threshold r :=
    (by decide +kernel : Z < 2^(2^15 : ℕ)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hr))
  exact aux _ (by decide +kernel)

private lemma ceiling (n : ℕ) :
    2^n ≤ ⌈exp (n:ℝ)⌉₊ ∧ ⌈exp (n:ℝ)⌉₊ ≤ 4^n := by
  have e : exp (n:ℝ) = exp 1^n := by simp
  have lo : (2:ℝ)^n ≤ exp (n:ℝ) := by
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
  have hi : exp (n:ℝ) ≤ 4^n := by
    rw [e]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
  constructor
  · exact_mod_cast lo.trans (Nat.le_ceil _)
  · exact Nat.ceil_le.mpr (by exact_mod_cast hi)

private lemma multiple (x : ℝ) (hx : 0 ≤ x) :
    ⌈x⌉₊ ≤ 26*⌈x/26⌉₊ ∧ 26*⌈x/26⌉₊ ≤ ⌈x⌉₊+26 := by
  constructor
  · apply Nat.ceil_le.mpr
    push_cast
    linarith only [Nat.le_ceil (x/26)]
  · have bound : (26:ℝ)*↑⌈x/26⌉₊ ≤ ↑⌈x⌉₊+26 := by
      linarith only [Nat.le_ceil x, Nat.ceil_lt_add_one (div_nonneg hx (by norm_num : (0:ℝ) ≤ 26))]
    exact_mod_cast bound

private lemma upperHeight (n : ℕ) (l : 3 ≤ n) :
    4^n+26 ≤ 2^(2*n+1) := by
  rw [pow_succ, pow_mul]
  have v : 4^3 ≤ 4^n := Nat.pow_le_pow_right (by decide) l
  change 4^n+26 ≤ 4^n*2
  omega

private lemma scaled (n v : ℕ) (l : 8194 ≤ n) (u : 2*n+1 ≤ v) :
    2^8194 ≤ 26*⌈exp (n:ℝ)/26⌉₊ ∧ 26*⌈exp (n:ℝ)/26⌉₊ ≤ 2^v := by
  obtain ⟨a,b⟩ := multiple (exp (n:ℝ)) (exp_pos _).le
  have bounds := ceiling n
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) l).trans (bounds.1.trans a),
    b.trans ((Nat.add_le_add_right bounds.2 26).trans
      ((upperHeight n (by omega)).trans (Nat.pow_le_pow_right (by decide : 0 < 2) u)))⟩

private lemma height : 2^8194 ≤ H ∧ H ≤ 2^4000000 := by
  have h := scaled 1914885 4000000 (by decide) (by decide)
  rw [show (↑(1914885:ℕ) : ℝ) = 1914885 by norm_num] at h
  exact h

private lemma rounded (n : ℕ) :
    n < 2*(679 * ⌈0.368 * (n:ℝ)⌉₊ / 250 + 1) ∧
    679 * ⌈0.368 * (n:ℝ)⌉₊ / 250 ≤ 3*n := by
  let t := ⌈0.368 * (n:ℝ)⌉₊
  have lo : 46*n ≤ 125*t := by
    have : (46:ℝ)*n ≤ 125*↑t := by
      unfold t
      linarith only [Nat.le_ceil (0.368 * (n:ℝ))]
    exact_mod_cast this
  have hi : t ≤ n := Nat.ceil_le.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  change n < 2*(679*t/250+1) ∧ 679*t/250 ≤ 3*n
  omega

private lemma sizeV (h : ℕ) :
    2^(h^(35*h^2) : ℕ) ≤ V h ∧ V h ≤ 4^(h^(35*h^2) : ℕ) := by
  have e := ceiling (h^(35*h^2))
  rw [Nat.cast_pow] at e
  exact e

private lemma compareLow (r h : ℕ) (step : r+2 ≤ h) (large : 2 ≤ h) :
    Family.threshold r < lastBound h := by
  have le : 2^r+2 ≤ 2^h := by
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) step
    rw [pow_add] at p
    have : 0 < 2^r := pow_pos (by decide) _
    omega
  have w : h ≤ 35*h^2 := by
    have : h ≤ h^2 := by simpa using Nat.pow_le_pow_right (show 0 < h by omega) (by decide : 1 ≤ 2)
    omega
  have v := le.trans ((Nat.pow_le_pow_left large h).trans
    (Nat.pow_le_pow_right (show 0 < h by omega) w))
  have hi := (Nat.pow_le_pow_right (by decide : 0 < 2) v).trans (sizeV h).1
  rw [pow_add] at hi
  have pos : 0 < 2^(2^r : ℕ) := pow_pos (by decide) _
  have small := (rounded (V h)).1
  change V h < 2*(lastBound h+1) at small
  unfold Family.threshold
  omega

theorem dayAboveCut : cut < lastBound H := by
  refine compareLow (Family.exponent 4083 4079) H
    ((by decide +kernel : Family.exponent 4083 4079 + 2 ≤ 2^8194).trans height.1)
    ((by decide +kernel : 2 ≤ 2^8194).trans height.1)

private lemma pay (a r : ℕ) (bound : a+3 ≤ r) :
    3*4^(2^a : ℕ) < Family.threshold r := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) bound
  rw [pow_add] at p
  have pp : 0 < 2^a := pow_pos (by decide) _
  have z : 2+2*2^a < 2^r := by omega
  have x := Nat.pow_lt_pow_right (by decide : 1 < 2) z
  rw [pow_add, pow_mul] at x
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)) x

private lemma compareHigh (h a r : ℕ) (hi : h ≤ 2^a)
    (bound : a*(35*h^2)+3 ≤ r) : lastBound h < Family.threshold r := by
  have e := Nat.pow_le_pow_left hi (35*h^2)
  rw [← pow_mul] at e
  exact (rounded (V h)).2.trans_lt ((Nat.mul_le_mul_left 3
    ((sizeV h).2.trans (Nat.pow_le_pow_right (by decide : 0 < 4) e))).trans_lt
    (pay _ _ bound))

private lemma compareIndex (h a n : ℕ) (hi : h ≤ 2^a)
    (cost : a*35 ≤ 2^28) (room : 28 + a*2 + 3 ≤ n) :
    a*(35*h^2)+3 ≤ 262144*(145*2^n)^8-2 := by
  have z := Nat.mul_le_mul cost (Nat.pow_le_pow_left hi 2)
  rw [Nat.mul_assoc a 35, ← pow_mul, ← pow_add] at z
  have w := Nat.pow_le_pow_right (by decide : 0 < 2) room
  rw [pow_add] at w
  have pos : 0 < 2^(28+a*2) := pow_pos (by decide) _
  have l : 0 < 2^n := pow_pos (by decide) _
  have v : 145*2^n ≤ (145*2^n)^8 := by
    simpa using Nat.pow_le_pow_right (show 0 < 145*2^n by omega) (by decide : 1 ≤ 8)
  omega

private lemma strictRoom (r d x : ℕ) (l : x < Family.threshold r) :
    x < 2^(2^r : ℕ) * 2^d := by
  have p : 0 < 2^d := pow_pos (by decide) _
  exact l.trans_le (by simpa [Family.threshold] using Nat.mul_le_mul_left (2^(2^r : ℕ)) p)

theorem dayBelowTop : lastBound H < originalTop :=
  strictRoom (262144*(145*2^95000000000)^8-2) ((145*2^95000000000)^10) _
    (compareHigh H 4000000 _ height.2
      (compareIndex _ _ 95000000000 height.2 (by decide) (by decide)))

#print axioms lowerOrder
#print axioms dayAboveCut
#print axioms dayBelowTop
end Gap287.G41.Receipt
