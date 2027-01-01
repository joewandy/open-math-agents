import G41Day

/-! Locate the assigned maxima and the whole first part of the family.
The index limit is a convenient sufficient bound. -/
noncomputable section
namespace Gap287.G41.Receipt
open Strip29.Display Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 50000

private lemma growth (n : ℕ) :
    (2:ℝ)^n ≤ exp (n:ℝ) := by
  have e : exp (n:ℝ) = exp 1^n := by simp
  rw [e]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _

private lemma bigH (a n : ℕ) (h : a+3 ≤ n) :
    2^(a+3) ≤ 26*⌈exp (n:ℝ)/26⌉₊ := by
  have l : (2:ℝ)^(a+3) ≤ 26*(⌈exp (n:ℝ)/26⌉₊:ℝ) := by
    have lo := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans (growth n)
    linarith only [lo,Nat.le_ceil (exp (n:ℝ)/26)]
  exact_mod_cast l

private lemma hugeV (h : ℕ) (h₂ : 2 ≤ h) :
    Family.threshold h ≤ V h := by
  have p : 0 < h := by omega
  have w : h ≤ 35*h^2 := by
    have : h ≤ h^2 := by simpa using Nat.pow_le_pow_right p (by decide : 1 ≤ 2)
    omega
  have r := (Nat.pow_le_pow_left h₂ h).trans (Nat.pow_le_pow_right p w)
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) r).trans
  have l := (growth (h^(35*h^2))).trans (Nat.le_ceil _)
  rw [show V h = ⌈exp ↑(h^(35*h^2))⌉₊ by rw [Nat.cast_pow]; rfl]
  exact_mod_cast l

private lemma rounding (n : ℕ) :
    n < 2*(679 * ⌈0.368 * (n:ℝ)⌉₊ / 250 + 1) := by
  let t := ⌈0.368 * (n:ℝ)⌉₊
  have lo : 46*n ≤ 125*t := by
    have : (46:ℝ)*n ≤ 125*↑t := by
      unfold t
      linarith only [Nat.le_ceil (0.368 * (n:ℝ))]
    exact_mod_cast this
  change n < 2*(679*t/250+1)
  omega

private lemma fitBand (a h : ℕ) (p : 2 ≤ a) (hi : 2^(a+3) ≤ h) :
    2*Family.maximum a < lastBound h := by
  have x := Nat.pow_le_pow_right (by decide : 0 < 2) p
  have y : 2^a+3 ≤ 2^(a+1) := by rw [pow_succ]; omega
  have bound : Family.maximum a < Family.threshold (2^(a+1)) :=
    lt_of_not_ge fun d => (Nat.not_succ_le_self a) ((Family.crosses _ a a y le_rfl).mp d)
  rw [pow_add] at hi
  have r : 2^(a+1)+2 ≤ h := by rw [pow_succ]; omega
  have z : 2^(2^(a+1) : ℕ)+2 ≤ 2^h := by
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) r
    rw [pow_add] at z
    have : 0 < 2^(2^(a+1) : ℕ) := pow_pos (by decide) _
    omega
  have u := (Nat.pow_le_pow_right (by decide : 0 < 2) z).trans (hugeV h (by omega))
  rw [pow_add, Nat.mul_comm] at u
  have lo := rounding (V h)
  change V h < 2*(lastBound h+1) at lo
  unfold Family.threshold at bound
  omega

theorem dayFamily {a : ℕ} (lo : 8191 ≤ a) (hi : a ≤ 1914882) :
    cut ≤ Family.maximum a ∧ 2*Family.maximum a < lastBound H := by
  have u := bigH a 1914885 (by omega)
  rw [show (↑(1914885:ℕ) : ℝ) = 1914885 by norm_num] at u
  exact ⟨(Family.current a).mpr lo,fitBand a H (by omega) u⟩

private lemma beforeRange (a : ℕ) (ha : a < 8191) (q : 15 ≤ 2^a) :
    Z < Family.maximum a ∧ Family.maximum a < cut := by
  refine ⟨?_,lt_of_not_ge fun l => ha.not_ge ((Family.current a).mp l)⟩
  have lower (r : ℕ) (h : 15 ≤ r) : Z < 42*30^(2^r : ℕ) := by
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have small : Z < 2^(2^15 : ℕ) := by decide +kernel
    exact (small.trans_le (Nat.pow_le_pow_right (by decide) u)).trans_le
      (Family.baseBound _ ((by decide : 2 ≤ 2^15).trans u)).1
  exact lower (2^a) q

theorem beforeCut : Z < Family.maximum 434 ∧ Family.maximum 434 < cut :=
  beforeRange 434 (by decide) (by decide +kernel)

theorem day8200 :
    cut ≤ Family.maximum 8200 ∧ 2*Family.maximum 8200 < lastBound H :=
  dayFamily (by decide) (by decide)

#print axioms dayFamily
#print axioms beforeCut
#print axioms day8200
end Gap287.G41.Receipt
