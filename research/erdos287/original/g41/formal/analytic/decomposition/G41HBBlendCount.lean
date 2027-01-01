import G41HBBlendPrice

/-! A scalar bound covering both discrete lengths, the two cardinality
parameters and every nominal slot. Additional subdivisions may use the
explicit remaining factor. -/
noncomputable section
namespace Gap287.G41.HB.Blend
open Finset Real
open scoped Classical
set_option maxHeartbeats 3000000

def lengths (v : ℝ) := ⌈2*v^(0.03:ℝ)⌉₊+1
def bins (v : ℝ) := ⌊v^3*10^23⌋₊+1
def choices (v : ℝ) := 3*((10:ℝ)^12+1)*(lengths v:ℝ)^2*(bins v:ℝ)^(10^18+3:ℕ)
def reserve (v : ℝ) := (10*v)^(10^20:ℕ)

variable {v : ℝ} {k : ℕ}

theorem base_one (h : Marked.Height k v) : 1 ≤ 10*v := by linarith only [h.vp]

theorem lengths_le (h : Marked.Height k v) : (lengths v:ℝ) ≤ 10*v := by
  have l := ceiling_price h
  have a := rpow_le_self_of_one_le h.vp (by norm_num : (0.03:ℝ) ≤ 1)
  rw [lengths,Nat.cast_add,Nat.cast_one]
  linarith only [l,a,h.vp]

theorem bins_le (h : Marked.Height k v) : (bins v:ℝ) ≤ (10*v)^24 := by
  have p := zero_lt_one.trans_le h.vp
  have t := Nat.floor_le (show 0 ≤ v^3*10^23 by positivity)
  rw [bins,Nat.cast_add,Nat.cast_one,mul_pow]
  apply (add_le_add t (le_refl 1)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.vp
    (by decide : (3:ℕ) ≤ 24)) (by norm_num : (0:ℝ) ≤ 10^24))
  linarith only [one_le_pow₀ (n:=3) h.vp]

theorem starts_le (h : Marked.Height k v) : 3*((10:ℝ)^12+1) ≤ (10*v)^13 := by
  rw [mul_pow]
  exact le_trans (by norm_num : 3*((10:ℝ)^12+1) ≤ 10^13)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h.vp))

theorem choices_le (h : Marked.Height k v) : choices v ≤ reserve v := by
  have p : 0 < v := zero_lt_one.trans_le h.vp
  have l := pow_le_pow_left₀ (Nat.cast_nonneg _) (lengths_le h) 2
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) (bins_le h) (10^18+3:ℕ)
  apply (mul_le_mul (mul_le_mul (starts_le h) l (by positivity) (by positivity))
    b (by positivity) (by positivity)).trans
  rw [← pow_mul,← pow_add,← pow_add,reserve]
  exact pow_le_pow_right₀ (base_one h) (by norm_num)

theorem groups_extra (h : Marked.Height k v) :
    choices v*reserve v ≤ groups v := by
  apply (mul_le_mul_of_nonneg_right (choices_le h)
    (show 0 ≤ reserve v from pow_nonneg (zero_le_one.trans (base_one h)) _)).trans
  rw [reserve,← pow_add,groups]
  exact pow_le_pow_right₀ (base_one h) (by norm_num)

theorem groups_basic (h : Marked.Height k v) : choices v ≤ groups v := by
  apply (choices_le h).trans
  exact pow_le_pow_right₀ (base_one h) (by norm_num : (10:ℕ)^20 ≤ 10^21)

theorem nominal (h : Marked.Height k v) {r : ℕ} (hr : r ≤ 10^18+3)
    {D : ℝ} (extra : D ≤ reserve v) :
    3*((10:ℝ)^12+1)*(lengths v:ℝ)^2*(bins v:ℝ)^r * D ≤ groups v := by
  apply le_trans _ (groups_extra h)
  have bp : 1 ≤ (bins v:ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
  apply (mul_le_mul_of_nonneg_left extra (by positivity)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bp hr)
    (by positivity)) (pow_nonneg (zero_le_one.trans (base_one h)) _)

theorem pay_groups {D : ℝ} (h : Marked.Height k v) (dc : D ≤ groups v) :
    D*box v ≤ budget v :=
  mul_le_mul_of_nonneg_right dc (box_pos h).le

theorem pay_choices (h : Marked.Height k v) :
    choices v*box v ≤ budget v := pay_groups h (groups_basic h)

#print axioms base_one
#print axioms lengths_le
#print axioms bins_le
#print axioms starts_le
#print axioms choices_le
#print axioms groups_extra
#print axioms groups_basic
#print axioms nominal
#print axioms pay_groups
#print axioms pay_choices
end Gap287.G41.HB.Blend
end
