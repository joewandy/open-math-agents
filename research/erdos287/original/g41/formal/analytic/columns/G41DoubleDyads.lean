import G41DoublePhi
import Mathlib.Data.Nat.Log

/-! Clamped dyadic cells for the two true rectangular sides. Points
below the lower clamp still belong to the finite axes. Only the
nonzero short support needs the cutoff to attain one. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

open Erdos287

namespace Dyads
variable {k j n : ℕ} {L U : ℝ}

abbrev Bins (k : ℕ) := Fin (k+1) × Fin (k+1)
def tag (k n : ℕ) : Fin (k+1) := ⟨min (Nat.log 2 n) k,Nat.lt_succ_of_le (min_le_right _ _)⟩
def scale (L : ℝ) (a : Fin (k+1)) := max L ((2:ℝ)^a.val)
def axis (C : ℝ) := Icc (1:ℤ) (⌈5*C⌉₊:ℤ)
def pad (j : ℕ) (D C : ℝ) (c z : ℤ) :=
  DICutoff.phi j (c/C) * DICutoff.phi j (z/D)

theorem bins (k : ℕ) : Fintype.card (Bins k) = (k+1)^2 := by
  simp [Bins,pow_two]

theorem scaleOne (L : ℝ) (a : Fin (k+1)) : 1 ≤ scale L a :=
  le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (le_max_right _ _)

theorem scaleLow (L : ℝ) (a : Fin (k+1)) : L ≤ scale L a := le_max_left _ _

theorem scaleHigh (n : ℕ) (k : ℕ) (np : 0 < n) (h : L ≤ U) (u : (n:ℝ) ≤ U) :
    scale L (tag k n) ≤ U := by
  refine max_le h (le_trans ?_ u)
  have e : 2^(tag k n).val ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide) (min_le_left _ _)) (Nat.pow_log_le_self _ np.ne')
  exact_mod_cast e

theorem small (L : ℝ) (h : n < 2^k) : (n:ℝ) ≤ 2 * scale L (tag k n) := by
  have e : (tag k n).val = Nat.log 2 n := by
    by_cases p : n = 0
    · simp [p,tag]
    exact min_eq_left (Nat.log_lt_of_lt_pow p h).le
  have m : n < 2^(Nat.log 2 n + 1) :=
    Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  rw [e,mul_comm,← pow_succ]
  exact_mod_cast m.le

theorem inside (L : ℝ) (np : 0 < n) (h : n < 2^k) :
    (n:ℤ) ∈ axis (scale L (tag k n)) := by
  have a := scaleOne L (tag k n)
  have b : (n:ℝ) ≤ (⌈5*scale L (tag k n)⌉₊:ℝ) :=
    le_trans (by linarith only [a,small L h]) (Nat.le_ceil _)
  exact mem_Icc.mpr ⟨by exact_mod_cast (show 1 ≤ n from np),by exact_mod_cast b⟩

theorem phi (j : ℕ) (np : 0 < n) (h : n < 2^k) (m : L ≤ n) :
    DICutoff.phi j ((n:ℤ) / scale L (tag k n)) = 1 := by
  have a := scaleOne L (tag k n)
  have r := zero_lt_one.trans_le a
  apply DICutoff.phi_eq_one
  rw [Int.cast_natCast]
  exact ⟨(one_le_div r).mpr (scaleHigh n k np m le_rfl),
    (div_le_iff₀ r).mpr (by linarith only [small L h,a])⟩

#print axioms bins
#print axioms inside
#print axioms phi
end Dyads
end Gap287.G41.Double
