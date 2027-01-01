import G27Projection
import G40Core
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! G40's integral short-row threshold, grid, and endpoints for the assigned family. -/
namespace Gap287.G41.Grid
open Finset Real
open scoped Classical

set_option maxHeartbeats 1800000

def s (M : ℕ) : ℕ := Nat.log 2 M
def u (M : ℕ) : ℕ := Nat.log 2 (s M)

/-- Cardinality of the image, so coincident rational subset sums count just once. -/
def sums (w : ℕ) : ℕ := (((Ioc (w/2) w).powerset).image G27.rs).card

noncomputable def dyadic (M : ℕ) : Finset ℕ :=
  (Icc 1 (u M / 16)).filter fun w => ∃ j : ℕ, w = 2^j

noncomputable def B (M : ℕ) : ℝ :=
  ∑ w ∈ dyadic M, (Nat.clog 2 (sums w):ℝ) / w

noncomputable def K (M : ℕ) : ℕ :=
  10^11 * ⌈(s M:ℝ) * u M / B M⌉₊

noncomputable def h (M : ℕ) : ℕ := ⌊(M:ℝ) ^ (0.501:ℝ)⌋₊
noncomputable def P (M : ℕ) : ℕ := Nat.lcmUpto (h M)
def start (M : ℕ) : ℕ := 83*M / 250

variable {M w p i r : ℕ}

theorem sumsLower (hw : 0 < w) : 1 < sums w := by
  have h : w ∈ Ioc (w/2) w := mem_Ioc.mpr (by omega)
  have nonzero : G27.rs ∅ ≠ G27.rs {w} := by
    simp [G27.rs]
    exact (show (0:ℚ) < w by exact_mod_cast hw).ne
  exact one_lt_card.mpr ⟨_,mem_image_of_mem G27.rs (mem_powerset.mpr (empty_subset _)),
    _,mem_image_of_mem G27.rs (mem_powerset.mpr (singleton_subset_iff.mpr h)),nonzero⟩

theorem sumsUpper (w : ℕ) : Nat.clog 2 (sums w) ≤ w := by
  apply Nat.clog_le_of_le_pow
  apply card_image_le.trans
  rw [card_powerset, Nat.card_Ioc]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

theorem width (hd : 16 ≤ u M) : 0 < B M ∧ B M ≤ u M := by
  constructor
  · apply sum_pos' (fun _ _ => by positivity)
    have pos := Nat.clog_pos (by decide : 1 < 2) (sumsLower (by decide : 0 < 1))
    refine ⟨1,mem_filter.mpr ⟨mem_Icc.mpr (by omega), 0, rfl⟩,?_⟩
    exact div_pos (by exact_mod_cast pos) (by norm_num)
  · have less : (dyadic M).card ≤ u M := by
      apply (card_le_card (filter_subset _ _)).trans
      rw [Nat.card_Icc]
      omega
    apply le_trans (sum_le_card_nsmul _ _ (1:ℝ) ?_)
    · simpa using (show ((dyadic M).card:ℝ) ≤ u M by exact_mod_cast less)
    intro w hw
    have wp := (mem_Icc.mp (mem_filter.mp hw).1).1
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast sumsUpper w)

/-- This one-sided cutoff bound is sufficient for compulsory retention. -/
theorem retain (hd : 16 ≤ u M) : s M ≤ K M := by
  obtain ⟨pos,le⟩ := width hd
  have under : (s M:ℝ) ≤ (s M:ℝ)*u M / B M :=
    (le_div_iff₀ pos).mpr (mul_le_mul_of_nonneg_left le (by positivity))
  have rounded : s M ≤ ⌈(s M:ℝ) * u M / B M⌉₊ := by
    exact_mod_cast under.trans (Nat.le_ceil _)
  exact rounded.trans (Nat.le_mul_of_pos_left _ (by decide))

theorem binary (mp : 0 < M) : log (M:ℝ) < (s M:ℝ) + 1 := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have r := log_lt_log (show (0:ℝ) < M by exact_mod_cast mp)
    (show (M:ℝ) < 2^(s M + 1) by exact_mod_cast h)
  rw [log_pow] at r
  push_cast at r
  exact r.trans_le (mul_le_of_le_one_right (by positivity)
    (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

theorem height (mp : 0 < M) (hi : i^2 ≤ M) : i ≤ h M := by
  apply Nat.le_floor
  apply le_trans _ (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ M from mp))
    (by norm_num : (1/2:ℝ) ≤ 0.501))
  rw [← sqrt_eq_rpow, le_sqrt (by positivity) (by positivity)]
  exact_mod_cast hi

theorem positive (mp : 0 < M) : 0 < h M := height mp (by simpa)

theorem square (mp : 0 < M) : M < (h M + 1)^2 := by
  by_contra! bad
  exact Nat.not_succ_le_self _ (height mp bad)

theorem noLarge (mp : 0 < M) (hp : p.Prime) (hd : h M < p^i) :
    ¬ p^i ∣ P M := G27.smallGrid (positive mp) hp hd

theorem support (M : ℕ) : P M ∣ ∏ j ∈ Icc 1 (h M), j :=
  lcm_dvd fun _ hj => dvd_prod_of_mem id hj

theorem inside (a : 0 < i) (c : i ≤ h M) : i ∣ P M :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨a,c⟩)

/-- The individual prime powers of 42·30^r divide the grid. -/
theorem endpoint (hr : 3 ≤ r) : 42*30^r ∣ P (42*30^r) := by
  have mp : 0 < 42*30^r := by positivity
  have cap : 5^(r+1) ≤ h (42*30^r) := by
    apply height mp
    rw [← pow_mul, mul_comm (r+1), pow_mul, pow_succ, mul_comm]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have two := inside (show 0 < 2^(r+1) by positivity)
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 5) _).trans cap)
  have three := inside (show 0 < 3^(r+1) by positivity)
    ((Nat.pow_le_pow_left (by decide : 3 ≤ 5) _).trans cap)
  have five := inside (show 0 < 5^r by positivity)
    ((Nat.pow_le_pow_right (by decide) (Nat.le_succ r)).trans cap)
  have seven := inside (show 0 < 7 by decide)
    ((show 7 ≤ 5^3 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (show 3 ≤ r+1 by omega)).trans cap))
  have pair : Nat.Coprime (2^(r+1)) (3^(r+1)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have third : Nat.Coprime (2^(r+1)*3^(r+1)) (5^r) :=
    (((show Nat.Coprime 2 5 by decide).pow_left _).mul_left
      ((show Nat.Coprime 3 5 by decide).pow_left _)).pow_right _
  have last : Nat.Coprime (2^(r+1)*3^(r+1)*5^r) 7 :=
    (((show Nat.Coprime 2 7 by decide).pow_left _).mul_left
      ((show Nat.Coprime 3 7 by decide).pow_left _)).mul_left
      ((show Nat.Coprime 5 7 by decide).pow_left _)
  have all := last.mul_dvd_of_dvd_of_dvd
    (third.mul_dvd_of_dvd_of_dvd (pair.mul_dvd_of_dvd_of_dvd two three) five) seven
  rwa [show 2^(r+1)*3^(r+1)*5^r*7 = 42*30^r by
    rw [pow_succ,pow_succ,show (30:ℕ) = 2*3*5 by decide, mul_pow,mul_pow]; ring] at all

theorem exactStart (hr : 3 ≤ r) : start (42*30^r)*250 = 83*(42*30^r) := by
  have d : 250 ∣ 30^r := dvd_trans (by decide : 250 ∣ 30^3) (pow_dvd_pow 30 hr)
  exact Nat.div_mul_cancel (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d 42) 83)

theorem reference (hr : 3 ≤ r) : start (42*30^r) ∣ P (42*30^r) := by
  have mp : 0 < 42*30^r := by positivity
  have h : 83^2 ≤ 42*30^r :=
    (by decide : 83^2 ≤ 42*30^3).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) hr))
  have mem := inside (by decide : 0 < 83) (height mp h)
  have co : Nat.Coprime 83 (42*30^r) := (Nat.Coprime.mul_right
    (by decide : Nat.Coprime 83 42) ((by decide : Nat.Coprime 83 30).pow_right _))
  exact (Nat.div_dvd_of_dvd (show 250 ∣ 83*(42*30^r) from
    ⟨start (42*30^r), by rw [Nat.mul_comm 250]; exact (exactStart hr).symm⟩)).trans
    (co.mul_dvd_of_dvd_of_dvd mem (endpoint hr))

theorem position (hr : 3 ≤ r) :
    2 ≤ start (42*30^r) ∧ 100*start (42*30^r) ≤ 37*(42*30^r) := by
  have e := exactStart hr
  have : 0 < 30^r := by positivity
  omega

#print axioms sumsLower
#print axioms sumsUpper
#print axioms width
#print axioms retain
#print axioms binary
#print axioms height
#print axioms positive
#print axioms square
#print axioms noLarge
#print axioms support
#print axioms inside
#print axioms endpoint
#print axioms exactStart
#print axioms reference
#print axioms position
end Gap287.G41.Grid
