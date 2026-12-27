import ReserveScale
import ReservePlacement

/-! The total log weight of the interval (90 L, 218 L] exceeds L.
The elementary bounds follow the argument of OddElementary, with no
additional project dependencies or prime-count assumptions. -/

noncomputable section
namespace Gap287.G23.Reserve
open Finset Real Five

variable {y L u : ℝ} {N : ℕ}

theorem theta_low (big : 3000000 ≤ y) : 0.65*y ≤ Chebyshev.theta y := by
  have affine {x : ℝ} (xp : 0 < x) : log x ≤ x/1024 + 7 := by
    have cmp := log_le_self (show 0 ≤ x/1024 by positivity)
    rw [log_div xp.ne' (by norm_num), show (1024:ℝ) = 2^10 by norm_num, log_pow] at cmp
    norm_num at cmp
    linarith only [cmp,log_two_lt_d9]
  have yp : 0 < y := by linarith
  have sq := Real.sq_sqrt yp.le
  have sp : 0 < √y := Real.sqrt_pos.mpr yp
  have size : 1500 ≤ √y := by nlinarith only [sq,sp,big]
  have logy : log y ≤ 0.015*√y := by
    have e := log_pow (√y) 2
    rw [sq] at e
    norm_num at e
    linarith only [e,affine sp,size]
  have err := mul_le_mul_of_nonneg_left logy sp.le
  have main := mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ y-1 by linarith)
  have l := affine (show 0 < y+2 by linarith)
  linarith only [Chebyshev.theta_ge' (x := y) (by linarith), main, err, l, sq, big]

def labels (L : ℝ) : Finset ℕ := ⌊218*L⌋₊.primesLE \ ⌊90*L⌋₊.primesLE

theorem label_spec (s : Scale L u) {j : ℕ} (hj : j ∈ labels L) : Label (cutoff L u) j := by
  obtain ⟨up,out⟩ := mem_sdiff.mp hj
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp up
  have lt : ⌊90*L⌋₊ < j := lt_of_not_ge fun h => out (Nat.mem_primesLE.mpr ⟨h,pr⟩)
  have lp := s.lp
  have above : 90*L < j := (Nat.floor_lt (by positivity)).mp lt
  have high : (j:ℝ) ≤ 218*L := (Nat.le_floor_iff (by positivity)).mp le
  have lower := mul_le_mul_of_nonneg_left
    (one_le_mul_of_one_le_of_one_le s.min s.width_one) lp.le
  refine ⟨pr,?_,?_⟩
  · exact_mod_cast (by linarith only [above,s.one] : (13:ℝ) < j)
  · unfold cutoff
    linarith only [high,lower,lp]

theorem label_mass (s : Scale L u) : L < ∑ j ∈ labels L, log (j:ℝ) := by
  have lp := s.lp
  have big : 3000000 ≤ 218*L := by
    have cmp := pow_le_pow_left₀ (by norm_num) s.large 2
    linarith only [cmp,s.leads]
  have high := Chebyshev.theta_le_log4_mul_x (x := 90*L) (by positivity)
  have l4 : log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  have cmp := mul_le_mul_of_nonneg_right l4 lp.le
  have sub := Nat.primesLE_mono (Nat.floor_mono (show 90*L ≤ 218*L by linarith))
  rw [labels,sum_sdiff_eq_sub sub,← Chebyshev.theta_eq_sum_primesLE,
    ← Chebyshev.theta_eq_sum_primesLE]
  linarith only [high,cmp,theta_low big,lp]

theorem label_product (s : Scale (log N) u) :
    N < ∏ j ∈ labels (log N), j := by
  have pos (j : ℕ) (hj : j ∈ labels (log N)) : (0:ℝ) < j :=
    by exact_mod_cast (label_spec s hj).1.pos
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_prod,← log_lt_log_iff (log_numbers s).np (prod_pos pos),
    log_prod (fun j hj => (pos j hj).ne')]
  exact label_mass s

#print axioms theta_low
#print axioms label_spec
#print axioms label_mass
#print axioms label_product
end Gap287.G23.Reserve
end
