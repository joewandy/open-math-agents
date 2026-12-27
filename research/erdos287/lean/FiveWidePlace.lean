import FiveWideCells
import FivePlace

/-! The factor 4 multiplies the entire dilation. It does not increase
the multiplier that is chosen separately at each cell. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level
variable {g : Level} {l : ℕ} {j : Cell}

theorem WideValid.range (v : g.WideValid j) (δ : g.Dilation l) :
    (85/10^9)*g.K ≤ g.u*↑(4*base l j : ℕ) ∧ g.u*↑(4*base l j : ℕ) ≤ (872/10^9)*g.K := by
  have hi := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul δ.high v.rhi (Nat.cast_nonneg _) g.X_pos.le)
      v.hhi (Nat.cast_nonneg _) (mul_nonneg g.X_pos.le (by linarith [g.lp]))) g.up.le
  have lo := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul δ.low.le v.rlo.le (by linarith [g.lp]) (Nat.cast_nonneg _))
      v.hlo.le (by linarith [g.xp]) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) g.up.le
  simp only [base,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · linarith only [lo,g.X_identity,g.kp]
  · linarith only [hi,g.X_identity]

/-- The c bound is strict, leaving room for all five independent multipliers. -/
theorem wide_place {z : ℕ} (cop : (g.d*z).Coprime 165)
    (lo : (85/10^9)*g.K ≤ g.u*z) (hi : g.u*z ≤ (872/10^9)*g.K) :
    ∃ c : ℕ, 0 < c ∧ (c:ℝ) < 2000000*g.u ∧ 14 ∣ c ∧ g.Window (z*c) := by
  have up := g.up
  have kp := g.kp
  have zp : 0 < (z:ℝ) := pos_of_mul_pos_right
    ((mul_pos (by norm_num) kp).trans_le lo) up.le
  have small : 0 < 1/6-0.004/g.u :=
    sub_pos.mpr ((div_lt_iff₀ up).mpr (by linarith [g.one]))
  let s := (1/6-0.004/g.u)*g.K
  have sp : 0 < s := mul_pos small kp
  obtain ⟨c,dv,mod,low,high⟩ := crt_step cop (div_pos sp zp).le
  have bottom := (div_lt_iff₀ zp).mp low
  have top := mul_le_mul_of_nonneg_right high zp.le
  rw [add_mul,div_mul_cancel₀ _ zp.ne'] at top
  have gap : s+2310*z ≤ (1/6-0.001/g.u)*g.K := by
    unfold s
    field_simp
    linarith only [hi,kp]
  have upper := top.trans gap
  have us : (c:ℝ)*z ≤ g.K/6 := by
    refine upper.trans ?_
    linarith only [show 0 ≤ 0.001/g.u*g.K by positivity]
  have bound : (c:ℝ) < 2000000*g.u := by
    have a := mul_le_mul_of_nonneg_left us up.le
    have b := mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg c)
    apply lt_of_mul_lt_mul_right _ kp.le
    linarith only [a,b,mul_pos up kp]
  refine ⟨c,Nat.cast_pos.mp ((div_pos sp zp).trans low),bound,dv,
    dvd_mul_of_dvd_right dv _,?_,?_,?_⟩
  · rw [← Nat.mul_assoc]
    exact mod
  · rw [Nat.cast_mul,mul_comm (z:ℝ)]
    exact bottom
  · rw [Nat.cast_mul,mul_comm (z:ℝ)]
    exact upper

theorem WideValid.place (h : g.WideValid j) (δ : g.Dilation l)
    (room : g.M*g.x ≤ 90*g.L) :
    ∃ c : ℕ, 0 < c ∧ (c:ℝ) < 2000000*g.u ∧ 14 ∣ c ∧ g.Window (4*(base l j*c)) := by
  simp_rw [← Nat.mul_assoc 4 (base l j)]
  exact wide_place (h.modulus δ room) (h.range δ).1 (h.range δ).2

end Level

end Gap287.G23.Five
end
