import FiveCells

/-! Place the five centers by solving the two congruences and rounding once. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level
variable {g : Level} {l : ℕ} {j : Cell}

/-- This is the entire CRT loss measured in the multiplier c. -/
theorem crt_step {z : ℕ} (cop : z.Coprime 165) {y : ℝ} (yn : 0 ≤ y) :
    ∃ c : ℕ, 14 ∣ c ∧ z*c ≡ 31 [MOD 165] ∧ y < c ∧ (c:ℝ) ≤ y+2310 := by
  have h := cop.mul_left (by decide : Nat.Coprime 14 165)
  obtain ⟨a,⟨small,rep⟩,_⟩ := Signs.class_unique 31 (by decide) h
  obtain ⟨t,lo,hi,mod⟩ := Signs.next_parameter (by decide) small ⌊y/14⌋₊
  refine ⟨14*t,Nat.dvd_mul_right _ _,?_,?_,?_⟩
  · rw [← Nat.mul_assoc]
    exact (rep _).mpr mod
  · have right : y/14 < t := (Nat.floor_lt (by positivity)).mp lo
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [right]
  · have le := (Nat.cast_le (α := ℝ)).mpr hi
    push_cast at le ⊢
    linarith only [le,Nat.floor_le (show 0 ≤ y/14 by positivity)]

theorem X_identity (g : Level) : g.X*(10^9*g.u*g.L*g.x) = g.K := by
  exact div_mul_cancel₀ _ (mul_pos (mul_pos (mul_pos (by norm_num) g.up) g.lp) g.xp).ne'

theorem X_pos (g : Level) : 0 < g.X :=
  div_pos g.kp (mul_pos (mul_pos (mul_pos (by norm_num) g.up) g.lp) g.xp)

theorem Valid.range (v : g.Valid j) (δ : g.Dilation l) :
    (85/10^9)*g.K ≤ g.u*base l j ∧ g.u*base l j ≤ (218/10^9)*g.K := by
  have hi := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul δ.high v.rhi (Nat.cast_nonneg _) g.X_pos.le)
      v.hhi (Nat.cast_nonneg _) (mul_nonneg g.X_pos.le (by linarith [g.lp]))) g.up.le
  have lo := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul δ.low.le v.rlo.le (by linarith [g.lp]) (Nat.cast_nonneg _))
      v.hlo.le (by linarith [g.xp]) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) g.up.le
  simp only [base,Nat.cast_mul]
  constructor
  · linarith only [lo,g.X_identity,g.kp]
  · linarith only [hi,g.X_identity]

structure Window (g : Level) (t : ℕ) : Prop where
  div : 14 ∣ t
  mod : g.d*t ≡ 31 [MOD 165]
  low : (1/6-0.004/g.u)*g.K < t
  high : (t:ℝ) ≤ (1/6-0.001/g.u)*g.K

/-- The c bound is strict, leaving room for all five independent multipliers. -/
theorem place {z : ℕ} (cop : (g.d*z).Coprime 165)
    (lo : (85/10^9)*g.K ≤ g.u*z) (hi : g.u*z ≤ (218/10^9)*g.K) :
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

theorem Valid.place (h : g.Valid j) (δ : g.Dilation l) :
    ∃ c : ℕ, 0 < c ∧ (c:ℝ) < 2000000*g.u ∧ 14 ∣ c ∧ g.Window (base l j*c) :=
  Level.place (h.modulus δ) (h.range δ).1 (h.range δ).2

end Level

end Gap287.G23.Five
end
