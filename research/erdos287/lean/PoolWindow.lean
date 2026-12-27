import Mathlib

/-! Exact integer endpoints for the interval and a lower bound on
the number of admissible consecutive multipliers. -/
namespace Gap287.G23.DoublePool
open Finset

def value (H k : ℕ) := 1+k*H

def first (Y u H : ℕ) : ℕ := (Nat.sqrt ((Y-1)/u) - 1)/H + 1

def window (Y u H : ℕ) := Ico (first Y u H) (first (11*Y+1) (10*u) H)

variable {Y u H k m x y : ℕ}

theorem value_mono (H : ℕ) : Monotone (value H) :=
  fun _ _ le => Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem value_strict (step : 0 < H) : StrictMono (value H) :=
  fun _ _ lt => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt step) _

theorem first_pos (Y u H : ℕ) : 1 ≤ first Y u H := Nat.succ_pos _

theorem below_iff (pos : 0 < u) (gap : u < Y) (step : 0 < H) :
    u*(value H k)^2 < Y ↔ k < first Y u H := by
  have ht : 1 ≤ Nat.sqrt ((Y-1)/u) := by
    rw [Nat.le_sqrt',Nat.le_div_iff_mul_le pos,one_pow,one_mul]
    omega
  rw [first,Nat.lt_succ_iff,Nat.le_div_iff_mul_le step]
  have border : u*(value H k)^2 < Y ↔ value H k ≤ Nat.sqrt ((Y-1)/u) := by
    rw [Nat.le_sqrt',Nat.le_div_iff_mul_le pos,mul_comm u]
    omega
  rw [border,value]
  omega

theorem window_iff (pos : 0 < u) (gap : u < Y) (step : 0 < H) :
    k ∈ window Y u H ↔ Y ≤ u*(value H k)^2 ∧ 10*u*(value H k)^2 ≤ 11*Y := by
  rw [window,mem_Ico,← not_lt,← below_iff pos gap step,not_lt,
    ← below_iff (by omega : 0 < 10*u) (by omega : 10*u < 11*Y+1) step,Nat.lt_succ_iff]

theorem add_square (x y : ℕ) : 20*(x+y)^2 ≤ 21*x^2 + 420*y^2 := by
  zify
  nlinarith only [sq_nonneg ((x:ℤ) - 20*y)]

theorem overshoot (below : u*x^2 < Y) (room : 420*u*y^2 ≤ Y) :
    10*u*(x+y)^2 ≤ 11*Y := by
  have bd := Nat.mul_le_mul_left u (add_square x y)
  linarith only [below,room,bd]

theorem run (pos : 0 < u) (gap : u < Y) (step : 0 < H)
    (room : 420*u*(m*H)^2 ≤ Y) :
    Ico (first Y u H) (first Y u H + m) ⊆ window Y u H := by
  intro k hk
  obtain ⟨lo,hi⟩ := mem_Ico.mp hk
  have one := first_pos Y u H
  have low : Y ≤ u*(value H k)^2 :=
    le_of_not_gt (fun lt => Nat.not_lt_of_le lo ((below_iff pos gap step).mp lt))
  have prev := (below_iff pos gap step (k:=first Y u H-1)).mpr (by omega)
  have le : value H k ≤ value H (first Y u H-1)+m*H := by
    rw [show value H (first Y u H-1) = 1+(first Y u H-1)*H from rfl,add_assoc,← add_mul]
    exact value_mono H (show k ≤ first Y u H-1+m by omega)
  exact (window_iff pos gap step).mpr ⟨low,
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)).trans (overshoot prev room)⟩

theorem count (pos : 0 < u) (gap : u < Y) (step : 0 < H)
    (room : 420*u*(m*H)^2 ≤ Y) : m ≤ #(window Y u H) := by
  simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using
    card_le_card (run pos gap step room)

#print axioms value_mono
#print axioms value_strict
#print axioms first_pos
#print axioms below_iff
#print axioms window_iff
#print axioms add_square
#print axioms overshoot
#print axioms run
#print axioms count
end Gap287.G23.DoublePool
