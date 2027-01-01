import Erdos287.DivisorTuples

/-! Public interface for the first Fourier factor and taper.
The operation back agrees definitionally with G41.Shift.diff. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

def back (f : ℤ → ℂ) (h : ℤ) : ℂ := f (h-1)-f h

def SmoothFactor (W U : ℝ) (F : ℤ → ℂ) : Prop :=
  ∀ j : ℕ, j ≤ 8 → ∀ h : ℤ, |(h:ℝ)| ≤ 10*W → ‖(back^[j]) F h‖ ≤ (U/W)^j

structure Taper (W : ℝ) (ω : ℤ → ℂ) : Prop where
  bounded : ∀ h, ‖ω h‖ ≤ 1
  one : ∀ h : ℤ, h ≠ 0 → |(h:ℝ)| ≤ W → ω h = 1
  zero : ∀ h : ℤ, 3*W < |(h:ℝ)| → ω h = 0

theorem smoothConst {z : ℂ} (h : ‖z‖ ≤ 1) {W U : ℝ} (wp : 0 < W) (up : 0 ≤ U) :
    SmoothFactor W U (fun _ => z) := by
  intro j _ k _
  have e (j : ℕ) : (back^[j]) (fun _ => (0:ℂ)) = fun _ => (0:ℂ) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih]
      funext
      simp [back]
  cases j with
  | zero => simpa using h
  | succ j =>
    rw [Function.iterate_succ_apply,show back (fun _ => z) = (fun _ => 0) by
      funext; simp [back],e,norm_zero]
    positivity

theorem back_sub (f g : ℤ → ℂ) (j : ℕ) :
    (back^[j]) (fun h => f h - g h) = (fun h => (back^[j]) f h - (back^[j]) g h) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    funext k
    simp only [Function.iterate_succ_apply',back]
    ring

theorem back_div (f : ℤ → ℂ) (z : ℂ) (j : ℕ) :
    (back^[j]) (fun h => f h / z) = (fun h => (back^[j]) f h / z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    funext k
    simp only [Function.iterate_succ_apply',back,sub_div]

#print axioms smoothConst
#print axioms back_sub
#print axioms back_div
end Gap287.G41.Double
