import Mathlib

/-! Encode a centered frequency by an integer displacement and a bounded multiple. -/

noncomputable section
namespace Gap287.G23.Tail
open Finset Real
open scoped Classical

variable {N Q M : ℕ} [NeZero Q]

theorem lift (z : ZMod Q) {B : ℝ} {y : ℤ}
    (cut : (N:ℝ)/16 < |(z.valMinAbs:ℝ)|)
    (width : B ≤ (N:ℝ)/16) (close : |(z.valMinAbs:ℝ) - y| < B) :
    0 < y.natAbs ∧ y.natAbs < Q ∧ (y-z.valMinAbs).natAbs ≤ N := by
  have cen : 2*z.valMinAbs.natAbs ≤ Q := by
    have := z.natAbs_valMinAbs_le
    omega
  have cen' : 2 * |(z.valMinAbs:ℝ)| ≤ (Q:ℝ) := by
    have e : 2*|z.valMinAbs| ≤ (Q:ℤ) := by rw [← Int.natCast_natAbs]; omega
    exact_mod_cast e
  have tri := abs_sub_abs_le_abs_sub (z.valMinAbs:ℝ) y
  have tri' := abs_sub_abs_le_abs_sub (y:ℝ) z.valMinAbs
  rw [abs_sub_comm (y:ℝ)] at tri'
  have yl : 0 < |(y:ℝ)| := by linarith
  have yh : |(y:ℝ)| < (Q:ℝ) := by linarith
  have yd : |(y:ℝ) - (z.valMinAbs:ℝ)| ≤ (N:ℝ) := by
    rw [abs_sub_comm]
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  have l : (0:ℤ) < |y| := by exact_mod_cast yl
  have h : |y| < (Q:ℤ) := by exact_mod_cast yh
  have c : |y-z.valMinAbs| ≤ (N:ℤ) := by exact_mod_cast yd
  simp only [← Int.natCast_natAbs] at l h c
  omega

theorem code (z : ZMod Q) {d : ℕ} {y : ℤ}
    (pd : 0 < d) (dm : d ≤ M)
    (yn : y.natAbs < Q) (dist : (y-z.valMinAbs).natAbs ≤ N)
    (dv : Q ∣ d*y.natAbs) :
    ∃ w : ℕ × ℤ × ℤ,
      w ∈ Icc 1 M ×ˢ Icc (-(M:ℤ)) (M:ℤ) ×ˢ Icc (-(N:ℤ)) (N:ℤ) ∧
      (w.1:ℤ)*(z.valMinAbs+w.2.2) = Q*w.2.1 := by
  have dd : (Q:ℤ) ∣ (d:ℤ)*y := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul]
    simpa using dv
  obtain ⟨a, ha⟩ := dd
  have ac : a.natAbs ≤ M := by
    apply le_of_mul_le_mul_left _ (NeZero.pos Q)
    have e := congrArg Int.natAbs ha
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at e
    rw [← e, mul_comm Q]
    exact Nat.mul_le_mul dm yn.le
  refine ⟨(d,a,y-z.valMinAbs), ?_, ?_⟩
  · simp only [mem_product,mem_Icc]
    omega
  · simpa using ha

omit [NeZero Q] in
theorem count_codes {S : Finset (ZMod Q)} (hn : 1 ≤ N) (hm : 1 ≤ M)
    (codes : ∀ z ∈ S, ∃ w : ℕ × ℤ × ℤ,
      w ∈ Icc 1 M ×ˢ Icc (-(M:ℤ)) (M:ℤ) ×ˢ Icc (-(N:ℤ)) (N:ℤ) ∧
      (w.1:ℤ)*(z.valMinAbs+w.2.2) = Q*w.2.1) :
    #S ≤ M * ((3*M)*(3*N)) := by
  choose! f mem eq using codes
  refine le_trans (card_le_card_of_injOn f (fun z hz => mem z hz) ?_) ?_
  · intro z hz z' hz' e
    have h := eq z hz
    have hp : 1 ≤ (f z').1 := (mem_Icc.mp (mem_product.mp (mem z' hz')).1).1
    rw [e, ← eq z' hz'] at h
    have ha := mul_left_cancel₀ (show ((f z').1:ℤ) ≠ 0 by omega) h
    have hb := add_right_cancel ha
    simpa only [ZMod.coe_valMinAbs] using congrArg (fun a : ℤ => (a : ZMod Q)) hb
  · simp only [card_product, Nat.card_Icc, Int.card_Icc]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))

#print axioms lift
#print axioms code
#print axioms count_codes
end Gap287.G23.Tail
end
