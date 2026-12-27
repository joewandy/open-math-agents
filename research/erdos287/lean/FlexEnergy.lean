import FlexProduct

/-!
A separate pointwise transfer for the product arrays. Any energy estimate
for the original surviving labels loses at most the square of the cap.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {ι : Type*} {p D : ℕ} {M Z : ℝ} {S : Finset ι} {f g : ι → ZMod p}

theorem centered_multiple (x : ZMod p) (m : ℕ) :
    ((m:ZMod p)*x).valMinAbs.natAbs ≤ m*x.valMinAbs.natAbs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Nat.succ_mul]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans
      ((Int.natAbs_add_le _ _).trans (Nat.add_le_add_right ih _))

theorem normalized_multiple [NeZero p] (x : ZMod p) {m : ℕ} (cap : (m:ℝ) ≤ M) :
    ((((m:ZMod p)*x).valMinAbs:ℝ)/p)^2 ≤ M^2*((x.valMinAbs:ℝ)/p)^2 := by
  have q := (Nat.cast_le (α := ℝ)).mpr (centered_multiple x m)
  rw [Nat.cast_natAbs,Int.cast_abs,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs] at q
  have cmp := q.trans (mul_le_mul_of_nonneg_right cap (abs_nonneg _))
  have sq := pow_le_pow_left₀ (abs_nonneg _) cmp 2
  rw [sq_abs,mul_pow,sq_abs] at sq
  rw [div_pow,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right sq (by positivity)

variable [NeZero p]

theorem energy_transfer (rel : Related D S g f) (cap : (D:ℝ) ≤ M) (h : ZMod p) :
    phaseEnergy S f h ≤ M^2 * phaseEnergy S g h := by
  rw [phaseEnergy,phaseEnergy,mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨m,bd,eq⟩ := rel j hj
  rw [← eq,mul_left_comm h (m:ZMod p)]
  exact normalized_multiple _ ((Nat.cast_le.mpr bd).trans cap)

theorem energy_lower (rel : Related D S g f) (cap : (D:ℝ) ≤ M) (mp : 0 < M)
    (old : ∀ h, h ≠ 0 → M^2*Z ≤ phaseEnergy S f h) (h : ZMod p) (nz : h ≠ 0) :
    Z ≤ phaseEnergy S g h :=
  le_of_mul_le_mul_left ((old h nz).trans (energy_transfer rel cap h)) (by positivity)

theorem energy_inverse [Fact p.Prime] (i H : ι → ℕ)
    (choose : ∀ j ∈ S, (i j:ℝ) ≤ M ∧ ¬p ∣ i j) (mp : 0 < M)
    (old : ∀ h, h ≠ 0 → M^2*Z ≤ phaseEnergy S (fun j => (H j:ZMod p)⁻¹) h)
    (h : ZMod p) (nz : h ≠ 0) :
    Z ≤ phaseEnergy S (fun j => ((i j * H j:ℕ):ZMod p)⁻¹) h := by
  have rel := reciprocal (p := p) (D := ⌊M⌋₊) i H (C := S) fun j hj =>
    ⟨Nat.le_floor (choose j hj).1,(choose j hj).2⟩
  exact energy_lower rel (Nat.floor_le mp.le) mp old h nz

#print axioms centered_multiple
#print axioms normalized_multiple
#print axioms energy_transfer
#print axioms energy_lower
#print axioms energy_inverse
end Gap287.G23.Flex
end
