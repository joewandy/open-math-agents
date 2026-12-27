import OuterArray
import OuterRow

/-!
The original array has enough phase energy for both the factorial
denominator and arbitrary cell-dependent multipliers after losses.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real Rect Flex Five
open scoped Classical

def array (L u : ℝ) (A : Finset ℕ) (D : Finset Cell) :=
  (A ×ˢ top L u) \ D

variable {L u : ℝ} {p : ℕ} {A : Finset ℕ} {D : Finset Cell}
    {m : Cell → ℕ} (s : Five.Scale L u)

theorem as_grid (l : Family L u) : array L u A D ⊆ grid l A D :=
  sdiff_subset_sdiff (product_subset_product (Subset.refl A) subset_union_left) (Subset.refl _)

include s

theorem loss_small : (loss L u:ℝ) ≤ a L := by
  have up := s.up
  have bp := s.bp
  have den : 1 ≤ 10^72*u^6*(b L)^3 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ s.min))
      (one_le_pow₀ (by linarith only [s.b_low]))
  have := s.ap
  unfold loss
  exact (Nat.floor_le (by positivity)).trans (div_le_self s.ap.le den)

theorem erosion (bank : Bank L p A) (limitD : (#D:ℝ) ≤ tolerance L u) :
    32*#D ≤ #A * #(top L u) := by
  have row := (div_le_iff₀ s.ep).mp bank.2
  have high := (le_div_iff₀ s.ep).mp limitD
  have h := mul_le_mul row (top_large s) (by have := s.ap; positivity)
    (by have := s.ep; positivity)
  have k := mul_le_mul_of_nonneg_right (loss_small s) s.lp.le
  have rt : 32*(#D:ℝ) ≤ #A * (#(top L u):ℝ) := by
    apply le_of_mul_le_mul_right _ s.ep
    linarith only [high,h,k,mul_pos s.lp s.ap]
  exact_mod_cast rt

theorem margin (bank : Bank L p A) :
    (limit u)^2 * depth L u ≤ (#A:ℝ) * #(top L u) / (128*(width L u)^2) := by
  have hi : 1 ≤ (#(top L u):ℝ) := by linarith only [top_large s,s.large,s.a_low]
  have xp := s.width_pos
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg _) hi)
  have row := (div_le_iff₀ s.ep).mp bank.2
  apply le_of_mul_le_mul_right _ s.ep
  have phase := phase_room s
  unfold depth bound
  unfold bound at phase
  linarith only [phase,s.lp,row]

theorem bank_energy [Fact p.Prime] (big : bound L u < p) (lg : log p ≤ L)
    (bank : Bank L p A) (limitD : (#D:ℝ) ≤ tolerance L u)
    (small : choices u m (array L u A D)) (h : ZMod p) (nz : h ≠ 0) :
    depth L u ≤ phaseEnergy (array L u A D) (term p (changed m)) h := by
  have old (z : ZMod p) (neq : z ≠ 0) :
      (limit u)^2 * depth L u ≤ phaseEnergy (array L u A D)
        (fun i => ((i.1*i.2:ℕ):ZMod p)⁻¹) z := by
    have rect := outer_array s (Fact.out : p.Prime) big lg bank
    have en := rect.energy s.width_pos neq (erosion s bank limitD)
    simpa only [array,phaseEnergy,Rect.energy,center,one_mul,div_eq_mul_inv] using
      (margin s bank).trans en
  have lt : limit u < p := (le_mul_of_one_le_right (limit_pos s.min).le s.width_one).trans_lt big
  have indiv (i) (hi : i ∈ array L u A D) : (m i:ℝ) ≤ limit u ∧ ¬p ∣ m i :=
    ⟨(small i hi).2,fun dv => ((small i hi).2.trans_lt lt).not_ge
      (by exact_mod_cast Nat.le_of_dvd (small i hi).1 dv)⟩
  unfold term changed
  simpa only [mul_left_comm] using
    energy_inverse m (fun i => i.1*i.2) indiv (limit_pos s.min) old h nz

#print axioms as_grid
#print axioms loss_small
#print axioms erosion
#print axioms margin
#print axioms bank_energy
end Gap287.G23.Outer
end
