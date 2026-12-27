import OddCover

/-!
A bank is the set of attained residues from a row collection. Use all
distinct values with equal weight. Orthogonality bounds its squared
Fourier sum exactly by the size of this image times the modulus.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real Rect OddSupport
open scoped Classical

variable {ι : Type*} {p : ℕ}

def reach (C : Finset ι) (f : ι → ZMod p) := C.powerset.image fun V => ∑ i ∈ V, f i

theorem mem_reach {C : Finset ι} {f : ι → ZMod p} {t : ZMod p} :
    t ∈ reach C f ↔ ∃ V ⊆ C, ∑ i ∈ V, f i = t := by
  simp only [reach,mem_image,mem_powerset]

theorem reach_pos (C : Finset ι) (f : ι → ZMod p) : 0 < #(reach C f) :=
  card_pos.mpr ⟨0,mem_reach.mpr ⟨∅,empty_subset _,sum_empty⟩⟩

variable [NeZero p]

def wave (S : Finset (ZMod p)) (h : ZMod p) : ℂ :=
  ∑ s ∈ S, ZMod.stdAddChar (h*s)

theorem wave_zero (S : Finset (ZMod p)) : wave S 0 = (#S:ℂ) := by
  simp only [wave,zero_mul,AddChar.map_zero_eq_one,sum_const,nsmul_eq_mul,mul_one]

theorem wave_square (S : Finset (ZMod p)) (h : ZMod p) :
    ((‖wave S h‖^2:ℝ):ℂ) = ∑ s ∈ S, ∑ t ∈ S, ZMod.stdAddChar (h*(s-t)) := by
  rw [Complex.sq_norm,← Complex.mul_conj,wave,map_sum,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,mul_sub,sub_eq_add_neg]

theorem wave_energy (S : Finset (ZMod p)) :
    (∑ h : ZMod p, ‖wave S h‖^2) = (p:ℝ)*#S := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [wave_square]
  rw [sum_comm]
  calc
    _ = ∑ _s ∈ S, (p:ℂ) := by
      refine sum_congr rfl fun s hs => ?_
      rw [sum_comm]
      simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card,sub_eq_zero]
      simp [hs]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; push_cast; ring

variable {S T : Finset (ZMod p)} {Z : ℝ}

theorem wave_partial (F : Finset (ZMod p)) (lo : (p:ℝ) ≤ exp Z * #S) :
    ∑ h ∈ F, ‖wave S h‖^2 ≤ exp Z * (#S:ℝ)^2 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun _ _ _ => sq_nonneg _)) ?_
  rw [wave_energy,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg _)

theorem wave_pair (F : Finset (ZMod p))
    (lo : (p:ℝ) ≤ exp Z * #S) (hi : (p:ℝ) ≤ exp Z * #T) :
    ∑ h ∈ F, ‖wave S h‖*‖wave T h‖ ≤ exp Z * (#S:ℝ)*#T := by
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => by positivity) (by positivity)).mp
  refine (sum_mul_sq_le_sq_mul_sq F (fun h => ‖wave S h‖) (fun h => ‖wave T h‖)).trans ?_
  refine (mul_le_mul (wave_partial F lo) (wave_partial F hi)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

#print axioms mem_reach
#print axioms reach_pos
#print axioms wave_zero
#print axioms wave_square
#print axioms wave_energy
#print axioms wave_partial
#print axioms wave_pair
end Gap287.G23.Outer
end
