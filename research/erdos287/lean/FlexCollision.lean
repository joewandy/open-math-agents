import FlexProduct
import FlexWeights

/-!
The squared Fourier sum of the biased subset law is p times the
probability of collision of two independent draws. The collision score
is defined for a variable modulus, so it can also be averaged over primes.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {ι : Type*} {p : ℕ}

/-- Mass of one ordered pair of subsets that agrees modulo p. -/
def pairMass (α : ℝ) (C : Finset ι) (f : ι → ZMod p) (V W : Finset ι) : ℝ :=
  if ∑ j ∈ V, f j = ∑ j ∈ W, f j then weight α C V * weight α C W else 0

def biasedScore (α : ℝ) (C : Finset ι) (f : ι → ZMod p) : ℝ :=
  (p:ℝ) * ∑ V ∈ C.powerset, ∑ W ∈ C.powerset, pairMass α C f V W

variable [NeZero p]

theorem char_sum (C : Finset ι) (g : ι → ZMod p) :
    (∏ j ∈ C, ZMod.stdAddChar (g j)) = ZMod.stdAddChar (∑ j ∈ C, g j) := by
  induction C using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert j C hj ih =>
    rw [prod_insert hj,sum_insert hj,ih,AddChar.map_add_eq_mul]

theorem transform_expand (α : ℝ) (C : Finset ι) (f : ι → ZMod p) (h : ZMod p) :
    transform α C f h = ∑ V ∈ C.powerset,
      (weight α C V:ℂ) * ZMod.stdAddChar (h * ∑ j ∈ V, f j) := by
  unfold transform factor
  rw [prod_add]
  refine sum_congr rfl fun V hv => ?_
  rw [prod_mul_distrib,prod_const,prod_const,card_sdiff_of_subset (mem_powerset.mp hv),
    char_sum,← mul_sum,weight]
  push_cast
  ring

/-- The transform and its complex conjugate give two independent copies. -/
theorem norm_expand (α : ℝ) (C : Finset ι) (f : ι → ZMod p) (h : ZMod p) :
    ((‖transform α C f h‖^2:ℝ):ℂ) = ∑ V ∈ C.powerset, ∑ W ∈ C.powerset,
      ((weight α C V * weight α C W : ℝ):ℂ) *
        ZMod.stdAddChar (h * ((∑ j ∈ V, f j) - ∑ j ∈ W, f j)) := by
  rw [Complex.sq_norm,← Complex.mul_conj,transform_expand,map_sum,sum_mul]
  refine sum_congr rfl fun V _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun W _ => ?_
  rw [map_mul (starRingEnd ℂ),Complex.conj_ofReal,← AddChar.map_neg_eq_conj,Complex.ofReal_mul,
    mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
  ring

theorem pair_sum (α : ℝ) (C : Finset ι) (f : ι → ZMod p) (V W : Finset ι) :
    (∑ h : ZMod p, ((weight α C V * weight α C W : ℝ):ℂ) *
      ZMod.stdAddChar (h * ((∑ j ∈ V, f j) - ∑ j ∈ W, f j))) =
      ((p * pairMass α C f V W : ℝ):ℂ) := by
  rw [← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card]
  by_cases eq : ∑ j ∈ V, f j = ∑ j ∈ W, f j
  · simp only [pairMass,eq,sub_self,if_true]
    push_cast
    ring
  · simp [pairMass,sub_eq_zero,eq]

theorem biased_collision (α : ℝ) (C : Finset ι) (f : ι → ZMod p) :
    (∑ h : ZMod p, ‖transform α C f h‖^2) = biasedScore α C f := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [norm_expand]
  rw [sum_comm,biasedScore,Finset.mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun V _ => ?_
  rw [sum_comm,Finset.mul_sum,Complex.ofReal_sum]
  exact sum_congr rfl fun W _ => pair_sum α C f V W

#print axioms char_sum
#print axioms transform_expand
#print axioms norm_expand
#print axioms pair_sum
#print axioms biased_collision
end Gap287.G23.Flex
end
