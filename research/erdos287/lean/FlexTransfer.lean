import FlexCondition
import OddCover

/-!
Transfer the biased estimates on the original sets to the fair choices
on arbitrary surviving subsets. A common frequency is used throughout.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {ι κ : Type*} {p D : ℕ} {α Z : ℝ}
  {A S : Finset ι} {B T : Finset κ} {f g : ι → ZMod p} {f' g' : κ → ZMod p}

variable [NeZero p]

theorem fair_to_biased (bias : Bias α D) (rel : Related D S g f) :
    score S g ≤ biasedScore α S f := by
  rw [← score_fourier,← biased_collision]
  exact square_compare bias rel univ 0

theorem fair_restrict (bias : Bias α D) (sub : S ⊆ A) (rel : Related D S g f) :
    score S g * ((1-α)^(#A-#S))^2 ≤ biasedScore α A f :=
  (mul_le_mul_of_nonneg_right (fair_to_biased bias rel) (sq_nonneg _)).trans
    (restrict_score bias.lo bias.hi sub f)

theorem fair_loss (bias : Bias α D) (half : α ≤ 1/2) (sub : S ⊆ A) (rel : Related D S g f) :
    score S g ≤ biasedScore α A f * exp (4*α*(#A-#S:ℕ)) :=
  (fair_to_biased bias rel).trans (loss_bound bias.lo half sub f)

theorem square_loss (bias : Bias α D) (half : α ≤ 1/2) (sub : S ⊆ A)
    (rel : Related D S g f) (F : Finset (ZMod p)) (t : ZMod p) :
    ∑ h ∈ F, ‖mode S g t h‖^2 ≤ biasedScore α A f * exp (4*α*(#A-#S:ℕ)) := by
  refine (square_compare bias rel F t).trans ?_
  rw [biased_collision]
  exact loss_bound bias.lo half sub f

/-- Cauchy bound on two fair transforms, allowing unrelated labels and
different realizations on the two sets. -/
theorem cauchy_loss (bias : Bias α D) (half : α ≤ 1/2) (sa : S ⊆ A) (tb : T ⊆ B)
    (rel : Related D S g f) (rel' : Related D T g' f') (F : Finset (ZMod p)) (t t' : ZMod p) :
    (∑ h ∈ F, ‖mode S g t h‖ * ‖mode T g' t' h‖)^2 ≤
      biasedScore α A f * biasedScore α B f' * exp (4*α*((#A-#S:ℕ)+(#B-#T:ℕ):ℝ)) := by
  have one := square_loss bias half sa rel F t
  have two := square_loss bias half tb rel' F t'
  refine (sum_mul_sq_le_sq_mul_sq F (fun h => ‖mode S g t h‖)
    (fun h => ‖mode T g' t' h‖)).trans ?_
  refine le_trans (mul_le_mul one two (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (score_nonnegative bias.lo bias.hi _ _) (exp_pos _).le)) ?_
  rw [mul_add,exp_add]
  exact le_of_eq (by ring)

theorem fair_exp (bias : Bias α D) (half : α ≤ 1/2) (sa : S ⊆ A)
    (rel : Related D S g f) (bound : biasedScore α A f ≤ exp (Z/2))
    (loss : 4*α*(#A-#S:ℕ) ≤ Z/2) :
    score S g ≤ exp Z := by
  refine (fair_loss bias half sa rel).trans ?_
  refine (mul_le_mul bound (exp_le_exp.mpr loss) (exp_pos _).le (exp_pos _).le).trans ?_
  rw [← exp_add, add_halves]

#print axioms fair_to_biased
#print axioms fair_restrict
#print axioms fair_loss
#print axioms square_loss
#print axioms cauchy_loss
#print axioms fair_exp
end Gap287.G23.Flex
end
