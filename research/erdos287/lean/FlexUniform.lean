import FlexAverage
import FlexEnergy
import FlexBias

/-!
Two fixed collections of prime labels and a third source of energy on
the original labels. The exceptions are selected before any multiplier,
loss set or target is specified.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {A B C R P E : Finset ℕ} {x p n : ℕ} {a α u Z : ℝ}

def omitted (P A B : Finset ℕ) (α Z : ℝ) :=
  P.filter fun p => exp (Z/2) < biasedScore α A (invMod p) ∨
    exp (Z/2) < biasedScore α B (invMod p)

theorem omitted_bound (lo : 0 ≤ α) (hi : α ≤ 1)
    (avA : ∑ p ∈ P, biasedScore α A (invMod p) ≤ 1+3*n*x/a)
    (avB : ∑ p ∈ P, biasedScore α B (invMod p) ≤ 1+3*n*x/a) (Z : ℝ) :
    (#(omitted P A B α Z):ℝ)*exp (Z/2) ≤ 2*(1+3*n*x/a) := by
  let F (p : ℕ) := biasedScore α A (invMod p) + biasedScore α B (invMod p)
  have nn := fun (C : Finset ℕ) (p : ℕ) => score_nonnegative lo hi C (invMod p)
  calc
    _ = ∑ _p ∈ omitted P A B α Z, exp (Z/2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ omitted P A B α Z, F p := by
      refine sum_le_sum fun p hp => ?_
      rcases (mem_filter.mp hp).2 with high | high
      · exact high.le.trans (le_add_of_nonneg_right (nn B p))
      · exact high.le.trans (le_add_of_nonneg_left (nn A p))
    _ ≤ ∑ p ∈ P, F p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => add_nonneg (nn A p) (nn B p)
    _ ≤ _ := by unfold F; rw [sum_add_distrib]; linarith only [avA,avB]

theorem erase_exp (lo : 0 ≤ α) (half : α ≤ 1/2) (lost : (#E:ℝ) ≤ Z/100) (C : Finset ℕ) :
    4*α*(#C-#(C \ E):ℕ) ≤ Z/2 := by
  have cc : #C ≤ #(C \ E) + #E := card_le_card_sdiff_add_card
  have size : ((#C-#(C \ E):ℕ):ℝ) ≤ #E := by exact_mod_cast (show #C-#(C \ E) ≤ #E by omega)
  linarith only [lost,mul_le_mul_of_nonneg_left size lo,
    mul_le_mul_of_nonneg_right half (Nat.cast_nonneg (α := ℝ) #E),
    Nat.cast_nonneg (α := ℝ) #E]

theorem flexible_hit [Fact p.Prime] (base : 1 ≤ u) (pos : 0 < Z)
    (ab : Disjoint A B) (sep : Disjoint (A ∪ B) R) (hp : p ∈ P)
    (good : p ∉ omitted P A B (alpha u) Z) (lost : (#E:ℝ) ≤ Z/100)
    (energy : ∀ h, h ≠ 0 → (limit u)^2*Z ≤ phaseEnergy (R \ E) (invMod p) h)
    (i : ℕ → ℕ) (choose : ∀ j ∈ (A ∪ B ∪ R) \ E, (i j:ℝ) ≤ limit u ∧ ¬p ∣ i j)
    (t : ZMod p) :
    ∃ W ⊆ (A ∪ B ∪ R) \ E, ∑ j ∈ W, ((i j*j:ℕ):ZMod p)⁻¹ = t := by
  obtain ⟨ap,half⟩ := alpha_range base
  have bias := variable_bias base
  have rel := reciprocal (C := (A ∪ B ∪ R) \ E) (D := ⌊limit u⌋₊) (p := p) i (fun j => j)
      (fun j hj => ⟨Nat.le_floor (choose j hj).1,(choose j hj).2⟩)
  have ok : biasedScore (alpha u) A (invMod p) ≤ exp (Z/2) ∧
      biasedScore (alpha u) B (invMod p) ≤ exp (Z/2) := by
    simpa only [omitted,mem_filter,hp,true_and,not_or,not_lt] using good
  rw [union_sdiff_distrib,union_sdiff_distrib] at rel ⊢
  have left := rel.restrict (subset_union_left.trans subset_union_left)
  have right := rel.restrict (subset_union_right.trans subset_union_left)
  have ar := rel.restrict subset_union_right
  have sep' : Disjoint (A \ E ∪ B \ E) (R \ E) := by
    rw [← union_sdiff_distrib]
    exact sep.mono sdiff_subset sdiff_subset
  exact cover (ab.mono sdiff_subset sdiff_subset) sep' pos
    (fair_exp bias half sdiff_subset left ok.1 (erase_exp ap.le half lost A))
    (fair_exp bias half sdiff_subset right ok.2 (erase_exp ap.le half lost B))
    (energy_lower ar (Nat.floor_le (limit_pos base).le) (limit_pos base) energy) t

/-- Uniform finite statement before inserting individual supply estimates.
The original energy is tested on the surviving unmodified labels. -/
theorem uniform (base : 1 ≤ u) (pos : 0 < Z) (np : 0 < n)
    (ab : Disjoint A B) (sep : Disjoint (A ∪ B) R)
    (upper : ∀ j ∈ A ∪ B, j.Prime ∧ j ≤ x) (xp : 0 < x)
    (tests : ∀ p ∈ P, p.Prime ∧ x < p ∧ 2*a/3 ≤ log p) (ap : 0 < a)
    (cap : ∀ p ∈ P, p ≤ n)
    (ma : 2*log n ≤ (#A:ℝ)*alpha u) (mb : 2*log n ≤ (#B:ℝ)*alpha u) :
    ∃ Q ⊆ P, (#Q:ℝ)*exp (Z/2) ≤ 2*(1+3*n*x/a) ∧
      ∀ p ∈ P, p ∉ Q → ∀ E : Finset ℕ, (#E:ℝ) ≤ Z/100 →
        (∀ h, h ≠ 0 → (limit u)^2*Z ≤ phaseEnergy (R \ E) (invMod p) h) →
        ∀ i : ℕ → ℕ, (∀ j ∈ (A ∪ B ∪ R) \ E, (i j:ℝ) ≤ limit u ∧ ¬p ∣ i j) →
        ∀ t : ZMod p, ∃ W ⊆ (A ∪ B ∪ R) \ E, ∑ j ∈ W, ((i j*j:ℕ):ZMod p)⁻¹ = t := by
  obtain ⟨al,half⟩ := alpha_range base
  have avA := score_budget al.le half np (fun j hj => upper j (mem_union_left _ hj))
    xp tests ap cap ma
  have avB := score_budget al.le half np (fun j hj => upper j (mem_union_right _ hj))
    xp tests ap cap mb
  refine ⟨omitted P A B (alpha u) Z,filter_subset _ _,
    omitted_bound al.le (by linarith) avA avB Z,?_⟩
  intro p hp ok E lost energy i choose t
  let : Fact p.Prime := ⟨(tests p hp).1⟩
  exact flexible_hit base pos ab sep hp ok lost energy i choose t

#print axioms omitted_bound
#print axioms erase_exp
#print axioms flexible_hit
#print axioms uniform
end Gap287.G23.Flex
end
