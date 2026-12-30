import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Additive tests on independent Boolean choices

Each summand may ignore a different input coordinate. Pairing assignments
along such a coordinate cancels its entire alternating sum. The proof
never divides by two, so it also applies in characteristic two.

The hypotheses concern functions on the full cube. A product of tests or
a single test depending on every coordinate need not satisfy them.
-/

namespace Gap287.G26.Toggle

open Finset

variable {I A R : Type*} [CommRing R]

/-- The function has the same value whenever inputs agree away from i. -/
def Ignores (i : I) (f : (I → Bool) → R) : Prop :=
  ∀ x y : I → Bool, (∀ j, j ≠ i → x j = y j) → f x = f y

variable [Fintype I] [DecidableEq I]

/-- Sign in the mixed difference, with the all-false assignment positive. -/
def weight (x : I → Bool) : R := ∏ j, if x j then -1 else 1

theorem cancel (i : I) (f : (I → Bool) → R) (hf : Ignores i f) :
    ∑ x : I → Bool, weight x * f x = 0 := by
  let flipAt (x : I → Bool) (j : I) := if j = i then !(x j) else x j
  have off (x : I → Bool) (j : I) (hj : j ≠ i) : flipAt x j = x j :=
    if_neg hj
  have neg (x : I → Bool) : weight (flipAt x) = -(weight x : R) := by
    unfold weight
    rw [← mul_prod_erase univ (fun j => if flipAt x j then (-1 : R) else 1) (mem_univ i),
        ← mul_prod_erase univ (fun j => if x j then (-1 : R) else 1) (mem_univ i)]
    have eq : (∏ j ∈ univ.erase i, if flipAt x j then (-1 : R) else 1) =
        ∏ j ∈ univ.erase i, if x j then (-1 : R) else 1 := by
      refine prod_congr rfl ?_
      intro j hj
      rw [off x j (mem_erase.mp hj).1]
    rw [eq, show flipAt x i = !(x i) from if_pos rfl]
    cases x i <;> simp
  refine sum_involution (fun x _ => flipAt x) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro x _
    rw [neg x, hf (flipAt x) x (off x), neg_mul, add_neg_cancel]
  · intro x _ _ hx
    have heq := congrFun hx i
    simp [flipAt] at heq
  · intro x _
    funext j
    by_cases hj : j = i <;> simp [flipAt, hj]

theorem mixed_zero (s : Finset A) (f : A → (I → Bool) → R)
    (h : ∀ a ∈ s, ∃ i, Ignores i (f a)) :
    ∑ x : I → Bool, weight x * (∑ a ∈ s, f a x) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro a ha
  obtain ⟨i, hi⟩ := h a ha
  exact cancel i (f a) hi

/-- Every finite additive representation of the exact all-false detector
has a summand that depends on all coordinates. -/
theorem no_detector [Nontrivial R] (s : Finset A) (f : A → (I → Bool) → R)
    (h : ∀ a ∈ s, ∃ i, Ignores i (f a)) :
    ¬ ∀ x : I → Bool, (∑ a ∈ s, f a x) = if x = (fun _ => false) then 1 else 0 := by
  intro det
  have impossible := mixed_zero s f h
  simp only [det, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq'] at impossible
  simp [weight] at impossible

#print axioms cancel
#print axioms mixed_zero
#print axioms no_detector

end Gap287.G26.Toggle
