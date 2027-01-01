import G41Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A weighted finite Cartesian product and its one- and two-coordinate
identities. No cancellation of a possibly zero mass is needed. -/
noncomputable section
namespace Gap287.G41.Truncation
open Finset Real
open scoped Classical
set_option maxHeartbeats 1900000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {s t : ι → Finset ℕ} {w g : ι → ℕ → ℝ} {x : ι → ℕ} {i j : ι}

def average (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) (f : (ι → ℕ) → ℝ) :=
  ∑ x ∈ Fintype.piFinset s, weight w x * f x

def tilt (w : ι → ℕ → ℝ) (i : ι) (f : ℕ → ℝ) (j : ι) (m : ℕ) :=
  if j = i then w j m * f m else w j m

theorem nonneg (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m) (hx : x ∈ Fintype.piFinset s) :
    0 ≤ weight w x :=
  prod_nonneg (fun i _ => nn _ _ (Fintype.mem_piFinset.mp hx i))

omit [Fintype ι] [DecidableEq ι] in
theorem massNonneg (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m) (i : ι) :
    0 ≤ mass s w i := sum_nonneg (nn i)

omit [DecidableEq ι] in
theorem totalNonneg (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m) :
    0 ≤ total s w := prod_nonneg (fun i _ => massNonneg nn i)

theorem pull (w : ι → ℕ → ℝ) (i : ι) (f : ℕ → ℝ) (x : ι → ℕ) :
    weight (tilt w i f) x = weight w x * f (x i) := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => w j (x j)) (mem_univ i)]
  have h : (∏ j ∈ univ.erase i, tilt w i f j (x j)) = ∏ j ∈ univ.erase i, w j (x j) := by
    apply prod_congr rfl
    intro j hj
    exact if_neg (mem_erase.mp hj).1
  rw [h,tilt,if_pos rfl]
  ring

omit [Fintype ι] in
theorem others {f : ℕ → ℝ} (ne : j ≠ i) :
    mass s (tilt w i f) j = mass s w j := by simp only [mass,tilt,ne,if_false]

theorem cartesian (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) :
    (∑ x ∈ Fintype.piFinset s, weight w x) = total s w :=
  (prod_univ_sum s w).symm

theorem one (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) (i : ι) (f : ℕ → ℝ) :
    average s w (fun x => f (x i)) =
      (∑ m ∈ s i, w i m * f m) * ∏ j ∈ univ.erase i, mass s w j := by
  unfold average
  simp only [← pull]
  rw [cartesian,total,← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp only [mass,tilt,if_true]
  · apply prod_congr rfl
    intro j hj
    exact others (mem_erase.mp hj).1

theorem oneBound {f : ℕ → ℝ} {b : ℝ} (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m)
    (h : (∑ m ∈ s i, w i m * f m) ≤ mass s w i * b) :
    average s w (fun x => f (x i)) ≤ total s w * b := by
  rw [one,total,← mul_prod_erase _ _ (mem_univ i)]
  have n : 0 ≤ ∏ j ∈ univ.erase i, mass s w j :=
    prod_nonneg (fun j _ => massNonneg nn j)
  rw [mul_right_comm (mass s w i)]
  exact mul_le_mul_of_nonneg_right h n

theorem two (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) (ne : i ≠ j) (f g : ℕ → ℝ) :
    average s w (fun x => f (x i) * g (x j)) =
      (∑ m ∈ s i, w i m * f m) * ∏ k ∈ univ.erase i, mass s (tilt w j g) k := by
  have e : average s w (fun x => f (x i) * g (x j)) =
      average s (tilt w j g) (fun x => f (x i)) := by
    unfold average
    apply sum_congr rfl
    intro x _
    rw [pull]
    ring
  rw [e,one]
  simp only [tilt,ne,if_false]

theorem twoBound {f g : ℕ → ℝ} {b c : ℝ} (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m)
    (ne : i ≠ j) (bp : 0 ≤ b) (gp : ∀ m, 0 ≤ g m)
    (hf : (∑ m ∈ s i, w i m * f m) ≤ mass s w i * b)
    (hg : (∑ m ∈ s j, w j m * g m) ≤ mass s w j * c) :
    average s w (fun x => f (x i) * g (x j)) ≤ total s w * (b*c) := by
  have n (k : ι) (m : ℕ) (hm : m ∈ s k) : 0 ≤ tilt w j g k m := by
    rw [tilt]
    split
    · exact mul_nonneg (nn k m hm) (gp _)
    · exact nn k m hm
  have h : (∑ m ∈ s i, tilt w j g i m * f m) ≤ mass s (tilt w j g) i * b := by
    rw [others ne]
    simp only [tilt,ne,if_false]
    exact hf
  have b₁ := oneBound n h
  have b₂ : total s (tilt w j g) ≤ total s w * c := by
    rw [← cartesian]
    simp only [pull]
    exact oneBound nn hg
  rw [two s w ne]
  rw [one] at b₁
  simp only [tilt,ne,if_false] at b₁
  exact b₁.trans (by rw [mul_comm b,← mul_assoc]; exact mul_le_mul_of_nonneg_right b₂ bp)

#print axioms nonneg
#print axioms massNonneg
#print axioms totalNonneg
#print axioms pull
#print axioms others
#print axioms cartesian
#print axioms one
#print axioms oneBound
#print axioms two
#print axioms twoBound
end Gap287.G41.Truncation
