import G41Factor

/-! On the enlarged box, divide a multiple by its divisor. The image is
contained in the original range and the new weight dominates the scaled
old weight. We allow a different majorant in every coordinate. -/
noncomputable section
namespace Gap287.G41.Truncation
open Finset Real
open scoped Classical
set_option maxHeartbeats 1900000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {s t : ι → Finset ℕ} {w g : ι → ℕ → ℝ} {x : ι → ℕ} {i j : ι}

def mult (d m : ℕ) : ℝ := if d ∣ m then 1 else 0
def twice (d : ℕ) (i j : ι) (x : ι → ℕ) : ℝ :=
  if i = j then mult (d*d) (x i) else mult d (x i) * mult d (x j)

theorem multNonneg (d m : ℕ) : 0 ≤ mult d m := by
  rw [mult]
  split <;> norm_num

omit [Fintype ι] in
theorem twiceNonneg (d : ℕ) (i j : ι) (x : ι → ℕ) : 0 ≤ twice d i j x := by
  rw [twice]
  split
  · exact multNonneg _ _
  · exact mul_nonneg (multNonneg _ _) (multNonneg _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem localBound (maj : Majorant s t w g) (i : ι) {d : ℕ} (p : 0 < d) :
    (∑ m ∈ t i, g i m * mult d m) ≤ mass t g i * (1/(d:ℝ)) := by
  let u := (t i).filter fun m => d ∣ m
  have cut (m) (hm : m ∈ u) : m/d ∈ t i ∧ (d:ℝ)*g i m ≤ g i (m/d) := by
    obtain ⟨mem,div⟩ := mem_filter.mp hm
    have r := maj.divide i d (m/d) p (by rw [Nat.mul_div_cancel' div]; exact mem)
    rwa [Nat.mul_div_cancel' div] at r
  have inj : Set.InjOn (fun m => m/d) (↑u : Set ℕ) := by
    intro m hm n hn eq
    have m' := Nat.mul_div_cancel' (mem_filter.mp hm).2
    have n' := Nat.mul_div_cancel' (mem_filter.mp hn).2
    change m/d = n/d at eq
    rw [eq] at m'
    exact m'.symm.trans n'
  have sub : u.image (fun m => m/d) ⊆ t i := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    exact (cut _ hn).1
  have e : (∑ m ∈ t i, g i m * mult d m) = ∑ m ∈ u, g i m := by
    simp only [u,sum_filter,mult,mul_ite,mul_one,mul_zero]
  rw [e,← mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast p : 0 < (d:ℝ)),
    mul_comm,mul_sum]
  calc
    _ ≤ ∑ m ∈ u.image (fun n => n/d), g i m := by
      rw [sum_image inj]
      apply sum_le_sum
      intro m hm
      exact (cut m hm).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun m hm _ => maj.nn _ _ hm)

theorem majorize (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m) (maj : Majorant s t w g)
    (f : (ι → ℕ) → ℝ) (p : ∀ x, 0 ≤ f x) : average s w f ≤ average t g f := by
  have sub : Fintype.piFinset s ⊆ Fintype.piFinset t := fun _ hx =>
    Fintype.mem_piFinset.mpr (fun i => maj.sub i (Fintype.mem_piFinset.mp hx i))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun x hx _ =>
    mul_nonneg (nonneg maj.nn hx) (p x)))
  apply sum_le_sum
  intro x hx
  have hm := Fintype.mem_piFinset.mp hx
  apply mul_le_mul_of_nonneg_right _ (p x)
  exact prod_le_prod (fun i _ => nn _ _ (hm i)) (fun i _ => maj.le _ _ (hm i))

theorem pairBound (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m) (maj : Majorant s t w g)
    {d : ℕ} (p : 0 < d) (i j : ι) :
    average s w (twice d i j) ≤ total t g * (1/(d:ℝ)^2) := by
  apply (majorize nn maj _ (twiceNonneg d i j)).trans
  unfold twice
  by_cases eq : i = j
  · simp only [eq,if_true]
    have h := oneBound maj.nn (localBound maj j (Nat.mul_pos p p))
    simpa only [Nat.cast_mul,sq] using h
  · simp only [eq,if_false]
    have h := twoBound maj.nn eq (by positivity : 0 ≤ 1/(d:ℝ)) (multNonneg d)
      (localBound maj i p) (localBound maj j p)
    simpa only [div_mul_div_comm,one_mul,sq] using h

#print axioms multNonneg
#print axioms twiceNonneg
#print axioms localBound
#print axioms majorize
#print axioms pairBound
end Gap287.G41.Truncation
