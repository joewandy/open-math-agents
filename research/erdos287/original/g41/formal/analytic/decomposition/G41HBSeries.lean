import G41HBDilation

/-! Exact finite expansion at the scaled long variable. Each inner kernel
may be complex. The equality of the signed expression is used first, so the
triangle inequality is charged just once against the outer coefficient. -/
noncomputable section
namespace Gap287.G41.HB.Dilated
open Finset Real Windows Separate
open scoped Classical
set_option maxHeartbeats 2400000

variable {F B M U N k : ℕ} {x : ℝ} {a c : ZMod F} {K α : ℕ → ℝ} {β : ℕ → ℕ → ℂ}

def bilinear (x : ℝ) (B M U N : ℕ) (r : ZMod F) (α : ℕ → ℝ) (γ f : ℕ → ℂ) :=
  ∑ m ∈ Icc M U, (gate r α m:ℂ) * ∑ n ∈ Icc 1 N, kept x γ n * f ((B*m)*n)

theorem pull [NeZero F] (bp : 0 < B) {T : Finset ℕ} (sub : rows B M U ⊆ T)
    (x : ℝ) (N : ℕ) (r : ZMod F) (α : ℕ → ℝ) (γ f : ℕ → ℂ) :
    (∑ y ∈ T, (if y ∈ rows B M U then (coeff B r α y:ℂ) else 0) *
      ∑ n ∈ Icc 1 N, kept x γ n * f (y*n)) =
      bilinear x B M U N r α γ f := by
  apply Eq.trans (sum_subset sub (by
    intro y _ ne
    rw [ite_eq_right ne,zero_mul])).symm
  rw [pullback bp,bilinear]
  refine sum_congr rfl fun m hm => ?_
  rw [ite_eq_left (show B*m ∈ rows B M U from mem_image.mpr ⟨m,hm,rfl⟩),coeff_eq bp]

theorem preserve [NeZero F] (h : Marked.Height k (log x)) (xp : 0 < x)
    (bp : 0 < B) (s : Size x M U N) (t : Square x M U α) (r : ZMod F)
    {b : ℂ} (hb : ‖b‖ ≤ credit x) :
    (∑ y ∈ rows B M U, coeff B r α y^2) * ‖b‖^2 ≤ (B:ℝ)*M*weight x := by
  have pc : 0 < credit x := exp_pos _
  calc
    _ ≤ (B:ℝ)*M*credit x * credit x^2 :=
      mul_le_mul (reserve h xp bp s t r) (pow_le_pow_left₀ (norm_nonneg _) hb 2)
        (by positivity) (by positivity)
    _ = (B:ℝ)*M*credit x^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (credit_cube h) (by positivity)

theorem recombine [NeZero F] (bp : 0 < B) (hc : IsUnit c)
    (e : Input x a N β) (inside : Inside x M U β) (α : ℕ → ℝ)
    {κ : Type} (T : Finset κ) (z : κ → ℂ) (f : κ → ℕ → ℂ)
    (expand : ∀ m n : ℕ, Matches x B M U N c a m n →
      (K (m*n):ℂ) = ∑ i ∈ T, z i * f i ((B*m)*n)) :
    (rect (Icc M U) N (gate (c*a⁻¹) α) (fun n => (kept x (β 1) n).re) K:ℂ) =
      ∑ i ∈ T, z i * bilinear x B M U N (c*a⁻¹) α (β 1) (f i) := by
  have real (n : ℕ) : ((kept x (β 1) n).re:ℂ) = kept x (β 1) n := by
    unfold kept
    split
    · exact e.real n
    simp
  simp only [rect,Complex.ofReal_sum,Complex.ofReal_mul,real,
    bilinear,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  by_cases nz : gate (c*a⁻¹) α m = 0
  · simp [nz]
  by_cases ok : kept x (β 1) n = 0
  · simp [ok]
  rw [expand m n (compatible bp hc e inside hm hn nz ok),mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem recombineBound [NeZero F] (h : Marked.Height k (log x)) (bp : 0 < B)
    (small : (B:ℝ) ≤ exp ((log x)^(0.005:ℝ))) (hc : IsUnit c)
    (e : Input x a N β) (inside : Inside x M U β) (α : ℕ → ℝ)
    {κ : Type} (T : Finset κ) (z : κ → ℂ) (f : κ → ℕ → ℂ)
    (expand : ∀ m n : ℕ, Matches x B M U N c a m n →
      (K (m*n):ℂ) = ∑ i ∈ T, z i * f i ((B*m)*n))
    (cost : (∑ i ∈ T, ‖z i‖) ≤ exp ((log x)^(0.036:ℝ)))
    (bound : ∀ i ∈ T, ‖bilinear x B M U N (c*a⁻¹) α (β 1) (f i)‖ ≤
      (B:ℝ)*M*N*factor x) :
    |rect (Icc M U) N (gate (c*a⁻¹) α) (fun n => (kept x (β 1) n).re) K| ≤
      (M:ℝ)*N*room x := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,recombine bp hc e inside α T z f expand]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ T, ‖z i‖ * ((B:ℝ)*M*N*factor x) := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bound i hi) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right cost
        (mul_nonneg (by positivity) (factor_pos x).le)).trans (payment h small)


#print axioms pull
#print axioms preserve
#print axioms recombine
#print axioms recombineBound
end Gap287.G41.HB.Dilated
end
