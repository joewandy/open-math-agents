import G41Factor

/-! Concentration for the ordinary logarithms. The same ordinary sum
appears in both cuts, with at most four additional short logs in each. -/
noncomputable section
namespace Gap287.G41.Truncation
open Finset Real
open scoped Classical
set_option maxHeartbeats 1900000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {s : ι → Finset ℕ} {w : ι → ℕ → ℝ} {x : ι → ℕ} {i : ι}
  {k R Z : ℕ} {V h : ℝ} {μ σ₂ : ι → ℝ} {O L A : Finset ι}

def center (μ : ι → ℝ) (i : ι) (m : ℕ) := log (m:ℝ) - μ i
def deviation (O : Finset ι) (μ : ι → ℝ) (x : ι → ℕ) :=
  ∑ i ∈ O, center μ i (x i)

def cutLoss (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) (V : ℝ) (L A : Finset ι) :=
  ∑ x ∈ Fintype.piFinset s, if fits V L x ∧ fits V A x then 0 else weight w x

omit [Fintype ι] [DecidableEq ι] in
private lemma centered (u : Moments s w O k V h μ σ₂) (hi : i ∈ O) :
    (∑ m ∈ s i, w i m * center μ i m) = 0 := by
  simp only [center,mul_sub,sum_sub_distrib,← sum_mul,u.first i hi,mass,sub_self]

omit [Fintype ι] [DecidableEq ι] in
private lemma centeredBound (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m)
    (u : Moments s w O k V h μ σ₂) (hi : i ∈ O) :
    (∑ m ∈ s i, w i m * (center μ i m)^2) ≤ mass s w i * σ₂ i := by
  have eq (m : ℕ) : w i m * (center μ i m)^2 =
      w i m * log (m:ℝ)^2 - (w i m * log (m:ℝ))*(2*μ i) + w i m*(μ i)^2 := by
    unfold center
    ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← sum_mul,u.first i hi]
  change (∑ m ∈ s i, w i m * log (m:ℝ)^2) - _ + mass s w i * (μ i)^2 ≤ _
  linarith only [u.second i hi,mul_nonneg (massNonneg nn i) (sq_nonneg (μ i))]

private lemma avgSum (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) (J : Finset ι)
    (f : ι → (ι → ℕ) → ℝ) :
    average s w (fun x => ∑ j ∈ J, f j x) = ∑ j ∈ J, average s w (f j) := by
  simp only [average,mul_sum]
  exact sum_comm

theorem variance (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m)
    (u : Moments s w O k V h μ σ₂) :
    average s w (fun x => deviation O μ x ^ 2) ≤ total s w * ∑ i ∈ O, σ₂ i := by
  have e (x : ι → ℕ) : deviation O μ x ^ 2 =
      ∑ i ∈ O, ∑ j ∈ O, center μ i (x i) * center μ j (x j) := by
    rw [deviation,sq,sum_mul]
    simp only [mul_sum]
  simp only [e]
  rw [avgSum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [avgSum,sum_eq_single_of_mem i hi]
  · simp only [← sq]
    exact oneBound nn (centeredBound nn u hi)
  · intro j _ ne
    rw [two s w ne.symm (center μ i) (center μ j),centered u hi,zero_mul]

theorem meets (sup : Support s w R Z) (u : Moments s w O k V h μ σ₂) (d : Cut s V O L)
    (hx : x ∈ Fintype.piFinset s) (hl : deviation O μ x ≤ 0.000009*V) :
    fits V L x := by
  have mem := Fintype.mem_piFinset.mp hx
  have pos (i : ι) : 0 < (x i:ℝ) := by exact_mod_cast sup.pos i _ (mem i)
  have zp : 0 < ∏ i ∈ L, (x i:ℝ) := prod_pos (fun i _ => pos i)
  have short : (∑ i ∈ L \ O, log (x i:ℝ)) ≤ 4*(V/10^14) := by
    apply le_trans (sum_le_sum (fun i hi => d.short i hi _ (mem i)))
    rw [sum_const,nsmul_eq_mul]
    have lc : ((L \ O).card:ℝ) ≤ 4 := by exact_mod_cast d.marks
    exact mul_le_mul_of_nonneg_right lc (div_nonneg u.vp.le (by norm_num))
  rw [fits,Nat.cast_prod,← log_le_iff_le_exp zp,Real.log_prod (fun i _ => (pos i).ne')]
  rw [← sum_sdiff d.shared]
  rw [deviation] at hl
  simp only [center,sum_sub_distrib] at hl
  linarith only [hl,u.average,u.vp,short]

omit [Fintype ι] [DecidableEq ι] in
theorem reserve (u : Moments s w O k V h μ σ₂) :
    (∑ i ∈ O, σ₂ i) ≤ (0.000009*V)^2 / 10^9 := by
  apply u.spread.trans
  linarith only [mul_le_mul_of_nonneg_right u.height u.vp.le,sq_nonneg V]

/-- One Chebyshev bound covers both product tests, including the empty
ordinary set and zero-mass coordinates. -/
theorem cutBound (sup : Support s w R Z) (u : Moments s w O k V h μ σ₂)
    (l : Cut s V O L) (a : Cut s V O A) :
    cutLoss s w V L A ≤ total s w / 10^9 := by
  have hp : 0 < 0.000009*V := mul_pos (by norm_num) u.vp
  have mark : cutLoss s w V L A * (0.000009*V)^2 ≤
      average s w (fun x => deviation O μ x ^ 2) := by
    rw [cutLoss,sum_mul,average]
    apply sum_le_sum
    intro x hx
    split
    · rw [zero_mul]
      exact mul_nonneg (nonneg sup.nn hx) (sq_nonneg _)
    · rename_i fail
      have t : 0.000009*V < deviation O μ x := by
        by_contra! ht
        exact fail ⟨meets sup u l hx ht,meets sup u a hx ht⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le t.le _) (nonneg sup.nn hx)
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  apply (mark.trans (variance sup.nn u)).trans
  convert mul_le_mul_of_nonneg_left (reserve u) (totalNonneg sup.nn) using 1
  ring

#print axioms variance
#print axioms meets
#print axioms reserve
#print axioms cutBound
end Gap287.G41.Truncation
