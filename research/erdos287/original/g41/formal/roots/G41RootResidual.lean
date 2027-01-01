import G41RootRows

/-! Fixing a monomial fixes a divisor in each coordinate. Removing these
divisors is injective on rows containing the monomial, and the unchosen
prime incidences pay one reciprocal per residual coordinate. -/
noncomputable section
namespace Gap287.G41.Roots
open Finset Real Rounding Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 2600000

variable {k R : ℕ} {V : ℝ} {m : Fin k → ℕ} {A : Assignment}

private def slice (A : Assignment) (j : ℕ) := ∏ x ∈ A with x.2 = j, x.1

private def residual (A : Assignment) (m : Fin k → ℕ) (i : Fin k) :=
  slice (graph m \ A) i.val

private lemma original (sq : Squarefree (∏ i, m i)) (i : Fin k) :
    slice (graph m) i.val = m i := by
  apply Eq.trans _ (recover sq i)
  rw [slice,prod_filter,graph,prod_image (tagInj m).injOn,prod_filter]
  apply prod_congr rfl
  intro p hp
  obtain ⟨j,o,t⟩ := onSupport sq hp
  simp [t,o,Fin.val_inj]

private lemma restore (sq : Squarefree (∏ i, m i)) (sub : A ⊆ graph m) (i : Fin k) :
    residual A m i * slice A i.val = m i := by
  apply Eq.trans _ (original sq i)
  unfold residual slice
  simp only [prod_filter]
  exact prod_sdiff sub

private lemma inside (vp : 0 < V) (hm : m ∈ rows k V R none)
    (sub : A ⊆ graph m) (i : Fin k) :
    residual A m i ∈ Icc 1 ⌊exp V⌋₊ := by
  have e := restore (rowSquarefree hm) sub i
  obtain ⟨lo,hi⟩ := mem_Icc.mp (coordinate vp hm i)
  have div : residual A m i ∣ m i := ⟨slice A i.val,e.symm⟩
  have nz : residual A m i ≠ 0 := by
    intro h
    rw [h,zero_mul] at e
    omega
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero nz,(Nat.le_of_dvd lo div).trans hi⟩

private def harmonic (m : Fin k → ℕ) := ∏ i, 1/(m i:ℝ)

private lemma residualMass (sq : Squarefree (∏ i, m i)) (A : Assignment) :
    (∏ x ∈ graph m \ A, 1/(x.1:ℝ)) = harmonic (residual A m) := by
  have h : ∏ i, residual A m i = ∏ x ∈ graph m \ A, x.1 := by
    unfold residual
    rw [Fin.prod_univ_eq_prod_range]
    exact prod_fiberwise_of_maps_to (g := Prod.snd)
      (fun _ hx => (inRange sq (mem_sdiff.mp hx).1).2) Prod.fst
  simp only [harmonic,one_div,prod_inv_distrib,← Nat.cast_prod,h]

private lemma pieceBound (vp : 0 < V) (el : 19 < log (k:ℝ)) (hm : m ∈ rows k V R none)
    (A : Assignment) : |piece V m A| ≤ harmonic (residual A m) := by
  obtain ⟨low,high⟩ := rowWeightBound vp el hm
  have nn : 0 ≤ harmonic (residual A m) := by unfold harmonic; positivity
  rw [piece,residualMass (rowSquarefree hm),abs_mul,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,mul_one,abs_of_nonneg low,abs_of_nonneg nn]
  exact mul_le_of_le_one_left nn high

theorem coeffBound (vp : 0 < V) (el : 19 < log (k:ℝ)) (R : ℕ) (E : Finset ℕ)
    (A : Assignment) : |coeff k V R E A| ≤ (1+V)^k := by
  let S := (rows k V R none).filter (fun m => A ⊆ live m E)
  let U := Fintype.piFinset fun _ : Fin k => Icc 1 ⌊exp V⌋₊
  have sub (m) (hm : m ∈ S) : A ⊆ graph m :=
    (mem_filter.mp hm).2.trans (filter_subset _ _)
  have rest (m) (hm : m ∈ S) := restore (rowSquarefree (mem_filter.mp hm).1) (sub m hm)
  have inj : Set.InjOn (residual A) (↑S : Set (Fin k → ℕ)) := by
    intro m hm n hn e
    funext i
    rw [← rest m hm i,← rest n hn i,e]
  have incl : S.image (residual A) ⊆ U := by
    intro m h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    exact Fintype.mem_piFinset.mpr (inside vp (mem_filter.mp hn).1 (sub n hn))
  have cap : (∑ m ∈ U, harmonic m) ≤ (1+V)^k := by
    unfold U harmonic
    rw [← prod_univ_sum (fun _ : Fin k => Icc 1 ⌊exp V⌋₊) (fun _ n => 1/(n:ℝ)),
      prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (by positivity) (harmonicCap vp) _
  have budget := (sum_le_sum_of_subset_of_nonneg incl
    (show ∀ m ∈ U, m ∉ S.image (residual A) → 0 ≤ harmonic m by
      intro m _ _; unfold harmonic; positivity)).trans cap
  rw [sum_image inj] at budget
  unfold coeff
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum fun _ hm => pieceBound vp el (mem_filter.mp hm).1 A).trans budget

#print axioms coeffBound
end Gap287.G41.Roots
