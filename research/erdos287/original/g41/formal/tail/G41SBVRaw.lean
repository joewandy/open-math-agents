import G41SBVNonunit

/-! A complete-modulus estimate for an actual bounded convolution. Every
inducing modulus is handled with its own coprimality restrictions. -/
noncomputable section
namespace Gap287.G41.SBV
open Finset Real BombieriVinogradov.VaughanMeanValue
open scoped Classical
set_option maxHeartbeats 3200000

/-- The two arrays may depend on the cofactor r, but must be the same for
all primitive conductors d. The actual G41 prime lists give these arrays. -/
structure ArrayData (X R : ℕ) (f : ℕ → ℝ) : Prop where
  positive : ∀ n, 0 ≤ f n
  bounded : ∀ n, f n ≤ 10^16
  rough : ∀ n, f n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → R^2 ≤ p
  arrays : ∀ r : ℕ, ∃ a b : ℕ → ℂ,
    (∀ m, ‖a m‖ ≤ 1) ∧ (∀ m, ‖b m‖ ≤ 10^16) ∧
    (∀ m, a m ≠ 0 → R^2 ≤ m) ∧ (∀ m, b m ≠ 0 → R^2 ≤ m) ∧
    ∀ d : ℕ, ∀ χ : DirichletCharacter ℂ d,
      twist X f r χ = restrictedBilinearCharacterSum a b X X X d χ

variable {X R Q : ℕ} {x U : ℝ} {E f : ℕ → ℝ}

theorem large (Xl : 2 ≤ X) (Xu : (X:ℝ) ≤ x)
    (rp : 2 ≤ R) (rq : R ≤ Q) (qx : (Q:ℝ) ≤ x)
    (qr : (Q:ℝ)^2*(R:ℝ)^2 ≤ x) (a : ArrayData X R f) (r : ℕ) :
    ∑ d ∈ Ioc R Q, prim X f r d / (d.totient:ℝ) ≤ 10^23 * (2+log x)^3*x/R := by
  obtain ⟨s,t,sc,tc,sl,tl,h⟩ := a.arrays r
  simpa only [prim,bilinearNorm,h] using high Xl Xu rp rq qx qr sc tc sl tl

private theorem rowBudget (xp : 1 ≤ x) (rp : 1 ≤ R) (up : 1 ≤ U)
    (ux : 2+log x ≤ U) {L H M : ℝ}
    (low : L ≤ R*(∑ d ∈ Icc 1 R, E d) + R*M)
    (cost : (R:ℝ)^2 * (∑ d ∈ Icc 1 R, E d) ≤ 100*U^17*x)
    (upper : H ≤ 10^23*(2+log x)^3*x/R)
    (loss : M ≤ 2*10^16 * log x * x / (R:ℝ)^2) :
    (L+H)+M ≤ 10^24*U^17*x/R := by
  have pos := zero_lt_one.trans_le xp
  have rr : (1:ℝ) ≤ R := by exact_mod_cast rp
  have r0 := zero_lt_one.trans_le rr
  have u0 := zero_lt_one.trans_le up
  have lx := log_nonneg xp
  have a : (R:ℝ)*M ≤ 2*10^16*U^17*x/R := by
    rw [le_div_iff₀ r0]
    have p : log x ≤ U^17 :=
      (show log x ≤ U by linarith only [ux]).trans (le_self_pow₀ up (by decide : 17 ≠ 0))
    have z := (le_div_iff₀ (sq_pos_of_pos r0)).mp loss
    exact (show (R:ℝ)*M*R ≤ 2*10^16*log x*x by linarith only [z]).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by norm_num)) pos.le)
  have b : M ≤ 2*10^16*U^17*x/R := by
    by_cases m : M ≤ 0
    · exact m.trans (by positivity)
    exact (le_mul_of_one_le_left (le_of_not_ge m) rr).trans a
  have c : (R:ℝ)*(∑ d ∈ Icc 1 R, E d) ≤ 100*U^17*x/R := by
    rw [le_div_iff₀ r0]
    linarith only [cost]
  have g : (2+log x)^3 ≤ U^17 := (pow_le_pow_left₀ (by positivity) ux 3).trans
    (pow_le_pow_right₀ up (by decide))
  have h : H ≤ 10^23*U^17*x/R := upper.trans (by gcongr)
  have z : 0 ≤ U^17*x/(R:ℝ) := by positivity
  simp only [div_eq_mul_inv] at a b c h z ⊢
  linarith only [a,b,c,h,low,z]

private theorem fullBudget (Xl : 2 ≤ X) (Xu : (X:ℝ) ≤ x)
    (rp : 2 ≤ R) (rq : R ≤ Q) (qx : (Q:ℝ) ≤ x)
    (qr : (Q:ℝ)^2*(R:ℝ)^2 ≤ x)
    (up : 1 ≤ U) (ux : 2+log x ≤ U)
    (a : ArrayData X R f)
    (e : ∀ d ∈ Icc 1 R, 0 ≤ E d ∧ ∀ t : ℕ, t.Coprime d →
      |residue X f d t - mass X f/(d.totient:ℝ)| ≤ E d)
    (cost : (R:ℝ)^2 * (∑ d ∈ Icc 1 R, E d) ≤ 100*U^17*x)
    (r : ℕ) (hr : r ∈ Icc 1 Q) :
    (∑ d ∈ Icc 1 Q, prim X f r d / (d.totient:ℝ)) + missing X f r ≤
      10^24*U^17*x/R := by
  have rp1 : 1 ≤ R := by omega
  have xp : 1 ≤ x := (show (1:ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega)).trans Xu
  have e1 := low r R a.positive e
  have e2 := large Xl Xu rp rq qx qr a r
  have e3 := nonunit Xu rp1 (mem_Icc.mp hr).1 ((Nat.cast_le.mpr (mem_Icc.mp hr).2).trans qx)
    a.positive a.bounded a.rough
  have eq : Icc 1 Q = Icc 1 R ∪ Ioc R Q := by
    ext d
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have ds : Disjoint (Icc 1 R) (Ioc R Q) := by
    rw [disjoint_left]
    exact fun d hd hq => (mem_Ioc.mp hq).1.not_ge (mem_Icc.mp hd).2
  rw [eq,sum_union ds]
  exact rowBudget xp rp1 up ux e1 cost e2 e3

/-- Unweighted sum over complete moduli. The extra cutoff by the elementary
bound will be used when restoring the divisor powers. -/
theorem raw (Xl : 2 ≤ X) (Xu : (X:ℝ) ≤ x)
    (rp : 2 ≤ R) (rq : R ≤ Q) (qx : (Q:ℝ) ≤ x)
    (qr : (Q:ℝ)^2*(R:ℝ)^2 ≤ x)
    (up : 1 ≤ U) (ux : 2+log x ≤ U)
    (a : ArrayData X R f)
    (e : ∀ d ∈ Icc 1 R, 0 ≤ E d ∧ ∀ t : ℕ, t.Coprime d →
      |residue X f d t - mass X f/(d.totient:ℝ)| ≤ E d)
    (cost : (R:ℝ)^2 * (∑ d ∈ Icc 1 R, E d) ≤ 100*U^17*x) :
    ∃ F : ℕ → ℝ, (∀ q ∈ Icc 1 Q, (0 ≤ F q ∧ F q ≤ 10^18*x/(q.totient:ℝ)) ∧
      ∀ t : ℕ, t.Coprime q → |residue X f q t - mass X f/(q.totient:ℝ)| ≤ F q) ∧
      ∑ q ∈ Icc 1 Q, F q ≤ 10^50 * U^24*x/R := by
  have xp := (Nat.cast_nonneg _).trans Xu
  have u0 := zero_lt_one.trans_le up
  have qp : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have lq := log_nonneg qp
  refine ⟨fun q => min (major X f q) (10^18*x/(q.totient:ℝ)),?_,?_⟩
  · intro q hq
    obtain ⟨ql,qu⟩ := mem_Icc.mp hq
    refine ⟨⟨le_min (majorNonneg a.positive _ _) (by positivity),min_le_right ..⟩,fun t ht => ?_⟩
    exact le_min (control X a.positive ql ht)
      (trivial Xu ql ((Nat.cast_le.mpr qu).trans qx) a.positive a.bounded t)
  apply (sum_le_sum fun _ _ => min_le_left _ _).trans
  apply (lift X Q f).trans
  rw [← sum_add_distrib]
  have row (r : ℕ) (hr : r ∈ Icc 1 Q) :
      (∑ d ∈ Icc 1 Q, prim X f r d / (d.totient:ℝ)) * (1/(r.totient:ℝ)) +
       missing X f r/(r.totient:ℝ) ≤ (10^24*U^17*x/R) * (1/(r.totient:ℝ)) := by
    have h := fullBudget Xl Xu rp rq qx qr up ux a e cost r hr
    exact le_trans (by ring_nf; exact le_rfl)
      (mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 1/r.totient by positivity))
  apply (sum_le_sum row).trans
  rw [← mul_sum]
  have t : (∑ r ∈ Icc 1 Q, 1/(r.totient:ℝ)) ≤ U^7 := by
    have lu : 1+log (Q:ℝ) ≤ U := by
      linarith only [ux, log_le_log (zero_lt_one.trans_le qp) qx]
    exact (BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq Q).trans
      ((pow_le_pow_left₀ (by positivity) lu 2).trans (pow_le_pow_right₀ up (by decide)))
  apply (mul_le_mul_of_nonneg_left t (show 0 ≤ 10^24*U^17*x/R by positivity)).trans
  convert mul_le_mul_of_nonneg_right (show (10:ℝ)^24 ≤ 10^50 by norm_num)
    (show 0 ≤ U^24*x/R by positivity) using 1 <;> ring

#print axioms large
#print axioms raw
end Gap287.G41.SBV
