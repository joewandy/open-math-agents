import G41SBVHigh

/-! Partition only the first factor. A block with leading length M is
counted against a complementary interval of length floor(X/M). -/
noncomputable section
namespace Gap287.G41.SBV
open Finset Real BombieriVinogradov.VaughanMeanValue BombieriVinogradov.LargeSieve
open scoped Classical
set_option maxHeartbeats 3200000

variable {X Q R d : ℕ} {x : ℝ} {a b : ℕ → ℂ}

def slice (a : ℕ → ℂ) (P u : ℕ) := if P < u ∧ u ≤ 2*P then a u else 0

private lemma partition (X : ℕ) (a : ℕ → ℂ) (a1 : a 1 = 0) {m : ℕ} (hm : m ∈ Icc 1 X) :
    ∑ j ∈ dyadicExponentSet X, slice a (2^j) m = a m := by
  obtain ⟨l,u⟩ := mem_Icc.mp hm
  by_cases he : m = 1
  · subst m
    simp [slice,a1]
  have f := dyadicExponent_mem_for (show 2 ≤ m by omega) u
  rw [sum_eq_single (Nat.log 2 (m-1))]
  · exact if_pos f.2
  · intro j _ ne
    exact if_neg (fun t => ne (dyadicExponent_unique t).symm)
  · exact fun nh => (nh f.1).elim

private lemma shrink (X P : ℕ) (pp : 0 < P) (a b : ℕ → ℂ)
    (χ : DirichletCharacter ℂ d) :
    restrictedBilinearCharacterSum (slice a P) b X X X d χ =
      restrictedBilinearCharacterSum (slice a P) b (2*P) (X/P) X d χ := by
  let F := fun p : ℕ × ℕ => if p.1*p.2 ≤ X then
    slice a P p.1 * b p.2 * χ ((p.1*p.2:ℕ):ZMod d) else 0
  have u {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ne : F (m,n) ≠ 0) :
      m ≤ X ∧ n ≤ X ∧ m ≤ 2*P ∧ n ≤ X/P := by
    have cut : m*n ≤ X := by
      by_contra c
      exact ne (if_neg c)
    have hit : P < m ∧ m ≤ 2*P := by
      by_contra h
      apply ne
      simp [F,slice,h]
    exact ⟨(Nat.le_mul_of_pos_right m hn).trans cut,
      (Nat.le_mul_of_pos_left n hm).trans cut, hit.2,
      (Nat.le_div_iff_mul_le pp).mpr (by
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_right n hit.1.le).trans cut)⟩
  unfold restrictedBilinearCharacterSum
  rw [← sum_product',← sum_product']
  change ∑ p ∈ Icc 1 X ×ˢ Icc 1 X, F p = ∑ p ∈ Icc 1 (2*P) ×ˢ Icc 1 (X/P), F p
  apply sum_congr_of_eq_on_inter
  · rintro ⟨m,n⟩ h nh
    obtain ⟨s,t⟩ := mem_product.mp h
    have l := (mem_Icc.mp s).1
    have r := (mem_Icc.mp t).1
    by_contra ne
    obtain ⟨_,_,b1,b2⟩ := u l r ne
    exact nh (mem_product.mpr ⟨mem_Icc.mpr ⟨l,b1⟩,mem_Icc.mpr ⟨r,b2⟩⟩)
  · rintro ⟨m,n⟩ h nh
    obtain ⟨s,t⟩ := mem_product.mp h
    have l := (mem_Icc.mp s).1
    have r := (mem_Icc.mp t).1
    by_contra ne
    obtain ⟨b1,b2,_⟩ := u l r ne
    exact nh (mem_product.mpr ⟨mem_Icc.mpr ⟨l,b1⟩,mem_Icc.mpr ⟨r,b2⟩⟩)

  · exact fun _ _ _ => rfl

private lemma dissection (a1 : a 1 = 0) (χ : DirichletCharacter ℂ d) (X : ℕ) (b : ℕ → ℂ) :
    restrictedBilinearCharacterSum a b X X X d χ =
      ∑ j ∈ dyadicExponentSet X, restrictedBilinearCharacterSum (slice a (2^j)) b
        (2*2^j) (X/2^j) X d χ := by
  simp_rw [← shrink X _ (Nat.two_pow_pos _) a b χ]
  unfold restrictedBilinearCharacterSum
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  by_cases h : m*n ≤ X
  · simp only [if_pos h,← sum_mul,partition X a a1 hm]
  simp [h]

def bilinearNorm (X M N : ℕ) (a b : ℕ → ℂ) (d : ℕ) :=
  ∑ χ ∈ (primitiveCharacters d).erase 1,
    ‖restrictedBilinearCharacterSum a b M N X d χ‖

theorem bilinearNonneg (X M N : ℕ) (a b : ℕ → ℂ) (d : ℕ) :
    0 ≤ bilinearNorm X M N a b d := sum_nonneg fun _ _ => norm_nonneg _

private theorem bounded (X M N : ℕ) (a b : ℕ → ℂ) (d : ℕ) :
    bilinearNorm X M N a b d ≤ highNorm X M N a b d := by
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (erase_subset 1 (primitiveCharacters d)) fun χ _ _ => maxNonneg X M N a b χ)
  exact fun χ _ => le_sup' (fun t => ‖restrictedBilinearCharacterSum a b M N t d χ‖)
    (mem_range.mpr (Nat.lt_succ_self X))

private theorem box (Xl : 2 ≤ X) (Xu : (X:ℝ) ≤ x)
    (rp : 1 ≤ R) (rq : R ≤ Q) (qx : (Q:ℝ) ≤ x)
    (qr : (Q:ℝ)^2*(R:ℝ)^2 ≤ x)
    (ac : ∀ m, ‖a m‖ ≤ 1) (bc : ∀ m, ‖b m‖ ≤ 10^16)
    (al : ∀ m, a m ≠ 0 → R^2 ≤ m) (bl : ∀ m, b m ≠ 0 → R^2 ≤ m)
    (P : ℕ) :
    ∑ d ∈ Ioc R Q, bilinearNorm X (2*P) (X/P) (slice a P) b d / (d.totient:ℝ) ≤
      10^22 * (2+log x)^2*x/R := by
  by_cases h : R^2 ≤ 2*P ∧ R^2 ≤ X/P
  · have mp : (R:ℝ)^2 ≤ ((2*P:ℕ):ℝ) := by exact_mod_cast h.1
    have np : (R:ℝ)^2 ≤ ((X/P:ℕ):ℝ) := by exact_mod_cast h.2
    have mn : ((2*P:ℕ):ℝ)*((X/P:ℕ):ℝ) ≤ 2*x := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left Xu (by norm_num : (0:ℝ) ≤ 2))
      exact_mod_cast (show 2*P*(X/P) ≤ 2*X by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left 2 (Nat.mul_div_le X P))
    have a1 (m : ℕ) : ‖slice a P m‖ ≤ 1 := by
      unfold slice
      split
      · exact ac m
      simp
    exact (sum_le_sum fun d _ => div_le_div_of_nonneg_right (bounded _ _ _ _ _ d)
      (Nat.cast_nonneg _)).trans (highBlock Xl Xu rp rq qx qr mp np mn a1 bc)
  have zero (m n : ℕ) (hm : m ∈ Icc 1 (2*P)) (hn : n ∈ Icc 1 (X/P)) :
      slice a P m * b n = 0 := by
    by_cases ma : a m = 0
    · simp [slice,ma]
    by_cases nb : b n = 0
    · simp [nb]
    exact (h ⟨(al m ma).trans (mem_Icc.mp hm).2,(bl n nb).trans (mem_Icc.mp hn).2⟩).elim
  have z (d : ℕ) (χ : DirichletCharacter ℂ d) :
      restrictedBilinearCharacterSum (slice a P) b (2*P) (X/P) X d χ = 0 :=
    sum_eq_zero fun m hm => sum_eq_zero fun n hn => by rw [zero m n hm hn]; simp
  have xp : 0 ≤ x := (Nat.cast_nonneg _).trans Xu
  simp only [bilinearNorm,z,norm_zero,sum_const_zero,zero_div]
  positivity

/-- High primitive conductors for a general bounded convolution, with
sharp product cutoff and two factors of length at least R². -/
theorem high (Xl : 2 ≤ X) (Xu : (X:ℝ) ≤ x)
    (rp : 2 ≤ R) (rq : R ≤ Q) (qx : (Q:ℝ) ≤ x)
    (qr : (Q:ℝ)^2*(R:ℝ)^2 ≤ x)
    (ac : ∀ m, ‖a m‖ ≤ 1) (bc : ∀ m, ‖b m‖ ≤ 10^16)
    (al : ∀ m, a m ≠ 0 → R^2 ≤ m) (bl : ∀ m, b m ≠ 0 → R^2 ≤ m) :
    ∑ d ∈ Ioc R Q, bilinearNorm X X X a b d / (d.totient:ℝ) ≤
      10^23 * (2+log x)^3*x/R := by
  have a1 : a 1 = 0 := by
    by_contra e
    have : 2^2 ≤ (1:ℕ) := (Nat.pow_le_pow_left rp 2).trans (al 1 e)
    omega
  have one : 1 ≤ R := by omega
  have row (d : ℕ) :
      bilinearNorm X X X a b d / (d.totient:ℝ) ≤
        ∑ j ∈ dyadicExponentSet X, bilinearNorm X (2*2^j) (X/2^j) (slice a (2^j)) b d /
          (d.totient:ℝ) := by
    rw [← sum_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold bilinearNorm
    conv_rhs => rw [sum_comm]
    exact sum_le_sum fun χ _ => by rw [dissection a1]; exact norm_sum_le _ _
  have lx := log_nonneg ((show (1:ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega)).trans Xu)
  apply (sum_le_sum (s := Ioc R Q) fun d _ => row d).trans
  rw [sum_comm]
  apply (sum_le_sum fun j _ => box Xl Xu one rq qx qr ac bc al bl (2^j)).trans
  rw [sum_const,nsmul_eq_mul]
  have cap : ((dyadicExponentSet X).card:ℝ) ≤ 10*(2+log x) := by
    have xp : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
    exact (dyadicExponentSet_card_le_log X Xl).trans (by linarith only [lx,log_le_log xp Xu])
  have xp : 0 ≤ x := (Nat.cast_nonneg _).trans Xu
  exact (mul_le_mul_of_nonneg_right cap (by positivity)).trans_eq (by ring)

#print axioms high
end Gap287.G41.SBV
