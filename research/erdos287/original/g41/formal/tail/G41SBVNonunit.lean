import G41SBVLow
import Mathlib.Data.Nat.Factorization.Basic

/-! Removing the induced mask is charged only on the small-conductor
branch. For a principal character the same charge measures the exact
difference between unrestricted mass and unit mass. -/
noncomputable section
namespace Gap287.G41.SBV
open Finset Real
open scoped Classical
set_option maxHeartbeats 2700000

variable {X Q R q : ℕ} {x : ℝ} {f : ℕ → ℝ}

private theorem factors (qp : 0 < q) (qx : (q:ℝ) ≤ x) :
    (q.primeFactors.card:ℝ) ≤ 2*log x := by
  have bound : 2^q.primeFactors.card ≤ q := by
    apply le_trans _ (Nat.le_of_dvd qp (Nat.prod_primeFactors_dvd q))
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le 2) fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le
  have b : (2:ℝ)^q.primeFactors.card ≤ x := le_trans (by exact_mod_cast bound) qx
  have z := log_le_log (by positivity) b
  rw [log_pow] at z
  have l : (1:ℝ)/2 ≤ log 2 := by
    have t := Real.le_log_one_add_of_nonneg (x := (1:ℝ)) (by norm_num)
    norm_num at t ⊢
    linarith only [t]
  nlinarith only [z,mul_le_mul_of_nonneg_left l
    (Nat.cast_nonneg (α := ℝ) q.primeFactors.card)]

private lemma hitCost (Xu : (X:ℝ) ≤ x) (rp : 1 ≤ R)
    (hf : ∀ n, f n ≤ 10^16)
    (rough : ∀ n, f n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → R^2 ≤ p)
    (p : ℕ) (pp : p.Prime) :
    ∑ n ∈ Icc 1 X with p ∣ n, f n ≤ 10^16 * x / (R:ℝ)^2 := by
  have xp := (Nat.cast_nonneg _).trans Xu
  by_cases low : R^2 ≤ p
  · have eq : (Icc 1 X).filter (fun n => p ∣ n) =
        (range X.succ).filter (fun n => n ≠ 0 ∧ p ∣ n) := by
      ext n
      simp only [mem_filter,mem_range,mem_Icc]
      omega
    apply (sum_le_sum fun n _ => hf n).trans
    rw [sum_const,nsmul_eq_mul,eq,Nat.card_multiples']
    have rp' : (0:ℝ) < R := Nat.cast_pos.mpr rp
    have le : ((X/p:ℕ):ℝ) * (R:ℝ)^2 ≤ x := by
      exact le_trans (by exact_mod_cast
        (Nat.mul_le_mul_left (X/p) low).trans (Nat.div_mul_le_self X p)) Xu
    rw [le_div_iff₀ (by positivity)]
    linear_combination 10^16*le
  have z : (∑ n ∈ Icc 1 X with p ∣ n, f n) = 0 := by
    apply sum_eq_zero
    intro n hn
    by_contra e
    exact low (rough n e p pp (mem_filter.mp hn).2)
  rw [z]
  positivity

theorem nonunit (Xu : (X:ℝ) ≤ x) (rp : 1 ≤ R) (qp : 0 < q) (qx : (q:ℝ) ≤ x)
    (hf : ∀ n, 0 ≤ f n) (hu : ∀ n, f n ≤ 10^16)
    (rough : ∀ n, f n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → R^2 ≤ p) :
    missing X f q ≤ 2*10^16 * log x * x / (R:ℝ)^2 := by
  have xp := (Nat.cast_nonneg _).trans Xu
  let g := fun n p : ℕ => if p ∣ n then f n else 0
  have gn (n p) : 0 ≤ g n p := by unfold g; split <;> simp [hf]
  have cover (n : ℕ) :
      (if ¬n.Coprime q then f n else 0) ≤ ∑ p ∈ q.primeFactors, g n p := by
    split
    · rename_i e
      obtain ⟨p,pp,pn,pq⟩ := Nat.Prime.not_coprime_iff_dvd.mp e
      have hp := Nat.mem_primeFactors.mpr ⟨pp,pq,qp.ne'⟩
      exact (show f n = g n p from (if_pos pn).symm).le.trans
        (single_le_sum (fun m _ => gn n m) hp)
    exact sum_nonneg fun p _ => gn n p
  rw [missing,sum_filter]
  apply (sum_le_sum fun n _ => cover n).trans
  rw [sum_comm]
  have price (p) (hp : p ∈ q.primeFactors) :
      ∑ n ∈ Icc 1 X, g n p ≤ 10^16 * x / (R:ℝ)^2 := by
    simpa only [sum_filter,g] using hitCost Xu rp hu rough p (Nat.mem_primeFactors.mp hp).1
  apply (sum_le_sum price).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (factors qp qx) (by positivity)).trans_eq (by ring)

private lemma residueSize (X q t : ℕ) :
    ((Icc 1 X).filter fun n => n ≡ t [MOD q]).card ≤ X/q+1 := by
  let S := (Icc 1 X).filter fun n => n ≡ t [MOD q]
  have h : Set.InjOn (fun n => n/q) S := by
    intro m hm n hn e
    have z : m % q = n % q := (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
    change m/q = n/q at e
    have t := Nat.mod_add_div m q
    rwa [z,e,Nat.mod_add_div,eq_comm] at t
  rw [← card_image_of_injOn h]
  apply le_trans _ (card_range (X/q+1)).le
  apply card_le_card
  intro m hm
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
  exact mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))

theorem trivial (Xu : (X:ℝ) ≤ x) (qp : 0 < q) (qx : (q:ℝ) ≤ x)
    (hf : ∀ n, 0 ≤ f n) (hu : ∀ n, f n ≤ 10^16) (t : ℕ) :
    |residue X f q t - mass X f/(q.totient:ℝ)| ≤ 10^18*x/(q.totient:ℝ) := by
  have tot : (q.totient:ℝ) ≤ q := Nat.cast_le.mpr (Nat.totient_le _)
  have tp : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp)
  have xp := (Nat.cast_nonneg _).trans Xu
  have res : residue X f q t ≤ 10^18*x/(q.totient:ℝ) := by
    apply (sum_le_sum fun n _ => hu n).trans
    rw [sum_const,nsmul_eq_mul,le_div_iff₀ tp]
    have le : ((((Icc 1 X).filter fun n => n ≡ t [MOD q]).card:ℝ)) * q.totient ≤ x+x := by
      apply (mul_le_mul_of_nonneg_left tot (Nat.cast_nonneg _)).trans
      apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (residueSize X q t))
        (Nat.cast_nonneg (α := ℝ) q)).trans
      apply le_trans _ (add_le_add Xu qx)
      exact_mod_cast (show (X/q+1)*q ≤ X+q by
        rw [add_mul,one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self X q) q)
    linarith only [le,xp]
  have m : mass X f ≤ 10^18*x := by
    apply (sum_le_sum fun n _ => hu n).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    linarith only [Xu,xp]
  have p : 0 ≤ residue X f q t := sum_nonneg fun n _ => hf n
  have w : 0 ≤ mass X f := sum_nonneg fun n _ => hf n
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (div_nonneg w tp.le)).trans res,
    (sub_le_self _ p).trans (div_le_div_of_nonneg_right m tp.le)⟩

#print axioms nonunit
#print axioms trivial
end Gap287.G41.SBV
