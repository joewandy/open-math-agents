import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient

/-! A divisor moment with no external number theory library.
Each additional power of the divisor count is one Dirichlet convolution
inequality. The totient denominator consumes one such power. -/
noncomputable section
namespace Gap287.G41.Reservation
open Finset Real
set_option maxHeartbeats 1000000

theorem divisor_submul (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  let f : ℕ × ℕ → ℕ := fun t => t.1 * t.2
  have sub : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image f := by
    intro n hn
    obtain ⟨d,h⟩ := Nat.mem_divisors.mp hn
    obtain ⟨i,j,di,dj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul d
    exact mem_image.mpr ⟨(i,j),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨di,left_ne_zero_of_mul h⟩,
       Nat.mem_divisors.mpr ⟨dj,right_ne_zero_of_mul h⟩⟩,rfl⟩
  exact ((card_le_card sub).trans card_image_le).trans_eq (card_product _ _)

private def term (b : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (n.divisors.card:ℝ)^b / n, by simp⟩

private theorem term_nonneg (b n : ℕ) : 0 ≤ term b n := by
  change 0 ≤ (n.divisors.card:ℝ)^b / n
  positivity

private theorem step (b n : ℕ) : term (b+1) n ≤ (term b * term b) n := by
  have hc : n.divisorsAntidiagonal.card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors,card_map]
  rw [ArithmeticFunction.mul_apply]
  calc
    _ = ∑ _ ∈ n.divisorsAntidiagonal, term b n := by
      rw [sum_const,nsmul_eq_mul,hc]
      change (n.divisors.card:ℝ)^(b+1) / n =
        n.divisors.card * ((n.divisors.card:ℝ)^b / n)
      ring
    _ ≤ _ := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨e,_⟩ := Nat.mem_divisorsAntidiagonal.mp ht
      rw [← e]
      change (((t.1*t.2).divisors.card:ℝ)^b / ((t.1*t.2:ℕ):ℝ)) ≤
        ((t.1.divisors.card:ℝ)^b / t.1) * ((t.2.divisors.card:ℝ)^b / t.2)
      rw [div_mul_div_comm,← mul_pow,Nat.cast_mul]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast divisor_submul t.1 t.2

private theorem harmonicMoment (Q b : ℕ) :
    (∑ n ∈ Ioc 0 Q, term b n) ≤ (1+log Q)^(2^b:ℕ) := by
  induction b with
  | zero =>
    rw [pow_zero,pow_one]
    have hi : Ioc 0 Q = Icc 1 Q := by ext n; simp only [mem_Ioc,mem_Icc]; omega
    have he : (∑ n ∈ Ioc 0 Q, term 0 n) = (harmonic Q:ℝ) := by
      rw [hi,harmonic_eq_sum_Icc,Rat.cast_sum]
      refine sum_congr rfl fun n _ => ?_
      change (n.divisors.card:ℝ)^0 / n = _
      simp
    exact he.trans_le (harmonic_le_one_add_log Q)
  | succ b ih =>
    calc
      _ ≤ ∑ n ∈ Ioc 0 Q, (term b * term b) n := sum_le_sum fun n _ => step b n
      _ ≤ ∑ t ∈ Ioc 0 Q ×ˢ Ioc 0 Q, term b t.1 * term b t.2 := by
        rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun t _ _ => mul_nonneg (term_nonneg ..) (term_nonneg ..)
      _ = (∑ n ∈ Ioc 0 Q, term b n)^2 := by
        rw [sq,sum_product,sum_mul]
        exact sum_congr rfl fun n _ => (mul_sum (Ioc 0 Q) (term b) (term b n)).symm
      _ ≤ _ := by
        rw [pow_succ (2:ℕ) b,pow_mul]
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => term_nonneg ..) ih 2

theorem divisor_moment (Q b : ℕ) :
    (∑ n ∈ Icc 1 Q, (n.divisors.card:ℝ)^b / (n.totient:ℝ)) ≤
      (1+log Q)^(2^(b+1):ℕ) := by
  have hi : Icc 1 Q = Ioc 0 Q := by ext n; simp only [mem_Ioc,mem_Icc]; omega
  rw [hi]
  refine le_trans (sum_le_sum ?_) (harmonicMoment Q (b+1))
  intro n hn
  have np := (mem_Ioc.mp hn).1
  have fp := Nat.totient_pos.mpr np
  have lim : n ≤ n.divisors.card * n.totient := by
    calc
      n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
      _ ≤ ∑ _ ∈ n.divisors, n.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd fp (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const,smul_eq_mul]
  change _ ≤ (n.divisors.card:ℝ)^(b+1)/n
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr fp) (Nat.cast_pos.mpr np),pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast lim

#print axioms divisor_moment
end Gap287.G41.Reservation
