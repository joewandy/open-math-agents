import G32Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! G35. Specialize the G23 eleven-group calculation to the sharper joint
upper bound and a smaller first moment. The six inequalities remain inputs. -/
namespace Gap287.G35
open Finset
set_option maxHeartbeats 3600000

private lemma short (b : Finset ℕ) (hb : b ⊆ range 11)
    (bad : ∀ g ∈ b, ∀ h ∈ b, g+3 ≤ h → g+8 < h) : b.card ≤ 3 := by
  by_cases hn : b.Nonempty
  · let u := b.min' hn
    have hu : u ∈ b := min'_mem b hn
    let low := b.filter (· ≤ u+2)
    have hin : u ∈ low := mem_filter.mpr ⟨hu, by omega⟩
    let a := low.max' ⟨_,hin⟩
    have ha : a ∈ low := max'_mem low _
    have hi := mem_filter.mp ha
    have sub : b ⊆ Icc u a ∪ Icc (a+9) 10 := by
      intro h hh
      have hu' : u ≤ h := min'_le b h hh
      have endp := mem_range.mp (hb hh)
      rw [mem_union, mem_Icc, mem_Icc]
      by_cases hl : h ≤ u+2
      · exact Or.inl ⟨hu', le_max' low h (mem_filter.mpr ⟨hh,hl⟩)⟩
      have d := bad u hu h hh (by omega)
      have d' := bad a hi.1 h hh (by omega)
      omega
    apply le_trans (card_le_card sub)
    apply le_trans (card_union_le ..)
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

private lemma point (f : ℕ → ℝ) (t : ℝ)
    (bad : ∀ g ∈ range 11, f g ≠ 0 → ∀ h ∈ range 11, f h ≠ 0 → g+3 ≤ h → g+8 < h) :
    2*(t/3)*(∑ g ∈ range 11, f g) ≤ (∑ g ∈ range 11, f g ^ 2) + t^2/3 := by
  let b := (range 11).filter (fun i => f i ≠ 0)
  have sm : b.card ≤ 3 := by
    apply short b (filter_subset ..)
    intro g hg h hh
    exact bad g (mem_filter.mp hg).1 (mem_filter.mp hg).2 h
      (mem_filter.mp hh).1 (mem_filter.mp hh).2
  have hb : (b.card:ℝ) ≤ 3 := by exact_mod_cast sm
  have hh : ∑ g ∈ range 11, (2*(t/3)*f g - f g ^ 2) ≤ t^2/3 := by
    rw [← sum_subset (show b ⊆ range 11 from filter_subset ..) (by
      intro g hg hn
      have hz : f g = 0 := by
        by_contra h
        exact hn (mem_filter.mpr ⟨hg,h⟩)
      rw [hz]; ring)]
    apply le_trans (sum_le_card_nsmul _ _ ((t/3)^2) (fun i _ => by
      nlinarith [sq_nonneg (f i-t/3)]))
    rw [nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (t/3))]
  rw [sum_sub_distrib, ← mul_sum] at hh
  linarith



/-- A common real polynomial P and a second polynomial Q. The sign of Q
can vary. Its three new moments are one mixed mass, one square and one
mixed first moment. The hypotheses are finite real inequalities. -/
theorem separated {s : Finset ℕ} {w P Q : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {t : ℝ}
    (hn : ∀ n ∈ s, 0 ≤ w n) (ht : 36.7 ≤ t)
    (mass : ∑ n ∈ s, w n * P n ^ 2 ≤ 1.00001)
    (hit : 0.99999*t ≤ ∑ n ∈ s, w n * P n ^ 2 * ∑ g ∈ range 11, f n g)
    (sq : ∑ n ∈ s, w n * P n ^ 2 * (∑ g ∈ range 11, f n g ^ 2) ≤
          1.00001*t + 3.4141*t^2/11)
    (cross : ∑ n ∈ s, w n * P n * Q n ≤ 0.00001*t)
    (extra : ∑ n ∈ s, w n * Q n ^ 2 ≤ 0.48001*t + 0.00001*t^2)
    (mixed : 0.47999*t - 0.00001*t^2 ≤
       ∑ n ∈ s, w n * P n * Q n * ∑ g ∈ range 11, f n g) :
    ∃ n ∈ s, ∃ g ∈ range 11, f n g ≠ 0 ∧
    ∃ h ∈ range 11, f n h ≠ 0 ∧ g+3 ≤ h ∧ h ≤ g+8 := by
  by_contra! bad
  have hi (n : ℕ) (h : n ∈ s) :
      2*t*(w n * P n ^ 2 * ∑ g ∈ range 11, f n g) +
      2*(w n * P n * Q n * ∑ g ∈ range 11, f n g) ≤
      3*(w n * P n ^ 2 * ∑ g ∈ range 11, f n g ^ 2) +
      t^2*(w n * P n ^ 2) + 2*t*(w n * P n * Q n) + w n * Q n ^ 2 := by
    have u := point (fun g => P n*f n g) (t*P n+Q n) (by
      intro g hg hpg j hj hpj
      apply bad n h g hg _ j hj _
      · exact (mul_ne_zero_iff.mp hpg).2
      · exact (mul_ne_zero_iff.mp hpj).2)
    simp only [mul_pow, ← mul_sum] at u
    linarith [mul_le_mul_of_nonneg_left u (hn n h)]
  have h := sum_le_sum (s := s) hi
  simp only [sum_add_distrib, ← mul_sum] at h
  have ht' : 0 < t := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hit ht'.le, mul_le_mul_of_nonneg_left cross ht'.le,
      mul_le_mul_of_nonneg_left mass (sq_nonneg t), mul_le_mul_of_nonneg_right ht ht'.le]



theorem rate (μ ν x e : ℝ) (hm : μ ≤ 3.261918) (hv : ν ≤ 0.0424)
    (hx : 0.03877 ≤ x) (he : e ≤ 0.00047) :
    μ + 3.572*x + 3.62*(ν-x) + e < 3.4141 := by
  linarith

/-- Even dropping all comparison errors, the former separate price misses. -/
theorem oldPrice (μ ν T : ℝ) (hm : 3.2634887 ≤ μ) (hv : 0.0423973 ≤ ν)
    (ht : 0 < T) (hu : T ≤ 36.9) :
    1 - 3*(μ+(2/0.553)*ν)/11 - 2.52/T < 0 := by
  have old : 3.4168 < μ+(2/0.553)*ν := by linarith
  have gap : 0.0682 < 2.52/T := (lt_div_iff₀ ht).mpr (by linarith)
  linarith

#print axioms separated
#print axioms rate
#print axioms oldPrice
end Gap287.G35
