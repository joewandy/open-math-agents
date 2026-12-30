import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Quantitative form of Gap287.first_above and the charge in notes/entropy.md.
Count each missed pair by its right endpoint. The union of the chosen
sites and their successors covers the complement of these endpoints. -/

namespace Gap287.G28
open Finset Real

def holes (S : Finset ℕ) (m M : ℕ) : Finset ℕ :=
  Icc m M \ (S ∪ S.image (fun n => n+1))

theorem hole_iff {S : Finset ℕ} {m M x : ℕ} (hm : m ∈ S) :
    x ∈ holes S m M ↔ m < x ∧ x ≤ M ∧ x-1 ∉ S ∧ x ∉ S := by
  simp only [holes, mem_sdiff, mem_Icc, mem_union, mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    have h := not_or.mp c
    have lt := lt_of_le_of_ne a (fun e => h.1 (e ▸ hm))
    exact ⟨lt,b,fun h' => h.2 ⟨x-1,h',by omega⟩,h.1⟩
  · rintro ⟨a,b,c,d⟩
    refine ⟨⟨a.le,b⟩,not_or.mpr ⟨d,?_⟩⟩
    rintro ⟨n,hn,rfl⟩
    exact c (by simpa using hn)

private lemma log_increment {n : ℕ} (hn : 0 < n) :
    log (↑(n+1:ℕ)) - log n ≤ 1/(n:ℝ) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← log_div (by positivity) h.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  push_cast
  field_simp
  linarith

private lemma log_lower {m M : ℕ} (hpos : 0 < m) (hM : m ≤ M) :
    log (↑(M+1:ℕ)) - log m ≤ ∑ n ∈ Icc m M, 1/(n:ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simpa only [Icc_self, sum_singleton] using log_increment hpos
  | succ M hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    linarith [log_increment (show 0 < M+1 by omega)]

/-- Among sets of the same size the terminal interval has the least mass. -/
private theorem tail_min {m a M : ℕ} {A : Finset ℕ}
    (pos : 0 < m) (sub : A ⊆ Icc m M) (ha : m ≤ a)
    (card : #(Icc a M) = #A) :
    (∑ n ∈ Icc a M, 1 / (n : ℝ)) ≤ ∑ n ∈ A, 1 / (n : ℝ) := by
  let I := Icc a M
  let f := fun n : ℕ => 1 / (n : ℝ)
  have small : (∑ n ∈ I \ A, f n) ≤ #(I \ A) • f a := by
    apply sum_le_card_nsmul
    intro n hn
    exact one_div_le_one_div_of_le (by exact_mod_cast pos.trans_le ha)
      (by exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hn).1).1)
  have big : #(A \ I) • f a ≤ ∑ n ∈ A \ I, f n := by
    rw [← sum_const]
    apply sum_le_sum
    intro n hn
    obtain ⟨u,v⟩ := mem_sdiff.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp (sub u)
    have lt : n < a := lt_of_not_ge fun h => v (mem_Icc.mpr ⟨h,hi⟩)
    exact one_div_le_one_div_of_le (by exact_mod_cast pos.trans_le lo) (by exact_mod_cast lt.le)
  rw [card_sdiff_comm (show #I = #A from card)] at small
  have x := sum_sdiff (f := f) (inter_subset_left (s₁ := I) (s₂ := A))
  have y := sum_sdiff (f := f) (inter_subset_right (s₁ := I) (s₂ := A))
  have hI : I \ (I ∩ A) = I \ A := by ext; simp
  have hA : A \ (I ∩ A) = A \ I := by ext; simp
  rw [hI] at x
  rw [hA] at y
  change I.sum f ≤ A.sum f
  exact x.ge.trans ((add_le_add_left (small.trans big) _).trans y.le)

/-- Moving the first denominator right by the total number of missed
pairs gives the usual log bound, even with arbitrary runs of omissions. -/
theorem displaced_cost {S : Finset ℕ} {m M : ℕ}
    (pos : 0 < m) (ne : S.Nonempty) (bounds : ∀ n ∈ S, m ≤ n ∧ n ≤ M) :
    (M:ℝ)+1 ≤ Real.exp (2 * (∑ n ∈ S, 1 / (n : ℝ))) *
      (↑(m + #(holes S m M) : ℕ) : ℝ) := by
  let B := S.image (fun n => n+1)
  let f (n : ℕ) : ℝ := 1/(n:ℝ)
  let A := Icc m M ∩ (S ∪ B)
  let a := m + #(holes S m M)
  have ap : 0 < a := Nat.add_pos_left pos _
  have count : #(holes S m M) + #A = M + 1 - m := by
    simpa only [holes, A, B, Nat.card_Icc] using card_sdiff_add_card_inter (Icc m M) (S ∪ B)
  obtain ⟨x,hx⟩ := ne
  have inc : x ∈ A := mem_inter.mpr ⟨mem_Icc.mpr (bounds x hx),mem_union_left _ hx⟩
  have keep : 0 < #A := card_pos.mpr ⟨x,inc⟩
  have hm := (bounds x hx)
  have ha : a ≤ M := by unfold a; omega
  have size : #(Icc a M) = #A := by rw [Nat.card_Icc]; unfold a; omega
  have hb : B.sum f ≤ S.sum f := by
    unfold B
    rw [sum_image (fun i _ j _ h => Nat.add_right_cancel h)]
    refine sum_le_sum fun i hi => one_div_le_one_div_of_le ?_ ?_
    · exact_mod_cast pos.trans_le (bounds _ hi).1
    · exact_mod_cast Nat.le_succ i
  have hnn : 0 ≤ (S ∩ B).sum f := sum_nonneg (by intros; positivity)
  have hh : log ↑(M+1:ℕ) - log a ≤ 2 * S.sum f := by
    apply (log_lower ap ha).trans
    apply (tail_min pos (show A ⊆ Icc m M from inter_subset_left) (Nat.le_add_right _ _) size).trans
    have small : A.sum f ≤ (S ∪ B).sum f :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; positivity)
    refine small.trans ?_
    linarith only [hb,hnn,sum_union_inter (s₁ := S) (s₂ := B) (f := f)]
  have ht : 0 < (a:ℝ) := by exact_mod_cast ap
  rw [← log_div (by positivity) ht.ne', log_le_iff_le_exp (by positivity), div_le_iff₀ ht] at hh
  simpa only [Nat.cast_add,Nat.cast_one,a] using hh

theorem displaced {S : Finset ℕ} {m M : ℕ}
    (pos : 0 < m) (start : m ∈ S) (bounds : ∀ n ∈ S, m ≤ n ∧ n ≤ M)
    (one : ∑ n ∈ S, 1 / (n : ℝ) = 1) :
    (M:ℝ)+1 ≤ Real.exp 2 * (↑(m + #(holes S m M) : ℕ) : ℝ) := by
  simpa only [one,mul_one] using displaced_cost pos ⟨m,start⟩ bounds

theorem span_loss {S : Finset ℕ} {m M : ℕ}
    (pos : 0 < m) (start : m ∈ S) (bounds : ∀ n ∈ S, m ≤ n ∧ n ≤ M)
    (one : ∑ n ∈ S, 1 / (n : ℝ) = 1) :
    13533*M < 100000*(m + #(holes S m M)) := by
  have h := displaced pos start bounds one
  have he : exp 2 ≤ 7.3891 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  have ht : 13533*(M:ℝ) < 100000*(↑(m + #(holes S m M) : ℕ) : ℝ) := by
    have hp : 0 < (↑(m + #(holes S m M) : ℕ) : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_right he hp.le]
  exact_mod_cast ht

#print axioms hole_iff
#print axioms displaced_cost
#print axioms displaced
#print axioms span_loss
end Gap287.G28
