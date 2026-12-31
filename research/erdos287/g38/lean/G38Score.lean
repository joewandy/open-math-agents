import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Gap287.G38
open Finset
set_option maxHeartbeats 1500000

abbrev Hits := ℕ → Finset ℕ
abbrev Groups := ℕ → Fin 4
abbrev Edge := ℕ × ℕ

/-- Count ordered hits from the same group, including the diagonal. -/
noncomputable def within (H : Hits) (g : Groups) (n : ℕ) : ℝ :=
  ∑ e ∈ H n ×ˢ H n, if g e.1 = g e.2 then (1:ℝ) else 0

def fibre (X : Finset ℕ) (H : Hits) (g : Groups) (e : Edge) : Finset ℕ :=
  X.filter (fun n => e ∈ H n ×ˢ H n ∧ g e.1 ≠ g e.2)

/-- w includes the normalization, and is the same on every label.
    The last inequality charges all choices of the ordered pair. -/
structure Moments (X L : Finset ℕ) (H : Hits) (g : Groups)
    (w : ℕ → ℝ) (T : ℝ) (B : ℕ) : Prop where
  labels : L.Nonempty
  sub : ∀ n ∈ X, H n ⊆ L
  pos : ∀ n ∈ X, 0 ≤ w n
  size : 15 ≤ T
  mass : ∑ n ∈ X, w n ≤ 1.001
  rate : 0.999*T ≤ ∑ n ∈ X, w n * (H n).card
  square : ∑ n ∈ X, w n * within H g n ≤ 1.001*T + 0.905*T^2
  spread : (((L ×ˢ L).card : ℝ))^2 * B * ∑ n ∈ X, (w n)^2 ≤ 1

variable {X L : Finset ℕ} {H : Hits} {g : Groups} {w : ℕ → ℝ} {T : ℝ} {B : ℕ}

theorem splitHits (n : ℕ) (g : Groups) (sub : H n ⊆ L) :
    ((H n).card : ℝ)^2 = within H g n +
      ∑ e ∈ L ×ˢ L, if e ∈ H n ×ˢ H n ∧ g e.1 ≠ g e.2 then (1:ℝ) else 0 := by
  let f : Edge → ℝ := fun e => if e ∈ H n ×ˢ H n ∧ g e.1 ≠ g e.2 then 1 else 0
  have rest : ∑ e ∈ H n ×ˢ H n, f e = ∑ e ∈ L ×ˢ L, f e := by
    apply sum_subset (product_subset_product sub sub)
    intro e _ he
    exact if_neg (fun t => he t.1)
  change _ = within H g n + ∑ e ∈ L ×ˢ L, f e
  unfold within
  rw [← rest,← sum_add_distrib]
  have eq : ((H n).card : ℝ)^2 = ∑ _e ∈ H n ×ˢ H n, (1:ℝ) := by
    simp [card_product,sq]
  rw [eq]
  refine sum_congr rfl ?_
  intro e he
  by_cases a : g e.1 = g e.2 <;> simp only [f,he,a,ne_eq,not_true_eq_false,not_false_eq_true, and_self, and_false, if_true, if_false,add_zero, zero_add]

theorem surplus (m : Moments X L H g w T B) :
    1 < ∑ e ∈ L ×ˢ L, ∑ n ∈ fibre X H g e, w n := by
  have point (n : ℕ) (h : n ∈ X) :
      2*T*(w n * (H n).card) ≤ T^2*w n + w n * within H g n +
        ∑ e ∈ L ×ˢ L, if e ∈ H n ×ˢ H n ∧ g e.1 ≠ g e.2 then w n else 0 := by
    have s := congrArg (fun y : ℝ => w n * y) (splitHits n g (m.sub n h))
    simp only [mul_add,mul_sum,mul_ite,mul_one,mul_zero] at s
    linarith only [s,mul_nonneg (m.pos n h) (sq_nonneg (T-(H n).card))]
  have h := sum_le_sum (s := X) point
  simp only [sum_add_distrib, ← mul_sum] at h
  unfold fibre
  simp only [sum_filter]
  rw [sum_comm]
  have ht : 0 ≤ T := le_trans (by norm_num) m.size
  linarith only [h,m.square,m.size,mul_le_mul_of_nonneg_left m.mass (sq_nonneg T),
    mul_le_mul_of_nonneg_left m.rate ht,mul_le_mul_of_nonneg_left m.size ht]

/-- A single pair of labels, chosen once, works on more than B arguments. -/
theorem frequentPair (m : Moments X L H g w T B) :
    ∃ e ∈ L ×ˢ L, B < (fibre X H g e).card := by
  let c : ℝ := (L ×ˢ L).card
  have cp : 0 < c := Nat.cast_pos.mpr (card_pos.mpr (m.labels.product m.labels))
  by_contra! bad
  have per (e : Edge) (he : e ∈ L ×ˢ L) :
      c * ∑ n ∈ fibre X H g e, w n ≤ 1 := by
    let E := fibre X H g e
    have sub : E ⊆ X := filter_subset _ _
    have a := sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) w
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at a
    have b : (∑ n ∈ E, w n ^ 2) ≤ ∑ n ∈ X, w n ^ 2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    have l : (E.card : ℝ) ≤ B := Nat.cast_le.mpr (bad e he)
    have d := a.trans (mul_le_mul l b (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    have k : (c * ∑ n ∈ E, w n)^2 ≤ 1 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left d (sq_nonneg c)).trans (by rw [← mul_assoc]; exact m.spread)
    change c * ∑ n ∈ E, w n ≤ 1
    nlinarith only [k,sq_nonneg (c * ∑ n ∈ E, w n - 1)]
  have p := sum_le_sum (s := L ×ˢ L) per
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at p
  exact (ne_of_lt ((mul_lt_mul_of_pos_left (surplus m) cp).trans_le p))
    (by rw [mul_one])

#print axioms splitHits
#print axioms surplus
#print axioms frequentPair
end Gap287.G38
