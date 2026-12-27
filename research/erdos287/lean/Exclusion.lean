import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An elementary power-of-a-prime version of Peng's exclusion lemma.
The denominator bound uses a common multiple, here a small factorial. -/
open Finset
namespace Gap287

noncomputable def mass (s : Finset ℕ) : ℝ := ∑ n ∈ s, 1 / (n : ℝ)

private def Vanishes (p : ℕ) (x : ℝ) : Prop :=
  ∃ b a : ℕ, ¬p ∣ b ∧ b * x = ((p * a : ℕ) : ℝ)

private lemma vanish_add {p : ℕ} (hp : p.Prime) {x y : ℝ}
    (hx : Vanishes p x) (hy : Vanishes p y) : Vanishes p (x + y) := by
  obtain ⟨b,a,hb,h⟩ := hx
  obtain ⟨d,c,hd,g⟩ := hy
  refine ⟨b*d, a*d + c*b, fun h' => (hp.dvd_mul.mp h').elim hb hd, ?_⟩
  push_cast at *
  linear_combination (d:ℝ) * h + (b:ℝ) * g

private lemma vanish_sum {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ n ∈ s, Vanishes p (f n)) : Vanishes p (∑ n ∈ s, f n) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,hp.not_dvd_one,by simp⟩
  | @insert n s hn ih =>
    rw [sum_insert hn]
    exact vanish_add hp (h n (mem_insert_self ..)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

private lemma vanish_term {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (e D : ℕ)
    (hd : ¬p^e ∣ n) : Vanishes p ((p:ℝ)^e * D * (1 / n)) := by
  induction e generalizing n with
  | zero => simp at hd
  | succ e ih =>
    by_cases h : p ∣ n
    · obtain ⟨m,rfl⟩ := h
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.pos] at hd
      convert ih hm hd using 1
      have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
      push_cast
      field_simp
      ring
    · refine ⟨n,p^e*D,h,?_⟩
      push_cast
      rw [pow_succ]
      field_simp

/-- The common denominator can be chosen after the cofactors are known.
Taking a larger common multiple also works. -/
theorem row_dvd {s : Finset ℕ} (hs : mass s = 1) (hpos : ∀ n ∈ s, 0 < n)
    {p e D : ℕ} (hp : p.Prime) (he : 0 < e)
    (hD : ∀ n ∈ s, p^e ∣ n → n / p^e ∣ D) :
    p ∣ ∑ n ∈ s.filter (fun n => p^e ∣ n), D / (n / p^e) := by
  let d := p^e
  let A := s.filter (fun n => d ∣ n)
  let T := ∑ n ∈ A, D / (n / d)
  have link (n : ℕ) (hn : n ∈ A) : D / (n/d) * n = d * D := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    have hdiv : n / d ∣ D := hD n h₁ h₂
    calc
      _ = D / (n/d) * ((n/d) * d) :=
        congrArg (D / (n/d) * ·) (Nat.div_mul_cancel (mem_filter.mp hn).2).symm
      _ = d * D := by rw [← mul_assoc, Nat.div_mul_cancel hdiv, mul_comm]
  let f (n : ℕ) : ℝ := (p:ℝ)^e * D * (1 / n)
  have eqT : ∑ n ∈ A, f n = T := by
    simp only [T, Nat.cast_sum]
    refine sum_congr rfl fun n hn => ?_
    have h : (0:ℝ) < n := by exact_mod_cast hpos n (mem_filter.mp hn).1
    dsimp [f]
    rw [← mul_div_assoc, mul_one, div_eq_iff h.ne', eq_comm]
    exact_mod_cast link n hn
  have eqS : ∑ n ∈ s, f n = ((d * D : ℕ) : ℝ) := by
    simp only [f, ← mul_sum, show ∑ n ∈ s, 1 / (n:ℝ) = 1 from hs, mul_one,
      Nat.cast_mul, d, Nat.cast_pow]
  have rem := vanish_sum (f := f) (s := s.filter (fun n => ¬ d ∣ n)) hp
    (fun n hn => vanish_term hp (hpos n (mem_filter.mp hn).1) e D (mem_filter.mp hn).2)
  obtain ⟨b,a,hb,h⟩ := rem
  have split := sum_filter_add_sum_filter_not s (fun n => d ∣ n) f
  rw [eqT, eqS] at split
  have hrel : b*T+p*a=b*(d*D) := by
    have ht : (b:ℝ)*T+↑(p*a : ℕ)=b*↑(d*D : ℕ) := by
      rw [← h, ← mul_add, split]
    exact_mod_cast ht
  have dv : p ∣ b * (d * D) := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_pow_self p (ne_of_gt he)) D) b
  rw [← hrel] at dv
  have ht : p ∣ T := (hp.dvd_mul.mp
    ((Nat.dvd_add_iff_left (dvd_mul_right p a)).mpr dv)).resolve_left hb
  exact ht

/-- Exclude all multiples of a large prime power using only a small bound
on the number of possible cofactors. The proof does not assume small gaps. -/
theorem absent {s : Finset ℕ} (hs : mass s = 1) (hpos : ∀ n ∈ s, 0 < n)
    {p e K : ℕ} (hp : p.Prime) (he : 0 < e)
    (hK : ∀ n ∈ s, n < p^e * (K+1))
    (hsmall : K * K.factorial < p) :
    ∀ n ∈ s, ¬p^e ∣ n := by
  let d := p^e
  let D := K.factorial
  let A := s.filter (fun n => d ∣ n)
  have dpos : 0 < d := pow_pos hp.pos _
  have Dpos : 0 < D := Nat.factorial_pos K
  have bounds (n : ℕ) (hn : n ∈ A) : n/d ∈ Icc 1 K := by
    obtain ⟨hn',hd⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le dpos).2 (by
      rw [one_mul]; exact Nat.le_of_dvd (hpos _ hn') hd),
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul dpos).mpr (by
        rw [Nat.mul_comm]; exact hK _ hn'))⟩
  have inj : Set.InjOn (fun n => n/d) ↑A := by
    intro a ha b hb hab
    change a/d = b/d at hab
    rw [← Nat.div_mul_cancel (show d ∣ a from (mem_filter.mp ha).2),
        ← Nat.div_mul_cancel (show d ∣ b from (mem_filter.mp hb).2), hab]
  have ca : A.card ≤ K := by
    simpa using card_le_card_of_injOn (fun n => n/d) (fun n => bounds n) inj
  let T := ∑ n ∈ A, D / (n / d)
  have thin : T < p := calc
    T ≤ A.card * D := by
      simpa using sum_le_card_nsmul A (fun n => D / (n / d)) D (fun _ _ => Nat.div_le_self ..)
    _ ≤ K * D := Nat.mul_le_mul_right _ ca
    _ < p := hsmall
  have ht : p ∣ T := row_dvd hs hpos hp he (fun n hn hd => by
    obtain ⟨lo,hi⟩ := mem_Icc.mp (bounds n (mem_filter.mpr ⟨hn,hd⟩))
    exact Nat.dvd_factorial lo hi)
  intro n hn hd
  have hm : n ∈ A := mem_filter.mpr ⟨hn,hd⟩
  obtain ⟨lo,hi⟩ := mem_Icc.mp (bounds n hm)
  have hx : 0 < D / (n/d) :=
    Nat.div_pos (Nat.le_of_dvd Dpos (Nat.dvd_factorial lo hi)) lo
  exact thin.not_ge (Nat.le_of_dvd (hx.trans_le (single_le_sum
    (f := fun i => D / (i/d)) (fun _ _ => Nat.zero_le _) hm)) ht)

#print axioms row_dvd
#print axioms absent
end Gap287
