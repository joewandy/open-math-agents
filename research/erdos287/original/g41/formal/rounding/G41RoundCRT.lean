import G41ResidueCount
import Mathlib.Data.Nat.ChineseRemainder

/-! A real half-open interval and a fixed residue class. The error in
the product of periodic factors is bounded by the product of their
individual sums of absolute values, even for signed factors. -/
noncomputable section
namespace Gap287.G41.Rounding
open Finset
set_option maxHeartbeats 1500000

variable {w r p : ℕ} {s P : Finset ℕ} {l t : ℝ}

def Interval (s : Finset ℕ) (w r : ℕ) (l t : ℝ) :=
  ∀ n, n ∈ s ↔ n % w = r ∧ l < (n:ℝ) ∧ (n:ℝ) ≤ t

theorem count (proper : r < w) (low : 0 ≤ l) (top : l ≤ t)
    (spec : Interval s w r l t) : |(s.card:ℝ) - (t-l)/w| ≤ 1 := by
  let f := fun n : ℕ => n+w
  have hr : (r:ℝ) < w := by exact_mod_cast proper
  have m : Interval (s.image f) w r (l+w) (t+w) := by
    intro n
    constructor
    · intro a
      obtain ⟨n,hn,rfl⟩ := mem_image.mp a
      obtain ⟨res,lo,hi⟩ := (spec _).mp hn
      simp only [f,Nat.add_mod_right,Nat.cast_add]
      exact ⟨res,by linarith only [lo],by linarith only [hi]⟩
    rintro ⟨res,lo,hi⟩
    have ge : w ≤ n := by
      have eq : (w:ℝ) ≤ n := by linarith only [lo,low]
      exact_mod_cast eq
    have eq : (n-w)+w = n := Nat.sub_add_cancel ge
    refine mem_image.mpr ⟨n-w,(spec _).mpr ?_,eq⟩
    rw [← eq,Nat.add_mod_right] at res
    rw [← eq,Nat.cast_add] at lo hi
    exact ⟨res,by linarith only [lo],by linarith only [hi]⟩
  have h := Setup.exactCount (w := w) proper (by linarith only [hr,low])
    (add_le_add_left top (w:ℝ)) (s.image f) m
  rw [card_image_of_injective _ (fun _ _ eq => Nat.add_right_cancel eq),
    show t+w-(l+w) = t-l by ring] at h
  exact h.le

theorem slice (proper : r < w) (spec : Interval s w r l t) (cp : p.Coprime w)
    {x : ℕ} (hx : x < p) :
    ∃ y < p*w, Interval (s.filter fun n => n%p=x) (p*w) y l t := by
  let a := Nat.chineseRemainder cp x r
  have cap : a.val < p*w := Nat.chineseRemainder_lt_mul cp x r (by omega) (by omega)
  refine ⟨a.val,cap,?_⟩
  intro n
  have eq : n % (p*w) = a.val ↔ n%p=x ∧ n%w=r := by
    have l : a.val % p = x := Eq.trans a.property.1 (Nat.mod_eq_of_lt hx)
    have u : a.val % w = r := Eq.trans a.property.2 (Nat.mod_eq_of_lt proper)
    have h := Nat.modEq_and_modEq_iff_modEq_mul (a := n) (b := a.val) cp
    simp only [Nat.ModEq,Nat.mod_eq_of_lt cap,l,u] at h
    exact h.symm
  rw [mem_filter,spec n,eq]
  tauto

theorem splitSum (pp : p.Prime) (fresh : p ∉ P) (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ s, ∏ q ∈ insert p P, f q (n%q)) =
      ∑ x ∈ range p, f p x * ∑ n ∈ s with n%p = x, ∏ q ∈ P, f q (n%q) := by
  rw [← sum_fiberwise_of_maps_to (g := fun n => n%p) (s := s) (t := range p)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ pp.pos))]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [prod_insert fresh,(mem_filter.mp hn).2]

theorem splitMean (fresh : p ∉ P) (l t : ℝ) (w : ℕ) (f : ℕ → ℕ → ℝ) :
    (t-l)/w * (∏ q ∈ insert p P, (∑ x ∈ range q, f q x)/(q:ℝ)) =
    ∑ x ∈ range p, f p x *
      ((t-l)/(↑(p*w:ℕ):ℝ) * (∏ q ∈ P, (∑ z ∈ range q, f q z)/(q:ℝ))) := by
  rw [prod_insert fresh,← sum_mul,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem crtError (pr : ∀ p ∈ P, p.Prime) (cop : ∀ p ∈ P, p.Coprime w)
    (proper : r < w) (low : 0 ≤ l) (top : l ≤ t)
    (spec : Interval s w r l t) (f : ℕ → ℕ → ℝ) :
    |(∑ n ∈ s, ∏ q ∈ P, f q (n%q)) -
      (t-l)/w * (∏ q ∈ P, (∑ x ∈ range q, f q x)/(q:ℝ))| ≤
      ∏ q ∈ P, ∑ x ∈ range q, |f q x| := by
  induction P using Finset.induction_on generalizing w r s with
  | empty =>
    simp only [prod_empty,sum_const,nsmul_eq_mul,mul_one]
    exact count proper low top spec
  | @insert p P fresh ih =>
    have pp := pr p (mem_insert_self ..)
    have rest : ∀ q ∈ P, Nat.Prime q := fun q h => pr q (mem_insert_of_mem h)
    have ok : ∀ q ∈ P, Nat.Coprime q (p*w) := fun q h =>
      Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_primes (rest q h) pp).mpr
        (fun e => fresh (e ▸ h)),cop q (mem_insert_of_mem h)⟩
    rw [splitSum pp fresh,splitMean fresh,← sum_sub_distrib,prod_insert fresh,sum_mul]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro x hx
    obtain ⟨y,hy,next⟩ := slice proper spec (cop p (mem_insert_self ..)) (mem_range.mp hx)
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (ih rest ok hy next) (abs_nonneg _)

#print axioms count
#print axioms slice
#print axioms splitSum
#print axioms splitMean
#print axioms crtError
end Gap287.G41.Rounding
