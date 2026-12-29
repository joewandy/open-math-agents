import Exclusion
import Span

/-!
Two sufficient counting tests at a specified maximum. These test ordinary
integers and reciprocal sums. They do not quantify over putative solutions.
The analytic estimates for the counts are separate from this implication.
-/

open Finset
namespace Gap287
noncomputable section
open scoped Classical

/-- The numerator test for the proportional cofactor interval.
It works for every common denominator, including a multiple of the lcm. -/
def Exceptional (M q : ℕ) : Prop :=
  ∃ J : Finset ℕ, J.Nonempty ∧
    (∀ j ∈ J, 13533*(M/q) < 100000*j ∧ j ≤ M/q) ∧
    ∀ D : ℕ, (∀ j ∈ J, j ∣ D) → q ∣ ∑ j ∈ J, D / j

theorem exceptional_of_mem {A : Finset ℕ} {M q : ℕ} (hq : q.Prime)
    (hs : mass A = 1) (hrange : ∀ n ∈ A, 13533*M < 100000*n ∧ n ≤ M)
    {n : ℕ} (hn : n ∈ A) (hd : q ∣ n) : Exceptional M q := by
  let S := A.filter fun t => q ∣ t
  let J := S.image fun t => t/q
  have hpos : ∀ t ∈ A, 0 < t := fun t ht => by have := hrange t ht; omega
  refine ⟨J,⟨n/q, mem_image_of_mem _ (mem_filter.mpr ⟨hn,hd⟩)⟩,?_,?_⟩
  · intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    obtain ⟨ht,hqt⟩ := mem_filter.mp ht
    obtain ⟨hlo,hhi⟩ := hrange t ht
    refine ⟨Nat.lt_of_mul_lt_mul_right (a := q) ?_, Nat.div_le_div_right hhi⟩
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.div_mul_cancel hqt]
    exact (Nat.mul_le_mul_left 13533 (show M/q*q ≤ M by rw [mul_comm]; exact Nat.mul_div_le M q)).trans_lt hlo
  · intro D hD
    have inj : Set.InjOn (fun t => t/q) ↑S := by
      intro a ha b hb hab
      change a/q = b/q at hab
      rw [← Nat.div_mul_cancel (show q ∣ a from (mem_filter.mp ha).2),
        ← Nat.div_mul_cancel (show q ∣ b from (mem_filter.mp hb).2),hab]
    unfold J
    rw [sum_image inj]
    have hdiv : ∀ t ∈ A, q^1 ∣ t → t / q^1 ∣ D := by
      rw [pow_one]
      exact fun t ht hd => hD _ (mem_image_of_mem _ (mem_filter.mpr ⟨ht,hd⟩))
    simpa only [pow_one] using row_dvd hs hpos hq (by decide : 0 < 1) hdiv

def Large (M K n : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ M < q*(K+1)

def Possible (M K n : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ M < q*(K+1) ∧ Exceptional M q

/-- Adjacent starts in the top half with two sufficiently large factors. -/
def starts (M K : ℕ) : Finset ℕ :=
  (Ico (M/2+1) M).filter (fun n => Large M K n ∧ Large M K (n+1))

def escapes (M K : ℕ) : Finset ℕ :=
  (starts M K).filter (fun n => Possible M K n ∨ Possible M K (n+1))

/-- The alternative test, counting predecessors of primes. -/
def predecessors (M K : ℕ) : Finset ℕ :=
  (Ico (M/2+1) M).filter (fun n => Large M K n ∧ (n+1).Prime)

def escapedPredecessors (M K : ℕ) : Finset ℕ :=
  (predecessors M K).filter (fun n => Possible M K n)

/-- Enough survivors in either count would force the required gap.
One may choose a different test and a different K at each M. -/
def Enough (M : ℕ) : Prop :=
  ∃ K : ℕ, (escapes M K).card < (starts M K).card ∨
    (escapedPredecessors M K).card < (predecessors M K).card

/-- No representation of this maximum with gaps at most two can pass
either purely arithmetical test. -/
theorem fails_tests {A : Finset ℕ} {m M : ℕ}
    (hpos : 0 < m) (hlt : m < M) (hrange : ∀ n ∈ A, m ≤ n ∧ n ≤ M)
    (hm : m ∈ A) (hM : M ∈ A)
    (hpairs : ∀ n, m ≤ n → n < M → n ∈ A ∨ n+1 ∈ A)
    (hs : mass A = 1) : ¬ Enough M := by
  have upper := first_le_half hpos hlt hrange hM hs
  have lower := first_above hpos hlt.le hrange hm hpairs hs
  have hr (n : ℕ) (hn : n ∈ A) : 13533*M < 100000*n ∧ n ≤ M := by
    obtain ⟨lo,hi⟩ := hrange n hn
    omega
  rintro ⟨K,h⟩
  have pay (n : ℕ) (hn : n ∈ A) (hf : Large M K n) : Possible M K n := by
    obtain ⟨q,hq,hd,hb⟩ := hf
    exact ⟨q,hq,hd,hb,exceptional_of_mem hq hs hr hn hd⟩
  rcases h with left|right
  · apply left.not_ge
    apply card_le_card
    intro n hn
    obtain ⟨hh,hf,hg⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hh
    refine mem_filter.mpr ⟨hn,?_⟩
    exact (hpairs n (by omega) hu).imp (fun ht => pay n ht hf) (fun ht => pay (n+1) ht hg)
  · apply right.not_ge
    apply card_le_card
    intro n hn
    obtain ⟨hh,hf,hp⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hh
    refine mem_filter.mpr ⟨hn,pay n ?_ hf⟩
    refine (hpairs n (by omega) hu).resolve_right fun ht => ?_
    have hbound (i : ℕ) (hi : i ∈ A) : i < (n+1)^1 * (1+1) := by
      rw [pow_one]
      have := hrange i hi
      omega
    have hsmall : 1 * Nat.factorial 1 < n+1 := by simpa using hp.one_lt
    exact absent hs (fun i hi => hpos.trans_le (hrange i hi).1) hp (by decide : 0 < 1)
      hbound hsmall _ ht (by rw [pow_one])

#print axioms exceptional_of_mem
#print axioms fails_tests
end
end Gap287
