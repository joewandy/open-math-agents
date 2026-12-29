import Exclusion
import MassWindow
import SquarePrimes
import FormalConjectures.ErdosProblems.«287»

/-!
A finite interval of the original gap question. We use the upstream definition
of the maximum gap. None of the upstream open conjectures enter the proof.
-/
open Real Finset
namespace Gap287

/-- A walk in steps of at most two ending above two missing sites must
have started above both. This also applies to other pairs of missing sites. -/
theorem above_holes {r z : ℕ} (s : Fin (r+1) → ℕ)
    (hg : Erdos287.max_gap (r+1) s < 3)
    (hlast : z+2 ≤ s (Fin.last r))
    (holes : ∀ i, s i ≠ z ∧ s i ≠ z+1) (i : Fin (r+1)) :
    z+2 ≤ s i := by
  induction i using Fin.reverseInduction with
  | last => exact hlast
  | cast i ih =>
    have hstep : s i.succ - s i.castSucc ≤ Erdos287.max_gap (r+1) s :=
      Finset.le_sup (f := fun j : Fin (r+1-1) =>
        s ⟨j.val+1,by omega⟩ - s ⟨j.val,by omega⟩) (mem_univ i)
    have := holes i.castSucc
    omega

private theorem far_too_large {z : ℕ} (hz : 128 * (383 * Nat.factorial 383) ≤ z)
    {A : Finset ℕ} (hA : mass A = 1) (hp : ∀ n ∈ A, 0 < n)
    (hu : ∀ n ∈ A, 1000*n ≤ 2719*z)
    (k : ℕ) (hk : k ∈ Icc 1 128) (p : ℕ) (hprime : p.Prime)
    (hkp : z < k*p) : k*p ∉ A := by
  have h : z < 128*p := hkp.trans_le (Nat.mul_le_mul_right _ (mem_Icc.mp hk).2)
  have hbig : 383 * Nat.factorial 383 < p :=
    Nat.lt_of_mul_lt_mul_left (hz.trans_lt h)
  have hbound : ∀ n ∈ A, n < p^1 * (383+1) := by
    intro n hn
    rw [pow_one]
    have := hu n hn
    omega
  intro ht
  exact absent hA hp hprime (by decide : 0 < 1) hbound hbig _ ht
    (by rw [pow_one]; exact dvd_mul_left ..)

/-- Transfer from a square and twice a prime to a finite gap theorem. -/
theorem through_square {r z p q : ℕ} (s : Fin (r+1) → ℕ)
    (hm : StrictMono s) (hfirst : 1 < s 0)
    (hs : ∑ i, 1/(s i:ℝ) = 1)
    (hlast : z+2 ≤ s (Fin.last r)) (hhigh : s (Fin.last r) ≤ 2719*z/1000)
    (hp : p.Prime) (hq : q.Prime) (he : z = p^2) (he' : z+1 = 2*q)
    (hp' : 2 * Nat.factorial 2 < p) (hq' : 5 * Nat.factorial 5 < q)
    (hz : 10^20 ≤ z) (hsize : 128 * (383 * Nat.factorial 383) ≤ z)
    (hlog : log (3*(z:ℝ)+2) ≤ 2500) :
    3 ≤ Erdos287.max_gap (r+1) s := by
  by_contra! hg
  let A := univ.image s
  have hA : mass A = 1 := by
    unfold mass A
    rw [sum_image hm.injective.injOn, hs]
  have hmem (i) : s i ∈ A := mem_image_of_mem _ (mem_univ i)
  have hpos : ∀ n ∈ A, 0 < n := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact (Nat.zero_lt_one.trans hfirst).trans_le (hm.monotone (Fin.zero_le i))
  have hupper : ∀ n ∈ A, 1000*n ≤ 2719*z := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    have := (hm.monotone (Fin.le_last i)).trans hhigh
    omega
  have h1 : ∀ n ∈ A, n < p^2 * (2+1) := by
    intro n hn
    rw [← he]
    have := hupper n hn
    omega
  have h2 : ∀ n ∈ A, n < q^1 * (5+1) := by
    intro n hn
    rw [pow_one]
    have := hupper n hn
    omega
  have holes (i) : s i ≠ z ∧ s i ≠ z+1 := by
    constructor
    · intro h
      exact absent hA hpos hp (by decide : 0 < 2) h1 hp' _ (hmem i)
        (by rw [h, he])
    · intro h
      exact absent hA hpos hq (by decide : 0 < 1) h2 hq' _ (hmem i)
        (by rw [h, he', pow_one]; exact dvd_mul_left ..)
  have hboth : ∀ n ∈ A, z < n ∧ 1000*n ≤ 2719*z := by
    intro n hn
    refine ⟨?_,hupper n hn⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    have := above_holes s hg hlast holes i
    omega
  exact (insufficient hz hlog hboth (far_too_large hsize hA hpos hupper)).ne hA

set_option exponentiation.threshold 4000
set_option maxRecDepth 6000

private lemma log_cap {Z : ℕ} (hZ : 3*Z+2 ≤ 2^3500) : log (3*(Z:ℝ)+2) ≤ 2500 := by
  have h := log_le_log (by positivity : 0 < 3*(Z:ℝ)+2)
    (show 3*(Z:ℝ)+2 ≤ 2^3500 by exact_mod_cast hZ)
  rw [log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

/-- Inclusive endpoint using the last of the three verified squares. -/
def endpoint : ℕ := 2719*Z₂/1000

theorem exceeds_1052 : 10^1052 ≤ endpoint := by decide +kernel

/-- The three intervals overlap. This proof has no dependence on smaller cases. -/
theorem gap_on_interval (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hm : StrictMono s) (hfirst : 1 < s ⟨0,by omega⟩)
    (hs : ∑ i, 1/(s i:ℝ) = 1)
    (hlo : Z+2 ≤ s ⟨k-1,by omega⟩)
    (hhi : s ⟨k-1,by omega⟩ ≤ endpoint) :
    3 ≤ Erdos287.max_gap k s := by
  cases k with
  | zero => omega
  | succ r =>
    by_cases h : s (Fin.last r) ≤ 2719*Z/1000
    · exact through_square s hm hfirst hs hlo h p_prime q_prime rfl
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (log_cap (by decide +kernel))
    by_cases h' : s (Fin.last r) ≤ 2719*Z₁/1000
    · have hl : Z₁+2 ≤ s (Fin.last r) :=
        (show Z₁+2 ≤ 2719*Z/1000 + 1 by decide +kernel).trans (Nat.succ_le_of_lt (Nat.not_le.mp h))
      exact through_square s hm hfirst hs hl h' p₁_prime q₁_prime rfl
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (log_cap (by decide +kernel))
    have hl : Z₂+2 ≤ s (Fin.last r) :=
      (show Z₂+2 ≤ 2719*Z₁/1000 + 1 by decide +kernel).trans (Nat.succ_le_of_lt (Nat.not_le.mp h'))
    exact through_square s hm hfirst hs hl hhi p₂_prime q₂_prime rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (log_cap (by decide +kernel))

#print axioms above_holes
#print axioms through_square
#print axioms exceeds_1052
#print axioms gap_on_interval
end Gap287
