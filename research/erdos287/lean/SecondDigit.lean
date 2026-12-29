import Jump

/-!
An actual unit sum excludes n = 2^a all the way up to maximum 3n−1.
On the part from 2n onwards, Sloan's single binary digit permits n by itself.
The maximum-gap conclusion uses the original list and its actual sum.
-/

namespace Gap287.G23
open Finset Real

/-- First remove twice the power, then apply the binary row law again. -/
theorem binary_absent {a : ℕ} (ha : 0 < a) {A : Finset ℕ}
    (hs : mass A = 1) (hpos : ∀ m ∈ A, 0 < m)
    (hu : ∀ m ∈ A, m < 3 * 2^a) : 2^a ∉ A := by
  have hn : 0 < 2^a := pow_pos (by decide) _
  have h2 : ∀ m ∈ A, ¬2^(a+1) ∣ m := by
    apply absent hs hpos Nat.prime_two (Nat.succ_pos a) (K := 1) _ (by decide)
    intro m hm
    have := hu m hm
    rw [pow_succ]
    omega
  have only (m : ℕ) (hm : m ∈ A) (hd : 2^a ∣ m) : m = 2^a := by
    obtain ⟨j,hj⟩ := hd
    have hlt : j < 3 := Nat.lt_of_mul_lt_mul_left (by
      rw [← hj, mul_comm _ 3]
      exact hu m hm : 2^a * j < 2^a * 3)
    have h0 : j ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hj
      exact (hpos m hm).ne' hj
    have hnot : j ≠ 2 := by
      intro he
      exact h2 m hm (by rw [hj,he,pow_succ])
    rw [hj,show j = 1 by omega,mul_one]
  intro hnA
  have hd := row_dvd hs hpos Nat.prime_two ha (D := 1) (fun m hm h => by
    rw [only m hm h,Nat.div_self hn])
  have hrow : A.filter (fun m => 2^a ∣ m) = {2^a} := by
    ext m
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => only m h.1 h.2, fun h => h.symm ▸ ⟨hnA,dvd_refl _⟩⟩
  rw [hrow,sum_singleton,Nat.div_self hn,Nat.div_one] at hd
  exact Nat.prime_two.not_dvd_one hd

/-- This specific missing site is invisible to the independent top digit
at 2 as soon as 2n is in range. Other pairs may still obstruct H4. -/
theorem top_allows {a A B D : ℕ} (ha : 0 < a) (hl : A ≤ 2^a)
    (hu : 2^a * 2 ≤ B) (hD : ∀ m ∈ Icc 2 B, m ∣ D) :
    ({2^a} : Finset ℕ) ⊆ Icc A B ∧
    (∀ m ∈ ({2^a} : Finset ℕ), 2 ∣ m) ∧
    2 ∣ ∑ m ∈ ({2^a} : Finset ℕ), D / m := by
  have hn : 0 < 2^a := pow_pos (by decide) _
  refine ⟨singleton_subset_iff.mpr (mem_Icc.mpr ⟨hl,by omega⟩), ?_, ?_⟩
  · intro m hm
    rw [mem_singleton] at hm
    rw [hm]
    exact dvd_pow_self 2 ha.ne'
  · obtain ⟨w,hw⟩ := hD (2^a*2) (mem_Icc.mpr ⟨by omega,hu⟩)
    rw [sum_singleton,hw,mul_assoc,Nat.mul_div_cancel_left _ hn]
    exact dvd_mul_right _ _

/-- If the number immediately below a power of two is prime, the pair
excludes all maxima from that power through 2.718 times the power. -/
theorem mersenne_range {a : ℕ} (ha : 4 ≤ a) (hp : (2^a-1 : ℕ).Prime) :
    Jump.Range (2^a) (2718 * 2^a / 1000) := by
  let n : ℕ := 2^a
  have hn : 16 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  change (n-1).Prime at hp
  intro M hl hu k hk s hm hfirst hs hlast
  change n ≤ M at hl
  change M ≤ 2718*n/1000 at hu
  cases k with
  | zero => omega
  | succ r =>
    change s (Fin.last r) = M at hlast
    change 1 < s 0 at hfirst
    by_contra! hg
    let A := univ.image s
    have hA : mass A = 1 := by
      unfold mass A
      rw [sum_image hm.injective.injOn,hs]
    have hmem (i) : s i ∈ A := mem_image_of_mem _ (mem_univ i)
    have hpos : ∀ m ∈ A, 0 < m := by
      intro m hm'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hm'
      exact (Nat.zero_lt_one.trans hfirst).trans_le (hm.monotone (Fin.zero_le i))
    have hmax : ∀ m ∈ A, m ≤ M := by
      intro m hm'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hm'
      exact (hm.monotone (Fin.le_last i)).trans hlast.le
    have noPower : n ∉ A := by
      apply binary_absent (a := a) (by omega) hA hpos
      intro m hm'
      change m < 3*n
      have := hmax m hm'
      omega
    have noPrime : n-1 ∉ A := by
      intro h
      have size : 2 * Nat.factorial 2 < n-1 := by
        rw [show 2 * Nat.factorial 2 = 4 by decide]
        omega
      have low (m : ℕ) (h' : m ∈ A) : m < (n-1)^1 * (2+1) := by
        rw [pow_one]
        have := hmax m h'
        omega
      exact absent hA hpos hp (by decide : 0 < 1) low size _ h (by rw [pow_one])
    have holes (i) : s i ≠ n-1 ∧ s i ≠ n :=
      ⟨fun h => noPrime (h ▸ hmem i),fun h => noPower (h ▸ hmem i)⟩
    have above (i) : n < s i := by
      induction i using Fin.reverseInduction with
      | last =>
        have := holes (Fin.last r)
        omega
      | cast i ih =>
        have step : s i.succ - s i.castSucc ≤ Erdos287.max_gap (r+1) s :=
          Finset.le_sup (f := fun j : Fin (r+1-1) =>
            s ⟨j.val+1,by omega⟩ - s ⟨j.val,by omega⟩) (mem_univ i)
        have := holes i.castSucc
        omega
    have sub : A ⊆ Ioc n M := by
      intro m hm'
      refine mem_Ioc.mpr ⟨?_,hmax m hm'⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hm'
      exact above i
    have hlog : log M - log n < 1 := by
      have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hM' : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have hratio : 1000 * (M:ℝ) ≤ 2718 * n := by
        exact_mod_cast (show 1000*M ≤ 2718*n by omega)
      rw [← log_div hM'.ne' hn'.ne',log_lt_iff_lt_exp (by positivity),div_lt_iff₀ hn']
      linarith [mul_lt_mul_of_pos_right exp_one_gt_d9 hn']
    have small : mass A < 1 :=
      (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans_lt
        ((window (by omega : 0 < n) hl).trans_lt hlog)
    exact small.ne hA

#print axioms binary_absent
#print axioms top_allows
#print axioms mersenne_range
end Gap287.G23
