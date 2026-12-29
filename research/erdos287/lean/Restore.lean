import Witness
import Jump

/-!
Reinstate a necessary prime test. Every exact sum would have to
pass it, and no row choice on a subinterval can do so.
-/
namespace Gap287.G24.Cuts
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem prime_p : Nat.Prime p := Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨331,3,[2,3,5,11]⟩,⟨1553053,2,[2,2,3,17,23,331]⟩,⟨65228227,7,[2,3,7,1553053]⟩]) (by decide +kernel)
theorem prime_q : Nat.Prime q := Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨19,2,[2,3,3]⟩,⟨5701,2,[2,2,3,5,5,19]⟩,⟨3511817,3,[2,2,2,7,11,5701]⟩,⟨63212707,3,[2,3,3,3511817]⟩]) (by decide +kernel)
theorem prime_r : Nat.Prime r := Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨331,3,[2,3,5,11]⟩,⟨1553053,2,[2,2,3,17,23,331]⟩,⟨65228227,7,[2,3,7,1553053]⟩,⟨1043651633,3,[2,2,2,2,65228227]⟩]) (by decide +kernel)
theorem prime_s : Nat.Prime s := Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨19,2,[2,3,3]⟩,⟨7,3,[2,3]⟩,⟨5881,31,[2,2,2,3,5,7,7]⟩,⟨176431,3,[2,3,5,5881]⟩,⟨884977897,5,[2,2,2,3,11,19,176431]⟩]) (by decide +kernel)
theorem prime_c : Nat.Prime c := Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨19,2,[2,3,3]⟩,⟨5,2,[2,2]⟩,⟨7,3,[2,3]⟩,⟨37,2,[2,2,3,3]⟩,⟨149,2,[2,2,37]⟩,⟨33377,5,[2,2,2,2,2,7,149]⟩,⟨2002621,2,[2,2,3,5,33377]⟩,⟨913195177,5,[2,2,2,3,19,2002621]⟩]) (by decide +kernel)

variable {l u t a b : ℕ} {W : Finset ℕ}

theorem exact_row (total : mass W = 1) (inside : W ⊆ Icc A M)
    (prime : t.Prime) (lo : a*t < A+t) (hi : M < (b+1)*t) (small : b ≤ 22) :
    Pass t a b W := by
  have tp := prime.pos
  let L := W.filter (fun n => t ∣ n)
  have index (n : ℕ) (h : n ∈ L) : n/t ∈ Icc a b ∧ 1 ≤ n/t := by
    obtain ⟨m,dv⟩ := mem_filter.mp h
    obtain ⟨p₁,p₂⟩ := mem_Icc.mp (inside m)
    have dv' : n/t*t = n := Nat.div_mul_cancel dv
    have bot : a ≤ n/t := by
      by_contra! h'
      have bound := Nat.mul_le_mul_right t h'
      rw [Nat.succ_mul,dv'] at bound
      omega
    exact ⟨mem_Icc.mpr ⟨bot,Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul tp).mpr
      (p₂.trans_lt hi))⟩,(Nat.le_div_iff_mul_le tp).mpr
        (by rw [one_mul]; exact Nat.le_of_dvd (lt_of_lt_of_le (by decide) p₁) dv)⟩
  have eq : L = (row t a b W).image (t * ·) := by
    ext n
    constructor
    · intro h
      obtain ⟨m,dv⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨n/t,mem_filter.mpr ⟨(index n h).1,
        by rwa [Nat.mul_div_cancel' dv]⟩, Nat.mul_div_cancel' dv⟩
    · intro h
      obtain ⟨i,w,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp w).2, Nat.dvd_mul_right _ _⟩
  have all : ∀ j ∈ Icc 1 22, j ∣ D := by decide +kernel
  have dv : t ∣ ∑ n ∈ L, D/(n/t) := by
    have h := row_dvd total (fun n hn => lt_of_lt_of_le (by decide : 0 < A)
      (mem_Icc.mp (inside hn)).1) prime (e := 1) (D := D) (by decide) (by
        intro n hn ht
        rw [pow_one] at ht ⊢
        obtain ⟨u,v⟩ := index n (mem_filter.mpr ⟨hn,ht⟩)
        exact all _ (mem_Icc.mpr ⟨v,(mem_Icc.mp u).2.trans small⟩))
    simpa only [pow_one,L] using h
  rw [eq,sum_image (fun i _ j _ h => Nat.mul_left_cancel tp h)] at dv
  simpa only [Pass,value,Nat.mul_div_cancel_left _ tp] using dv

theorem no_exact (lo : A ≤ l) (hi : u ≤ M) (inside : W ⊆ Icc l u)
    (hit : Meets l u W) (total : mass W = 1) : False := by
  have sub : W ⊆ Icc A M := fun _ h =>
    mem_Icc.mpr ⟨lo.trans (mem_Icc.mp (inside h)).1, (mem_Icc.mp (inside h)).2.trans hi⟩
  have enough : Room l u := total.ge.trans (sum_le_sum_of_subset_of_nonneg inside
    (fun _ _ _ => by positivity))
  apply fifth lo hi enough hit
  · exact ⟨exact_row total sub prime_p (by decide) (by decide) (by decide),
       exact_row total sub prime_q (by decide) (by decide) (by decide),
       exact_row total sub prime_r (by decide) (by decide) (by decide),
       exact_row total sub prime_s (by decide) (by decide) (by decide)⟩
  · exact exact_row total sub prime_c (by decide) (by decide) (by decide)

#print axioms prime_p
#print axioms prime_q
#print axioms prime_r
#print axioms prime_s
#print axioms prime_c
#print axioms exact_row
#print axioms no_exact
end Gap287.G24.Cuts
