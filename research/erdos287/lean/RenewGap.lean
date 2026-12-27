import RenewOmit
import Jump

/-!
A pair of omitted neighbors forces every term of a hypothetical
small-gap word above both sites. The harmonic comparison uses z+1.
-/

section
namespace Gap287.G23.RenewRow

open Finset
set_option exponentiation.threshold 10000
open Real

variable {M z : ℕ}

theorem above_pair {r : ℕ} (s : Fin (r+1) → ℕ)
    (gap : Erdos287.max_gap (r+1) s < 3)
    (last : z ≤ s (Fin.last r))
    (holes : ∀ i, s i ≠ z ∧ s i ≠ z+1) (i : Fin (r+1)) :
    z+1 < s i := by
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

theorem gap_exp (lo : z ≤ M) (hi : (M:ℝ) < exp 1 * ↑(z+1:ℕ))
    (left : Omitted M z) (right : Omitted M (z+1)) : Jump.SafeAt M := by
  intro k hk s strict first unit last
  cases k with
  | zero => omega
  | succ r =>
    change s (Fin.last r) = M at last
    change 1 < s 0 at first
    by_contra! small
    let S := univ.image s
    have sum : mass S = 1 := by
      unfold mass S
      rw [sum_image strict.injective.injOn, unit]
    have bounds : ∀ n ∈ S, 0 < n ∧ n ≤ M := by
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact ⟨(Nat.zero_lt_one.trans first).trans_le (strict.monotone (Fin.zero_le i)),
        (strict.monotone (Fin.le_last i)).trans last.le⟩
    have holes (i) : s i ≠ z ∧ s i ≠ z+1 := by
      have mem : s i ∈ S := mem_image_of_mem _ (mem_univ i)
      exact ⟨fun e => left S sum bounds (e ▸ mem), fun e => right S sum bounds (e ▸ mem)⟩
    have above := above_pair s small (lo.trans last.ge) holes
    have sub : S ⊆ Ioc (z+1) M := by
      intro n hn
      refine mem_Ioc.mpr ⟨?_,(bounds n hn).2⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact above i
    have le : z+1 ≤ M := (above (Fin.last r)).le.trans last.le
    have zp : (0:ℝ) < ↑(z+1:ℕ) := by positivity
    have mp : (0:ℝ) < M := zp.trans_le (by exact_mod_cast le)
    have thin : mass S < 1 := by
      apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans_lt
      apply (window (Nat.succ_pos z) le).trans_lt
      rw [← log_div mp.ne' zp.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ zp]
      exact hi
    exact thin.ne sum

theorem gap (lo : z ≤ M) (hi : M ≤ 2718*(z+1)/1000)
    (left : Omitted M z) (right : Omitted M (z+1)) : Jump.SafeAt M := by
  refine gap_exp lo ?_ left right
  have zp : (0:ℝ) < ↑(z+1:ℕ) := by positivity
  have cut : 1000*(M:ℝ) ≤ 2718*↑(z+1:ℕ) := by
    exact_mod_cast (show 1000*M ≤ 2718*(z+1) by omega)
  linarith only [mul_lt_mul_of_pos_right exp_one_gt_d9 zp, cut, zp]

theorem omitted_range {H : ℕ} (top : H ≤ 2718*(z+1)/1000)
    (left : Omitted H z) (right : Omitted H (z+1)) : Jump.Range z H := by
  intro m lo hi
  exact gap lo (hi.trans top) (left.down hi) (right.down hi)

#print axioms above_pair
#print axioms gap_exp
#print axioms gap
#print axioms omitted_range
end Gap287.G23.RenewRow
end
