import Anchors

/-!
The four-prime model is feasible on the full interval. A finite
exception list suffices for a dense cover, with room to spare.
-/
namespace Gap287.G24.Cuts
open Finset Real
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def holes : Finset ℕ :=
  {9*p,14*p,15*p,18*p,20*p,9*q,15*q,18*q,20*q,r,s}
def high := Icc A M \ holes

theorem through (j : ℕ) (lo : A ≤ j) (hi : j+1 ≤ M) :
    j ∈ high ∨ j+1 ∈ high := by
  have rule : ∀ i ∈ holes, i+1 ∉ holes := by decide +kernel
  by_cases hit : j ∈ holes
  · exact .inr (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hi⟩,rule _ hit⟩)
  · exact .inl (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨lo,by omega⟩,hit⟩)

theorem check (t u v : ℕ) :
    row t u v high = (Icc u v).filter (fun i => A ≤ t*i ∧ t*i ≤ M ∧ t*i ∉ holes) := by
  ext i
  simp only [row,high,mem_filter,mem_sdiff,mem_Icc,and_assoc]

theorem legal : Four high := by
  unfold Four Pass
  rw [check,check,check,check]
  decide +kernel

theorem lower {a b : ℕ} (pos : 0 < a) (order : a ≤ b) :
    log ((b:ℝ)/a) ≤ ∑ i ∈ Icc a b, 1/(i:ℝ) := by
  have pa : (0:ℝ) < a := by exact_mod_cast pos
  have pb : (0:ℝ) < b := by exact_mod_cast pos.trans_le order
  rw [log_div pb.ne' pa.ne', ← sum_Ico_sub (fun i : ℕ => log (i:ℝ)) order]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show Ico a b ⊆ Icc a b from
    fun _ h => mem_Icc.mpr ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2.le⟩) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro i hi
  have h : (0:ℝ) < i := by exact_mod_cast pos.trans_le (mem_Ico.mp hi).1
  rw [Nat.cast_add,Nat.cast_one,← log_div (by positivity) h.ne']
  exact (log_le_sub_one_of_pos (by positivity)).trans (by rw [add_div,div_self h.ne']; linarith)

theorem room : 1+1/(21:ℝ) < mass (Icc A M) := by
  have h : 1 < log ((M:ℝ)/A*(20/21)) := by
    apply (lt_log_iff_exp_lt (by unfold M A; norm_num)).mpr
    exact exp_one_lt_d9.trans (by unfold M A; norm_num)
  rw [log_mul (by unfold M A; norm_num) (by norm_num)] at h
  have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20/21)
  have q := lower (by decide : 0 < A) (by decide : A ≤ M)
  unfold mass
  linarith only [q,h,z]

theorem dense : 1 < mass high := by
  have sub : holes ⊆ Icc A M := by
    have h : ∀ i ∈ holes, A ≤ i ∧ i ≤ M := by decide +kernel
    exact fun i hi => mem_Icc.mpr (h i hi)
  have loss : mass holes < 1/(21:ℝ) := by
    unfold mass
    calc
      _ ≤ ∑ _i ∈ holes, 1/(A:ℝ) := by
        apply sum_le_sum
        intro i hi
        apply one_div_le_one_div_of_le (by unfold A; norm_num)
        exact_mod_cast (mem_Icc.mp (sub hi)).1
      _ < _ := by
        rw [sum_const,nsmul_eq_mul,show holes.card = 11 by decide +kernel]
        unfold A
        norm_num
  have h : mass high + mass holes = mass (Icc A M) := sum_sdiff sub
  linarith only [h,loss,room]

theorem model : ∃ W : Finset ℕ, W ⊆ Icc A M ∧ Meets A M W ∧ Four W ∧ 1 < mass W :=
  ⟨high,sdiff_subset,through,legal,dense⟩

#print axioms through
#print axioms check
#print axioms legal
#print axioms lower
#print axioms room
#print axioms dense
#print axioms model
end Gap287.G24.Cuts
