import G41Distribution
import G41Repeats

/-! Cost of the repeated-prime union bound under a cap on the total weight
at one value of the tested form. No uniformity in progressions is needed. -/
noncomputable section
namespace Gap287.G41.Switched
open Finset Real
set_option maxHeartbeats 3200000

variable {V r B : ℝ} {S : Finset ℕ} {T : ℕ → ℕ} {W : ℕ → ℝ}

private lemma weightedMultiples (cut : ∀ i ∈ S, 0 < T i ∧ (T i:ℝ) ≤ r)
    (cap : ∀ n : ℕ, (∑ i ∈ S with T i = n, W i) ≤ B) (bp : 0 ≤ B) (rp : 0 ≤ r)
    (d : ℕ) (dp : 0 < d) :
    (∑ i ∈ S with d ∣ T i, W i) ≤ B*r*(1/(d:ℝ)) := by
  have count : (∑ i ∈ S with d ∣ T i, W i) =
      ∑ k ∈ Icc 1 (⌊r⌋₊/d), ∑ i ∈ S with T i = d*k, W i := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    obtain ⟨a,b⟩ := cut i hi
    by_cases h : d ∣ T i
    · have m : T i/d ∈ Icc 1 (⌊r⌋₊/d) :=
        mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd a h) dp,
          Nat.div_le_div_right (Nat.le_floor b)⟩
      rw [if_pos h,sum_eq_single_of_mem _ m]
      · rw [if_pos (Nat.mul_div_cancel' h).symm]
      · intro k _ ne
        apply if_neg
        intro e
        exact ne (Nat.eq_of_mul_eq_mul_left dp (e.symm.trans (Nat.mul_div_cancel' h).symm))
    · rw [if_neg h]
      symm
      exact sum_eq_zero (fun k _ => if_neg (fun e => h ⟨k,e⟩))
  rw [count]
  apply le_trans (sum_le_sum (fun k _ => cap (d*k)))
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_comm _ B,
    mul_assoc B r,mul_one_div]
  apply mul_le_mul_of_nonneg_left _ bp
  apply (le_div_iff₀ (by exact_mod_cast dp : (0:ℝ) < d)).mpr
  exact le_trans (by exact_mod_cast Nat.div_mul_le_self ⌊r⌋₊ d) (Nat.floor_le rp)

theorem squareTail (vp : 0 < V) (r : ℝ) :
    (∑ p ∈ squarePrimes V r, 1/(p:ℝ)^2) ≤ 1/(⌊exp (V*4/68)⌋₊:ℝ) := by
  let z := ⌊exp (V*4/68)⌋₊
  have zp : 0 < z := Nat.le_floor (by push_cast; exact one_le_exp_iff.mpr (by positivity))
  have a (p : ℕ) (m : p ∈ squarePrimes V r) : z < p ∧ p ≤ ⌊r⌋₊ := by
    obtain ⟨h,_,b,_⟩ := mem_filter.mp m
    exact ⟨(Nat.floor_lt (exp_pos _).le).mpr b,(mem_Icc.mp h).2⟩
  let f := fun p : ℕ => p-z-1
  have inj : Set.InjOn f (squarePrimes V r) := by
    intro p hp q hq e
    have x := a p hp
    have y := a q hq
    unfold f at e
    omega
  have s : (squarePrimes V r).image f ⊆ range ⌊r⌋₊ := by
    intro i hi
    obtain ⟨p,m,rfl⟩ := mem_image.mp hi
    have k := a p m
    apply mem_range.mpr
    unfold f
    omega
  apply le_trans _ (Truncation.tail zp ⌊r⌋₊)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by positivity))
  rw [sum_image inj]
  apply sum_le_sum
  intro p hp
  have u : z+f p+1 = p := by have := a p hp; unfold f; omega
  rw [u]

theorem squareCost (vp : 0 < V) (rp : 0 ≤ r)
    (cut : ∀ i ∈ S, 0 < T i ∧ (T i:ℝ) ≤ r)
    (bp : 0 ≤ B) (cap : ∀ n : ℕ, (∑ i ∈ S with T i = n, W i) ≤ B) :
    squares S W T V r ≤ (2:ℝ)^17 * (B*r*(1/(⌊exp (V*4/68)⌋₊:ℝ))) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (squareTail vp r) (mul_nonneg bp rp))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have pp := (mem_filter.mp hp).2.1.pos
  rw [← Nat.cast_pow]
  exact weightedMultiples cut cap bp rp (p^2) (by positivity)

theorem squareDecay (vp : 0 < V) (rp : 0 ≤ r)
    (cut : ∀ i ∈ S, 0 < T i ∧ (T i:ℝ) ≤ r)
    (inj : Set.InjOn T (S : Set ℕ)) (bp : 0 ≤ B) (cap : ∀ i ∈ S, W i ≤ B) :
    squares S W T V r ≤ (2:ℝ)^18 * B * r * exp (-(V*4/68)) := by
  have bound (n : ℕ) : (∑ i ∈ S with T i = n, W i) ≤ B := by
    by_cases h : ∃ i ∈ S, T i = n
    · obtain ⟨i,hi,e⟩ := h
      have a : (S.filter fun j => T j = n) = {i} := by
        ext j
        rw [mem_filter,mem_singleton]
        exact ⟨fun m => inj m.1 hi (m.2.trans e.symm),by rintro rfl; exact ⟨hi,e⟩⟩
      rw [a,sum_singleton]
      exact cap i hi
    · rw [sum_eq_zero (fun i m => (h ⟨i,(mem_filter.mp m).1,(mem_filter.mp m).2⟩).elim)]
      exact bp
  have a : 1 ≤ ⌊exp (V*4/68)⌋₊ := Nat.le_floor
    (by push_cast; exact one_le_exp_iff.mpr (by positivity))
  have b : (1:ℝ) ≤ (⌊exp (V*4/68)⌋₊:ℝ) := by exact_mod_cast a
  have k : 1/(⌊exp (V*4/68)⌋₊:ℝ) ≤ 2*exp (-(V*4/68)) := by
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by linarith : (0:ℝ) < (⌊exp (V*4/68)⌋₊:ℝ))
      (exp_pos _)]
    linarith only [b,Nat.lt_floor_add_one (exp (V*4/68))]
  apply (squareCost vp rp cut bp bound).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left k (mul_nonneg bp rp)) (by positivity))
  exact le_of_eq (by ring)

#print axioms squareTail
#print axioms squareCost
#print axioms squareDecay
end Gap287.G41.Switched
