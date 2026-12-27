import LossCover
import Factorial

/-!
Apply the existing factorial estimate to the weighted prime sum at both
endpoints. A different estimate suffices for all the higher powers.
-/

noncomputable section
namespace Gap287.G23.DivisorLoss

open Finset Real
open scoped Classical

open Gap287.G23.Condition.Primes

variable {N T : ℕ}

theorem weighted_range (s : Scale N T) :
    ∑ p ∈ largePrimes N T, log p / p ≤ 0.012 * log T := by
  have hN := (bounds (s.positive.trans_le s.order)).2
  have hT := (bounds s.positive).1
  unfold error at hN hT
  rw [largePrimes,sum_sdiff_eq_sub (Nat.primesLE_mono s.order)]
  change weighted N - weighted T ≤ _
  linarith only [hN,hT,scale_cost s]

theorem cost_one (s : Scale N T) {p : ℕ} (h : p ∈ largePrimes N T) :
    (#(multiples N p):ℝ)*log T ≤ (N:ℝ)*(log p / p) := by
  have le : (T:ℝ) ≤ p := Nat.cast_le.mpr (mem_large h).2.1.le
  have logle := log_le_log (Nat.cast_pos.mpr s.positive) le
  calc
    _ ≤ ((N:ℝ)/p)*log p := mul_le_mul
      ((Nat.cast_le.mpr (count_multiples N p)).trans Nat.cast_div_le) logle
      (scale_log s).le (by positivity)
    _ = _ := by ring

theorem prime_count (s : Scale N T) : (#(byPrime N T):ℝ) ≤ 0.012*N := by
  have cards : #(byPrime N T) ≤ ∑ p ∈ largePrimes N T, #(multiples N p) :=
    card_biUnion_le
  apply le_of_mul_le_mul_right _ (scale_log s)
  calc
    _ ≤ ((∑ p ∈ largePrimes N T, #(multiples N p):ℕ):ℝ)*log T :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cards) (scale_log s).le
    _ ≤ (N:ℝ)*(∑ p ∈ largePrimes N T, log p / p) := by
      rw [Nat.cast_sum,sum_mul,mul_sum]
      exact sum_le_sum (fun _ h => cost_one s h)
    _ ≤ (N:ℝ)*(0.012 * log T) :=
      mul_le_mul_of_nonneg_left (weighted_range s) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem prime_card (k : ℕ) : #k.primesLE ≤ k := by
  have sub : k.primesLE ⊆ Icc 1 k := by
    intro p h
    obtain ⟨up,pr⟩ := Nat.mem_primesLE.mp h
    exact mem_Icc.mpr ⟨pr.pos,up⟩
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card sub

theorem power_count_nat (tp : 0 < T) : #(byPower N T) ≤ N.sqrt*(N/T) := by
  calc
    _ ≤ ∑ p ∈ N.sqrt.primesLE, #(multiples N (raised T p)) := card_biUnion_le
    _ ≤ ∑ _p ∈ N.sqrt.primesLE, N/T := by
      refine sum_le_sum fun p hp => (count_multiples N (raised T p)).trans ?_
      exact Nat.div_le_div_left (raised_gt (Nat.mem_primesLE.mp hp).2 T).le tp
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (prime_card N.sqrt)

theorem power_count (s : Scale N T) : (#(byPower N T):ℝ) ≤ 0.001*N := by
  have tp : (0:ℝ) < T := Nat.cast_pos.mpr s.positive
  have h : (#(byPower N T):ℝ) ≤ (N.sqrt:ℝ) * ((N/T:ℕ):ℝ) := by
    exact_mod_cast power_count_nat (N := N) s.positive
  apply h.trans
  refine (mul_le_mul_of_nonneg_left Nat.cast_div_le (Nat.cast_nonneg N.sqrt)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ tp]
  linarith only [mul_le_mul_of_nonneg_right (scale_root s) (Nat.cast_nonneg (α := ℝ) N)]

theorem loss_scaled (s : Scale N T) : (#(lost N T):ℝ) ≤ 0.013*N := by
  have bc := (card_le_card (lost_cover N T)).trans (card_union_le _ _)
  have cc : (#(lost N T):ℝ) ≤ (#(byPrime N T):ℝ)+#(byPower N T) := by exact_mod_cast bc
  linarith only [cc,prime_count s,power_count s]

theorem divisor_loss (big : 10^18 ≤ log N) :
    (#((Icc 1 N).filter (fun n => ¬ n ∣ Nat.lcmUpto (limit N))):ℝ) ≤ 0.015*N :=
  (loss_scaled (scale big)).trans (mul_le_mul_of_nonneg_right
    (by norm_num : (0.013:ℝ) ≤ 0.015) (Nat.cast_nonneg N))

#print axioms weighted_range
#print axioms cost_one
#print axioms prime_count
#print axioms prime_card
#print axioms power_count_nat
#print axioms power_count
#print axioms loss_scaled
#print axioms divisor_loss
end Gap287.G23.DivisorLoss
end
