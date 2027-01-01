import G41DoubleTail
import G41DoubleRounding
import G41DoublePairs

/-! Decompose each opened pair into a finite nonzero sum and explicit
charges. The physical discard is counted before taking a bound on the
number of labels. Its mean keeps the intersection congruence. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

def bad (D : ℕ) (x y : Atom) (m n : ℕ) := D < delta x y ∨ discarded D m n

def seen (w : Window) (β : ℕ → ℂ) (x y : Atom) (m n u : ℕ) :=
  β m ≠ 0 ∧ β n ≠ 0 ∧ w.ψ u ≠ 0 ∧ Hit x u m ∧ Hit y u n

def spent (w : Window) (D : ℕ) (β : ℕ → ℂ) (x y : Atom) (m n : ℕ) :=
  ∑ u ∈ Icc 0 w.Y, mark (bad D x y m n ∧ seen w β x y m n u)

def physical (w : Window) (D N : ℕ) (β : ℕ → ℂ) (x y : Atom) :=
  ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, spent w D β x y m n

def lost (D N : ℕ) (x y : Atom) :=
  ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, mark (bad D x y m n ∧ Match x y m n)

def kept (w : Window) (D : ℕ) (H : ℝ) (x y : Atom) (m n : ℕ) :=
  if bad D x y m n then 0 else shortFreq w H x y m n

def remaining (w : Window) (D N : ℕ) (H : ℝ) (β : ℕ → ℂ) (x y : Atom) :=
  product N β (kept w D H x y)

variable (w : Window) (x y : Atom)

theorem keptIdentity (D : ℕ) (H : ℝ) (m n : ℕ) :
    kept w D H x y m n = ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊,
      if delta x y ≤ D ∧ m ≠ n ∧ Nat.gcd m n ≤ D ∧ Match x y m n ∧ h ≠ 0
      then freq w x y m n h else 0 := by
  by_cases h : bad D x y m n
  · rw [kept,ite_eq_left h]
    symm
    apply sum_eq_zero
    intro i _
    exact ite_eq_right fun e => h.elim (not_lt.mpr e.1)
      (fun t => t.elim e.2.1 (not_lt.mpr e.2.2.1))
  have r : delta x y ≤ D ∧ m ≠ n ∧ Nat.gcd m n ≤ D := by
    simpa only [bad,discarded,not_or,not_lt] using h
  rw [kept,ite_eq_right h,shortFreq]
  apply sum_congr rfl
  intro i _
  by_cases z : Match x y m n
  · by_cases t : i = 0 <;> simp [r.1,r.2.1,r.2.2,z,t]
  simp [z,freqZero w x y m n z]

variable {D N : ℕ} {H A T B : ℝ} {β : ℕ → ℂ}

theorem spentNonneg (D m n : ℕ) (β : ℕ → ℂ) : 0 ≤ spent w D β x y m n :=
  sum_nonneg (fun _ _ => mark0 _)

theorem physicalNonneg (D N : ℕ) (β : ℕ → ℂ) : 0 ≤ physical w D N β x y :=
  sum_nonneg (fun _ _ => sum_nonneg fun _ _ => spentNonneg w x y _ _ _ _)

theorem lostNonneg (D N : ℕ) : 0 ≤ lost D N x y :=
  sum_nonneg (fun _ _ => sum_nonneg fun _ _ => mark0 _)

theorem unitVolume :
    ‖(period x y:ℂ)⁻¹*w.vol‖ ≤ w.M*w.C / period x y := by
  rw [norm_mul,norm_inv,Complex.norm_natCast,div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right w.volume (by positivity)

theorem spentBound (m n : ℕ) (z : bad D x y m n) (a : β m ≠ 0) (b : β n ≠ 0) :
    ‖actual w x y m n‖ ≤ (w.M*w.C / period x y) * mark (bad D x y m n ∧ Match x y m n) +
       spent w D β x y m n := by
  rw [countFreq,add_comm]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro u hu
    split_ifs with h
    · by_cases e : w.ψ u = 0
      · rw [e,norm_zero]
        exact mark0 _
      rw [mark,ite_eq_left (show bad D x y m n ∧ seen w β x y m n u from
        ⟨z,a,b,e,h.1,h.2⟩)]
      exact w.bounded _ hu
    rw [norm_zero]
    exact mark0 _
  by_cases e : Match x y m n
  · simpa only [e,ite_true,mark,z,and_self,mul_one] using unitVolume w x y
  simp [e,mark]

theorem pointCost (m n : ℕ) (am : ‖β m‖ ≤ B) (an : ‖β n‖ ≤ B)
    (tz : 0 ≤ T) (tail : ‖actual w x y m n - shortFreq w H x y m n‖ ≤ T) :
    ‖β m * star (β n) * (actual w x y m n - kept w D H x y m n)‖ ≤
      B^2 * (T + ((w.M*w.C / period x y) * mark (bad D x y m n ∧ Match x y m n) +
        spent w D β x y m n)) := by
  have a0 := w.mp.le
  have b0 := w.c0
  have p := mark0 (bad D x y m n ∧ Match x y m n)
  have s := spentNonneg w x y D m n β
  have r := mul_nonneg (div_nonneg (mul_nonneg a0 b0) (Nat.cast_nonneg (period x y))) p
  have e := mul_nonneg (sq_nonneg B) (add_nonneg tz (add_nonneg r s))
  by_cases a : β m = 0
  · simpa only [a,zero_mul,norm_zero] using e
  by_cases b : β n = 0
  · simpa only [b,star_zero,mul_zero,zero_mul,norm_zero] using e
  rw [norm_mul,norm_mul,norm_star,pow_two]
  refine mul_le_mul (mul_le_mul am an (norm_nonneg _) ((norm_nonneg _).trans am))
    ?_ (norm_nonneg _) (mul_self_nonneg _)
  by_cases z : bad D x y m n
  · rw [kept,ite_eq_left z,sub_zero]
    exact (spentBound w x y m n z a b).trans (le_add_of_nonneg_left tz)
  rw [kept,ite_eq_right z]
  exact tail.trans (le_add_of_nonneg_right (add_nonneg r s))

theorem actualCost (bd : ∀ m ∈ Icc 1 N, ‖β m‖ ≤ B)
    (tz : 0 ≤ T) (tail : ∀ m n, ‖actual w x y m n - shortFreq w H x y m n‖ ≤ T) :
    ‖product N β (actual w x y) - remaining w D N H β x y‖ ≤
      B^2 * ((N:ℝ)^2 * T + ((w.M*w.C / period x y) * lost D N x y +
        physical w D N β x y)) := by
  unfold remaining product
  simp_rw [← sum_sub_distrib,← mul_sub]
  have q := norm_sum_le (Icc 1 N) (fun m => ∑ n ∈ Icc 1 N,
      β m * star (β n) * (actual w x y m n - kept w D H x y m n))
  apply q.trans
  apply le_trans (sum_le_sum (fun m hm => (norm_sum_le _ _).trans
    (sum_le_sum (fun n hn => pointCost w x y m n (bd m hm) (bd n hn) tz (tail m n)))))
  simp only [lost,physical,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel]
  ring_nf
  exact le_rfl

theorem roundingCost (bd : ∀ m ∈ Icc 1 N, ‖β m‖ ≤ B)
    (cost : ∀ m n, ‖rounding w x y m n‖ ≤ A) :
    ‖product N β (rounding w x y)‖ ≤ (N:ℝ)^2 * B^2 * A := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _m ∈ Icc 1 N, ∑ _n ∈ Icc 1 N, B^2 * A := by
      apply sum_le_sum
      intro m hm
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro n hn
      rw [norm_mul,norm_mul,norm_star,pow_two]
      exact mul_le_mul (mul_le_mul (bd _ hm) (bd _ hn) (norm_nonneg _)
        ((norm_nonneg _).trans (bd _ hm))) (cost m n) (norm_nonneg _) (mul_self_nonneg _)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel];ring

theorem reduce (bd : ∀ m ∈ Icc 1 N, ‖β m‖ ≤ B)
    (cost : ∀ m n, ‖rounding w x y m n‖ ≤ A)
    (tz : 0 ≤ T) (tail : ∀ m n, ‖actual w x y m n - shortFreq w H x y m n‖ ≤ T) :
    ‖pair w N β x y - remaining w D N H β x y‖ ≤
      ‖main w N β x y‖ + (N:ℝ)^2 * B^2 * (A+T) +
      B^2 * ((w.M*w.C / period x y) * lost D N x y) + B^2*physical w D N β x y := by
  rw [pairIdentity,add_sub_right_comm,add_sub_assoc]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans
    (add_le_add le_rfl (actualCost w x y bd tz tail))) (roundingCost w x y bd cost)).trans_eq
  ring

#print axioms keptIdentity
#print axioms spentBound
#print axioms reduce
end Gap287.G41.Double
