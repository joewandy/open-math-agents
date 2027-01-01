import G41HBShifts
import Erdos287.TypeIIDeletions.RootCount

/-! The projected root count uses the prime coordinates of a squarefree
modulus. The only shifts allowed are the actual shifts of the forms. -/
noncomputable section
namespace Gap287.G41.HB.Shifts
open Finset Real
open scoped Classical
set_option maxHeartbeats 2300000

variable {k i d r q s t : ℕ} {b : Forms} {v : ℝ}

def options (b : Forms) (i p : ℕ) :=
  (range b.k).image fun t => (b.h i : ZMod p) - b.h t

theorem options_card (b : Forms) (i p : ℕ) : (options b i p).card ≤ b.k :=
  card_image_le.trans (card_range _).le

theorem option {c p : ℕ} (t : ℕ) (ht : t ∈ range b.k)
    (e : c + b.h t ≡ b.h i [MOD p]) : (c:ZMod p) ∈ options b i p := by
  have z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  rw [Nat.cast_add] at z
  exact mem_image.mpr ⟨t,ht,(eq_sub_iff_add_eq.mpr z).symm⟩

theorem rootCount (dp : 0 < d) (sq : Squarefree d) {T : Finset ℕ}
    (small : ∀ c ∈ T, c < d)
    (root : ∀ c ∈ T, ∀ p ∈ d.primeFactors, ∃ t ∈ range b.k, c + b.h t ≡ b.h i [MOD p]) :
    T.card ≤ b.k ^ d.primeFactors.card := by
  let _ : NeZero d := ⟨dp.ne'⟩
  let P := {p : ℕ // p ∈ d.primeFactors}
  let E := Fintype.piFinset (fun p : P => options b i p.1)
  have inj : T.card ≤ E.card := by
    apply card_le_card_of_injOn (fun c : ℕ => fun p : P => (c : ZMod p.1))
    · intro c hc
      apply Fintype.mem_piFinset.mpr
      intro p
      obtain ⟨t,ht,z⟩ := root c hc _ p.2
      exact option t ht z
    intro c hc a ha e
    have h : (c:ZMod d) = (a:ZMod d) := by
      apply Erdos287.TypeIIDeletions.zmod_prime_coordinates_injective d sq
      simpa only [ZMod.val_natCast_of_lt (small c hc),ZMod.val_natCast_of_lt (small a ha)] using e
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (small c hc) (small a ha)
  calc
    _ ≤ E.card := inj
    _ = ∏ p : P, (options b i p.1).card := Fintype.card_piFinset _
    _ ≤ ∏ _p : P, b.k := prod_le_prod fun p _ => options_card b i p.1
    _ = _ := by simp [P]

theorem powers (h : Marked.Height k v) (rank : (r:ℝ) ≤ 2*v^(0.03:ℝ)) :
    (k:ℝ)^r ≤ allowance v := by
  have vp := zero_lt_one.trans_le h.vp
  have kp : (0:ℝ) < k := by linarith only [h.kp]
  have a := mul_le_mul rank ((log_le_self kp.le).trans (Cap.dim' h))
    (log_nonneg (by linarith only [h.kp])) (by positivity)
  rw [mul_assoc,← rpow_add vp,show (0.03:ℝ)+0.005=0.035 by norm_num] at a
  have t : 2 ≤ v^(0.002:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos vp _),log_rpow vp]
    nlinarith only [h.guard,h.kp,log_two_lt_d9]
  rw [allowance,← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  apply a.trans
  apply (mul_le_mul_of_nonneg_right t (rpow_pos_of_pos vp _).le).trans
  rw [← rpow_add vp]
  norm_num

theorem allowFit (h : Marked.Height k v) : allowance v ≤ exp (v^(0.038:ℝ)) :=
  exp_le_exp.mpr (rpow_le_rpow_of_exponent_le h.vp (by norm_num))

theorem costAllowance (h : Marked.Height k v) : cost v ≤ allowance v :=
  exp_le_exp.mpr (rpow_le_rpow_of_exponent_le h.vp (by norm_num))

theorem rankDvd (rp : 0 < r) (dvd : d ∣ r)
    (rank : (r.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ)) :
    (d.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ) := by
  apply le_trans _ rank
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨pr,dp,-⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨pr,dp.trans dvd,rp.ne'⟩

theorem rootCost (h : Marked.Height b.k v) (dp : 0 < d) (sq : Squarefree d)
    (rank : (d.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ)) {T : Finset ℕ}
    (small : ∀ c ∈ T, c < d)
    (root : ∀ c ∈ T, ∀ p ∈ d.primeFactors, ∃ t ∈ range b.k, c + b.h t ≡ b.h i [MOD p]) :
    (T.card:ℝ) ≤ exp (v^(0.038:ℝ)) := by
  apply le_trans _ (allowFit h)
  apply le_trans _ (powers h rank)
  exact_mod_cast rootCount dp sq small root

theorem divisorPower (sq : Squarefree d) : d.divisors.card ≤ 2^d.primeFactors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn Nat.primeFactors
  · intro n hn
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨pr,dp,-⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,dp.trans (Nat.dvd_of_mem_divisors hn),sq.ne_zero⟩
  intro a ha c hc eq
  have x := Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
  have y := Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hc))
  rw [eq] at x
  exact x.symm.trans y

theorem divisorRank (sq : Squarefree d) (rank : (d.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ)) :
    (d.divisors.card:ℝ) ≤ exp (2*v^(0.03:ℝ)) := by
  have t : (d.divisors.card:ℝ) ≤ (2:ℝ)^d.primeFactors.card := by exact_mod_cast divisorPower sq
  apply t.trans
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  apply le_trans _ rank
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [log_two_lt_d9])

theorem productPrice (h : Marked.Height k v) :
    exp (2*v^(0.03:ℝ)) * exp (2*v^(0.03:ℝ)) ≤ cost v := by
  have a := mul_le_mul_of_nonneg_right h.large.le
    (rpow_pos_of_pos (zero_lt_one.trans_le h.vp) (0.03:ℝ)).le
  rw [← rpow_add (zero_lt_one.trans_le h.vp),show (0.005:ℝ)+0.03=0.035 by norm_num] at a
  rw [cost,← exp_add,exp_le_exp]
  linarith only [a,rpow_nonneg (zero_le_one.trans h.vp) (0.03:ℝ)]

theorem costOfRank (h : Marked.Height k v) (sq : Squarefree q)
    (rank : (q.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ)) :
    (q.divisors.card:ℝ) ≤ cost v :=
  (divisorRank sq rank).trans ((le_mul_of_one_le_right (exp_pos _).le
    (one_le_exp (by have := h.vp; positivity))).trans (productPrice h))

theorem costOfParts (h : Marked.Height k v) (ss : Squarefree s) (sr : Squarefree r)
    (rs : (s.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ))
    (rr : (r.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ)) :
    ((s*r).divisors.card:ℝ) ≤ cost v := by
  apply le_trans _ (productPrice h)
  apply le_trans _ (mul_le_mul (divisorRank ss rs) (divisorRank sr rr) (Nat.cast_nonneg _) (exp_pos _).le)
  exact_mod_cast Erdos287.ProgressionDivisors.card_divisors_mul_le s r

theorem costOfDvd (h : Marked.Height k v) (qp : 0 < q) (small : ¬ Large.exceptional v q)
    (dvd : d ∣ q) : (d.divisors.card:ℝ) ≤ cost v := by
  have z : (d.divisors.card:ℝ) ≤ q.divisors.card := by
    exact_mod_cast Erdos287.ProgressionDivisors.divisor_card_le_of_dvd qp.ne' dvd
  have e : (q.divisors.card:ℝ) ≤ exp (v^(0.03:ℝ)) := (lt_of_not_ge small).le
  exact z.trans (e.trans (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le h.vp (by norm_num))))

theorem lcmCost (h : Marked.Height k v) (sp : 0 < s) (rp : 0 < r)
    (cs : (s.divisors.card:ℝ) ≤ cost v) (cr : (r.divisors.card:ℝ) ≤ cost v) :
    ((Nat.lcm s r).divisors.card:ℝ) ≤ exp (v^(0.038:ℝ)) := by
  have d := Nat.lcm_dvd (Nat.dvd_mul_right s r) (Nat.dvd_mul_left r s)
  have a := Erdos287.ProgressionDivisors.divisor_card_le_of_dvd (Nat.mul_pos sp rp).ne' d
  apply le_trans _ (fit h)
  apply le_trans _ (mul_le_mul cs (cr.trans (costAllowance h))
    (Nat.cast_nonneg _) (show 0 ≤ cost v from (exp_pos _).le))
  exact_mod_cast a.trans (Erdos287.ProgressionDivisors.card_divisors_mul_le s r)

#print axioms rootCount
#print axioms rootCost
#print axioms divisorPower
#print axioms costOfRank
#print axioms costOfParts
#print axioms costOfDvd
#print axioms lcmCost
end Gap287.G41.HB.Shifts
end
