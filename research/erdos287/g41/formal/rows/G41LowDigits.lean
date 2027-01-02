import G41Edges

/-! The small CRT gives the exact first nonzero p-adic digit of each shift
and separates two labels even if their valuations coincide. -/
namespace Gap287.G41.Setup
open Finset
set_option maxHeartbeats 1000000
variable {k v i j p d y : ℕ} {h : ℕ → ℕ} {e : ℕ × ℕ}

theorem valLt (hi : i < k) (p : ℕ) : valuation p i < digits k p ∧ digits k p ≤ k := by
  have le := Nat.div_le_div_right (c := p-1) (show i ≤ k-1 by omega)
  have ub := Nat.div_le_self (k-1) (p-1)
  unfold valuation digits
  omega

theorem digitLT (pp : p.Prime) (i : ℕ) : 0 < digit p i ∧ digit p i < p := by
  have two := pp.two_le
  have f := Nat.mod_lt i (by omega : 0 < p-1)
  unfold digit
  omega

theorem lowDigit (hp : p ∈ small k) (hi : i < k) (mt : Match k i y) :
    p^(valuation p i) ∣ y ∧ ¬p^(valuation p i+1) ∣ y := by
  have pp := (smallSpec hp).1
  obtain ⟨lo,up⟩ := digitLT pp i
  have b := (valLt hi p).1
  have eq := mt p hp
  refine ⟨(eq.dvd_iff (pow_dvd_pow p b.le)).mpr (dvd_mul_right ..),?_⟩
  intro d
  have h' := (eq.dvd_iff (pow_dvd_pow p b)).mp d
  rw [preferred,pow_succ,Nat.mul_dvd_mul_iff_left (pow_pos pp.pos _)] at h'
  exact up.not_ge (Nat.le_of_dvd lo h')

theorem lowSeparation (hp : p ∈ small k) (ij : i < j) (jk : j < k)
    (mi : Match k i (h i)) (mj : Match k j (h j)) :
    ¬ h i ≡ h j [MOD p^(valuation p i + 1)] := by
  intro eq
  have pp := (smallSpec hp).1
  have lt := (valLt (ij.trans jk) p).1
  have order : valuation p i ≤ valuation p j := Nat.div_le_div_right ij.le
  rcases eq_or_lt_of_le order with same|later
  · have ei := (mi p hp).of_dvd (pow_dvd_pow p lt)
    have ej := (mj p hp).of_dvd (pow_dvd_pow p lt)
    have collision := ei.symm.trans (eq.trans ej)
    rw [preferred,preferred,← same,pow_succ] at collision
    have digitsEq := (Nat.ModEq.mul_left_cancel' (pow_pos pp.pos _).ne' collision).eq_of_lt_of_lt
      (digitLT pp i).2 (digitLT pp j).2
    unfold digit at digitsEq
    unfold valuation at same
    have x := Nat.mod_add_div i (p-1)
    have z := Nat.mod_add_div j (p-1)
    rw [same] at x
    omega
  have d := (pow_dvd_pow p later).trans (lowDigit hp jk mj).1
  exact (lowDigit hp (ij.trans jk) mi).2 ((eq.dvd_iff (dvd_refl _)).mpr d)

theorem smallPower (hk : 10000 ≤ k) (ok : Partial k v k h) (he : e ∈ edges k)
    (hp : p ∈ small k) (dv : p^d ∣ diff h e) :
    d ≤ valuation p e.1 ∧ p^d ∣ h e.1 ∧ p^d ∣ h e.2 := by
  obtain ⟨ij,jk⟩ := memEdge.mp he
  have mi := ok.congruences _ (ij.trans jk)
  have mj := ok.congruences _ jk
  have order := (apart hk ij (ok.slots _ (ij.trans jk)) (ok.slots _ jk)).1
  have a : d ≤ valuation p e.1 := by
    by_contra! bad
    exact lowSeparation hp ij jk mi mj ((Nat.modEq_iff_dvd' order.le).mpr
      ((pow_dvd_pow p bad).trans dv))
  have b : valuation p e.1 ≤ valuation p e.2 := Nat.div_le_div_right ij.le
  exact ⟨a,(pow_dvd_pow p a).trans (lowDigit hp (ij.trans jk) mi).1,
    (pow_dvd_pow p (a.trans b)).trans (lowDigit hp jk mj).1⟩

/-- It suffices to test the maximal power at the primes actually dividing the integer. -/
theorem byPowers {a b : ℕ} (ap : 0 < a) (bp : 0 < b)
    (each : ∀ p, p.Prime → p ∣ a → p^(a.factorization p) ∣ b) : a ∣ b := by
  apply (Nat.factorization_prime_le_iff_dvd ap.ne' bp.ne').mp
  intro p pr
  by_cases d : p ∣ a
  · exact (pr.pow_dvd_iff_le_factorization bp.ne').mp (each p pr d)
  rw [Nat.factorization_eq_zero_of_not_dvd d]
  exact Nat.zero_le _

theorem hasLarge (hk : 10000 ≤ k) (div : 11 ∣ k)
    (ok : Partial k v k h) (he : e ∈ edges k) :
    ∃ p, p.Prime ∧ 2*k < p ∧ p ∣ diff h e := by
  obtain ⟨low,wide,_⟩ := edgeBound hk div le_rfl ok he
  by_contra! none
  have d : diff h e ∣ B k := by
    apply byPowers low (smallPos _)
    intro p pr dvd
    have inS : p ∈ small k := mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,
      le_of_not_gt (fun above => none p pr above dvd)⟩,pr⟩
    have val := (smallPower hk ok he inS (Nat.ordProj_dvd _ _)).1
    have il := (memEdge.mp he).1.trans (memEdge.mp he).2
    exact (pow_dvd_pow p (val.trans (valLt il p).1.le)).trans
      (dvd_prod_of_mem (fun p => p^(digits k p)) inS)
  have small := (Nat.le_of_dvd (smallPos k) d).trans (smallBound (by omega : 2 ≤ k))
  have tiny : 2*diff h e ≤ S₀ k := by
    apply (Nat.mul_le_mul (by omega : 2 ≤ k) small).trans
    rw [← pow_succ',S₀]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact wide.not_ge tiny

#print axioms valLt
#print axioms digitLT
#print axioms lowDigit
#print axioms lowSeparation
#print axioms smallPower
#print axioms byPowers
#print axioms hasLarge
end Gap287.G41.Setup
