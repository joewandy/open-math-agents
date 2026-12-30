import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Gap287.G27

open Finset

/-- Write a binary numerator as unit fractions with denominators
`h, 2h, ..., 2^k h`. The leading bit certifies membership of `h`. -/
private theorem gridBinary {k h c : ℕ} (hh : 0 < h) (hc : c < 2 * 2 ^ k) :
    ∃ F : Finset ℕ, (∀ n ∈ F, h ∣ n ∧ n ∣ h * 2 ^ k) ∧
      (2 ^ k ≤ c → h ∈ F) ∧ (∑ n ∈ F, 1 / (n : ℚ)) = c / (↑(h * 2 ^ k) : ℚ) := by
  induction k generalizing h c with
  | zero =>
    norm_num at hc
    rcases show c = 0 ∨ c = 1 by omega with rfl | rfl
    · exact ⟨∅, by simp⟩
    · exact ⟨{h}, by simp⟩
  | succ k ih =>
    let t := 2 ^ (k + 1)
    let u := if t ≤ c then t else 0
    have ht : t = 2 * 2 ^ k := pow_succ' 2 k
    change c < 2 * t at hc
    have hu : u ≤ c ∧ c - u < 2 * 2 ^ k := by
      unfold u
      split <;> omega
    obtain ⟨G, hG, _, hsum⟩ := ih (h := h * 2) (by omega) hu.2
    have he : h * 2 * 2 ^ k = h * t := by rw [ht, Nat.mul_assoc]
    rw [he] at hsum
    have hmem : ∀ n ∈ G, h ∣ n ∧ n ∣ h * t := by
      intro n hn
      exact ⟨dvd_trans (Nat.dvd_mul_right h 2) (hG n hn).1, he ▸ (hG n hn).2⟩
    by_cases hbit : t ≤ c
    · have hnot : h ∉ G := by
        intro hin
        have := Nat.le_of_dvd hh (hG h hin).1
        omega
      refine ⟨insert h G, ?_, fun _ => mem_insert_self _ _, ?_⟩
      · intro n hn
        rcases mem_insert.mp hn with rfl | hn
        · exact ⟨dvd_refl _, Nat.dvd_mul_right _ _⟩
        · exact hmem n hn
      · rw [sum_insert hnot, hsum]
        change 1 / (h : ℚ) + ((c - u : ℕ) : ℚ) / ↑(h * t) = (c : ℚ) / ↑(h * t)
        have htpos : 0 < t := by
          unfold t
          positivity
        rw [Nat.cast_sub hu.1, show u = t by simp [u, hbit], Nat.cast_mul]
        field_simp
        ring
    · refine ⟨G, hmem, fun h => (hbit h).elim, ?_⟩
      simpa only [u, if_neg hbit, Nat.sub_zero] using hsum

/-- Clear one odd prime power `h` while spending at most `1/P`.
The numerator of the residual fraction stays on the smaller grid `P*T`. -/
private theorem stripGrid {P T h w : ℕ} {r : ℚ} (hP : 0 < P) (hT : 0 < T)
    (hh : 0 < h) (hcop : T.Coprime h)
    (hw : r * ↑(P * (h * T)) = w) (hmin : 1 / (P : ℚ) ≤ r) :
    ∃ c : ℕ, c < h ∧ (c : ℚ) / ↑(h * P) ≤ 1 / (P : ℚ) ∧
      ∃ w' : ℕ, (r - (c : ℚ) / ↑(h * P)) * ↑(P * T) = w' := by
  obtain ⟨c, hc, hcmod⟩ := Nat.exists_mul_mod_eq_of_coprime w hcop hh.ne'
  have hle : T * c ≤ w := by
    have hrat : (T : ℚ) * c ≤ w := by
      rw [← hw, Nat.cast_mul, Nat.cast_mul]
      calc
        (T : ℚ) * c ≤ (T : ℚ) * h := by gcongr
        _ = 1 / (P : ℚ) * (↑P * (↑h * ↑T)) := by field_simp
        _ ≤ _ := by gcongr
    exact_mod_cast hrat
  obtain ⟨w', hw'⟩ := (Nat.modEq_iff_exists_eq_add hle).mp (show T * c ≡ w [MOD h] from hcmod)
  refine ⟨c, hc, ?_, w', ?_⟩
  · rw [Nat.cast_mul]
    field_simp
    exact_mod_cast hc.le
  · rw [hw'] at hw
    push_cast at hw ⊢
    field_simp
    linarith only [hw]

/-- The final, purely dyadic fraction lies in `[1/2,1)`. Its leading bit
therefore supplies the compulsory denominator 2. -/
private theorem gridDyadic {k w : ℕ} {r : ℚ} (hk : 0 < k)
    (hw : r * ↑(2 ^ k : ℕ) = w) (lo : 1 / 2 ≤ r) (hi : r < 1) :
    ∃ F : Finset ℕ, 2 ∈ F ∧ (∀ n ∈ F, 2 ≤ n ∧ n ∣ 2 ^ k) ∧
      (∑ n ∈ F, 1 / (n : ℚ)) = r := by
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ' 2 k] at hw ⊢
    have hlo : 2 ^ k ≤ w := by
      have hrat : (↑(2 ^ k : ℕ) : ℚ) ≤ w := by
        rw [← hw, Nat.cast_mul, Nat.cast_ofNat]
        linarith only [mul_le_mul_of_nonneg_right lo (by positivity : (0 : ℚ) ≤ ↑(2 ^ k : ℕ))]
      exact_mod_cast hrat
    have hhi : w < 2 * 2 ^ k := by
      have hrat : (w : ℚ) < ↑(2 * 2 ^ k : ℕ) := by
        rw [← hw]
        exact mul_lt_of_lt_one_left (by positivity) hi
      exact_mod_cast hrat
    obtain ⟨F, hF, h2, hsum⟩ := gridBinary (h := 2) (by decide) hhi
    refine ⟨F, h2 hlo, ?_, ?_⟩
    · intro n hn
      have hnpos : 0 < n := Nat.pos_of_dvd_of_pos (hF n hn).2 (by positivity)
      exact ⟨Nat.le_of_dvd hnpos (hF n hn).1, (hF n hn).2⟩
    · rw [hsum, div_eq_iff (by positivity)]
      exact hw.symm

/-- Remove the odd prime powers one at a time. All denominators constructed
recursively divide the smaller grid, which is coprime to the removed power.
This both prevents repetitions and preserves divisibility by the full grid. -/
private theorem gridBuild {B k P : ℕ} (hk : 0 < k) (hP : P = 2 ^ k)
    (hsmall : P ≤ B) (hlarge : B < 2 * P)
    {S : Finset ℕ} (hS : S ⊆ (Nat.primesLE B).erase 2)
    {r : ℚ} (hr : ∃ w : ℕ, r * ↑(P * ∏ p ∈ S, p ^ p.log B) = w)
    (lo : 1 / 2 + (#S : ℚ) / P ≤ r) (hi : r < 1) :
    ∃ F : Finset ℕ, 2 ∈ F ∧
      (∀ n ∈ F, 2 ≤ n ∧ n < B ^ 2 ∧ n ∣ P * ∏ p ∈ S, p ^ p.log B) ∧
      (∑ n ∈ F, 1 / (n : ℚ)) = r := by
  have hPpos : 0 < P := hP ▸ (by positivity : 0 < (2 : ℕ) ^ k)
  induction S using Finset.induction_on generalizing r with
  | empty =>
    obtain ⟨w, hw⟩ := hr
    simp only [prod_empty, mul_one, hP] at hw
    simp only [card_empty, Nat.cast_zero, zero_div, add_zero] at lo
    obtain ⟨F, htwo, hF, hsum⟩ := gridDyadic hk hw lo hi
    refine ⟨F, htwo, ?_, hsum⟩
    intro n hn
    have hd : n ∣ P := hP ▸ (hF n hn).2
    have hnB := (Nat.le_of_dvd hPpos hd).trans hsmall
    have hB2 := (hF n hn).1.trans hnB
    have hstrict : B < B ^ 2 := by
      rw [pow_two]
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < B by omega) (show 0 < B by omega)
    exact ⟨(hF n hn).1, hnB.trans_lt hstrict, by simpa using hd⟩
  | @insert p S hp ih =>
    have hs : S ⊆ (Nat.primesLE B).erase 2 := (subset_insert p S).trans hS
    obtain ⟨hp2, hpmem⟩ := mem_erase.mp (hS (mem_insert_self p S))
    obtain ⟨hpB, hprime⟩ := Nat.mem_primesLE.mp hpmem
    let h := p ^ p.log B
    let T := ∏ q ∈ S, q ^ q.log B
    have hmin : 2 ≤ h := hprime.two_le.trans
      (Nat.le_self_pow (Nat.log_pos hprime.one_lt hpB).ne' _)
    have hh : 0 < h := by omega
    have hB : h ≤ B := Nat.pow_log_le_self p (by omega)
    have hT : 0 < T := by
      refine prod_pos fun q hq => ?_
      exact pow_pos (Nat.prime_of_mem_primesLE (mem_erase.mp (hs hq)).2).pos _
    have hcop : T.Coprime h := by
      refine Nat.Coprime.prod_left fun q hq => ?_
      have hqprime := Nat.prime_of_mem_primesLE (mem_erase.mp (hs hq)).2
      have hqp : q ≠ p := fun he => hp (he ▸ hq)
      exact (((Nat.coprime_primes hqprime hprime).mpr hqp).pow_left _).pow_right _
    have hcopP : P.Coprime h := by
      rw [hP]
      exact (((Nat.coprime_primes Nat.prime_two hprime).mpr hp2.symm).pow_left _).pow_right _
    rw [prod_insert hp] at hr ⊢
    rw [card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, add_div] at lo
    have hbudget : 1 / (P : ℚ) ≤ r := by
      linarith only [lo, show 0 ≤ (#S : ℚ) / P by positivity]
    obtain ⟨w, hw⟩ := hr
    obtain ⟨c, hc, hcost, hr'⟩ := stripGrid hPpos hT hh hcop hw hbudget
    obtain ⟨F, htwo, hF, hsumF⟩ := ih hs hr' (by linarith only [lo, hcost])
      ((sub_le_self _ (by positivity)).trans_lt hi)
    have hc' : c < 2 * 2 ^ k := by
      rw [← hP]
      exact (hc.trans_le hB).trans hlarge
    obtain ⟨G, hG, _, hsumG⟩ := gridBinary hh hc'
    rw [← hP] at hG hsumG
    have hdis : Disjoint F G := by
      refine disjoint_left.mpr fun n hn hn' => ?_
      have hd : h ∣ P * T := dvd_trans (hG n hn').1 (hF n hn).2.2
      have := (hcopP.mul_left hcop).symm.eq_one_of_dvd hd
      omega
    refine ⟨F ∪ G, mem_union_left _ htwo, ?_, ?_⟩
    · intro n hn
      rcases mem_union.mp hn with hn | hn
      · obtain ⟨hn2, hnB, hd⟩ := hF n hn
        refine ⟨hn2, hnB, dvd_trans hd ?_⟩
        exact Nat.mul_dvd_mul_left P (Nat.dvd_mul_left T h)
      · obtain ⟨hhdiv, hd⟩ := hG n hn
        have hnpos := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hh hPpos)
        have hne : h ≠ P := by
          intro he
          have := hcopP.symm.eq_one_of_dvd (dvd_of_eq he)
          omega
        have hnB : n < B ^ 2 := by
          refine (Nat.le_of_dvd (Nat.mul_pos hh hPpos) hd).trans_lt ?_
          rw [pow_two]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (Nat.mul_lt_mul_of_pos_right (hlt.trans_le hsmall) hPpos).trans_le
              (Nat.mul_le_mul_left B hsmall)
          · exact (Nat.mul_lt_mul_of_pos_left (hgt.trans_le hB) hh).trans_le
              (Nat.mul_le_mul_right B hB)
        refine ⟨hmin.trans (Nat.le_of_dvd hnpos hhdiv), hnB, dvd_trans hd ?_⟩
        rw [Nat.mul_comm h P]
        exact Nat.mul_dvd_mul_left P (Nat.dvd_mul_right h T)
    · rw [sum_union hdis, hsumF, hsumG, sub_add_cancel]

/-- Fill a deficit on the least-common-multiple grid by distinct unit
fractions. The size reserve pays for one binary expansion per odd prime,
leaving at least one half for the dyadic expansion. -/
theorem fillGrid {B : ℕ} {r : ℚ} (hB : 6 ≤ B) (hr : r.den ∣ Nat.lcmUpto B)
    (lo : (1 : ℚ) / 2 + 2 * (Nat.primeCounting B : ℚ) / B ≤ r) (hi : r < 1) :
    ∃ F : Finset ℕ, 2 ∈ F ∧
      (∀ n ∈ F, 2 ≤ n ∧ n < B ^ 2 ∧ n ∣ Nat.lcmUpto B) ∧
      (∑ n ∈ F, 1 / (n : ℚ)) = r := by
  let k := Nat.log 2 B
  let P := 2 ^ k
  let S := (Nat.primesLE B).erase 2
  have hk : 0 < k := Nat.log_pos (by decide) (by omega)
  have hP : 0 < P := by
    unfold P
    positivity
  have hsmall : P ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hlarge : B < 2 * P := by
    simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (b := 2) (by decide) B
  have htwo : 2 ∈ Nat.primesLE B := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hgrid : Nat.lcmUpto B = P * ∏ p ∈ S, p ^ p.log B := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    exact (mul_prod_erase _ (fun p => p ^ p.log B) htwo).symm
  have hw : ∃ w : ℕ, r * ↑(Nat.lcmUpto B) = w := by
    obtain ⟨t, ht⟩ := hr
    have hr0 : 0 ≤ r := le_trans (by positivity) lo
    have hnum : (r.num.toNat : ℚ) = r.num := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr0)]
    have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    have hclear := (div_eq_iff hden).mp (Rat.num_div_den r)
    refine ⟨r.num.toNat * t, ?_⟩
    rw [ht, Nat.cast_mul, Nat.cast_mul, hnum, ← mul_assoc, hclear]
  have hcard : #S ≤ Nat.primeCounting B :=
    (card_le_card (erase_subset 2 (Nat.primesLE B))).trans_eq
      (Nat.primesLE_card_eq_primeCounting B)
  have hbudget : (#S : ℚ) / P ≤ 2 * (Nat.primeCounting B : ℚ) / B := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (Nat.primeCounting B : ℚ) * B := by gcongr
      _ ≤ (Nat.primeCounting B : ℚ) * (2 * P) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hlarge.le
      _ = _ := by ring
  rw [hgrid] at hw ⊢
  exact gridBuild hk rfl hsmall hlarge (Subset.refl S) hw
    ((add_le_add_right hbudget _).trans lo) hi

#print axioms fillGrid

end Gap287.G27
