import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3
import Mathlib

-- Reduction Erdos287.erdos_287.R1.H2.R3.H3.R1
-- Credit: @joewandy
/-!
Sloan's independent-row target at the 145-group threshold from Xuyang Peng.
The geometry and windows follow Galuisss/erdos-287-lean, commit
5c8d4de04cfcc78f4fe458a526186930c3f3a6ef, Apache 2.0. The new step
controls the most populated circular interval by the covariance of
ordinary upper weights. The prime may leave a small cofactor in the
affine form. No estimate for simultaneous primes is assumed.
The intervening range is left as a separate hypothesis.
-/

namespace OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1

open Finset
open scoped Classical

/-- Construct 145 equal blocks with controlled distances and common multiple. -/
def H1 : Prop :=
  ∀ L : ℕ, 1000000 ≤ 145 * L →
    ∃ (a : Fin (145 * L) → ℕ) (S : ℕ), 0 < S ∧
      (∀ i, 0 < a i) ∧ StrictMono a ∧
      (∀ i j, i < j → a j - a i ∣ a i) ∧
      Finset.univ.lcm a ≤ 2 ^ ((600 * (145 * L)^8 + 1) * (145 * L)) ∧
      ∀ i j, i < j → 39 ≤ j.val / L - i.val / L → j.val / L - i.val / L ≤ 106 →
        389999 * S ≤ 10000 * (a j - a i) ∧ 10000 * (a j - a i) ≤ 1060001 * S

/-- From individual counts and mixed tests to two separated primes.
This includes a uniform second moment theorem for the signed upper
sieve, derived from the count for one divisor with a rough quotient. -/
def H2 : Prop :=
  ∀ L : ℕ, 0 < L → ∀ (f : Fin (145*L) → ℕ → ℕ) (D X : ℕ),
  let k : ℝ := 145 * L
  let V := Real.log ((X:ℝ)/D)
  let v (m : ℕ) := Real.log m / V
  let rough (m : ℕ) (t : ℝ) := ∀ p ∈ m.primeFactors, t ≤ v p
  let marks (m : ℕ) := (m.primeFactors.image v).filter (· < 0.182)
  let b : ℝ := 0.546
  let legal (u : Finset ℝ) := ∀ x ∈ u,
    let v := u.filter (x < ·)
    Even v.card → (∑ y ∈ v, y) + 3*x < b
  let upper (r : Finset ℝ) := ∑ u ∈ r.powerset, if legal u then (-1:ℤ)^u.card else 0
  let g (m : ℕ) : ℝ := if rough m 0.00055 then (upper (marks m) : ℝ) else 0
  (10^24 ≤ V ∧
     ∃ (s : Finset ℕ) (w : ℕ → ℝ) (T c : ℝ),
       (∀ n ∈ s, 38997*X < 1000*(D*n) ∧ 1000*(D*n) ≤ 38999*X) ∧
       (∀ n ∈ s, 0 ≤ w n) ∧ (∑ n ∈ s, w n) ≤ 1.001 ∧
       290000000 ≤ T ∧ 0 ≤ c ∧
       (∀ i, ∀ n ∈ s, 2 ≤ f i n ∧ |v (f i n) - 1| ≤ 1/10^12) ∧
       0.9999*T ≤ (∑ n ∈ s, w n * ∑ i, if (f i n).Prime then (1:ℝ) else 0) ∧
       (∀ i, (∑ n ∈ s, w n * g (f i n)) ≤ 3.664*(T/k)) ∧
       (∀ i j, i ≠ j →
         |(∑ n ∈ s, w n * (g (f i n) * g (f j n))) - c| ≤ 0.00000001*(T/k)^2) ∧
       ∀ i (m : ℕ) (r : ℝ), 0 < m → rough m 0.00055 → 0.00055 ≤ r → r ≤ 0.1001 → v m ≤ 0.774 →
         (∑ n ∈ s, if m ∣ f i n ∧ rough (f i n / m) r then w n else 0) ≤ 0.95/(m*r)*(T/k)) →
    ∃ n : ℕ, (38997 * X < 1000 * (D*n) ∧ 1000 * (D*n) ≤ 38999 * X) ∧
      ∃ i j : Fin (145*L), i < j ∧ (f i n).Prime ∧
        (f j n).Prime ∧ 39 ≤ j.val / L - i.val / L ∧ j.val / L - i.val / L ≤ 106

/-- Single-prime and rough-cofactor counts plus first and mixed
moments. At a prime hit the value must divide the original form and
be large enough to empty its row. This permits removal of small
factors before counting. No diagonal bound is assumed. -/
def H3 : Prop :=
  ∀ L : ℕ, L = 2 ^ 400000000000 →
  ∀ a : Fin (145*L) → ℕ, (∀ i, 0 < a i) → StrictMono a →
  (∀ i j, i < j → a j - a i ∣ a i) →
  let D := univ.lcm a
  D ≤ 2 ^ ((600 * (145*L)^8 + 1) * (145*L)) →
  ∀ X : ℕ, 2 ^ (2 ^ (4096*(145*L)^10)) ≤ X →
  let k : ℝ := 145 * L
  let V := Real.log ((X:ℝ)/D)
  let v (m : ℕ) := Real.log m / V
  let rough (m : ℕ) (t : ℝ) := ∀ p ∈ m.primeFactors, t ≤ v p
  let marks (m : ℕ) := (m.primeFactors.image v).filter (· < 0.182)
  let b : ℝ := 0.546
  let legal (u : Finset ℝ) := ∀ x ∈ u,
    let v := u.filter (x < ·)
    Even v.card → (∑ y ∈ v, y) + 3*x < b
  let upper (r : Finset ℝ) := ∑ u ∈ r.powerset, if legal u then (-1:ℤ)^u.card else 0
  let g (m : ℕ) : ℝ := if rough m 0.00055 then (upper (marks m) : ℝ) else 0
  ∃ (B : ℕ) (f : Fin (145*L) → ℕ → ℕ),
  10000 ≤ B ∧ D ≤ B ∧ D * (B * (B * B.factorial)) < X ∧
  (∀ i n, (f i n).Prime → f i n ∣ D / a i * n + 1 ∧ D*n ≤ B * f i n) ∧
  10^24 ≤ V ∧
  ∃ (s : Finset ℕ) (w : ℕ → ℝ) (T c : ℝ),
    (∀ n ∈ s, 38997*X < 1000*(D*n) ∧ 1000*(D*n) ≤ 38999*X) ∧
    (∀ n ∈ s, 0 ≤ w n) ∧ (∑ n ∈ s, w n) ≤ 1.001 ∧
    290000000 ≤ T ∧ 0 ≤ c ∧
    (∀ i, ∀ n ∈ s, 2 ≤ f i n ∧ |v (f i n) - 1| ≤ 1/10^12) ∧
    0.9999*T ≤ (∑ n ∈ s, w n * ∑ i, if (f i n).Prime then (1:ℝ) else 0) ∧
    (∀ i, (∑ n ∈ s, w n * g (f i n)) ≤ 3.664*(T/k)) ∧
    (∀ i j, i ≠ j →
      |(∑ n ∈ s, w n * (g (f i n) * g (f j n))) - c| ≤ 0.00000001*(T/k)^2) ∧
    ∀ i (m : ℕ) (r : ℝ), 0 < m → rough m 0.00055 → 0.00055 ≤ r → r ≤ 0.1001 → v m ≤ 0.774 →
      (∑ n ∈ s, if m ∣ f i n ∧ rough (f i n / m) r then w n else 0) ≤ 0.95/(m*r)*(T/k)

/-- Keep the parent condition unchanged below the explicit threshold. -/
def H4 : Prop :=
  ∀ A B : ℕ, 2 ≤ A → A ≤ B → 1116544 * 2 ^ 13475 < 1000000 * B →
    B < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) →
    1 ≤ (∑ n ∈ Finset.Icc A B, 1 / (n : ℝ)) →
    ∃ (P : Finset ℕ) (D : ℕ), (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
      (∀ p ∈ P, Nat.Prime p ∧ p ∣ D ∧ ∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
      ∀ W : ℕ → Finset ℕ,
        (∀ p ∈ P, W p ⊆ Finset.Icc A B ∧ (∀ n ∈ W p, p ∣ n) ∧
          p ∣ (∑ n ∈ W p, D / n)) →
        ∃ j p q : ℕ, A ≤ j ∧ j + 1 ≤ B ∧ p ∈ P ∧ q ∈ P ∧
          p ∣ j ∧ q ∣ j+1 ∧ j ∉ W p ∧ j+1 ∉ W q

/-- For the same common denominator C = lcm(2,...,M), each p with M < p²
occurs just once in C. Divide a p-factor out of every available multiple,
then take the product to see that the resulting lcm quotient is prime to p. -/
lemma one_layer {M p : ℕ} (hp : p.Prime) (hle : p ≤ M) (hm : M < p * p) :
    let C := (Icc 2 M).lcm id
    p ∣ C ∧ ¬ p ∣ C / p := by
  intro C
  have hpc : p ∣ C := dvd_lcm (f := id) (mem_Icc.mpr ⟨hp.two_le, hle⟩)
  let f (n : ℕ) := if p ∣ n then n / p else n
  have hf (n : ℕ) (hn : n ∈ Icc 2 M) : ¬ p ∣ f n := by
    unfold f
    split
    · rename_i h
      intro hd
      have := Nat.le_of_dvd (by have := (mem_Icc.mp hn).1; omega : 0 < n)
        ((Nat.dvd_div_iff_mul_dvd h).mp hd)
      have := (mem_Icc.mp hn).2
      omega
    · assumption
  have prod_free (S : Finset ℕ) (hs : S ⊆ Icc 2 M) : ¬ p ∣ S.prod f := by
    induction S using Finset.induction_on with
    | empty => simpa using hp.not_dvd_one
    | @insert n S hn ih =>
      rw [prod_insert hn, hp.dvd_mul]
      exact fun h => h.elim (hf n (hs (mem_insert_self ..)))
        (ih (fun i hi => hs (mem_insert_of_mem hi)))
  have hbd : C ∣ p * (Icc 2 M).prod f := by
    apply Finset.lcm_dvd
    intro n hn
    have hd := dvd_prod_of_mem f hn
    dsimp only [id]
    unfold f at hd
    by_cases h : p ∣ n
    · rw [if_pos h] at hd
      exact (Nat.mul_div_cancel' h) ▸ Nat.mul_dvd_mul_left p hd
    · rw [if_neg h] at hd
      exact dvd_mul_of_dvd_right hd p
  have hdiv : C / p ∣ (Icc 2 M).prod f := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rwa [Nat.mul_div_cancel' hpc]
  exact ⟨hpc, fun hd => prod_free _ (by exact fun _ h => h) (hd.trans hdiv)⟩

/-- A locally admissible choice of multiples must be empty. Multiply its
congruence by D! and remove the unit C/p modulo p. The positive sum left
by any chosen multiple would be bounded by D times D!, strictly below p. -/
lemma empty_row {p C D : ℕ} {W : Finset ℕ} (hp : p.Prime)
    (hpc : ¬ p ∣ C / p)
    (hsmall : D * D.factorial < p)
    (hpos : ∀ n ∈ W, 0 < n)
    (hmax : ∀ n ∈ W, n < D * p) (hall : ∀ n ∈ W, n ∣ C)
    (hrow : ∀ n ∈ W, p ∣ n) (hsum : p ∣ ∑ n ∈ W, C / n) :
    ∀ n, n ∉ W := by
  have bounds (n : ℕ) (hn : n ∈ W) : n / p ∈ Icc 1 D := by
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hpos n hn) (hrow n hn)) hp.pos,
      ((Nat.div_lt_iff_lt_mul hp.pos).mpr (hmax n hn)).le⟩
  have inj : Set.InjOn (fun n => n / p) ↑W := by
    intro a ha b hb hab
    change a / p = b / p at hab
    rw [← Nat.div_mul_cancel (hrow a ha), ← Nat.div_mul_cancel (hrow b hb), hab]
  have card : W.card ≤ D := by
    simpa using card_le_card_of_injOn (fun n => n / p) (fun n => bounds n) inj
  let F := D.factorial
  let T := ∑ n ∈ W, F / (n / p)
  have small : T < p := calc
    T ≤ W.card * F := by
      simpa using sum_le_card_nsmul W (fun n => F / (n / p)) F (fun _ _ => Nat.div_le_self ..)
    _ ≤ D * F := Nat.mul_le_mul_right _ card
    _ < p := hsmall
  have dv (n : ℕ) (hn : n ∈ W) : n / p ∣ F :=
    Nat.dvd_factorial (mem_Icc.mp (bounds n hn)).1 (mem_Icc.mp (bounds n hn)).2
  have eq : C / p * T = F * (∑ n ∈ W, C / n) := by
    unfold T
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have he : C / p = n / p * (C / n) := by
      apply Eq.symm
      apply Nat.eq_div_of_mul_eq_left hp.ne_zero
      rw [mul_right_comm, Nat.div_mul_cancel (hrow n hn), Nat.mul_div_cancel' (hall n hn)]
    rw [he, mul_right_comm, Nat.mul_div_cancel' (dv n hn)]
  have ht : p ∣ T := by
    apply (hp.coprime_iff_not_dvd.mpr hpc).dvd_of_dvd_mul_left
    rw [eq]
    exact dvd_mul_of_dvd_right hsum _
  intro n hn
  have hx : 0 < F / (n / p) :=
    Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos D) (dv n hn)) (mem_Icc.mp (bounds n hn)).1
  exact small.not_ge (Nat.le_of_dvd (hx.trans_le (single_le_sum
    (f := fun i => F / (i / p)) (fun _ _ => Nat.zero_le _) hn)) ht)

open Real in
lemma harmonic {z M : ℕ} (hz : 0 < z) (hm : z ≤ M)
    (hu : 1060001 * z > 389970 * M) :
    ∑ n ∈ Ioc z M, 1 / (n : ℝ) < 1 := by
  have bound (m : ℕ) (h : z ≤ m) : ∑ n ∈ Ioc z m, 1 / (n : ℝ) ≤ log m - log z := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m h ih =>
      rw [sum_Ioc_succ_top h]
      have ha : (0 : ℝ) < m := by exact_mod_cast hz.trans_le h
      have hb : (0 : ℝ) < ↑(m+1:ℕ) := by positivity
      have hlog := log_le_sub_one_of_pos (div_pos ha hb)
      rw [log_div ha.ne' hb.ne'] at hlog
      have he : 1/(↑(m+1:ℕ):ℝ) + ((m:ℝ)/↑(m+1:ℕ)-1) = 0 := by
        push_cast
        field_simp
        ring
      linarith
  apply (bound M hm).trans_lt
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hm' : (0 : ℝ) < M := by exact_mod_cast hz.trans_le hm
  have hu' : 1060001 * (z : ℝ) > 389970 * M := by exact_mod_cast hu
  rw [← log_div hm'.ne' hz'.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hz']
  linarith [mul_lt_mul_of_pos_right exp_one_gt_d9 hz']

/-- A single forbidden pair works for every independent choice of rows.
The two primes share the same clearing denominator C. -/
lemma rows {A z M D p q : ℕ}
    (hA : 2 ≤ A) (hsum : 1 ≤ ∑ n ∈ Icc A M, 1 / (n : ℝ))
    (hz : 389970 * M < 1060001 * z) (hzm : z < M)
    (hp : p.Prime) (hq : q.Prime) (hpz : p ∣ z) (hqz : q ∣ z+1)
    (hMp : M < D * p) (hMq : M < D * q)
    (hD : D * (D * D.factorial) < M) :
    ∃ (P : Finset ℕ) (D : ℕ), (∀ n ∈ Finset.Icc 2 M, n ∣ D) ∧
      (∀ p ∈ P, Nat.Prime p ∧ p ∣ D ∧ ∀ n ∈ Finset.Icc 2 M, ¬ p ∣ n → p ∣ D / n) ∧
      ∀ W : ℕ → Finset ℕ,
        (∀ p ∈ P, W p ⊆ Finset.Icc A M ∧ (∀ n ∈ W p, p ∣ n) ∧
          p ∣ (∑ n ∈ W p, D / n)) →
        ∃ j p q : ℕ, A ≤ j ∧ j + 1 ≤ M ∧ p ∈ P ∧ q ∈ P ∧
          p ∣ j ∧ q ∣ j+1 ∧ j ∉ W p ∧ j+1 ∉ W q := by
  have hzpos : 0 < z := by omega
  have hleft : A ≤ z := by
    by_contra! h
    have hsub : Icc A M ⊆ Ioc z M := by
      intro n hn
      exact mem_Ioc.mpr ⟨h.trans_le (mem_Icc.mp hn).1, (mem_Icc.mp hn).2⟩
    exact (harmonic hzpos hzm.le hz).not_ge
      (hsum.trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)))
  let C := (Icc 2 M).lcm id
  have clearall (n : ℕ) (hn : n ∈ Icc 2 M) : n ∣ C := dvd_lcm (f := id) hn
  have layers (r : ℕ) (hr : r ∈ ({p, q} : Finset ℕ)) :
      r.Prime ∧ r ∣ C ∧ ¬ r ∣ C / r ∧ M < D * r ∧ D * D.factorial < r := by
    have props : r.Prime ∧ r ≤ M ∧ M < D * r := by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨hp, (Nat.le_of_dvd hzpos hpz).trans hzm.le, hMp⟩
      · exact ⟨hq, (Nat.le_of_dvd (Nat.succ_pos z) hqz).trans hzm, hMq⟩
    obtain ⟨prime, hle, hm⟩ := props
    have ht : D * D.factorial < r := Nat.lt_of_mul_lt_mul_left (hD.trans hm)
    have hdr := (Nat.le_mul_of_pos_right D (Nat.factorial_pos D)).trans ht.le
    obtain ⟨hpc, hpc'⟩ := one_layer prime hle (hm.trans_le (Nat.mul_le_mul_right r hdr))
    exact ⟨prime, hpc, hpc', hm, ht⟩
  refine ⟨{p,q}, C, clearall, ?_, ?_⟩
  · intro r hr
    obtain ⟨prime, hpc, _⟩ := layers r hr
    refine ⟨prime, hpc, ?_⟩
    intro n hn hfree
    apply (prime.coprime_iff_not_dvd.mpr hfree).dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' (clearall n hn)]
  · intro W hW
    have empty (r : ℕ) (hr : r ∈ ({p,q} : Finset ℕ)) : ∀ n, n ∉ W r := by
      obtain ⟨hsub, hdiv, htot⟩ := hW r hr
      obtain ⟨prime, _, hpc, hm, ht⟩ := layers r hr
      refine empty_row prime hpc ht ?_ ?_ ?_ hdiv htot
      · intro n hn
        have := (mem_Icc.mp (hsub hn)).1
        omega
      · exact fun _ hn => (mem_Icc.mp (hsub hn)).2.trans_lt hm
      · intro n hn
        have := mem_Icc.mp (hsub hn)
        exact clearall n (mem_Icc.mpr ⟨hA.trans this.1, this.2⟩)
    exact ⟨z, p, q, hleft, hzm, by simp, by simp, hpz, hqz,
      empty p (by simp) z, empty q (by simp) (z+1)⟩

/-- The two affine forms factor consecutive integers because their offsets
differ by d. The bounds are cross-multiplied before rounding. -/
lemma site {a d D n : ℕ} (ha : 0 < a) (hd : d ∣ a) (haD : a ∣ D) (hD : 0 < D) :
    ∃ z : ℕ, d * z = D*n + a ∧ D/a*n+1 ∣ z ∧ n ≤ D/a*n+1 := by
  have hp : 0 < D/a := Nat.div_pos (Nat.le_of_dvd hD haD) ha
  refine ⟨a/d * (D/a*n+1), ?_, dvd_mul_left .., ?_⟩
  · rw [← mul_assoc, Nat.mul_div_cancel' hd, mul_add, mul_one, ← mul_assoc,
      Nat.mul_div_cancel' haD]
  · exact (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_succ _)

lemma locate {a d S z M X : ℕ} (hs : 0 < S)
    (ha : 10000*a < M) (hl : 389999*S ≤ 10000*d) (hu : 10000*d ≤ 1060001*S)
    (hn : 38997*(S*M) < 1000*X) (hx : 1000*X ≤ 38999*(S*M))
    (hz : d*z = X+a) : 389970*M < 1060001*z ∧ z < M := by
  have hm := Nat.le_mul_of_pos_left M hs
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := S)
    have h := Nat.mul_le_mul_right z hu
    rw [mul_assoc, hz] at h
    rw [mul_assoc 1060001] at h
    rw [mul_left_comm S 389970, mul_left_comm S 1060001]
    omega
  · by_contra! hmz
    have h := Nat.mul_le_mul hl hmz
    rw [mul_assoc, mul_assoc, hz] at h
    omega

lemma from_blocks {L D n S M B : ℕ} {f : Fin (145 * L) → ℕ → ℕ} {a : Fin (145 * L) → ℕ}
    (ha : ∀ i, 0 < a i) (hi : StrictMono a)
    (hd : ∀ i j, i < j → a j - a i ∣ a i)
    (haD : ∀ i, a i ∣ D) (hD : 0 < D) (hs : 0 < S)
    (edges : ∀ i j, i < j → 39 ≤ j.val / L - i.val / L → j.val / L - i.val / L ≤ 106 →
        389999 * S ≤ 10000 * (a j - a i) ∧ 10000 * (a j - a i) ≤ 1060001 * S)
    (hm : 10000 * D < M) (hf : B * (B * B.factorial) < M)
    (hform : ∀ i n, (f i n).Prime → f i n ∣ D / a i * n + 1 ∧ D*n ≤ B * f i n)
    (hlo : 38997 * (S*M) < 1000 * (D*n)) (hhi : 1000 * (D*n) ≤ 38999 * (S*M))
    (hits : ∃ i j : Fin (145*L), i < j ∧ (f i n).Prime ∧
        (f j n).Prime ∧ 39 ≤ j.val / L - i.val / L ∧ j.val / L - i.val / L ≤ 106) :
    ∃ z p q B : ℕ, 389970 * M < 1060001 * z ∧ z < M ∧
      p.Prime ∧ q.Prime ∧ p ∣ z ∧ q ∣ z+1 ∧
      M < B * p ∧ M < B * q ∧ B * (B * B.factorial) < M := by
  obtain ⟨i,j,hij,hpi,hpj,lo,up⟩ := hits
  let d := a j - a i
  have hlt := hi hij
  have hdpos : 0 < d := Nat.sub_pos_of_lt hlt
  have heq : a j = a i + d := by unfold d; omega
  have hda : d ∣ a i := hd i j hij
  have hdb : d ∣ a j := by rw [heq]; exact dvd_add hda (dvd_refl d)
  obtain ⟨z, hz, hp, _⟩ := site (n := n) (ha i) hda (haD i) hD
  obtain ⟨y, hy, hq, _⟩ := site (n := n) (ha j) hdb (haD j) hD
  have hyz : y = z+1 := Nat.eq_of_mul_eq_mul_left hdpos (by
    rw [hy, mul_add, hz, mul_one, heq, add_assoc])
  obtain ⟨hsl, hsu⟩ := edges i j hij lo up
  have hma := (Nat.mul_le_mul_left 10000 (Nat.le_of_dvd hD (haD i))).trans_lt hm
  obtain ⟨hwin, hzm⟩ := locate hs hma hsl hsu hlo hhi hz
  have hmn : M < D*n := by have := Nat.le_mul_of_pos_left M hs; omega
  obtain ⟨hpi',hmp⟩ := hform i n hpi
  obtain ⟨hpj',hmq⟩ := hform j n hpj
  exact ⟨z, f i n, f j n, B, hwin, hzm, hpi, hpj,
    hpi'.trans hp, hpj'.trans (hyz ▸ hq), hmn.trans_le hmp, hmn.trans_le hmq, hf⟩

lemma large_block (m : ℕ) (h : 20 ≤ m) : 1000000 ≤ 2 ^ m :=
  (by decide : 1000000 ≤ 2 ^ 20).trans (Nat.pow_le_pow_right (by decide) h)

/-- The output of the sieve is a statement about integers alone. Fix both
sites and both primes before choosing any interval or subset of multiples. -/
lemma large_pair (ht : H1) (hc : H2) (hp : H3) (L : ℕ) (he : L = 2 ^ 400000000000)
    (hl : 1000000 ≤ L) {M : ℕ}
    (hM : 2 ^ (2 ^ (4096 * (145 * L) ^ 10)) ≤ M) :
    ∃ z p q B : ℕ, 389970 * M < 1060001 * z ∧ z < M ∧
      p.Prime ∧ q.Prime ∧ p ∣ z ∧ q ∣ z+1 ∧
      M < B * p ∧ M < B * q ∧ B * (B * B.factorial) < M := by
  have sieve := hp L he
  clear he
  obtain ⟨a, S, hs, ha, hi, hd, hD, edges⟩ := ht L (by omega)
  have hX := hM.trans (Nat.le_mul_of_pos_left M hs)
  let D := univ.lcm a
  have hdvd (i) : a i ∣ D := dvd_lcm (mem_univ i)
  have hpos : 0 < D := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (ha i).ne')
  have hSD : S ≤ D := by
    let i : Fin (145*L) := ⟨0,by omega⟩
    let j : Fin (145*L) := ⟨39*L,by omega⟩
    have hj : j.val / L = 39 := Nat.mul_div_cancel _ (by omega : 0 < L)
    have hh : j.val / L - i.val / L = 39 := by simp [hj,i]
    have hu := (edges i j (by change 0 < 39*L; omega) hh.ge (by omega)).1
    have hl := Nat.le_of_dvd hpos (hdvd j)
    omega
  obtain ⟨B, f, hb, hdB, hf, hform, counts⟩ := sieve a ha hi hd hD (S*M) hX
  have hbM : B * (B * B.factorial) < M := by
    exact Nat.lt_of_mul_lt_mul_left (hf.trans_le (Nat.mul_le_mul_right M hSD))
  have hm : 10000 * D < M :=
    lt_of_le_of_lt (Nat.mul_le_mul hb (hdB.trans
      (Nat.le_mul_of_pos_right B (Nat.factorial_pos B)))) hbM
  obtain ⟨n, ⟨hlo,hhi⟩, hits⟩ := hc L (by omega) f D (S*M) counts
  exact from_blocks ha hi hd hdvd hpos hs edges hm hbM hform hlo hhi hits

lemma assemble (ht : H1) (hc : H2) (hp : H3) (L : ℕ) (he : L = 2 ^ 400000000000)
    (hl : 1000000 ≤ L) {A M : ℕ}
    (hA : 2 ≤ A) (hsum : 1 ≤ ∑ n ∈ Icc A M, 1 / (n : ℝ))
    (hM : 2 ^ (2 ^ (4096 * (145 * L) ^ 10)) ≤ M) :
    ∃ (P : Finset ℕ) (D : ℕ), (∀ n ∈ Finset.Icc 2 M, n ∣ D) ∧
      (∀ p ∈ P, Nat.Prime p ∧ p ∣ D ∧ ∀ n ∈ Finset.Icc 2 M, ¬ p ∣ n → p ∣ D / n) ∧
      ∀ W : ℕ → Finset ℕ,
        (∀ p ∈ P, W p ⊆ Finset.Icc A M ∧ (∀ n ∈ W p, p ∣ n) ∧
          p ∣ (∑ n ∈ W p, D / n)) →
        ∃ j p q : ℕ, A ≤ j ∧ j + 1 ≤ M ∧ p ∈ P ∧ q ∈ P ∧
          p ∣ j ∧ q ∣ j+1 ∧ j ∉ W p ∧ j+1 ∉ W q := by
  obtain ⟨z,p,q,B,hz,hzm,hp',hq,dp,dq,hmp,hmq,hb⟩ :=
    large_pair ht hc hp L he hl hM
  exact rows hA hsum hz hzm hp' hq dp dq hmp hmq hb

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos287_erdos_287_R1_H2_R3.H3 := by
  intro ht hc hp hmid A M hA hAM hB hsum
  by_cases hi : 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) ≤ M
  · exact assemble ht hc hp (2 ^ 400000000000) rfl
      (large_block 400000000000 (by decide)) hA hsum hi
  · exact hmid A M hA hAM hB (Nat.lt_of_not_ge hi) hsum

end OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1
