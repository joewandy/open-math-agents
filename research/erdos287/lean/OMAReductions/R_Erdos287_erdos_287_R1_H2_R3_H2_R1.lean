import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3

-- Reduction Erdos287.erdos_287.R1.H2.R3.H2.R1
-- Credit: @joewandy
/-!
The input ranges follow @sloan111's certificate for Erdős 287, revision
840f9ed3b14f0e3a24888ba1f75d9031333ef1a6 in sloan111/open-math-agents,
research/erdos287/nine-hours. The first two use Xuyang Peng's Lemma 2.1
(hexagon 2612.00039v1). The last pair can instead use a residue test on
the cofactor sums. The implication here uses no external computation.
-/

namespace OMA.R_Erdos287_erdos_287_R1_H2_R3_H2_R1

open Finset

/-- Small maxima and a prefix of the prime-pair chain. -/
def H1 : Prop :=
  ∀ B : ℕ, 38 ≤ B → B ≤ 2 ^ 2202 - 1 →
    ∃ x : ℕ, x + 1 ≤ B ∧ 10 * B ≤ 27 * x ∧
      ∀ y : ℕ, (y = x ∨ y = x + 1) →
        ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ y ∧ B < p * (K + 1) ∧
          0 < D ∧ (∀ j ∈ Finset.Icc 1 K, j ∣ D) ∧
          (∑ j ∈ Finset.Icc 1 K, D / j) < p

/-- Further pairs through the last complete dyadic interval. -/
def H2 : Prop :=
  ∀ B : ℕ, 2 ^ 2202 - 1 < B → B < 2 ^ 13475 →
    ∃ x : ℕ, x + 1 ≤ B ∧ 10 * B ≤ 27 * x ∧
      ∀ y : ℕ, (y = x ∨ y = x + 1) →
        ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ y ∧ B < p * (K + 1) ∧
          0 < D ∧ (∀ j ∈ Finset.Icc 1 K, j ∣ D) ∧
          (∑ j ∈ Finset.Icc 1 K, D / j) < p

/-- One pair for the entire final extension. To check a cofactor sum D/j,
project to a set P of primes above K/2. The certificate uses 38 per side.
Each w(r) encodes the residue (D/r)/p at r and zero at the other primes. -/
def H3 : Prop :=
  let U : ℕ := 1116544 * 2 ^ 13475 / 1000000
  ∃ x : ℕ, x + 1 ≤ 2 ^ 13475 ∧ 1000000 * U ≤ 2718281 * x ∧
    ∀ y : ℕ, (y = x ∨ y = x + 1) →
      ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ y ∧ U < p * (K + 1) ∧
        0 < D ∧ (∀ j ∈ Finset.Icc 1 K, j ∣ D) ∧
        ∃ (P : Finset ℕ) (w : ℕ → ℕ),
          (∀ r ∈ P, r.Prime ∧ r ≤ K ∧ K < 2*r ∧ r ≠ p ∧
            p * w r % r = D / r % r ∧ (∀ t ∈ P, t ≠ r → r ∣ w t)) ∧
          let R := ∏ r ∈ P, r
          let cap := (∑ j ∈ Finset.Icc 1 K, D / j) / p
          cap < R ∧ ∀ S : Finset ℕ, S ⊆ P →
            (∑ r ∈ S, w r) % R = 0 ∨ cap < (∑ r ∈ S, w r) % R

/-- A multiplier clearing the prime-free denominators without introducing p. -/
lemma clear_rest (T : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ∃ C : ℕ, ¬ p ∣ C ∧ ∀ n ∈ T, ¬ p ∣ n → n ∣ C := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, hp.not_dvd_one, by simp⟩
  | @insert a T _ ih =>
    obtain ⟨C, hc, hcov⟩ := ih
    by_cases ha : p ∣ a
    · refine ⟨C, hc, ?_⟩
      intro n hn hpn
      rcases mem_insert.mp hn with rfl | hm
      · exact (hpn ha).elim
      · exact hcov n hm hpn
    · refine ⟨a * C, fun h => (hp.dvd_mul.mp h).elim ha hc, ?_⟩
      intro n hn hpn
      rcases mem_insert.mp hn with rfl | hm
      · exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (hcov n hm hpn) _

/-- The p-multiples in any legal selection would give a cofactor subset
with sum zero mod p. Enlarge pD by C so all other denominators divide it. -/
lemma scale {B y p K D : ℕ} (hp : p.Prime) (hd : p ∣ y) (hb : B < p * (K + 1))
    (hc : ∀ j ∈ Icc 1 K, j ∣ D)
    (hne : ∀ J : Finset ℕ, J ⊆ Icc 1 K → J.Nonempty → ¬ p ∣ ∑ j ∈ J, D / j) :
    ∃ p F : ℕ, p.Prime ∧ p ∣ y ∧ p ∣ F ∧
      (∀ n ∈ Icc 2 B, n ∣ F) ∧
      (∀ n ∈ Icc 2 B, ¬ p ∣ n → p ∣ F / n) ∧
      ∀ W : Finset ℕ, W ⊆ Icc 2 B → (∀ n ∈ W, p ∣ n) →
        y ∈ W → ¬ p ∣ (∑ n ∈ W, F / n) := by
  obtain ⟨C, hC, hrest⟩ := clear_rest (Icc 2 B) hp
  have bounds {n : ℕ} (hn : n ∈ Icc 2 B) (hdn : p ∣ n) : n / p ∈ Icc 1 K := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    have hj : n / p < K+1 :=
      (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm]; exact hu.trans_lt hb)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hp.pos, by omega⟩
  refine ⟨p, p * (C * D), hp, hd, dvd_mul_right _ _, ?_, ?_, ?_⟩
  · intro n hn
    by_cases hdn : p ∣ n
    · have h := Nat.mul_dvd_mul_left p (dvd_mul_of_dvd_right (hc _ (bounds hn hdn)) C)
      rwa [Nat.mul_div_cancel' hdn] at h
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hrest n hn hdn) _) _
  · intro n hn hdn
    rw [Nat.mul_div_assoc p (dvd_mul_of_dvd_left (hrest n hn hdn) D)]
    exact dvd_mul_right _ _
  · intro W hw hmul hy
    let J := W.image (fun n => n / p)
    have hj : J ⊆ Icc 1 K := by
      intro j h
      obtain ⟨n, hn, rfl⟩ := mem_image.mp h
      exact bounds (hw hn) (hmul n hn)
    have hjpos : J.Nonempty := ⟨y / p, mem_image_of_mem _ hy⟩
    have hinj : Set.InjOn (fun n => n / p) ↑W := by
      intro a ha b hb' hab
      change a / p = b / p at hab
      rw [← Nat.div_mul_cancel (hmul a ha), ← Nat.div_mul_cancel (hmul b hb'), hab]
    have eq : (∑ n ∈ W, p * (C * D) / n) = C * ∑ j ∈ J, D / j := by
      dsimp only [J]
      rw [sum_image hinj, Finset.mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have hdn := hmul n hn
      rw [← Nat.mul_div_assoc C (hc _ (bounds (hw hn) hdn))]
      exact (congrArg (fun m => p * (C * D) / m) (Nat.mul_div_cancel' hdn).symm).trans
        (Nat.mul_div_mul_left _ _ hp.pos)
    rw [eq]
    exact fun h => hne J hj hjpos ((hp.dvd_mul.mp h).resolve_left hC)

/-- Peng's stronger size criterion is sufficient for every subset. -/
lemma no_subset {p K D : ℕ} (hD : 0 < D) (hc : ∀ j ∈ Icc 1 K, j ∣ D)
    (hs : (∑ j ∈ Icc 1 K, D / j) < p) :
    ∀ J : Finset ℕ, J ⊆ Icc 1 K → J.Nonempty → ¬ p ∣ ∑ j ∈ J, D / j := by
  intro J hj hne hd
  have hpos : 0 < ∑ j ∈ J, D / j :=
    sum_pos (fun j h => Nat.div_pos (Nat.le_of_dvd hD (hc j (hj h)))
      (mem_Icc.mp (hj h)).1) hne
  exact hs.not_ge ((Nat.le_of_dvd hpos hd).trans (sum_le_sum_of_subset hj))

/-- Combine congruences for distinct prime moduli. -/
lemma combine (P : Finset ℕ) {a b : ℕ} (hp : ∀ r ∈ P, Nat.Prime r)
    (h : ∀ r ∈ P, a ≡ b [MOD r]) : a ≡ b [MOD ∏ r ∈ P, r] := by
  induction P using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert r P hr ih =>
    have pr := hp r (mem_insert_self ..)
    have rest (t : ℕ) (ht : t ∈ P) := hp t (mem_insert_of_mem ht)
    have cp : r.Coprime (∏ t ∈ P, t) := Nat.coprime_prod_right_iff.mpr fun t ht =>
      (Nat.coprime_primes pr (rest t ht)).mpr (by rintro rfl; exact hr ht)
    rw [prod_insert hr]
    exact (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
      ⟨h r (mem_insert_self ..), ih rest (fun t ht => h t (mem_insert_of_mem ht))⟩

/-- A zero residue for a nonempty cofactor subset would give a positive
quotient v at most cap. At each projected prime r all terms other than D/r
vanish. Thus v is the lift of the selected projection weights and violates
the certified lower bound on their positive residues. -/
lemma projection {p K D : ℕ} {P : Finset ℕ} {w : ℕ → ℕ} (hp : p.Prime) (hD : 0 < D)
    (hc : ∀ j ∈ Icc 1 K, j ∣ D)
    (hs : ∀ r ∈ P, r.Prime ∧ r ≤ K ∧ K < 2*r ∧ r ≠ p ∧
      p * w r % r = D / r % r ∧ (∀ t ∈ P, t ≠ r → r ∣ w t))
    (hlarge : (∑ j ∈ Icc 1 K, D / j) / p < ∏ r ∈ P, r)
    (hres : ∀ S : Finset ℕ, S ⊆ P →
      (∑ r ∈ S, w r) % (∏ r ∈ P, r) = 0 ∨
      (∑ j ∈ Icc 1 K, D / j) / p < (∑ r ∈ S, w r) % (∏ r ∈ P, r)) :
    ∀ J : Finset ℕ, J ⊆ Icc 1 K → J.Nonempty → ¬ p ∣ ∑ j ∈ J, D / j := by
  intro J hJ hne hd
  obtain ⟨v, hv⟩ := hd
  have hpos : 0 < ∑ j ∈ J, D / j :=
    sum_pos (fun j h => Nat.div_pos (Nat.le_of_dvd hD (hc j (hJ h)))
      (mem_Icc.mp (hJ h)).1) hne
  have hvpos : v ≠ 0 := by rintro rfl; simp [hv] at hpos
  have hvle : v ≤ (∑ j ∈ Icc 1 K, D / j) / p := by
    rw [Nat.le_div_iff_mul_le hp.pos, mul_comm, ← hv]
    exact sum_le_sum_of_subset hJ
  have heq : v ≡ (∑ r ∈ J ∩ P, w r) [MOD ∏ r ∈ P, r] := by
    refine combine P (fun r hr => (hs r hr).1) ?_
    intro r hr
    obtain ⟨pr, hrle, hrgt, hnep, hw, hoff⟩ := hs r hr
    have hrest (j : ℕ) (hj : j ∈ J) (hne : j ≠ r) : D / j ≡ 0 [MOD r] := by
      obtain ⟨hl, hu⟩ := mem_Icc.mp (hJ hj)
      have hnd : ¬ r ∣ j := by
        rintro ⟨k, hk⟩
        have h2 : 2 ≤ k := by
          by_contra! h
          interval_cases k <;> simp only [mul_zero, mul_one] at hk <;> omega
        have hm := Nat.mul_le_mul_right r h2
        rw [mul_comm k] at hm
        omega
      have hdiv : r ∣ D / j * j := by
        rw [Nat.div_mul_cancel (hc j (hJ hj))]
        exact hc r (mem_Icc.mpr ⟨pr.pos, hrle⟩)
      exact Nat.modEq_zero_iff_dvd.mpr ((pr.dvd_mul.mp hdiv).resolve_right hnd)
    have ht (t : ℕ) (ht : t ∈ J ∩ P) (hne : t ≠ r) : p * w t ≡ 0 [MOD r] :=
      Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_right (hoff t (mem_inter.mp ht).2 hne) p)
    apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_primes pr hp).mpr hnep)
    rw [← hv, Finset.mul_sum]
    refine (Nat.sum_modEq_ite hrest).trans (Nat.ModEq.trans ?_ (Nat.sum_modEq_ite ht).symm)
    simp only [mem_inter, hr, and_true]
    split
    · exact hw.symm
    · exact Nat.ModEq.refl _
  change v % (∏ r ∈ P, r) = _ at heq
  rw [Nat.mod_eq_of_lt (hvle.trans_lt hlarge)] at heq
  rcases hres (J ∩ P) (inter_subset_right) with h0 | hgt
  · exact hvpos (heq.trans h0)
  · exact (hvle.trans_lt hgt).ne heq

open Real in
lemma harmonic {z M : ℕ} (hz : 0 < z) (hm : z ≤ M)
    (hu : 1000000 * M ≤ 2718281 * z) :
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
  have hu' : 1000000 * (M : ℝ) ≤ 2718281 * z := by exact_mod_cast hu
  rw [← log_div hm'.ne' hz'.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hz']
  linarith [mul_lt_mul_of_pos_right exp_one_gt_d9 hz']

theorem main : H1 → H2 → H3 → OMA.R_Erdos287_erdos_287_R1_H2_R3.H2 := by
  intro h₁ h₂ h₃ B hlo htop
  by_cases hlt : B < 2 ^ 13475
  · have pair : ∃ x : ℕ, x + 1 ≤ B ∧ 10 * B ≤ 27 * x ∧
        ∀ y : ℕ, (y = x ∨ y = x + 1) →
          ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ y ∧ B < p * (K + 1) ∧
            0 < D ∧ (∀ j ∈ Icc 1 K, j ∣ D) ∧
            (∑ j ∈ Icc 1 K, D / j) < p := by
      rcases le_or_gt B (2 ^ 2202 - 1) with h | h
      · exact h₁ B hlo h
      · exact h₂ B h hlt
    obtain ⟨x, hx, hxb, hrow⟩ := pair
    refine ⟨x, hx, harmonic (by omega) (by omega) (by omega), ?_⟩
    intro y hy
    obtain ⟨p, K, D, hp, hd, hb, hD, hc, hs⟩ := hrow y hy
    exact scale hp hd hb hc (no_subset hD hc hs)
  · let U : ℕ := 1116544 * 2 ^ 13475 / 1000000
    have hb : B ≤ U := (Nat.le_div_iff_mul_le (by decide : 0 < 1000000)).mpr
      (by rw [mul_comm]; exact htop)
    obtain ⟨x, hx, hxu, hrow⟩ := h₃
    have hxB := hx.trans (le_of_not_gt hlt)
    have hx' : 1000000 * B ≤ 2718281 * x := (Nat.mul_le_mul_left _ hb).trans hxu
    refine ⟨x, hxB, harmonic (by omega) (by omega) hx', ?_⟩
    intro y hy
    obtain ⟨p, K, D, hp, hd, hu, hD, hc, P, w, hs, hlarge, hres⟩ := hrow y hy
    exact scale hp hd (hb.trans_lt hu) hc (projection hp hD hc hs hlarge hres)

end OMA.R_Erdos287_erdos_287_R1_H2_R3_H2_R1

