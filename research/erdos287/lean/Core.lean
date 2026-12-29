import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3_H3_R1

/-!
The exact arithmetic of the independent choices in the first G21 reduction.
One common selection suffices in both directions when one tests the largest
power of each prime. The starting and ending sites are free.
-/

namespace Gap287.G22
open Finset
open scoped Classical

def clear (B : ℕ) : ℕ := (Icc 2 B).lcm id
def bases (B : ℕ) := (Icc 2 B).filter Nat.Prime
def peak (B p : ℕ) : ℕ := p ^ Nat.log p B
def bill (D : ℕ) (S : Finset ℕ) := ∑ n ∈ S, D / n

/-- The word meets every adjacent pair on this interval. -/
def Covers (A B : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Icc A B ∧ ∀ j, A ≤ j → j + 1 ≤ B → j ∈ S ∨ j+1 ∈ S

/-- There are no further sum or endpoint constraints. -/
def Word (A B : ℕ) : Prop :=
  ∃ S, Covers A B S ∧ ∀ p ∈ bases B, p ∣ bill (clear B) S

/-- The local conclusion, with precisely the quantifiers of H4. -/
def Conflict (A B : ℕ) : Prop :=
  ∃ (P : Finset ℕ) (D : ℕ), (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
    (∀ p ∈ P, Nat.Prime p ∧ p ∣ D ∧ ∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
    ∀ W : ℕ → Finset ℕ,
      (∀ p ∈ P, W p ⊆ Finset.Icc A B ∧ (∀ n ∈ W p, p ∣ n) ∧
        p ∣ (∑ n ∈ W p, D / n)) →
      ∃ j p q : ℕ, A ≤ j ∧ j + 1 ≤ B ∧ p ∈ P ∧ q ∈ P ∧
        p ∣ j ∧ q ∣ j+1 ∧ j ∉ W p ∧ j+1 ∉ W q

variable {A B p q n D : ℕ} {S T : Finset ℕ}

theorem mem_bases : p ∈ bases B ↔ p.Prime ∧ p ≤ B := by
  simp only [bases, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩⟩

theorem clears (hn : n ∈ Icc 2 B) : n ∣ clear B := dvd_lcm (f := id) hn

theorem clear_pos (B : ℕ) : 0 < clear B := by
  refine Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr ?_)
  intro n hn
  have := (mem_Icc.mp hn).1
  exact (show n ≠ 0 by omega)

theorem peak_facts (h : p ∈ bases B) :
    p ∣ peak B p ∧ peak B p ∈ Icc 2 B ∧ B < peak B p * p := by
  obtain ⟨hp,hb⟩ := mem_bases.mp h
  have ha : 0 < Nat.log p B := Nat.log_pos hp.one_lt hb
  have hpow : p ∣ peak B p := dvd_pow_self p ha.ne'
  have hpos : 0 < peak B p := pow_pos hp.pos _
  refine ⟨hpow,mem_Icc.mpr ⟨hp.two_le.trans (Nat.le_of_dvd hpos hpow),
    Nat.pow_log_le_self p (hp.pos.trans_le hb).ne'⟩,?_⟩
  simpa only [peak, pow_succ] using Nat.lt_pow_succ_log_self hp.one_lt B

private theorem force_power {r : ℕ} (hp : p.Prime) (ha : p ^ r ∣ clear B)
    (hn : n ∈ Icc 2 B) (h : ¬p ∣ clear B / n) : p ^ r ∣ n := by
  apply ((hp.coprime_iff_not_dvd.mpr h).pow_left r).dvd_of_dvd_mul_right
  rwa [Nat.mul_div_cancel' (clears hn)]

theorem peak_unit (h : p ∈ bases B) : ¬p ∣ clear B / peak B p := by
  obtain ⟨hp,hb⟩ := mem_bases.mp h
  obtain ⟨_,hin,hout⟩ := peak_facts h
  intro bad
  have hbig : p ^ (Nat.log p B + 1) ∣ clear B := by
    rw [pow_succ]
    exact (Nat.dvd_div_iff_mul_dvd (clears hin)).mp bad
  have all : clear B ∣ clear B / p := by
    apply Finset.lcm_dvd
    intro n hn
    have hdiv : p ∣ clear B / n := by
      by_contra hc
      have hl := Nat.le_of_dvd (by have := (mem_Icc.mp hn).1; omega : 0 < n)
        (force_power hp hbig hn hc)
      rw [pow_succ] at hl
      exact hout.not_ge (hl.trans (mem_Icc.mp hn).2)
    change n ∣ clear B / p
    rw [Nat.dvd_div_iff_mul_dvd (clears (mem_filter.mp h).1),mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd (clears hn)).mp hdiv
  have dpos := Nat.div_pos (Nat.le_of_dvd (clear_pos B) (clears (mem_filter.mp h).1)) hp.pos
  exact (Nat.div_lt_self (clear_pos B) hp.one_lt).not_ge (Nat.le_of_dvd dpos all)

theorem active_iff (hp : p ∈ bases B) (hn : n ∈ Icc 2 B) :
    ¬p ∣ clear B / n ↔ peak B p ∣ n := by
  have hd := clears (peak_facts hp).2.1
  refine ⟨force_power (mem_bases.mp hp).1 hd hn, fun h bad => peak_unit hp ?_⟩
  rw [Nat.dvd_div_iff_mul_dvd hd]
  exact (Nat.mul_dvd_mul_right h p).trans ((Nat.dvd_div_iff_mul_dvd (clears hn)).mp bad)

theorem unique_owner (hp : p ∈ bases B) (hq : q ∈ bases B) (hn : n ∈ Icc 2 B)
    (a : peak B p ∣ n) (b : peak B q ∣ n) : p = q := by
  by_contra hne
  have cop : Nat.Coprime (peak B p) (peak B q) := Nat.coprime_pow_primes _ _
    (mem_bases.mp hp).1 (mem_bases.mp hq).1 hne
  have hl := (Nat.le_of_dvd (by have := (mem_Icc.mp hn).1; omega : 0 < n)
    (cop.mul_dvd_of_dvd_of_dvd a b)).trans (mem_Icc.mp hn).2
  obtain ⟨ap,ip,op⟩ := peak_facts hp
  obtain ⟨aq,iq,oq⟩ := peak_facts hq
  have pp := Nat.le_of_dvd (by have := (mem_Icc.mp ip).1; omega : 0 < peak B p) ap
  have pq := Nat.le_of_dvd (by have := (mem_Icc.mp iq).1; omega : 0 < peak B q) aq
  rcases le_total p q with l | l
  · exact op.not_ge ((Nat.mul_le_mul_left _ (l.trans pq)).trans hl)
  · rw [mul_comm] at hl
    exact oq.not_ge ((Nat.mul_le_mul_left _ (l.trans pp)).trans hl)

/-- Discard any multiples on which the congruence is silent. -/
theorem restrict_bill (f : ℕ → Prop) [DecidablePred f]
    (h : ∀ n ∈ S, ¬ f n → p ∣ D / n) :
    p ∣ bill D (S.filter f) ↔ p ∣ bill D S := by
  unfold bill
  rw [← sum_filter_add_sum_filter_not S f (fun n => D / n)]
  have hd : p ∣ ∑ n ∈ S.filter (fun n => ¬f n), D / n := by
    apply dvd_sum
    exact fun n hn => h n (mem_filter.mp hn).1 (mem_filter.mp hn).2
  exact Nat.dvd_add_iff_left hd

theorem sub_span (hA : 2 ≤ A) (hs : S ⊆ Icc A B) : S ⊆ Icc 2 B := by
  intro n hn
  obtain ⟨a,b⟩ := mem_Icc.mp (hs hn)
  exact mem_Icc.mpr ⟨hA.trans a,b⟩

theorem scaled (hs : S ⊆ Icc 2 B) (hD : ∀ n ∈ Icc 2 B, n ∣ D)
    (h : p ∣ bill (clear B) S) : p ∣ bill D S := by
  have hd : clear B ∣ D := lcm_dvd hD
  obtain ⟨k,rfl⟩ := hd
  have he : bill (clear B * k) S = bill (clear B) S * k := by
    unfold bill
    rw [sum_mul]
    refine sum_congr rfl fun n hn => ?_
    apply Eq.symm
    apply Nat.eq_div_of_mul_eq_left (by have := (mem_Icc.mp (hs hn)).1; omega)
    rw [mul_right_comm,Nat.div_mul_cancel (clears (hs hn))]
  rw [he]
  exact dvd_mul_of_dvd_left h _

theorem word_avoids (hA : 2 ≤ A) (hc : Word A B) : ¬Conflict A B := by
  rintro ⟨P,D,hD,hP,hW⟩
  obtain ⟨S,⟨hs,hit⟩,hp⟩ := hc
  let W (p : ℕ) := S.filter (fun n => p ∣ n)
  have sub := sub_span hA hs
  have valid (p : ℕ) (h : p ∈ P) :
      W p ⊆ Icc A B ∧ (∀ n ∈ W p, p ∣ n) ∧ p ∣ (∑ n ∈ W p, D / n) := by
    refine ⟨fun _ hn => hs (mem_filter.mp hn).1,fun _ hn => (mem_filter.mp hn).2,?_⟩
    by_cases hb : p ≤ B
    · apply (restrict_bill (S := S) (D := D) (p := p) (fun n => p ∣ n)
        (fun n hn => (hP p h).2.2 n (sub hn))).mpr
      exact scaled sub hD (hp p (mem_bases.mpr ⟨(hP p h).1,hb⟩))
    · have emp : W p = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨a,b⟩ := mem_filter.mp hn
        obtain ⟨lo,hi⟩ := mem_Icc.mp (sub a)
        exact hb ((Nat.le_of_dvd (by omega : 0 < n) b).trans hi)
      rw [emp,sum_empty]
      exact dvd_zero _
  obtain ⟨j,p,q,hj,hj',_,_,dp,dq,np,nq⟩ := hW W valid
  rcases hit j hj hj' with ha | hb
  · exact np (mem_filter.mpr ⟨ha,dp⟩)
  · exact nq (mem_filter.mpr ⟨hb,dq⟩)

/-- When there is no single covering word, take all primes and the
smallest possible common denominator. -/
theorem canonical (hA : 2 ≤ A) (hc : ¬Word A B) : Conflict A B := by
  have field (p : ℕ) (hp : p ∈ bases B) (n : ℕ) (hn : n ∈ Icc 2 B)
      (h : ¬p ∣ n) : p ∣ clear B / n := by
    by_contra bad
    exact h ((peak_facts hp).1.trans ((active_iff hp hn).mp bad))
  refine ⟨bases B,clear B,fun _ hn => clears hn,fun p hp =>
    ⟨(mem_bases.mp hp).1,clears (mem_filter.mp hp).1,field p hp⟩,?_⟩
  intro W hW
  let ok (n : ℕ) := ∀ p ∈ bases B, peak B p ∣ n → n ∈ W p
  let S := (Icc A B).filter ok
  have sub : S ⊆ Icc A B := filter_subset _ _
  have bills (p : ℕ) (hp : p ∈ bases B) : p ∣ bill (clear B) S := by
    have drop (T : Finset ℕ) (ht : T ⊆ Icc A B) :
        p ∣ bill (clear B) (T.filter (fun n => peak B p ∣ n)) ↔ p ∣ bill (clear B) T :=
      restrict_bill _ (fun n hn bad => by
        by_contra h
        exact bad ((active_iff hp (sub_span hA ht hn)).mp h))
    have he : S.filter (fun n => peak B p ∣ n) = (W p).filter (fun n => peak B p ∣ n) := by
      ext n
      constructor
      · intro h
        obtain ⟨hs,hd⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨(mem_filter.mp hs).2 p hp hd,hd⟩
      · intro h
        obtain ⟨hw,hd⟩ := mem_filter.mp h
        have hn := (hW p hp).1 hw
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hn,?_⟩,hd⟩
        intro q hq hqd
        have := unique_owner hp hq (sub_span hA (hW p hp).1 hw) hd hqd
        exact this ▸ hw
    rw [← drop S sub,he,drop (W p) (hW p hp).1]
    exact (hW p hp).2.2
  have missing (n : ℕ) (hi : n ∈ Icc A B) (hne : n ∉ S) :
      ∃ p ∈ bases B, p ∣ n ∧ n ∉ W p := by
    have bad : ¬ok n := fun yes => hne (mem_filter.mpr ⟨hi,yes⟩)
    unfold ok at bad
    push Not at bad
    obtain ⟨p,hp,hd,hn⟩ := bad
    exact ⟨p,hp,(peak_facts hp).1.trans hd,hn⟩
  by_contra miss
  apply hc
  refine ⟨S,⟨sub,?_⟩,bills⟩
  intro j hj hj'
  by_contra! h
  obtain ⟨p,hp,dp,np⟩ := missing j (mem_Icc.mpr ⟨hj,by omega⟩) h.1
  obtain ⟨q,hq,dq,nq⟩ := missing (j+1) (mem_Icc.mpr ⟨by omega,hj'⟩) h.2
  exact miss ⟨j,p,q,hj,hj',hp,hq,dp,dq,np,nq⟩

theorem canonical_iff (hA : 2 ≤ A) : Conflict A B ↔ ¬ Word A B :=
  ⟨fun h w => word_avoids hA w h, canonical hA⟩

/-- No assertion that these words are impossible is used here. -/
theorem middle_iff : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1.H4 ↔
    ∀ A B : ℕ, 2 ≤ A → A ≤ B → 1116544 * 2 ^ 13475 < 1000000 * B →
      B < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) →
      1 ≤ (∑ n ∈ Icc A B, 1 / (n : ℝ)) → ¬ Word A B := by
  constructor
  · exact fun h A B ha hb hl hu hs => (canonical_iff ha).mp (h A B ha hb hl hu hs)
  · exact fun h A B ha hb hl hu hs => (canonical_iff ha).mpr (h A B ha hb hl hu hs)

end Gap287.G22
