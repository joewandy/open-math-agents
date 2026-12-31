import G30Word
import Mathlib.Algebra.GCDMonoid.Finset

/-! A common word and its actual failed prime tests. The first two lemmas
adapt G21 candidate/Reduction.lean 114-201 to the inclusive cofactor cap. -/
namespace Gap287.G30
open Finset
set_option maxHeartbeats 3000000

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
    (hmax : ∀ n ∈ W, n < (D+1) * p) (hall : ∀ n ∈ W, n ∣ C)
    (hrow : ∀ n ∈ W, p ∣ n) (hsum : p ∣ ∑ n ∈ W, C / n) :
    ∀ n, n ∉ W := by
  have bounds (n : ℕ) (hn : n ∈ W) : n / p ∈ Icc 1 D := by
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hpos n hn) (hrow n hn)) hp.pos,
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr (hmax n hn))⟩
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

def den (M : ℕ) : ℕ := (Icc 2 M).lcm id

def failed (M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Icc 2 M).filter fun p => p.Prime ∧ ¬ p ∣ ∑ n ∈ S, den M / n

theorem paysFailed {A M : ℕ} {S : Finset ℕ} {U : ℝ}
    (hm : (M:ℝ) ≤ U) (ha : 2 ≤ A) (sub : S ⊆ Icc A M) :
    Pays U S (failed M S) := by
  intro p n hn h
  obtain ⟨hp,hd,k,hr,hk⟩ := h
  have upper : M < (k+1)*p := by
    rw [mul_comm]
    exact_mod_cast hm.trans_lt hr
  have sub' (m : ℕ) (hx : m ∈ S) : m ∈ Icc 2 M :=
    mem_Icc.mpr ⟨ha.trans (mem_Icc.mp (sub hx)).1,(mem_Icc.mp (sub hx)).2⟩
  have hn' := mem_Icc.mp (sub' n hn)
  have hle := (Nat.le_of_dvd (by omega : 0 < n) hd).trans hn'.2
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hle⟩,hp,?_⟩
  intro good
  have kp : k+1 ≤ p := (Nat.le_mul_of_pos_right k (Nat.factorial_pos k)).trans_lt hk
  obtain ⟨hpc,hfree⟩ := one_layer hp hle (upper.trans_le (Nat.mul_le_mul_right p kp))
  have clearall (m : ℕ) (hx : m ∈ S) : m ∣ den M := dvd_lcm (f := id) (sub' m hx)
  let W := S.filter fun m => p ∣ m
  have sum' : p ∣ ∑ m ∈ W, den M / m := by
    have other : p ∣ ∑ m ∈ S.filter (fun m => ¬ p ∣ m), den M / m := by
      refine dvd_sum fun m hx => ?_
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      apply (hp.coprime_iff_not_dvd.mpr h₂).dvd_of_dvd_mul_left
      rw [Nat.mul_div_cancel' (clearall m h₁)]
      exact hpc
    rw [← sum_filter_add_sum_filter_not S (fun m => p ∣ m)] at good
    exact (Nat.dvd_add_iff_left other).mpr good
  have out := empty_row (C := den M) (W := W) hp hfree hk (by
    intro m hx
    have := (mem_Icc.mp (sub' m (mem_filter.mp hx).1)).1
    omega) (fun m hx => (mem_Icc.mp (sub' m (mem_filter.mp hx).1)).2.trans_lt upper)
    (fun m hx => clearall m (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2) sum'
  exact out n (mem_filter.mpr ⟨hn,hd⟩)

theorem rowCost {U : ℝ} {Q A M i : ℕ} {Z S : Finset ℕ}
    (hu : 0 < U) (hc : Cell U i M) (many : Many U Q Z) (near : Near U i Z)
    (ha : 2 ≤ A) (sub : S ⊆ Icc A M) (full : 1 ≤ mass (Icc A M)) :
    Q ≤ (misses A M S).card + (failed M S).card :=
  charge hu hc many near full (paysFailed hc.1 ha sub)

theorem atMost45Rows {U D : ℝ} {Q : ℕ} {s : Finset ℕ}
    (hu : 0 < U) (hs : Supply U D (Many U Q)) (hw : ∀ i ∈ s, r^i ≤ r*D)
    (few : ∀ i ∈ s, ∃ A M : ℕ, ∃ S : Finset ℕ, Cell U i M ∧ 2 ≤ A ∧
      S ⊆ Icc A M ∧ 1 ≤ mass (Icc A M) ∧
      (misses A M S).card + (failed M S).card < Q) : s.card ≤ 45 := by
  apply spacing hs hw
  intro i hi
  obtain ⟨A,M,S,hc,ha,sub,full,low⟩ := few i hi
  rintro ⟨Z,many,near⟩
  exact low.not_ge (rowCost hu hc many near ha sub full)

#print axioms paysFailed
#print axioms rowCost
#print axioms atMost45Rows
end Gap287.G30
