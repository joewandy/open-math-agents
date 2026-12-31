import G38Primes

/-!
The modular calculation follows lean/Exclusion.lean. We use an arbitrary
positive denominator, even when a lower power of the row prime divides it.
-/
namespace Gap287.G38
open Finset

private def Vanishes (p : ℕ) (x : ℝ) : Prop :=
  ∃ b a : ℕ, ¬p ∣ b ∧ b * x = ((p * a : ℕ) : ℝ)

private lemma vanish_add {p : ℕ} (hp : p.Prime) {x y : ℝ}
    (hx : Vanishes p x) (hy : Vanishes p y) : Vanishes p (x + y) := by
  obtain ⟨b,a,hb,h⟩ := hx
  obtain ⟨d,c,hd,g⟩ := hy
  refine ⟨b*d, a*d + c*b, fun h' => (hp.dvd_mul.mp h').elim hb hd, ?_⟩
  push_cast at *
  linear_combination (d:ℝ) * h + (b:ℝ) * g

private lemma vanish_sum {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ n ∈ s, Vanishes p (f n)) : Vanishes p (∑ n ∈ s, f n) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,hp.not_dvd_one,by simp⟩
  | @insert n s hn ih =>
    rw [sum_insert hn]
    exact vanish_add hp (h n (mem_insert_self ..)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

private lemma vanish_term {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (e D : ℕ)
    (hd : ¬p^e ∣ n) : Vanishes p ((p:ℝ)^e * D * (1 / n)) := by
  induction e generalizing n with
  | zero => simp at hd
  | succ e ih =>
    by_cases h : p ∣ n
    · obtain ⟨m,rfl⟩ := h
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.pos] at hd
      convert ih hm hd using 1
      have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
      push_cast
      field_simp
      ring
    · refine ⟨n,p^e*D,h,?_⟩
      push_cast
      rw [pow_succ]
      field_simp

/-- The common denominator can be chosen after the cofactors are known.
Taking a larger common multiple also works. -/
theorem rowRational {s : Finset ℕ} {num den : ℕ}
    (hs : (den:ℝ) * mass s = num) (hden : 0 < den) (hpos : ∀ n ∈ s, 0 < n)
    {p e D : ℕ} (hp : p.Prime) (primePart : ¬p^e ∣ den)
    (hD : ∀ n ∈ s, p^e ∣ n → n / p^e ∣ D) :
    p ∣ ∑ n ∈ s.filter (fun n => p^e ∣ n), D / (n / p^e) := by
  let d := p^e
  let A := s.filter (fun n => d ∣ n)
  let T := ∑ n ∈ A, D / (n / d)
  have link (n : ℕ) (hn : n ∈ A) : D / (n/d) * n = d * D := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    have hdiv : n / d ∣ D := hD n h₁ h₂
    calc
      _ = D / (n/d) * ((n/d) * d) :=
        congrArg (D / (n/d) * ·) (Nat.div_mul_cancel (mem_filter.mp hn).2).symm
      _ = d * D := by rw [← mul_assoc, Nat.div_mul_cancel hdiv, mul_comm]
  let f (n : ℕ) : ℝ := (p:ℝ)^e * D * (1 / n)
  have eqT : ∑ n ∈ A, f n = T := by
    simp only [T, Nat.cast_sum]
    refine sum_congr rfl fun n hn => ?_
    have h : (0:ℝ) < n := by exact_mod_cast hpos n (mem_filter.mp hn).1
    dsimp [f]
    rw [← mul_div_assoc, mul_one, div_eq_iff h.ne', eq_comm]
    exact_mod_cast link n hn

  have total : Vanishes p (∑ n ∈ s, f n) := by
    have totalEq : ∑ n ∈ s, f n = (p:ℝ)^e * ↑(D*num) * (1 / den) := by
      simp only [f, ← mul_sum, Nat.cast_mul]
      unfold mass at hs
      rw [← hs]
      field_simp
    rw [totalEq]
    exact vanish_term hp hden e _ primePart
  have rem := vanish_sum (f := f) (s := s.filter (fun n => ¬ d ∣ n)) hp
    (fun n hn => vanish_term hp (hpos n (mem_filter.mp hn).1) e D (mem_filter.mp hn).2)
  obtain ⟨b,a,hb,h⟩ := rem
  obtain ⟨c,v,hc,j⟩ := total
  have split := sum_filter_add_sum_filter_not s (fun n => d ∣ n) f
  rw [eqT] at split
  have hrel : b*c*T+c*(p*a)=b*(p*v) := by
    have ht : (b:ℝ)*c*T+c*↑(p*a : ℕ)=b*↑(p*v : ℕ) := by
      rw [← h,← j,← split]
      ring
    exact_mod_cast ht
  have dv : p ∣ b*c*T+c*(p*a) := hrel.symm ▸ dvd_mul_of_dvd_right (dvd_mul_right p v) b
  have dt : p ∣ b*c*T := (Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_right (dvd_mul_right p a) c)).mpr dv
  exact (hp.dvd_mul.mp dt).resolve_left fun h' => (hp.dvd_mul.mp h').elim hb hc

/-- Exclude all multiples of a large prime power using only a small bound
on the number of possible cofactors. The proof does not assume small gaps. -/
theorem absentRational {s : Finset ℕ} {num den : ℕ}
    (hs : (den:ℝ) * mass s = num) (hden : 0 < den) (hpos : ∀ n ∈ s, 0 < n)
    {p e K : ℕ} (hp : p.Prime) (primePart : ¬p^e ∣ den)
    (hK : ∀ n ∈ s, n < p^e * (K+1))
    (hsmall : K * K.factorial < p) :
    ∀ n ∈ s, ¬p^e ∣ n := by
  let d := p^e
  let D := K.factorial
  let A := s.filter (fun n => d ∣ n)
  have dpos : 0 < d := pow_pos hp.pos _
  have Dpos : 0 < D := Nat.factorial_pos K
  have bounds (n : ℕ) (hn : n ∈ A) : n/d ∈ Icc 1 K := by
    obtain ⟨hn',hd⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le dpos).2 (by
      rw [one_mul]; exact Nat.le_of_dvd (hpos _ hn') hd),
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul dpos).mpr (by
        rw [Nat.mul_comm]; exact hK _ hn'))⟩
  have inj : Set.InjOn (fun n => n/d) ↑A := by
    intro a ha b hb hab
    change a/d = b/d at hab
    rw [← Nat.div_mul_cancel (show d ∣ a from (mem_filter.mp ha).2),
        ← Nat.div_mul_cancel (show d ∣ b from (mem_filter.mp hb).2), hab]
  have ca : A.card ≤ K := by
    simpa using card_le_card_of_injOn (fun n => n/d) (fun n => bounds n) inj
  let T := ∑ n ∈ A, D / (n / d)
  have thin : T < p := calc
    T ≤ A.card * D := by
      simpa using sum_le_card_nsmul A (fun n => D / (n / d)) D (fun _ _ => Nat.div_le_self ..)
    _ ≤ K * D := Nat.mul_le_mul_right _ ca
    _ < p := hsmall
  have ht : p ∣ T := rowRational hs hden hpos hp primePart (fun n hn hd => by
    obtain ⟨lo,hi⟩ := mem_Icc.mp (bounds n (mem_filter.mpr ⟨hn,hd⟩))
    exact Nat.dvd_factorial lo hi)
  intro n hn hd
  have hm : n ∈ A := mem_filter.mpr ⟨hn,hd⟩
  obtain ⟨lo,hi⟩ := mem_Icc.mp (bounds n hm)
  have hx : 0 < D / (n/d) :=
    Nat.div_pos (Nat.le_of_dvd Dpos (Nat.dvd_factorial lo hi)) lo
  exact thin.not_ge (Nat.le_of_dvd (hx.trans_le (single_le_sum
    (f := fun i => D / (i/d)) (fun _ _ => Nat.zero_le _) hm)) ht)

variable {M R B num den p z : ℕ} {A : Finset ℕ}


theorem denominator (hp : G32.GoodPrime M p) (sub : A ⊆ Icc 2 M)
    (hs : (den:ℝ) * mass A = num) (hden : 0 < den)
    (hz : p ∣ z) (mem : z ∈ A) : p ∣ den := by
  by_contra bad
  have bound (n : ℕ) (hn : n ∈ A) : n < p^1 * (M/p+1) := by
    rw [pow_one, Nat.mul_comm]
    apply lt_of_le_of_lt (mem_Icc.mp (sub hn)).2
    exact (Nat.div_lt_iff_lt_mul hp.1.pos).mp (Nat.lt_succ_self _)
  have pos (n : ℕ) (hn : n ∈ A) : 0 < n :=
    lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (sub hn)).1

  exact absentRational hs hden pos hp.1 (e := 1)
    (by rwa [pow_one]) bound (by rw [Nat.mul_comm]; exact hp.2.2) z mem (by rwa [pow_one])
/-- Each site used, including both sites in a single pair, charges a separate
    large prime to the denominator of the sum. -/
theorem chargedSites (sample : SieveInput M R B) :
    ∃ (a b : ℕ) (Y : Finset ℕ), B < 3*Y.card ∧
      (∀ i ∈ Y, ∀ j ∈ Y, i < j → i+1 < j) ∧ (∀ i ∈ Y, Site M R a b i) ∧
      ∀ (A : Finset ℕ) (num den : ℕ), A ⊆ Icc 2 M → (den:ℝ) * mass A = num → 0 < den →
        ∃ F : Finset ℕ, F.card = (Y.filter (fun i => i ∈ A)).card +
          (Y.filter (fun i => i+1 ∈ A)).card ∧ ∀ r ∈ F, G32.GoodPrime M r ∧ r ∣ den := by
  obtain ⟨a,b,Y,p,q,big,sep,site,fresh⟩ := disjointPrimes (manyFromSieve sample)
  refine ⟨a,b,Y,big,sep,fun i hi => (site i hi).1,?_⟩
  intro S v d sub hs hd
  let U := Y.filter (fun i => i ∈ S)
  let V := Y.filter (fun i => i+1 ∈ S)
  have pu : Set.InjOn p ↑U := by
    intro i hi j hj e
    exact Classical.byContradiction fun ne => (fresh i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne).1 e
  have qv : Set.InjOn q ↑V := by
    intro i hi j hj e
    exact Classical.byContradiction fun ne =>
      (fresh i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne).2.2.2 e
  have diff : Disjoint (U.image p) (V.image q) := by
    apply disjoint_left.mpr
    intro r l t
    obtain ⟨i,hi,rfl⟩ := mem_image.mp l
    obtain ⟨j,hj,e⟩ := mem_image.mp t
    by_cases h : i = j
    · subst j
      exact (site i (mem_filter.mp hi).1).2.2.2.2.2 e.symm
    · exact (fresh i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 h).2.1 e.symm
  refine ⟨U.image p ∪ V.image q,?_,?_⟩
  · rw [card_union_of_disjoint diff,card_image_of_injOn pu,card_image_of_injOn qv]
  · intro r hr
    rcases mem_union.mp hr with l|t
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp l
      obtain ⟨a1,a2⟩ := mem_filter.mp hi
      obtain ⟨_,hp,_,e,_⟩ := site i a1
      exact ⟨hp,denominator hp sub hs hd ⟨a,e.trans (Nat.mul_comm a _)⟩ a2⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp t
      obtain ⟨a1,a2⟩ := mem_filter.mp hi
      obtain ⟨_,_,hq,_,e,_⟩ := site i a1
      exact ⟨hq,denominator hq sub hs hd ⟨b,e.trans (Nat.mul_comm b _)⟩ a2⟩

#print axioms rowRational
#print axioms absentRational
#print axioms denominator
#print axioms chargedSites
end Gap287.G38
