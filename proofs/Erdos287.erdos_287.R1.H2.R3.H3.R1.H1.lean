import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3_H3_R1
import Mathlib

-- Step Erdos287.erdos_287.R1.H2.R3.H3.R1.H1
-- Credit: @joewandy
/-!
# A bounded 145-group template

Adapted under Apache-2.0 from Galuisss/erdos-287-lean at
5c8d4de04cfcc78f4fe458a526186930c3f3a6ef, files in Erdos287/
named CRT, TemplateOrders, TemplateSelection, TemplateBounds,
TemplateParameterBounds and ClassicalDI/Template145/{Construction, Bounds}.

The construction separates small primes by prescribing different orders
and large primes by avoiding collisions between pairs of differences.
The Chinese remainder theorem then translates the chosen points.

Changes for this Lean 4.33.1 proof include a direct small-prime argument,
a simpler choice of centres and integer estimates for the diameter,
translated modulus and spacing. All bounds hold for general block size.
-/

namespace Gap287.Template
open Finset

/-- Merge local prime-power conditions into one positive translation bounded by `Q`. -/
theorem exists_bounded_translation {ι : Type*} (a d : ι → ℕ) {Q : ℕ}
    (hQ : 0 < Q) (hd : ∀ i, 0 < d i) (hdQ : ∀ i, d i ∣ Q)
    (hlocal : ∀ p ∈ Q.primeFactors, ∃ r : ℕ,
      ∀ i, p ^ (d i).factorization p ∣ r + a i) :
    ∃ t : ℕ, 0 < t ∧ t ≤ Q ∧ ∀ i, d i ∣ t + a i := by
  classical
  let residue (p : ℕ) : ℕ :=
    if hp : p ∈ Q.primeFactors then (hlocal p hp).choose else 0
  let modulus (p : ℕ) : ℕ := p ^ Q.factorization p
  have hmod : ∀ p ∈ Q.primeFactors, modulus p ≠ 0 := by
    intro p hp
    exact pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero
  have hcop : Set.Pairwise (↑Q.primeFactors : Set ℕ)
      (fun p q => (modulus p).Coprime (modulus q)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).mpr hpq).pow _ _
  let x := Nat.chineseRemainderOfFinset residue modulus Q.primeFactors hmod hcop
  have hxlt : (x : ℕ) < Q := by
    have h := Nat.chineseRemainderOfFinset_lt_prod residue modulus hmod hcop
    change (x : ℕ) < ∏ p ∈ Q.primeFactors, p ^ Q.factorization p at h
    rw [← Nat.prod_primeFactors_pow_factorization hQ.ne'] at h
    exact h
  let t : ℕ := if (x : ℕ) = 0 then Q else x
  have htpos : 0 < t := by dsimp [t]; split_ifs with hx <;> omega
  have htle : t ≤ Q := by dsimp [t]; split_ifs <;> omega
  have htx : t ≡ (x : ℕ) [MOD Q] := by
    dsimp [t]
    split_ifs with hx
    · rw [hx]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl Q)
    · exact Nat.ModEq.refl _
  refine ⟨t, htpos, htle, fun i => ?_⟩
  apply (Nat.dvd_iff_prime_pow_dvd_dvd (t + a i) (d i)).mpr
  intro p e hp hpe
  by_cases he : e = 0
  · simp [he]
  have hpd : p ∣ d i := (dvd_pow_self p he).trans hpe
  have hpQ : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, hpd.trans (hdQ i), hQ.ne'⟩
  have hval : (d i).factorization p ≤ Q.factorization p :=
    (Nat.factorization_le_iff_dvd (hd i).ne' hQ.ne').mpr (hdQ i) p
  have hsmall : p ^ (d i).factorization p ∣ modulus p := Nat.pow_dvd_pow p hval
  have hmodQ : modulus p ∣ Q := Nat.ordProj_dvd Q p
  have htr : t ≡ residue p [MOD p ^ (d i).factorization p] :=
    ((htx.of_dvd hmodQ).trans (x.property p hpQ)).of_dvd hsmall
  have hresidue : p ^ (d i).factorization p ∣ residue p + a i := by
    simpa only [residue, dif_pos hpQ] using (hlocal p hpQ).choose_spec i
  have hdiv : p ^ (d i).factorization p ∣ t + a i :=
    Nat.modEq_zero_iff_dvd.mp
      ((htr.add_right (a i)).trans (Nat.modEq_zero_iff_dvd.mpr hresidue))
  exact (Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization (hd i).ne').mp hpe)).trans hdiv

/-- A prime supported on at most one edge imposes one compatible condition. -/
theorem local_translation_of_unique_edge {ι : Type*} (a d : ι → ℕ)
    {p : ℕ} (hp : p.Prime)
    (hunique : ∀ i j, p ∣ d i → p ∣ d j → i = j) :
    ∃ r : ℕ, ∀ i, p ^ (d i).factorization p ∣ r + a i := by
  classical
  by_cases hex : ∃ i, p ∣ d i
  · obtain ⟨j, hj⟩ := hex
    let m := p ^ (d j).factorization p
    let r := m * (a j + 1) - a j
    have hm : 0 < m := pow_pos hp.pos _
    have hbase : m ∣ r + a j := by
      dsimp [r]
      rw [Nat.sub_add_cancel (show a j ≤ m * (a j + 1) by nlinarith)]
      exact dvd_mul_right _ _
    refine ⟨r, fun i => ?_⟩
    by_cases hi : p ∣ d i
    · simpa only [hunique i j hi hj] using hbase
    · simp [Nat.factorization_eq_zero_of_not_dvd hi]
  · exact ⟨0, fun i => by
      simp [Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ d i from fun hi => hex ⟨i, hi⟩)]⟩

def templateEdges (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun e => e.1 < e.2)

def edgeModulus {k : ℕ} (h : Fin k → ℕ) : ℕ :=
  (templateEdges k).lcm (fun e => h e.2 - h e.1)

theorem templateEdges_card (k : ℕ) : (templateEdges k).card = k.choose 2 := by
  simpa only [templateEdges, Fintype.card_fin] using
    (Fintype.card_product_filter_lt (α := Fin k))

theorem difference_dvd_edgeModulus {k : ℕ} (h : Fin k → ℕ)
    {i j : Fin k} (hij : i < j) : h j - h i ∣ edgeModulus h := by
  unfold edgeModulus
  exact Finset.dvd_lcm (show (i, j) ∈ templateEdges k by simp [templateEdges, hij])

theorem edgeModulus_pos {k : ℕ} (h : Fin k → ℕ) (hinc : StrictMono h) :
    0 < edgeModulus h := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro e he
  exact (Nat.sub_pos_of_lt (hinc (Finset.mem_filter.mp he).2)).ne'

theorem edgeModulus_le_pow {k U : ℕ} (h : Fin k → ℕ) (hinc : StrictMono h)
    (hU : ∀ i j, i < j → h j - h i ≤ U) :
    edgeModulus h ≤ U ^ k.choose 2 := by
  have hprod : 0 < ∏ e ∈ templateEdges k, (h e.2 - h e.1) :=
    Finset.prod_pos fun e he => Nat.sub_pos_of_lt (hinc (Finset.mem_filter.mp he).2)
  calc
    edgeModulus h ≤ ∏ e ∈ templateEdges k, (h e.2 - h e.1) :=
      Nat.le_of_dvd hprod (Finset.lcm_dvd_prod _ _)
    _ ≤ ∏ _e ∈ templateEdges k, U :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun e he => hU _ _ (Finset.mem_filter.mp he).2)
    _ = _ := by simp only [Finset.prod_const, templateEdges_card]

/-- At a small prime, the next power after the order of the earlier residue
already divides the later point. It cannot divide the difference. -/
private theorem small_prime {k R p : ℕ} (h : Fin k → ℕ)
    (hinc : StrictMono h) (hp : p.Prime) (hR : R ≠ 0) (hpR : p ∣ R)
    (hr : ∀ i, h i ≡ R ^ (i.val + 1) [MOD R ^ (k + 1)])
    (i j : Fin k) (hij : i < j) :
    p ^ (h j - h i).factorization p ∣ h i := by
  let e := (R ^ (i.val + 1)).factorization p
  have hb : p ^ e ∣ R ^ (i.val + 1) := Nat.ordProj_dvd _ _
  have hd : p ^ (e + 1) ∣ R ^ (i.val + 2) := by
    rw [pow_succ p, pow_succ R (i.val + 1)]
    exact mul_dvd_mul hb hpR
  have hc := hd.trans (Nat.pow_dvd_pow R (show i.val + 2 ≤ k + 1 by omega))
  have hj : p ^ (e + 1) ∣ h j :=
    ((hr j).dvd_iff hc).mpr (hd.trans (Nat.pow_dvd_pow _ (by omega)))
  have he : (h j - h i).factorization p ≤ e := by
    by_contra! hgt
    have hsub := (Nat.pow_dvd_pow p hgt).trans (Nat.ordProj_dvd (h j - h i) p)
    have hi := Nat.dvd_sub hj hsub
    rw [Nat.sub_sub_self (hinc hij).le] at hi
    exact Nat.pow_succ_factorization_not_dvd (pow_ne_zero _ hR) hp
      (((hr i).dvd_iff hc).mp hi)
  exact (Nat.pow_dvd_pow p he).trans
    (((hr i).dvd_iff ((Nat.pow_dvd_pow p (Nat.le_succ e)).trans hc)).mpr hb)

/-- Each large prime occurs on at most one edge, so there is only one
translation to prescribe there. A zero residue works at all small primes. -/
private theorem translate_points {k P : ℕ} (h : Fin k → ℕ) (hinc : StrictMono h)
    (hsmall : ∀ p, p.Prime → p ≤ P → ∀ i j, i < j →
      p ^ (h j - h i).factorization p ∣ h i)
    (hlarge : ∀ p, p.Prime → P < p →
      ∀ i j l m, i < j → l < m → p ∣ h j - h i → p ∣ h m - h l → i = l ∧ j = m) :
    ∃ t : ℕ, 0 < t ∧ t ≤ edgeModulus h ∧ ∀ i j, i < j → h j - h i ∣ t + h i := by
  let Edge := {ij : Fin k × Fin k // ij.1 < ij.2}
  obtain ⟨t, ht, htQ, htd⟩ := exists_bounded_translation
    (fun e : Edge => h e.val.1) (fun e : Edge => h e.val.2 - h e.val.1)
    (edgeModulus_pos h hinc) (fun e => Nat.sub_pos_of_lt (hinc e.property))
    (fun e => difference_dvd_edgeModulus h e.property) (by
      intro p hp
      have hprime := (Nat.mem_primeFactors.mp hp).1
      by_cases hlo : p ≤ P
      · exact ⟨0, fun e => by simpa only [zero_add] using hsmall p hprime hlo _ _ e.property⟩
      · apply local_translation_of_unique_edge _ _ hprime
        intro e f he hf
        obtain ⟨hi, hj⟩ := hlarge p hprime (by omega) _ _ _ _ e.property f.property he hf
        exact Subtype.ext (Prod.ext hi hj))
  exact ⟨t, ht, htQ, fun i j hij => htd (⟨(i, j), hij⟩ : Edge)⟩

/-- Equal-length arithmetic progressions, parametrized by their finite sample index. -/
def progressionPoint {k N : ℕ} (a : Fin k → ℕ) (C : ℕ)
    (ω : Fin k → Fin N) (i : Fin k) : ℕ := a i + C * (ω i).val

private theorem progression_index_modEq {a C p x y : ℕ}
    (hcop : p.Coprime C) (h : a + C * x ≡ a + C * y [MOD p]) :
    x ≡ y [MOD p] :=
  Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_left_cancel' a h)

/-- Two constraints whose free endpoints are distinct have the expected square counting bound.
The quotient modulo `p` at each endpoint, together with all other coordinates, determines a sample. -/
theorem card_two_progression_collisions {k N p C : ℕ} (a : Fin k → ℕ)
    (hcop : p.Coprime C) (u v x y : Fin k)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    Fintype.card {ω : Fin k → Fin N //
      progressionPoint a C ω u ≡ progressionPoint a C ω x [MOD p] ∧
      progressionPoint a C ω v ≡ progressionPoint a C ω y [MOD p]} ≤
      (N / p + 1) ^ 2 * N ^ (k - 2) := by
  classical
  let Rest := {i : Fin k // i ≠ u ∧ i ≠ v}
  let Bad := {ω : Fin k → Fin N //
      progressionPoint a C ω u ≡ progressionPoint a C ω x [MOD p] ∧
      progressionPoint a C ω v ≡ progressionPoint a C ω y [MOD p]}
  let encode : Bad → (Rest → Fin N) × Fin (N / p + 1) × Fin (N / p + 1) :=
    fun ω => (fun i => ω.val i.val,
      ⟨(ω.val u).val / p, Nat.lt_succ_of_le (Nat.div_le_div_right (ω.val u).isLt.le)⟩,
      ⟨(ω.val v).val / p, Nat.lt_succ_of_le (Nat.div_le_div_right (ω.val v).isLt.le)⟩)
  have hinj : Function.Injective encode := by
    intro ω τ heq
    have hrest : ∀ i, i ≠ u → i ≠ v → ω.val i = τ.val i := by
      intro i hiu hiv
      exact congrFun (congrArg Prod.fst heq) (⟨i, hiu, hiv⟩ : Rest)
    have huq : (ω.val u).val / p = (τ.val u).val / p :=
      congrArg (fun z => z.2.1.val) heq
    have hvq : (ω.val v).val / p = (τ.val v).val / p :=
      congrArg (fun z => z.2.2.val) heq
    have hu : ω.val u = τ.val u := by
      apply Fin.ext
      have hm : (ω.val u).val ≡ (τ.val u).val [MOD p] := by
        apply progression_index_modEq hcop
        have hmid : progressionPoint a C ω.val x ≡ progressionPoint a C τ.val u [MOD p] := by
          simpa only [progressionPoint, hrest x hxu hxv] using τ.property.1.symm
        exact ω.property.1.trans hmid
      have hω := Nat.mod_add_div (ω.val u).val p
      have hτ := Nat.mod_add_div (τ.val u).val p
      rw [huq, hm] at hω
      omega
    have hv : ω.val v = τ.val v := by
      apply Fin.ext
      have hm : (ω.val v).val ≡ (τ.val v).val [MOD p] := by
        apply progression_index_modEq hcop
        have hmid : progressionPoint a C ω.val y ≡ progressionPoint a C τ.val v [MOD p] := by
          simpa only [progressionPoint, hrest y hyu hyv] using τ.property.2.symm
        exact ω.property.2.trans hmid
      have hω := Nat.mod_add_div (ω.val v).val p
      have hτ := Nat.mod_add_div (τ.val v).val p
      rw [hvq, hm] at hω
      omega
    apply Subtype.ext
    funext i
    by_cases hiu : i = u
    · simpa only [hiu] using hu
    by_cases hiv : i = v
    · simpa only [hiv] using hv
    exact hrest i hiu hiv
  have hrestcard : Fintype.card Rest = k - 2 := by
    change Fintype.card {i : Fin k // i ≠ u ∧ i ≠ v} = k - 2
    simp_rw [← not_or]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq_or_eq_of_ne huv]
    simp
  have hbound := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_prod, Fintype.card_fun, hrestcard, Fintype.card_fin,
    pow_two, mul_assoc, mul_comm, mul_left_comm] using hbound

/-- For two different ordered edges, sharing an endpoint still costs two independent constraints. -/
theorem card_distinct_edge_collisions {k N p C : ℕ} (a : Fin k → ℕ)
    (hcop : p.Coprime C) (i j l m : Fin k)
    (hij : i < j) (hlm : l < m) (hne : (i, j) ≠ (l, m)) :
    Fintype.card {ω : Fin k → Fin N //
      progressionPoint a C ω i ≡ progressionPoint a C ω j [MOD p] ∧
      progressionPoint a C ω l ≡ progressionPoint a C ω m [MOD p]} ≤
      (N / p + 1) ^ 2 * N ^ (k - 2) := by
  classical
  let Bad := {ω : Fin k → Fin N //
      progressionPoint a C ω i ≡ progressionPoint a C ω j [MOD p] ∧
      progressionPoint a C ω l ≡ progressionPoint a C ω m [MOD p]}
  have bound (u v x y : Fin k) (huv : u ≠ v)
      (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
      (hmap : ∀ ω : Bad,
        progressionPoint a C ω.val u ≡ progressionPoint a C ω.val x [MOD p] ∧
        progressionPoint a C ω.val v ≡ progressionPoint a C ω.val y [MOD p]) :
      Fintype.card Bad ≤ (N / p + 1) ^ 2 * N ^ (k - 2) := by
    exact (Fintype.card_le_of_injective
      (fun ω : Bad => (⟨ω.val, hmap ω⟩ : {ω : Fin k → Fin N //
        progressionPoint a C ω u ≡ progressionPoint a C ω x [MOD p] ∧
        progressionPoint a C ω v ≡ progressionPoint a C ω y [MOD p]}))
      (by
        intro ω τ h
        apply Subtype.ext
        simpa only [Subtype.mk.injEq] using h)).trans
      (card_two_progression_collisions a hcop u v x y huv hxu hxv hyu hyv)
  change Fintype.card Bad ≤ _
  by_cases hil : i = l
  · subst l
    apply bound j m i i (by intro h; exact hne (by simp [h]))
      (by omega) (by omega) (by omega) (by omega)
    exact fun ω => ⟨ω.property.1.symm, ω.property.2.symm⟩
  by_cases hjm : j = m
  · subst m
    apply bound i l j j hil (by omega) (by omega) (by omega) (by omega)
    exact fun ω => ω.property
  by_cases hjl : j = l
  · subst l
    apply bound i m j j (by omega) (by omega) (by omega) (by omega) (by omega)
    exact fun ω => ⟨ω.property.1, ω.property.2.symm⟩
  by_cases him : i = m
  · subst m
    apply bound j l i i (by omega) (by omega) (by omega) (by omega) (by omega)
    exact fun ω => ⟨ω.property.1.symm, ω.property.2⟩
  apply bound j m i l hjm (by omega) him (Ne.symm hjl) (by omega)
  exact fun ω => ⟨ω.property.1.symm, ω.property.2.symm⟩

/-- The finite union bound, stated without probability measures. -/
theorem exists_avoiding_of_sum_card_lt {Ω E : Type*} [Fintype Ω] [Fintype E]
    (bad : E → Ω → Prop) [∀ e, DecidablePred (bad e)]
    (h : ∑ e, Fintype.card {ω // bad e ω} < Fintype.card Ω) :
    ∃ ω, ∀ e, ¬bad e ω := by
  classical
  by_contra! hn
  let encode : Ω → (e : E) × {ω // bad e ω} :=
    fun ω => ⟨(hn ω).choose, ω, (hn ω).choose_spec⟩
  have hi : Function.Injective encode := by
    intro ω τ heq
    exact congrArg (fun z : (e : E) × {ω // bad e ω} => z.2.val) heq
  have hc := Fintype.card_le_of_injective encode hi
  rw [Fintype.card_sigma] at hc
  omega

/-- A bound on the total number of collisions gives a simultaneous choice
of one point from each arithmetic progression. -/
theorem exists_progression_selection {k N C : ℕ} (hk : 2 ≤ k) (hN : 0 < N)
    (a : Fin k → ℕ) (primes : Finset ℕ)
    (hcop : ∀ p ∈ primes, p.Coprime C)
    (hbudget : k ^ 4 * (∑ p ∈ primes, (N / p + 1) ^ 2) < N ^ 2) :
    ∃ ω : Fin k → Fin N, ∀ p ∈ primes, ∀ i j l m, i < j → l < m →
      progressionPoint a C ω i ≡ progressionPoint a C ω j [MOD p] →
      progressionPoint a C ω l ≡ progressionPoint a C ω m [MOD p] →
      i = l ∧ j = m := by
  classical
  let I := (Fin k × Fin k) × (Fin k × Fin k)
  let E := I × {p // p ∈ primes}
  let bad : E → (Fin k → Fin N) → Prop := fun e ω =>
    e.1.1.1 < e.1.1.2 ∧ e.1.2.1 < e.1.2.2 ∧ e.1.1 ≠ e.1.2 ∧
    progressionPoint a C ω e.1.1.1 ≡ progressionPoint a C ω e.1.1.2 [MOD e.2.val] ∧
    progressionPoint a C ω e.1.2.1 ≡ progressionPoint a C ω e.1.2.2 [MOD e.2.val]
  have hc (e : E) : Fintype.card {ω // bad e ω} ≤
      (N / e.2.val + 1) ^ 2 * N ^ (k - 2) := by
    by_cases he : e.1.1.1 < e.1.1.2 ∧ e.1.2.1 < e.1.2.2 ∧ e.1.1 ≠ e.1.2
    · have hm : Fintype.card {ω // bad e ω} ≤ Fintype.card {ω : Fin k → Fin N //
          progressionPoint a C ω e.1.1.1 ≡ progressionPoint a C ω e.1.1.2 [MOD e.2.val] ∧
          progressionPoint a C ω e.1.2.1 ≡ progressionPoint a C ω e.1.2.2 [MOD e.2.val]} :=
        Fintype.card_subtype_mono _ _ (fun _ h => ⟨h.2.2.2.1, h.2.2.2.2⟩)
      refine hm.trans ?_
      exact card_distinct_edge_collisions a (hcop _ e.2.property)
        _ _ _ _ he.1 he.2.1 he.2.2
    · have hz : Fintype.card {ω // bad e ω} = 0 := by
        exact Fintype.card_eq_zero_iff.mpr
          ⟨fun ω => he ⟨ω.property.1, ω.property.2.1, ω.property.2.2.1⟩⟩
      simp [hz]
  have hsum : (∑ e : E, (N / e.2.val + 1) ^ 2 * N ^ (k - 2)) =
      k ^ 4 * (∑ p ∈ primes, (N / p + 1) ^ 2) * N ^ (k - 2) := by
    have hpSum : (∑ p : primes, (N / p.val + 1) ^ 2) =
        ∑ p ∈ primes, (N / p + 1) ^ 2 :=
      Finset.sum_coe_sort primes (fun p : ℕ => (N / p + 1) ^ 2)
    rw [Fintype.sum_prod_type]
    change (∑ _ : I, ∑ p : primes, (N / p.val + 1) ^ 2 * N ^ (k - 2)) = _
    simp only [← Finset.sum_mul, hpSum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    simp only [I, Fintype.card_prod, Fintype.card_fin]
    ring
  have htotal : (∑ e : E, Fintype.card {ω // bad e ω}) <
      Fintype.card (Fin k → Fin N) := by
    apply (Finset.sum_le_sum (fun e _ => hc e)).trans_lt
    rw [hsum]
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hpow : k = 2 + (k - 2) := by omega
    conv_rhs => rw [hpow, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hbudget (pow_pos hN _)
  obtain ⟨ω, hω⟩ := exists_avoiding_of_sum_card_lt bad htotal
  refine ⟨ω, fun p hp i j l m hij hlm hi hl => ?_⟩
  by_contra he
  apply hω (((i, j), (l, m)), ⟨p, hp⟩)
  exact ⟨hij, hlm, fun h => he (Prod.mk.inj h), hi, hl⟩

/-- The elementary reciprocal-square bound pays for all possible common prime divisors. -/
theorem sum_progression_fibre_bounds {P U N : ℕ} (hP : 0 < P) (hPU : P ≤ U)
    (s : Finset ℕ) (hs : s ⊆ Ioc P U) :
    ((∑ p ∈ s, (N / p + 1) ^ 2 : ℕ) : ℝ) ≤
      2 * (N : ℝ) ^ 2 / (P : ℝ) + 2 * U := by
  have hpoint (p : ℕ) (hp : p ∈ Ioc P U) :
      (((N / p + 1) ^ 2 : ℕ) : ℝ) ≤
        2 * (N : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ + 2 := by
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hP.trans (mem_Ioc.mp hp).1))
    have hd : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
    have hd0 : (0 : ℝ) ≤ (N / p : ℕ) := Nat.cast_nonneg _
    have hratio : 0 ≤ (N : ℝ) / p := by positivity
    have hx : (((N / p + 1) ^ 2 : ℕ) : ℝ) ≤ ((N : ℝ) / p + 1) ^ 2 := by
      push_cast
      nlinarith
    have hid : 2 * (N : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ = 2 * ((N : ℝ) / p) ^ 2 := by
      field_simp
    exact hx.trans (by rw [hid]; nlinarith [sq_nonneg ((N : ℝ) / p - 1)])
  have hsum : (∑ p ∈ Ioc P U, ((p : ℝ) ^ 2)⁻¹) ≤ (P : ℝ)⁻¹ :=
    (sum_Ioc_inv_sq_le_sub hP.ne' hPU).trans (sub_le_self _ (by positivity))
  calc
    ((∑ p ∈ s, (N / p + 1) ^ 2 : ℕ) : ℝ) =
        ∑ p ∈ s, (((N / p + 1) ^ 2 : ℕ) : ℝ) := by norm_cast
    _ ≤ ∑ p ∈ Ioc P U, (((N / p + 1) ^ 2 : ℕ) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ioc P U, (2 * (N : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ + 2) :=
      sum_le_sum hpoint
    _ = 2 * (N : ℝ) ^ 2 * (∑ p ∈ Ioc P U, ((p : ℝ) ^ 2)⁻¹) + 2 * (U - P : ℕ) := by
      rw [sum_add_distrib, ← mul_sum]
      simp [Nat.card_Ioc, mul_comm]
    _ ≤ 2 * (N : ℝ) ^ 2 * (P : ℝ)⁻¹ + 2 * U := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hsum (by positivity)
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le U P) (by norm_num)
    _ = _ := by rw [div_eq_mul_inv]

/-- Small-prime cutoff in the source construction. -/
def templateSelectionCutoff (k : ℕ) : ℕ := 16 * k ^ 4

/-- Exactly `S₀/(200C)` sample indices at every point. -/
def templateSelectionCount (k C V : ℕ) : ℕ := 50000 * k ^ 4 * C * (V + 1)

/-- The source scale `S₀`. -/
def templateSelectionScale (k C V : ℕ) : ℕ := 10000000 * k ^ 4 * C ^ 2 * (V + 1)

/-- All sampled differences are bounded by `U₀`. -/
def templateSelectionDiameter (k C V : ℕ) : ℕ := templateSelectionScale k C V * (V + 1)

/-- Even counting all `k⁴` ordered edge quadruples leaves total bad proportion at most `133/1000`. -/
theorem template_selection_budget {k C V : ℕ} (hk : 2 ≤ k) (hC : 0 < C)
    (s : Finset ℕ)
    (hs : s ⊆ Ioc (templateSelectionCutoff k) (templateSelectionDiameter k C V)) :
    k ^ 4 * (∑ p ∈ s, (templateSelectionCount k C V / p + 1) ^ 2) <
      templateSelectionCount k C V ^ 2 := by
  have hk0 : 0 < k := by omega
  have hP : 0 < templateSelectionCutoff k := by
    dsimp [templateSelectionCutoff]
    positivity
  have hPU : templateSelectionCutoff k ≤ templateSelectionDiameter k C V := by
    dsimp [templateSelectionCutoff, templateSelectionDiameter, templateSelectionScale]
    calc
      16 * k ^ 4 ≤ 10000000 * k ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 10000000 * k ^ 4 * C ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hC _)
      _ ≤ 10000000 * k ^ 4 * C ^ 2 * (V + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 10000000 * k ^ 4 * C ^ 2 * (V + 1) * (V + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hsumb := sum_progression_fibre_bounds hP hPU s hs
    (N := templateSelectionCount k C V)
  have hid : (k : ℝ) ^ 4 *
      (2 * (templateSelectionCount k C V : ℝ) ^ 2 / templateSelectionCutoff k +
        2 * templateSelectionDiameter k C V) =
      (133 / 1000 : ℝ) * (templateSelectionCount k C V : ℝ) ^ 2 := by
    dsimp [templateSelectionCount, templateSelectionCutoff,
      templateSelectionDiameter, templateSelectionScale]
    push_cast
    field_simp
    ring
  have hN : 0 < (templateSelectionCount k C V : ℝ) := by
    dsimp [templateSelectionCount]
    positivity
  have hstrict : (k : ℝ) ^ 4 *
      ((∑ p ∈ s, (templateSelectionCount k C V / p + 1) ^ 2 : ℕ) : ℝ) <
      (templateSelectionCount k C V : ℝ) ^ 2 := by
    calc
      _ ≤ (k : ℝ) ^ 4 *
          (2 * (templateSelectionCount k C V : ℝ) ^ 2 / templateSelectionCutoff k +
            2 * templateSelectionDiameter k C V) :=
        mul_le_mul_of_nonneg_left hsumb (by positivity)
      _ = _ := hid
      _ < _ := by nlinarith [sq_pos_of_pos hN]
  exact_mod_cast hstrict

/-- An explicit starting point of the prescribed congruence class just above `b`. -/
def progressionStart (b r C : ℕ) : ℕ := C * (b / C + 1) + r % C

theorem progressionStart_bounds {b r C : ℕ} (hC : 0 < C) :
    b < progressionStart b r C ∧ progressionStart b r C < b + 2 * C := by
  have hb := Nat.mod_add_div b C
  have hbm := Nat.mod_lt b hC
  have hrm := Nat.mod_lt r hC
  dsimp [progressionStart]
  simp only [Nat.mul_add, Nat.mul_one]
  constructor <;> omega

theorem progressionStart_modEq (b r C : ℕ) : progressionStart b r C ≡ r [MOD C] := by
  simp [progressionStart, Nat.ModEq, Nat.add_mod]

theorem progression_sample_bounds {b r C N : ℕ} (hC : 0 < C) (hN : 0 < N)
    (t : Fin N) : b < progressionStart b r C + C * t.val ∧
      progressionStart b r C + C * t.val ≤ b + 2 * C * N := by
  obtain ⟨hb, ha⟩ := progressionStart_bounds (b := b) (r := r) hC
  have ht := Nat.mul_le_mul_left C (Nat.succ_le_of_lt t.isLt)
  have hCN : C ≤ C * N := Nat.le_mul_of_pos_right C hN
  constructor <;> nlinarith

theorem templateSelectionScale_div (k C V : ℕ) :
    templateSelectionScale k C V / 100 = 2 * C * templateSelectionCount k C V := by
  have h : templateSelectionScale k C V =
      (2 * C * templateSelectionCount k C V) * 100 := by
    dsimp [templateSelectionScale, templateSelectionCount]
    ring
  rw [h]
  omega

/-- Source-parameter selection, retaining the location, residue, and large-prime edge conditions. -/
theorem exists_template_point_selection {k V : ℕ} (hk : 2 ≤ k)
    (v : Fin k → ℕ) (hvinc : StrictMono v) (hv : ∀ i, v i ≤ V) :
    let R := (templateSelectionCutoff k).factorial
    let C := R ^ (k + 1)
    let S₀ := templateSelectionScale k C V
    let U₀ := templateSelectionDiameter k C V
    ∃ h : Fin k → ℕ, StrictMono h ∧ (∀ i, 0 < h i) ∧
      (∀ i, S₀ * v i ≤ h i ∧ h i ≤ S₀ * v i + S₀ / 100) ∧
      (∀ i, h i ≡ R ^ (i.val + 1) [MOD C]) ∧ (∀ i, h i ≤ U₀) ∧
      ∀ p, p.Prime → templateSelectionCutoff k < p →
        ∀ i j l m, i < j → l < m → p ∣ h j - h i → p ∣ h m - h l →
          i = l ∧ j = m := by
  classical
  let R := (templateSelectionCutoff k).factorial
  let C := R ^ (k + 1)
  let S₀ := templateSelectionScale k C V
  let U₀ := templateSelectionDiameter k C V
  let N := templateSelectionCount k C V
  let primes := (Ioc (templateSelectionCutoff k) U₀).filter Nat.Prime
  let a : Fin k → ℕ := fun i => progressionStart (S₀ * v i) (R ^ (i.val + 1)) C
  have hk0 : 0 < k := by omega
  have hR : 0 < R := Nat.factorial_pos _
  have hC : 0 < C := pow_pos hR _
  have hN : 0 < N := by dsimp [N, templateSelectionCount]; positivity
  have hS : 0 < S₀ := by dsimp [S₀, templateSelectionScale]; positivity
  have hcop : ∀ p ∈ primes, p.Coprime C := by
    intro p hp
    obtain ⟨hpint, hprime⟩ := mem_filter.mp hp
    exact (hprime.coprime_factorial_of_lt (mem_Ioc.mp hpint).1).pow_right _
  have hbudget : k ^ 4 * (∑ p ∈ primes, (N / p + 1) ^ 2) < N ^ 2 :=
    template_selection_budget hk hC primes (filter_subset _ _)
  obtain ⟨ω, hω⟩ := exists_progression_selection hk hN a primes hcop hbudget
  let h : Fin k → ℕ := progressionPoint a C ω
  have hwindow (i : Fin k) : S₀ * v i < h i ∧ h i ≤ S₀ * v i + S₀ / 100 := by
    have hi := progression_sample_bounds (b := S₀ * v i) (r := R ^ (i.val + 1)) hC hN (ω i)
    simpa only [h, progressionPoint, a, S₀, templateSelectionScale_div] using hi
  have hinc : StrictMono h := by
    intro i j hij
    have hbase : S₀ * v i + S₀ ≤ S₀ * v j := by
      calc
        _ = S₀ * (v i + 1) := by ring
        _ ≤ S₀ * v j := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (hvinc hij))
    have hslt : S₀ / 100 < S₀ := Nat.div_lt_self hS (by norm_num)
    have hi := (hwindow i).2
    have hj := (hwindow j).1
    omega
  have hbound (i : Fin k) : h i ≤ U₀ := by
    have hi := (hwindow i).2
    have hv' := Nat.mul_le_mul_left S₀ (hv i)
    have hdiv : S₀ / 100 ≤ S₀ := Nat.div_le_self _ _
    change h i ≤ S₀ * (V + 1)
    nlinarith
  refine ⟨h, hinc, fun i => lt_of_le_of_lt (Nat.zero_le _) (hwindow i).1,
    fun i => ⟨(hwindow i).1.le, (hwindow i).2⟩, ?_, hbound, ?_⟩
  · intro i
    change a i + C * (ω i).val ≡ R ^ (i.val + 1) [MOD C]
    simpa only [Nat.add_modulus_mul_modEq_iff] using
      progressionStart_modEq (S₀ * v i) (R ^ (i.val + 1)) C
  · intro p hp hpP i j l m hij hlm hdij hdlm
    have hpU : p ≤ U₀ :=
      (Nat.le_of_dvd (Nat.sub_pos_of_lt (hinc hij)) hdij).trans
        ((Nat.sub_le _ _).trans (hbound j))
    have hpmem : p ∈ primes := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpP, hpU⟩, hp⟩
    exact hω p hpmem i j l m hij hlm
      ((Nat.modEq_iff_dvd' (hinc hij).le).mpr hdij)
      ((Nat.modEq_iff_dvd' (hinc hlm).le).mpr hdlm)

/-- The generous exponent in the final modulus bound allows elementary
estimates throughout, starting with n! ≤ n^n and k ≤ 2^k. -/
private theorem diameter_bound (k : ℕ) (hk : 0 < k) :
    templateSelectionDiameter k ((templateSelectionCutoff k).factorial ^ (k + 1))
      (145 * (1000000 * k)) ≤ 2 ^ (600 * k ^ 6) := by
  have hk2 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hc : templateSelectionCutoff k ≤ 2 ^ (8 * k) := by
    calc
      16 * k ^ 4 ≤ 2 ^ 4 * (2 ^ k) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk2 4)
      _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hf := (Nat.factorial_le_pow (templateSelectionCutoff k)).trans
    (Nat.pow_le_pow_left hc _)
  have hv : 145 * (1000000 * k) + 1 ≤ 2 ^ (28 + k) := by
    rw [pow_add]
    exact le_trans (show 145 * (1000000 * k) + 1 ≤ 2 ^ 28 * k by omega)
      (Nat.mul_le_mul_left _ hk2)
  unfold templateSelectionDiameter templateSelectionScale
  calc
    _ ≤ 2 ^ 24 * (2 ^ k) ^ 4 *
        (((2 ^ (8 * k)) ^ templateSelectionCutoff k) ^ (k + 1)) ^ 2 *
        2 ^ (28 + k) * 2 ^ (28 + k) := by
      have : 10000000 ≤ (2:ℕ) ^ 24 := by decide
      gcongr
    _ ≤ _ := by
      simp only [← pow_mul, ← pow_add, templateSelectionCutoff]
      apply Nat.pow_le_pow_right (by decide)
      have h₅ : k ^ 5 ≤ k ^ 6 := Nat.pow_le_pow_right hk (by decide)
      have h₁ : k ≤ k ^ 6 := by simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 6)
      nlinarith

/-- The lcm of all edge differences involves at most k² factors. The
lcm of all translated points involves only k more factors. -/
private theorem modulus_bound {k t : ℕ} (_hk : 1000000 ≤ k) (h : Fin k → ℕ)
    (hinc : StrictMono h) (hbound : ∀ i, h i ≤ 2 ^ (600 * k ^ 6))
    (ht : 0 < t) (htQ : t ≤ edgeModulus h) :
    univ.lcm (fun i => t + h i) ≤ 2 ^ ((600 * k ^ 8 + 1) * k) := by
  have hQ : edgeModulus h ≤ 2 ^ (600 * k ^ 8) := by
    have hc : k.choose 2 ≤ k ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc
      _ ≤ (2 ^ (600 * k ^ 6)) ^ k.choose 2 :=
        edgeModulus_le_pow h hinc (fun _ j _ => (Nat.sub_le _ _).trans (hbound j))
      _ ≤ (2 ^ (600 * k ^ 6)) ^ (k ^ 2) := Nat.pow_le_pow_right (by positivity) hc
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have ha (i : Fin k) : t + h i ≤ 2 ^ (600 * k ^ 8 + 1) := by
    have hi : h i ≤ 2 ^ (600 * k ^ 8) := (hbound i).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))))
    rw [pow_succ]
    omega
  calc
    _ ≤ ∏ i, (t + h i) := Nat.le_of_dvd (prod_pos fun i _ => by omega) (lcm_dvd_prod _ _)
    _ ≤ ∏ _i : Fin k, 2 ^ (600 * k ^ 8 + 1) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => ha i)
    _ = 2 ^ ((600 * k ^ 8 + 1) * k) := by simp [pow_mul]

end Gap287.Template

open Gap287.Template

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1.H1 := by
  intro L hk
  let k := 145 * L
  have hk0 : 0 < k := by dsimp [k]; omega
  let T := 1000000 * k
  let g : Fin k → ℕ := fun i => i.val / L
  let v : Fin k → ℕ := fun i => i.val + T * g i
  have hv : StrictMono v := by
    intro i j hij
    exact Nat.add_lt_add_of_lt_of_le hij (Nat.mul_le_mul_left T (Nat.div_le_div_right hij.le))
  have hb (i : Fin k) : v i ≤ 145 * T := by
    have hL : 0 < L := by omega
    have hg : g i < 145 := (Nat.div_lt_iff_lt_mul hL).mpr i.isLt
    have hm := Nat.mul_le_mul_left T (show g i ≤ 144 by omega)
    dsimp [v]
    have : i.val < T := i.isLt.trans_le (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000000))
    omega
  let R := (templateSelectionCutoff k).factorial
  let C := R ^ (k + 1)
  let s := templateSelectionScale k C (145 * T)
  obtain ⟨h, hinc, _, hw, hr, hd, hlarge⟩ :=
    exists_template_point_selection (by omega : 2 ≤ k) v hv hb
  have hsmall (p : ℕ) (hp : p.Prime) (hle : p ≤ templateSelectionCutoff k) :=
    small_prime h hinc hp (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos hle) hr
  obtain ⟨t, ht, htQ, htdiv⟩ := translate_points h hinc hsmall hlarge
  have hR : 0 < R := Nat.factorial_pos _
  have hs : 0 < s := by dsimp [s, templateSelectionScale, C]; positivity
  let S := s * T
  refine ⟨fun i => t + h i, S, Nat.mul_pos hs (Nat.mul_pos (by decide) hk0),
    fun i => Nat.add_pos_left ht _, fun i j hij => Nat.add_lt_add_left (hinc hij) t,
    fun i j hij => by simpa only [Nat.add_sub_add_left] using htdiv i j hij,
    modulus_bound hk h hinc (fun i => (hd i).trans (diameter_bound k hk0)) ht htQ, ?_⟩
  -- Each point lies between its group centre and the centre plus S/10000.
  have near (i : Fin k) :
      S * g i ≤ h i ∧ 10000 * h i ≤ 10000 * (S * g i) + S := by
    obtain ⟨lo, hi⟩ := hw i
    have eq : s * v i = s * i.val + S * g i := by dsimp [v, S]; ring
    change s * v i ≤ h i at lo
    change h i ≤ s * v i + s / 100 at hi
    have hsi := Nat.mul_le_mul_left s (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ] at hsi
    have hSt : S = 1000000 * (s * k) := by dsimp [S, T]; ring
    omega
  intro i j hij hlo hhi
  change 39 ≤ g j - g i at hlo
  change g j - g i ≤ 106 at hhi
  have hgl := Nat.mul_le_mul_left S (show g i + 39 ≤ g j by omega)
  have hgu := Nat.mul_le_mul_left S (show g j ≤ g i + 106 by omega)
  rw [Nat.mul_add] at hgl hgu
  have hi := near i
  have hj := near j
  dsimp only
  omega
