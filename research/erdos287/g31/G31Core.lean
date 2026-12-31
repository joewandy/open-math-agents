import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset

namespace Gap287.G31

def mass (s : Finset ℕ) : ℚ := ∑ i ∈ s, (i : ℚ)⁻¹

def value (w : ℕ → ℕ) (s : Finset ℕ) : ℕ := ∑ i ∈ s, w i

theorem coprime_row {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q) (h : p ∉ s) : Nat.Coprime p (∏ q ∈ s, q) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using Nat.coprime_one_right p
  | @insert q s hq ih =>
    rw [prod_insert hq]
    have hn : p ≠ q := by
      intro heq
      exact h (heq ▸ mem_insert_self _ _)
    have np : p ∉ s := fun h' => h (mem_insert_of_mem h')
    exact Nat.Coprime.mul_right ((Nat.coprime_primes hp (hs q (mem_insert_self _ _))).mpr hn)
      (ih (fun j hj => hs j (mem_insert_of_mem hj)) np)

theorem all_rows {z : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hd : ∀ p ∈ s, p ∣ z) : (∏ p ∈ s, p) ∣ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    have hpr : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    exact (coprime_row (hs p (mem_insert_self _ _)) s hpr hp).mul_dvd_of_dvd_of_dvd
      (hd p (mem_insert_self _ _)) (ih hpr (fun q hq => hd q (mem_insert_of_mem hq)))

theorem row_product_pos (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    exact Nat.mul_pos (hs p (mem_insert_self _ _)).pos
      (ih (fun q hq => hs q (mem_insert_of_mem hq)))

theorem single_numerator (pr : Finset ℕ) (F : ℕ → Finset ℕ) (w : ℕ → ℕ) (n : ℕ)
    (hp : ∀ p ∈ pr, Nat.Prime p) (hd : (pr : Set ℕ).PairwiseDisjoint F)
    (hr : ∀ p ∈ pr, value w (F p) ≡ n [MOD p])
    (ho : ∀ p ∈ pr, ∀ q ∈ pr, q ≠ p → ∀ i ∈ F q, p ∣ w i)
    (hl : value w (pr.biUnion F) ≤ n) :
    (∏ p ∈ pr, p) ∣ (n - value w (pr.biUnion F)) := by
  apply all_rows pr hp
  intro p h
  apply (Nat.modEq_iff_dvd' hl).mp
  have hsum : value w (pr.biUnion F) = ∑ q ∈ pr, value w (F q) :=
    Finset.sum_biUnion hd
  rw [hsum, ← sum_erase_add pr (fun q => value w (F q)) h]
  have hz : (∑ q ∈ pr.erase p, value w (F q)) ≡ 0 [MOD p] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    apply dvd_sum
    intro q hq
    obtain ⟨hneq,hmem⟩ := mem_erase.mp hq
    exact dvd_sum (ho p h q hmem hneq)
  simpa only [zero_add] using hz.add (hr p h)

theorem fill_grid (P n v lo hi : ℕ) (w : ℕ → ℕ) (slots : Finset ℕ)
    (hP : 0 < P) (hd : P ∣ n - v) (hlo : v + P * lo ≤ n) (hhi : n ≤ v + P * hi)
    (hgrid : ∀ k : ℕ, lo ≤ k → k ≤ hi → ∃ a ⊆ slots, value w a = P * k) :
    ∃ a ⊆ slots, v + value w a = n := by
  obtain ⟨k,hk⟩ := hd
  have he : v + P * k = n := by omega
  have h1 : lo ≤ k := Nat.le_of_mul_le_mul_left (by omega) hP
  have h2 : k ≤ hi := Nat.le_of_mul_le_mul_left (by omega) hP
  obtain ⟨a,ha,hva⟩ := hgrid k h1 h2
  exact ⟨a,ha,by rw [hva,he]⟩

theorem clear_weights (s : Finset ℕ) (w : ℕ → ℕ) (Z : ℕ)
    (hw : ∀ i ∈ s, (w i : ℚ) = (Z : ℚ) * (i : ℚ)⁻¹) :
    (value w s : ℚ) = (Z : ℚ) * mass s := by
  rw [value, Nat.cast_sum, mass, mul_sum]
  exact sum_congr rfl hw

def misses (x : Finset ℕ) (j : ℕ) : Prop := j ∉ x ∧ j + 1 ∉ x

theorem guards (x must may : Finset ℕ) (m N : ℕ) (hl : must ⊆ x) (hu : x ⊆ may)
    (hg : ∀ j : ℕ, m ≤ j → j < N → j ∈ must ∨ j + 1 ∈ must ∨ misses may j) :
    ∀ j : ℕ, m ≤ j → j < N → (misses x j ↔ misses may j) := by
  intro j hj hj'
  constructor
  · intro h
    rcases hg j hj hj' with hh|hh|hh
    · exact False.elim (h.1 (hl hh))
    · exact False.elim (h.2 (hl hh))
    · exact hh
  · exact fun h => ⟨fun h1 => h.1 (hu h1),fun h1 => h.2 (hu h1)⟩

/-- Whole masks already meeting the same requested numerator, and a
    terminal reserve, suffice to construct one list with all guarantees. -/
theorem assemble (pr : Finset ℕ) (F : ℕ → Finset ℕ) (w : ℕ → ℕ)
    (base slots must may : Finset ℕ) (m N n Z lo hi : ℕ) (hZ : 0 < Z)
    (hp : ∀ p ∈ pr, Nat.Prime p) (hd : (pr : Set ℕ).PairwiseDisjoint F)
    (hr : ∀ p ∈ pr, value w (F p) ≡ n [MOD p])
    (ho : ∀ p ∈ pr, ∀ q ∈ pr, q ≠ p → ∀ i ∈ F q, p ∣ w i)
    (hw : ∀ i ∈ (pr.biUnion F ∪ slots), (w i : ℚ) = (Z : ℚ) * (i : ℚ)⁻¹)
    (hlo : value w (pr.biUnion F) + (∏ p ∈ pr, p) * lo ≤ n)
    (hhi : n ≤ value w (pr.biUnion F) + (∏ p ∈ pr, p) * hi)
    (hgrid : ∀ k : ℕ, lo ≤ k → k ≤ hi →
       ∃ a ⊆ slots, value w a = (∏ p ∈ pr, p) * k)
    (hb : Disjoint base (pr.biUnion F ∪ slots))
    (hf : Disjoint (pr.biUnion F) slots)
    (hleft : m ∈ must) (hright : N ∈ must)
    (hl : must ⊆ base ∪ pr.biUnion F) (hu : base ∪ (pr.biUnion F ∪ slots) ⊆ may)
    (hg : ∀ j : ℕ, m ≤ j → j < N → j ∈ must ∨ j + 1 ∈ must ∨ misses may j) :
    ∃ x : Finset ℕ, (∃ a ⊆ slots, x = base ∪ (pr.biUnion F ∪ a)) ∧
      m ∈ x ∧ N ∈ x ∧ must ⊆ x ∧ x ⊆ may ∧
      (∀ j : ℕ, m ≤ j → j < N → (misses x j ↔ misses may j)) ∧
      mass x = mass base + (n : ℚ) / (Z : ℚ) := by
  have hsub : value w (pr.biUnion F) ≤ n := by omega
  have hdiv := single_numerator pr F w n hp hd hr ho hsub
  obtain ⟨a,has,hval⟩ := fill_grid _ _ _ lo hi w slots
    (row_product_pos pr hp) hdiv hlo hhi hgrid
  let V := pr.biUnion F ∪ a
  have hs : V ⊆ pr.biUnion F ∪ slots := union_subset_union (Subset.refl _) has
  have hy : must ⊆ base ∪ V :=
    hl.trans (union_subset_union (Subset.refl _) (subset_union_left))
  have hx : base ∪ V ⊆ may := (union_subset_union (Subset.refl _) hs).trans hu
  refine ⟨base ∪ V, ⟨a,has,rfl⟩, hy hleft, hy hright, hy, hx,
    guards _ _ _ m N hy hx hg, ?_⟩
  have hval' : value w V = n := by
    rw [value, show V = pr.biUnion F ∪ a from rfl, sum_union (hf.mono_right has)]
    exact hval
  have he := clear_weights V w Z (fun i hi' => hw i (hs hi'))
  rw [hval'] at he
  have hc : mass V = (n : ℚ) / (Z : ℚ) := by
    apply (eq_div_iff (by exact_mod_cast hZ.ne' : (Z : ℚ) ≠ 0)).mpr
    rw [mul_comm,← he]
  have eq : mass (base ∪ V) = mass base + mass V := sum_union (hb.mono_right hs)
  rw [eq,hc]

theorem positive_spacing (x y : ℚ) (C d : ℕ) (a : ℤ) (hC : 0 < C)
    (hxy : x < y) (he : (a : ℚ) = (C : ℚ) * (y-x)) (hd : (d : ℤ) ∣ a) :
    (d : ℚ) / (C : ℚ) ≤ y-x := by
  have hc : (0 : ℚ) < C := by exact_mod_cast hC
  have ha : (0 : ℚ) < a := by rw [he]; exact mul_pos hc (sub_pos.mpr hxy)
  have hap : (0 : ℤ) < a := by exact_mod_cast ha
  have hda : (d : ℚ) ≤ a := by exact_mod_cast Int.le_of_dvd hap hd
  rw [he] at hda
  apply (div_le_iff₀ hc).mpr
  rwa [mul_comm]

theorem two_sides (x t y : ℚ) (C d : ℕ) (a : ℤ) (hC : 0 < C)
    (hx : x < t) (hy : t < y)
    (he : (a : ℚ) = (C : ℚ) * (y-x)) (hd : (d : ℤ) ∣ a) :
    ((d : ℚ) / (C : ℚ)) / 2 ≤ max (t-x) (y-t) := by
  have h := positive_spacing x y C d a hC (hx.trans hy) he hd
  linarith [le_max_left (t-x) (y-t),le_max_right (t-x) (y-t)]

/-- An optimum on the remaining masks returns with its entire miss set. -/
theorem common_optimum (admitted : ℚ → Finset ℕ → Prop)
    (outer : Finset ℕ → Prop) (lost : Finset ℕ → Finset ℕ)
    (Z : Finset ℕ) (hZ : outer Z)
    (hopt : ∀ Y, outer Y → (lost Z).card ≤ (lost Y).card)
    (y : ℚ)
    (forward : ∀ x, admitted y x → ∃ Y, outer Y ∧ lost Y ⊆ lost x)
    (back : ∀ Y, outer Y → ∃ x, admitted y x ∧ lost x ⊆ lost Y) :
    (∀ x, admitted y x → (lost Z).card ≤ (lost x).card) ∧
    (∃ x, admitted y x ∧ lost x = lost Z) := by
  have hb : ∀ x, admitted y x → (lost Z).card ≤ (lost x).card := by
    intro x hx
    obtain ⟨Y,hY,sub⟩ := forward x hx
    exact le_trans (hopt Y hY) (card_le_card sub)
  obtain ⟨x,hx,sub⟩ := back Z hZ
  exact ⟨hb, x, hx, eq_of_subset_of_card_le sub (hb x hx)⟩

/-- If each test row has few exceptional choices of a prime to delete,
    a single deletion works simultaneously on enough rows. -/
theorem drop_one (tests choices : Finset ℕ) (bad : ℕ → ℕ → Prop)
    [DecidableRel bad] (cap lim : ℕ) (hne : choices.Nonempty)
    (hcap : ∀ p ∈ tests, (choices.filter (bad p)).card ≤ cap)
    (hsize : tests.card * cap ≤ choices.card * lim) :
    ∃ r ∈ choices, tests.card - lim ≤ (tests.filter (fun p => ¬ bad p r)).card := by
  have hsum : (∑ r ∈ choices, (tests.filter (fun p => bad p r)).card) ≤
      ∑ _r ∈ choices, lim := by
    calc
      _ = ∑ p ∈ tests, (choices.filter (bad p)).card := by
        simp only [card_filter]
        exact sum_comm
      _ ≤ ∑ _p ∈ tests, cap := sum_le_sum hcap
      _ ≤ ∑ _r ∈ choices, lim := by simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using hsize
  obtain ⟨r,hr,hb⟩ := exists_le_of_sum_le hne hsum
  have eq := card_filter_add_card_filter_not (s := tests) (fun p => bad p r)
  exact ⟨r,hr,by omega⟩

/-- The one choice works for every difference set admitted by the
    signed-mask bound, with no averaging over the compared lists. -/
theorem separated (tests choices : Finset ℕ) (bad : ℕ → ℕ → Prop)
    [DecidableRel bad] (cap lim minChanges : ℕ) (hne : choices.Nonempty)
    (hcap : ∀ p ∈ tests, (choices.filter (bad p)).card ≤ cap)
    (hsize : tests.card * cap ≤ choices.card * lim)
    (row : ℕ → Finset ℕ) (hd : (tests : Set ℕ).PairwiseDisjoint row)
    (valid : ℕ → Finset ℕ → Prop)
    (hs : ∀ r ∈ choices, ∀ p ∈ tests, ¬ bad p r →
      ∀ x, valid r x → minChanges ≤ (row p ∩ x).card) :
    ∃ r ∈ choices, ∀ x, valid r x → (tests.card - lim) * minChanges ≤ x.card := by
  obtain ⟨r,hr,hn⟩ := drop_one tests choices bad cap lim hne hcap hsize
  let good := tests.filter (fun p => ¬ bad p r)
  refine ⟨r,hr,?_⟩
  intro x hx
  let small := fun p => row p ∩ x
  have hd' : (good : Set ℕ).PairwiseDisjoint small := by
    intro p hp q hq hne'
    exact (hd (mem_filter.mp hp).1 (mem_filter.mp hq).1 hne').mono inter_subset_left
      inter_subset_left
  have incl : good.biUnion small ⊆ x :=
    biUnion_subset_iff_forall_subset.mpr (fun _ _ => inter_subset_right)
  calc
    _ ≤ good.card * minChanges := Nat.mul_le_mul_right minChanges hn
    _ = ∑ _p ∈ good, minChanges := by rw [sum_const,nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ p ∈ good, (small p).card := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',hbg⟩ := mem_filter.mp hp
      exact hs r hr p hp' hbg x hx
    _ = (good.biUnion small).card := (card_biUnion hd').symm
    _ ≤ x.card := card_le_card incl

theorem common_centre (vectors : Finset ℕ) (d : ℕ → ℕ → ℕ)
    (targets : Finset ℕ) (bound : ℕ → ℕ)
    (hne : vectors.Nonempty)
    (hav : ∀ i ∈ targets, ∑ v ∈ vectors, d i v ≤ vectors.card * bound i) :
    ∃ v ∈ vectors, ∑ i ∈ targets, d i v ≤ ∑ i ∈ targets, bound i := by
  apply exists_le_of_sum_le hne
  rw [sum_comm,sum_const,nsmul_eq_mul, Nat.cast_id,mul_sum]
  exact sum_le_sum hav

/-- A varying threshold still covers every true zero. -/
theorem threshold_cover (V : Finset ℕ) (R C t : ℕ → ℕ)
    (h : ∀ i ∈ V, C i ≤ R i) :
    (V.filter (fun i => R i = C i)).card ≤
      (V.filter (fun i => R i < t i)).card + (V.filter (fun i => t i ≤ C i)).card ∧
    (V.filter (fun i => R i < t i)).card + (V.filter (fun i => t i ≤ C i)).card +
      (V.filter (fun i => C i < t i ∧ t i ≤ R i)).card = V.card := by
  have hp (i) (hi : i ∈ V) := h i hi
  constructor
  · rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    split_ifs <;> omega
  · rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
    have hv : V.card = ∑ _i ∈ V, (1 : ℕ) := by simp
    rw [hv]
    apply sum_congr rfl
    intro i hi
    have hle := hp i hi
    split_ifs <;> omega

/-- A finite sufficient moment estimate, using the second moment about
    zero. The first moment is the strictly positive mean d. -/
theorem fifth_from_moment (V : Finset ℕ) (F : ℕ → ℚ) (d : ℚ) (hd : 0 < d)
    (h1 : ∑ i ∈ V, F i = (V.card : ℚ) * d)
    (h2 : 4 * (∑ i ∈ V, (F i)^2) ≤ 5 * (V.card : ℚ) * d^2) :
    5 * (V.filter (fun i => F i = 0)).card ≤ V.card := by
  have aux :
      25*d^2 * ((V.filter (fun i => F i = 0)).card : ℚ) ≤
        (V.card : ℚ) * (25*d^2) - (40*d) * (∑ i ∈ V, F i)
            + 16 * (∑ i ∈ V, (F i)^2) := by
    rw [← sum_boole (fun i => F i = 0) V, mul_sum, mul_sum, mul_sum]
    have hconst : (V.card : ℚ) * (25*d^2) = ∑ _i ∈ V, 25*d^2 := by
      rw [sum_const, nsmul_eq_mul]
    rw [hconst, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs with hz
    · simp [hz]
    · nlinarith [sq_nonneg (5*d - 4*F i)]
  rw [h1] at aux
  have h3 : 5*d^2 * (5*((V.filter (fun i => F i = 0)).card : ℚ)) ≤
      5*d^2 * (V.card : ℚ) := by linarith
  have h4 := (mul_le_mul_iff_right₀ (show 0 < 5*d^2 by positivity)).mp h3
  exact_mod_cast h4

theorem failure_ceiling (V failures jointly : Finset ℕ) (T : ℚ) (hT : 0 < T)
    (hv : (V.card : ℚ) ≤ 4.72 * T)
    (hsub : jointly ⊆ failures)
    (hprime : 0.95 * T < (jointly.card : ℚ)) :
    V.card < 5 * failures.card := by
  have hle : (jointly.card : ℚ) ≤ (failures.card : ℚ) := by
    exact_mod_cast card_le_card hsub
  have he : (V.card : ℚ) < 5 * (failures.card : ℚ) := by linarith
  exact_mod_cast he

#print axioms coprime_row
#print axioms all_rows
#print axioms row_product_pos
#print axioms single_numerator
#print axioms fill_grid
#print axioms clear_weights
#print axioms guards
#print axioms assemble
#print axioms positive_spacing
#print axioms two_sides
#print axioms common_optimum
#print axioms drop_one
#print axioms separated
#print axioms common_centre
#print axioms threshold_cover
#print axioms fifth_from_moment
#print axioms failure_ceiling

end Gap287.G31
