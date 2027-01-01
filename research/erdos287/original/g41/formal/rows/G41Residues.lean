import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite progression count with several forbidden residues per prime.
The interval is the half-open integer interval [0,H). -/
namespace Gap287.G41.Sieve
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

variable {P : Finset ℕ} {F : ℕ → Finset ℕ} {m p H : ℕ}

def inside (P : Finset ℕ) (F : ℕ → Finset ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ P, n % p ∈ F p

noncomputable def full (P : Finset ℕ) (F : ℕ → Finset ℕ) :=
  (range (∏ p ∈ P, p)).filter (inside P F)

theorem fullCount (pr : ∀ p ∈ P, Nat.Prime p) (sub : ∀ p ∈ P, F p ⊆ range p) :
    (full P F).card = ∏ p ∈ P, (F p).card := by
  induction P using Finset.induction_on with
  | empty =>
    have all : inside ∅ F = fun _ => True := by funext n; simp [inside]
    simp [full,all]
  | @insert p P fresh ih =>
    have hp := pr p (mem_insert_self ..)
    have rest : ∀ q ∈ P, Nat.Prime q := fun q h => pr q (mem_insert_of_mem h)
    have cp : Nat.Coprime p (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes hp (rest q h)).mpr (fun e => fresh (e.symm ▸ h))
    have pp : 0 < ∏ q ∈ P, q := prod_pos fun q h => (rest q h).pos
    let R := ∏ q ∈ P, q
    rw [prod_insert fresh, ← ih rest (fun q h => sub q (mem_insert_of_mem h)), ← card_product]
    unfold full
    rw [prod_insert fresh]
    apply card_bij (fun n _ => (n%p,n%R))
    · intro n hn
      obtain ⟨_,h⟩ := mem_filter.mp hn
      refine mem_product.mpr ⟨h p (mem_insert_self ..),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pp),?_⟩⟩
      intro q hq
      rw [Nat.mod_mod_of_dvd _ (show q ∣ R from dvd_prod_of_mem id hq)]
      exact h q (mem_insert_of_mem hq)
    · intro n hn k hk e
      obtain ⟨left,right⟩ := Prod.mk.inj e
      exact ((Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨left,right⟩).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hn).1) (mem_range.mp (mem_filter.mp hk).1)
    · rintro ⟨a,b⟩ h
      obtain ⟨ha,hb⟩ := mem_product.mp h
      obtain ⟨hb',other⟩ := mem_filter.mp hb
      let n := Nat.chineseRemainder cp a b
      have l : n.val % p = a := Eq.trans n.property.1 (Nat.mod_eq_of_lt
          (mem_range.mp (sub p (mem_insert_self ..) ha)))
      have r : n.val % R = b := Eq.trans n.property.2 (Nat.mod_eq_of_lt (mem_range.mp hb'))
      refine ⟨n.val,mem_filter.mpr ⟨mem_range.mpr
        (Nat.chineseRemainder_lt_mul cp a b hp.ne_zero pp.ne'),?_⟩,Prod.ext l r⟩
      intro q hq
      rcases mem_insert.mp hq with e|hq
      · subst q
        rwa [l]
      rw [← Nat.mod_mod_of_dvd _ (show q ∣ R from dvd_prod_of_mem id hq), r]
      exact other q hq

theorem blocks (hm : 0 < m) (S : Finset ℕ) (sub : S ⊆ range m) (H : ℕ) :
    S.card * (H/m) ≤ ((range H).filter fun n => n % m ∈ S).card ∧
    ((range H).filter fun n => n % m ∈ S).card ≤ S.card * (H/m+1) := by
  constructor
  · rw [← card_range (H/m), ← card_product]
    apply card_le_card_of_injOn (fun x => x.1 + m*x.2)
    · intro x hx
      obtain ⟨left,right⟩ := mem_product.mp hx
      have lt := mem_range.mp (sub left)
      have cap := (Nat.mul_le_mul_left m (mem_range.mp right)).trans (Nat.mul_div_le H m)
      rw [Nat.mul_succ] at cap
      exact mem_filter.mpr ⟨mem_range.mpr (by change x.1 + m*x.2 < H; omega),by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]; exact left⟩
    · intro x hx y hy eq
      have l := (Nat.div_mod_unique hm).mpr
        ⟨eq,mem_range.mp (sub (mem_product.mp hx).1)⟩
      have r := (Nat.div_mod_unique (d := y.2) hm).mpr
        ⟨rfl,mem_range.mp (sub (mem_product.mp hy).1)⟩
      exact Prod.ext (l.2.symm.trans r.2) (l.1.symm.trans r.1)
  · rw [← card_range (H/m+1), ← card_product]
    apply card_le_card_of_injOn (fun n => (n%m,n/m))
    · intro n hn
      obtain ⟨lo,mod⟩ := mem_filter.mp hn
      exact mem_product.mpr ⟨mod,mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp lo).le))⟩
    · intro x _ y _ e
      obtain ⟨left,right⟩ := Prod.mk.inj e
      exact (Nat.mod_add_div x m).symm.trans
        ((congrArg₂ (· + ·) left (congrArg (m * ·) right)).trans (Nat.mod_add_div y m))

noncomputable def frac (F : ℕ → Finset ℕ) (p : ℕ) : ℝ := ((F p).card:ℝ) / p

theorem countError (pr : ∀ p ∈ P, Nat.Prime p) (sub : ∀ p ∈ P, F p ⊆ range p) (H : ℕ) :
    |(((range H).filter (inside P F)).card : ℝ) - H * ∏ p ∈ P, frac F p| ≤
      ∏ p ∈ P, ((F p).card:ℝ) := by
  let m := ∏ p ∈ P, p
  have mp : 0 < m := prod_pos fun p hp => (pr p hp).pos
  have eq : (range H).filter (inside P F) = (range H).filter (fun n => n%m ∈ full P F) := by
    ext n
    simp only [full,mem_filter,mem_range,show n%m < ∏ p ∈ P, p from Nat.mod_lt n mp,true_and]
    have same : inside P F n ↔ inside P F (n%m) := by
      unfold inside
      apply forall_congr' fun p => forall_congr' fun hp => ?_
      rw [Nat.mod_mod_of_dvd _ (show p ∣ m from dvd_prod_of_mem id hp)]
    exact and_congr_right' same
  have total := blocks mp (full P F) (filter_subset ..) H
  rw [← eq] at total
  let C := ((range H).filter (inside P F)).card
  let L := (full P F).card
  have castL : ∏ p ∈ P, ((F p).card:ℝ) = (L:ℝ) := by
    unfold L
    rw [fullCount pr sub,Nat.cast_prod]
  have val : ∏ p ∈ P, frac F p = (L:ℝ)/m := by
    unfold frac
    rw [prod_div_distrib, castL]
    simp [m]
  have low : (L:ℝ) * ↑(H/m) ≤ C := by exact_mod_cast total.1
  have high : (C:ℝ) ≤ L * (↑(H/m) + 1 : ℝ) := by exact_mod_cast total.2
  have hor : ((H/m:ℕ):ℝ) ≤ (H:ℝ)/m :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self H m)
  have top : (H:ℝ)/m ≤ ↑(H/m) + 1 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ H mp).le
  rw [val,castL]
  change |(C:ℝ) - H * ((L:ℝ)/m)| ≤ L
  rw [mul_div_left_comm,abs_le]
  constructor
  · linarith only [low, mul_le_mul_of_nonneg_left top (Nat.cast_nonneg (α := ℝ) L)]
  · linarith only [high, mul_le_mul_of_nonneg_left hor (Nat.cast_nonneg (α := ℝ) L)]

#print axioms fullCount
#print axioms blocks
#print axioms countError
end Gap287.G41.Sieve
