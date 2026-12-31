import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith

/-! An essential prime in a simultaneous cover obstruction needs many other
rows if its own admissible masks can meet an arbitrary small set of demands.
There is no exact selected mass condition in the panel. -/
namespace Gap287.G30
open Finset
set_option maxHeartbeats 3000000

def touch (A B : Finset ℕ) : Finset ℕ :=
  A.filter (fun x => x+1 ∈ B) ∪ A.filter (fun x => ∃ y ∈ B, y+1=x)

theorem twoContacts {A B : Finset ℕ} {M d e : ℕ}
    (ha : ∀ x ∈ A, x ≤ M ∧ d ∣ x) (hb : ∀ x ∈ B, e ∣ x)
    (cop : Nat.Coprime d e) (big : M < d*e) : (touch A B).card ≤ 2 := by
  have uniq (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
      (he : e ∣ x-y) : x ≤ y := by
    by_contra! h
    have hde := cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub (ha _ hx).2 (ha _ hy).2) he
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hde
    have := (ha x hx).1
    omega
  apply (card_union_le _ _).trans
  refine Nat.add_le_add (show _ ≤ 1 from ?_) (show _ ≤ 1 from ?_)
  · refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨xa,xb⟩ := mem_filter.mp hx
    obtain ⟨ya,yb⟩ := mem_filter.mp hy
    exact le_antisymm (uniq x y xa ya (by simpa using Nat.dvd_sub (hb _ xb) (hb _ yb)))
      (uniq y x ya xa (by simpa using Nat.dvd_sub (hb _ yb) (hb _ xb)))
  · refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨xa,u,ub,rfl⟩ := mem_filter.mp hx
    obtain ⟨ya,v,vb,rfl⟩ := mem_filter.mp hy
    exact le_antisymm (uniq _ _ xa ya (by simpa using Nat.dvd_sub (hb _ ub) (hb _ vb)))
      (uniq _ _ ya xa (by simpa using Nat.dvd_sub (hb _ vb) (hb _ ub)))

def feasible (a M : ℕ) (R : ℕ → Finset ℕ) (ok : ℕ → Finset ℕ → Prop)
    (P : Finset ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Icc a M ∧ (∀ x ∈ Ico a M, x ∈ S ∨ x+1 ∈ S) ∧
    ∀ q ∈ P, ok q (S ∩ R q)

theorem eliminate {a M p : ℕ} {P : Finset ℕ} {R : ℕ → Finset ℕ}
    {ok : ℕ → Finset ℕ → Prop}
    (apart : ∀ x ∈ R p, x+1 ∉ R p)
    (inside : R p ⊆ Icc a M)
    (sep : ∀ q ∈ P, ∀ x ∈ R q, x ∉ R p)
    {T : Finset ℕ} (sub : T ⊆ R p) (good : ok p T)
    (must : (P.biUnion fun q => touch (R p) (R q)) ⊆ T)
    (rest : feasible a M R ok P) : feasible a M R ok (insert p P) := by
  obtain ⟨S,hS,cover,pass⟩ := rest
  let B := P.biUnion R
  let V := (S ∩ B) ∪ T ∪ (Icc a M \ (B ∪ R p))
  have dis (x : ℕ) (hx : x ∈ B) : x ∉ R p := by
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp hx
    exact sep _ hq x h
  have free (x : ℕ) (hx : x ∈ Icc a M) (no : x ∉ V) (out : x ∉ B) :
      x ∈ R p := by
    by_contra h
    exact no (mem_union_right _ (mem_sdiff.mpr ⟨hx,by simp [out,h]⟩))
  have paid (x : ℕ) (hx : x ∈ T) : x ∈ V :=
    mem_union_left _ (mem_union_right _ hx)
  refine ⟨V, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with l|r
    · rcases mem_union.mp l with l|r
      · exact hS (mem_inter.mp l).1
      · exact inside (sub r)
    · exact (mem_sdiff.mp r).1
  · intro x hx
    by_contra! h
    obtain ⟨lo,hi⟩ := mem_Ico.mp hx
    have left : x ∈ Icc a M := mem_Icc.mpr ⟨lo,hi.le⟩
    have right : x+1 ∈ Icc a M := mem_Icc.mpr ⟨by omega, hi⟩
    rcases cover x hx with l|r
    · have xp := free x left h.1 (fun b => h.1 (mem_union_left _ (mem_union_left _
        (mem_inter.mpr ⟨l,b⟩))))
      by_cases yb : x+1 ∈ B
      · obtain ⟨q,hq,yq⟩ := mem_biUnion.mp yb
        exact h.1 (paid x (must (mem_biUnion.mpr ⟨q,hq,
          mem_union_left _ (mem_filter.mpr ⟨xp,yq⟩)⟩)))
      · exact apart x xp (free (x+1) right h.2 yb)
    · have yp := free (x+1) right h.2 (fun b => h.2 (mem_union_left _ (mem_union_left _
        (mem_inter.mpr ⟨r,b⟩))))
      by_cases xb : x ∈ B
      · obtain ⟨q,hq,xq⟩ := mem_biUnion.mp xb
        exact h.2 (paid (x+1) (must (mem_biUnion.mpr ⟨q,hq,
          mem_union_right _ (mem_filter.mpr ⟨yp,x,xq,rfl⟩)⟩)))
      · exact apart x (free x left h.1 xb) yp
  · intro q hq
    rcases mem_insert.mp hq with rfl|old
    · suffices V ∩ R q = T by rw [this]; exact good
      ext x
      have sx := @sub x
      have dx := dis x
      simp only [V,mem_inter,mem_union,mem_sdiff]
      tauto
    · have eq : V ∩ R q = S ∩ R q := by
        ext x
        have inc (hx : x ∈ R q) : x ∈ B := mem_biUnion.mpr ⟨q,old,hx⟩
        have sx := @sub x
        have dx := dis x
        simp only [V,mem_inter,mem_union,mem_sdiff]
        tauto
      rw [eq]
      exact pass q old

theorem essential {a M p b d : ℕ} {P : Finset ℕ} {R : ℕ → Finset ℕ}
    {ok : ℕ → Finset ℕ → Prop}
    (ha : 0 < a) (hd : 1 < d)
    (inside : R p ⊆ Icc a M) (own : ∀ x ∈ R p, d ∣ x)
    (other : ∀ q ∈ P, ∃ e : ℕ, Nat.Coprime d e ∧ M < d*e ∧ ∀ x ∈ R q, e ∣ x)
    (repair : ∀ J : Finset ℕ, J ⊆ R p → J.card ≤ b →
      ∃ T : Finset ℕ, T ⊆ R p ∧ ok p T ∧ J ⊆ T)
    (rest : feasible a M R ok P) (bad : ¬ feasible a M R ok (insert p P)) :
    b < 2*P.card := by
  have sep (q : ℕ) (hq : q ∈ P) (x : ℕ) (hx : x ∈ R q) (hp : x ∈ R p) : False := by
    obtain ⟨e,cp,big,he⟩ := other q hq
    have bounds := mem_Icc.mp (inside hp)
    exact big.not_ge ((Nat.le_of_dvd (ha.trans_le bounds.1)
      (cp.mul_dvd_of_dvd_of_dvd (own x hp) (he x hx))).trans bounds.2)
  have apart (x : ℕ) (hx : x ∈ R p) (hy : x+1 ∈ R p) : False := by
    have h : d ∣ 1 := by simpa using Nat.dvd_sub (own _ hy) (own x hx)
    exact hd.not_ge (Nat.le_of_dvd (by decide) h)
  let J := P.biUnion fun q => touch (R p) (R q)
  have sub : J ⊆ R p := by
    intro x hx
    obtain ⟨q,_,hm⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hm with l|r
    · exact (mem_filter.mp l).1
    · exact (mem_filter.mp r).1
  have bound : J.card ≤ 2*P.card := calc
    _ ≤ ∑ q ∈ P, (touch (R p) (R q)).card := card_biUnion_le
    _ ≤ ∑ _q ∈ P, (2:ℕ) := by
      refine sum_le_sum (fun q hq => ?_)
      obtain ⟨e,cp,big,he⟩ := other q hq
      exact twoContacts (fun x hx => ⟨(mem_Icc.mp (inside hx)).2,own x hx⟩) he cp big
    _ = 2*P.card := by simp [mul_comm]
  by_contra! h
  obtain ⟨T,subT,okT,hit⟩ := repair J sub (bound.trans h)
  exact bad (eliminate apart inside sep subT okT hit rest)

#print axioms twoContacts
#print axioms eliminate
#print axioms essential
end Gap287.G30
