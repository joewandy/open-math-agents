import G38Defect
import Mathlib.Data.Nat.PrimeFin

/-! The arithmetic assumption is a distinct good divisor at each site.
There is no hypothesis on the sample, positions of the sites or common multipliers. -/
namespace Gap287.G41
open Finset

variable {M num den : ℕ} {B : ℝ} {A X E : Finset ℕ} {p : ℕ → ℕ}

/-- A site may be used only if its prime divides the chosen denominator.
Count against the actual prime factors of that denominator, without multiplicities. -/
theorem siteCharge (good : ∀ x ∈ X, G32.GoodPrime M (p x) ∧ B < (p x : ℝ) ∧ p x ∣ x)
    (fresh : Set.InjOn p ↑X) (sub : A ⊆ Icc 2 M)
    (hs : (den:ℝ) * mass A = num) (hd : 0 < den) :
    (X ∩ A).card ≤ (den.primeFactors.filter (fun q : ℕ => B < (q : ℝ))).card := by
  apply card_le_card_of_injOn p
  · intro x hx
    obtain ⟨hX,hA⟩ := mem_inter.mp hx
    obtain ⟨hp,large,dvd⟩ := good x hX
    have factor := G38.denominator hp sub hs hd dvd hA
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp.1,factor,hd.ne'⟩,large⟩
  · intro x hx y hy eq
    exact fresh (mem_inter.mp hx).1 (mem_inter.mp hy).1 eq

/-- An edge is indexed by its left endpoint. -/
def sites (E : Finset ℕ) : Finset ℕ := E ∪ E.image (fun z => z+1)

/-- For disjoint edges count both ends of doubly hit edges. In particular the number of
edges is at most the number missed plus the number of large denominator primes. -/
theorem edgeCharge (sep : ∀ i ∈ E, ∀ j ∈ E, i < j → i+1 < j)
    (good : ∀ x ∈ sites E, G32.GoodPrime M (p x) ∧ B < (p x : ℝ) ∧ p x ∣ x)
    (fresh : Set.InjOn p ↑(sites E)) (sub : A ⊆ Icc 2 M)
    (hs : (den:ℝ) * mass A = num) (hd : 0 < den) :
    E.card + (E.filter (fun z => z ∈ A ∧ z+1 ∈ A)).card ≤
      (E.filter (fun z => z ∉ A ∧ z+1 ∉ A)).card +
      (den.primeFactors.filter (fun q : ℕ => B < (q : ℝ))).card := by
  let L := E.filter (fun z => z ∈ A)
  let R := E.filter (fun z => z+1 ∈ A)
  let D := E.filter (fun z => z ∈ A ∧ z+1 ∈ A)
  let U := E.filter (fun z => z ∉ A ∧ z+1 ∉ A)
  let rightSite := fun z : ℕ => z+1
  have disj : Disjoint L (R.image rightSite) := by
    apply disjoint_left.mpr
    intro z hz hr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    exact (lt_irrefl (y+1)) (sep y (mem_filter.mp hy).1 (y+1) (mem_filter.mp hz).1
      (Nat.lt_succ_self _))
  have incl : L ∪ R.image rightSite ⊆ sites E ∩ A := by
    intro z hz
    rcases mem_union.mp hz with l|r
    · obtain ⟨a,b⟩ := mem_filter.mp l
      exact mem_inter.mpr ⟨mem_union.mpr (Or.inl a),b⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp r
      obtain ⟨a,b⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨mem_union.mpr (Or.inr (mem_image.mpr ⟨y,a,rfl⟩)),b⟩
  have bound := (card_le_card incl).trans (siteCharge good fresh sub hs hd)
  have inj : Set.InjOn rightSite ↑R := fun _ _ _ _ e => Nat.add_right_cancel e
  rw [card_union_of_disjoint disj, card_image_of_injOn inj] at bound
  have both : D ⊆ L ∩ R := by
    intro z hz
    obtain ⟨a,b,c⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨a,b⟩,mem_filter.mpr ⟨a,c⟩⟩
  have cover : E ⊆ U ∪ (L ∪ R) := by
    intro z hz
    by_cases l : z ∈ A
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hz,l⟩))))
    by_cases r : z+1 ∈ A
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hz,r⟩))))
    exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hz,l,r⟩))
  have hc := (card_le_card cover).trans (card_union_le ..)
  have hb := card_le_card both
  have split := card_union_add_card_inter L R
  change E.card + D.card ≤ U.card + _
  omega

/-- Count all missed adjacent pairs strictly between the first and last denominators.
A site at the last denominator is necessarily hit. -/
theorem inSpan (sep : ∀ i ∈ E, ∀ j ∈ E, i < j → i+1 < j)
    (good : ∀ x ∈ sites E, G32.GoodPrime M (p x) ∧ B < (p x : ℝ) ∧ p x ∣ x)
    (fresh : Set.InjOn p ↑(sites E)) (sub : A ⊆ Icc 2 M)
    (hs : (den:ℝ) * mass A = num) (hd : 0 < den)
    (last : M ∈ A) (loc : ∀ z ∈ E, A.min' ⟨M,last⟩ < z ∧ z+1 ≤ M) :
    E.card ≤ ((Ioo (A.min' ⟨M,last⟩) M).filter
      (fun z => z+1 < M ∧ z ∉ A ∧ z+1 ∉ A)).card +
      (den.primeFactors.filter (fun q : ℕ => B < (q : ℝ))).card := by
  have inc : E.filter (fun z => z ∉ A ∧ z+1 ∉ A) ⊆
      (Ioo (A.min' ⟨M,last⟩) M).filter (fun z => z+1 < M ∧ z ∉ A ∧ z+1 ∉ A) := by
    intro z hz
    obtain ⟨h,a,b⟩ := mem_filter.mp hz
    obtain ⟨lo,hi⟩ := loc z h
    have lt : z+1 < M := lt_of_le_of_ne hi (fun e => b (e.symm ▸ last))
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo, (Nat.lt_succ_self z).trans lt⟩,lt,a,b⟩
  exact (Nat.le_add_right _ _).trans ((edgeCharge sep good fresh sub hs hd).trans
    (Nat.add_le_add_right (card_le_card inc) _))

#print axioms siteCharge
#print axioms edgeCharge
#print axioms inSpan
end Gap287.G41
