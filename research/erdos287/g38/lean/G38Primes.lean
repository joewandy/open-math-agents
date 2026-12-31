import G38Bridge
import Mathlib.Tactic.Choose

namespace Gap287.G38
open Finset
set_option maxHeartbeats 2000000

/-- Finite selection lemma from G23/propagate/Surplus.lean. -/
theorem pack (R : ℕ → ℕ → Prop) [DecidableRel R] (sym : ∀ {i j}, R i j → R j i)
    {K : ℕ} (s : Finset ℕ)
    (self : ∀ i ∈ s, R i i) (cap : ∀ i ∈ s, (s.filter (R i)).card ≤ K) :
    ∃ T ⊆ s, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ R i j) ∧ s.card ≤ K*T.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with h | ⟨i,hi⟩
    · subst s
      exact ⟨∅, Subset.refl _, by simp, by simp⟩
    let t := s.filter (fun j => ¬ R i j)
    have sub : t ⊆ s := filter_subset ..
    have missing : i ∉ t := fun h => (mem_filter.mp h).2 (self i hi)
    have smaller : t ⊂ s := ⟨sub, fun h => missing (h hi)⟩
    obtain ⟨T,hT,hsep,hc⟩ := ih t smaller (fun j h => self j (sub h))
      (fun j h => (card_le_card (filter_subset_filter (R j) sub)).trans (cap j (sub h)))
    refine ⟨insert i T, insert_subset hi (Subset.trans hT sub), ?_, ?_⟩
    · intro j hj l hl hne
      rcases mem_insert.mp hj with rfl | hjT <;> rcases mem_insert.mp hl with rfl | hlT
      · exact (hne rfl).elim
      · exact (mem_filter.mp (hT hlT)).2
      · exact fun h => (mem_filter.mp (hT hjT)).2 (sym h)
      · exact hsep j hjT l hlT hne
    · rw [card_insert_of_notMem (fun h => missing (hT h)), Nat.mul_succ]
      have split := card_filter_add_card_filter_not (s := s) (p := R i)
      have bound := cap i hi
      unfold t at hc
      omega

def Fresh (M R B : ℕ) : Prop :=
  ∃ (a b : ℕ) (Y : Finset ℕ) (p q : ℕ → ℕ),
    B < 3*Y.card ∧
    (∀ i ∈ Y, ∀ j ∈ Y, i < j → i+1 < j) ∧
    (∀ i ∈ Y, Site M R a b i ∧ G32.GoodPrime M (p i) ∧
      G32.GoodPrime M (q i) ∧ i = a*p i ∧ i+1 = b*q i ∧ p i ≠ q i) ∧
    (∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ p j ∧ q i ≠ q j)

theorem unitBound {Z : Finset ℕ} {p : ℕ → ℕ}
    (inj : ∀ i ∈ Z, ∀ j ∈ Z, p i = p j → i = j) (c : ℕ) :
    (Z.filter (fun j => c = p j)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ai,ci⟩ := mem_filter.mp hi
  obtain ⟨aj,cj⟩ := mem_filter.mp hj
  exact inj i ai j aj (ci.symm.trans cj)

theorem disjointPrimes {M R B : ℕ} (many : Many M R B) : Fresh M R B := by
  classical
  obtain ⟨a,b,Z,large,sep,each⟩ := many
  have choose (i : ℕ) : ∃ p q, i ∈ Z → G32.GoodPrime M p ∧ G32.GoodPrime M q ∧
      i = a*p ∧ i+1 = b*q := by
    by_cases hi : i ∈ Z
    · obtain ⟨p,q,e⟩ := (each i hi).2.2.2.1
      exact ⟨p,q,fun _ => e⟩
    · exact ⟨0,0,fun hz => False.elim (hi hz)⟩
  choose p q h using choose
  have ip (i : ℕ) (hi : i ∈ Z) (j : ℕ) (hj : j ∈ Z) (e : p i = p j) : i = j := by
    exact (h i hi).2.2.1.trans ((congrArg (a * ·) e).trans (h j hj).2.2.1.symm)
  have iq (i : ℕ) (hi : i ∈ Z) (j : ℕ) (hj : j ∈ Z) (e : q i = q j) : i = j := by
    exact Nat.add_right_cancel ((h i hi).2.2.2.trans ((congrArg (b * ·) e).trans (h j hj).2.2.2.symm))
  let rel := fun i j => i = j ∨ p i = q j ∨ q i = p j
  have sym {i j : ℕ} (t : rel i j) : rel j i := by
    rcases t with t|t|t
    · exact Or.inl t.symm
    · exact Or.inr (Or.inr t.symm)
    · exact Or.inr (Or.inl t.symm)
  have cap (i : ℕ) (_ : i ∈ Z) : (Z.filter (rel i)).card ≤ 3 := by
    let U := Z.filter (fun j => p i = q j)
    let V := Z.filter (fun j => q i = p j)
    have sub : Z.filter (rel i) ⊆ insert i (U ∪ V) := by
      intro j hj
      obtain ⟨z,t⟩ := mem_filter.mp hj
      rcases t with t|t|t
      · exact mem_insert.mpr (Or.inl t.symm)
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨z,t⟩))))
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨z,t⟩))))
    have l := (card_le_card sub).trans (card_insert_le _ _)
    have c := card_union_le U V
    have u : U.card ≤ 1 := unitBound iq (p i)
    have v : V.card ≤ 1 := unitBound ip (q i)
    omega
  obtain ⟨Y,ys,dif,bound⟩ := pack rel sym Z (fun _ _ => Or.inl rfl) cap
  refine ⟨a,b,Y,p,q,large.trans_le bound,fun i hi j hj => sep i (ys hi) j (ys hj),?_,?_⟩
  · intro i hi
    obtain ⟨hp,hq,l,r⟩ := h i (ys hi)
    refine ⟨each i (ys hi),hp,hq,l,r,?_⟩
    intro e
    have dl : p i ∣ i := ⟨a,l.trans (Nat.mul_comm a _)⟩
    have dr : p i ∣ i+1 := ⟨b,by rw [e,Nat.mul_comm]; exact r⟩
    exact (Nat.Prime.not_dvd_one hp.1) ((Nat.dvd_add_iff_right dl).mpr dr)
  · intro i hi j hj ne
    have diff := dif i hi j hj ne
    exact ⟨fun t => ne (ip i (ys hi) j (ys hj) t),fun t => diff (Or.inr (Or.inl t)),
      fun t => diff (Or.inr (Or.inr t)),fun t => ne (iq i (ys hi) j (ys hj) t)⟩

#print axioms pack
#print axioms unitBound
#print axioms disjointPrimes
end Gap287.G38
