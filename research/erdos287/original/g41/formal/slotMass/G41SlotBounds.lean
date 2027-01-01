import G41RefSlots
import G41Truncation

/-! Both actual product constraints depend on exactly the same ordinary
slots. On either side the other cut positions lie over E or a single
additional label. The empty support handles incompatible lengths. -/
noncomputable section
namespace Gap287.G41.Slots
open Finset Univariate Real
open scoped Classical
set_option maxHeartbeats 2200000

variable {k : ℕ} {E : Finset ℕ} {l r : Option ℕ} {a : Main.Data}

/-- A shared short coordinate has only one draw, in its false slot. -/
def O (k : ℕ) (E : Finset ℕ) (l r : Option ℕ) : Finset (Idx k) :=
  univ.filter fun t => t.2 = false ∧ t.1.val ∉ E ∧ l ≠ some t.1.val ∧ r ≠ some t.1.val

private lemma ordinary {t : Idx k} (ht : t ∈ O k E l r) : label E l r t = .ordinary := by
  obtain ⟨b,h,n,p⟩ := (mem_filter.mp ht).2
  simp [label,b,h,n,p]

private lemma cardBy (s : Finset (Idx k)) (D : Finset ℕ) (f : ℕ → Bool)
    (h : ∀ t ∈ s, t.1.val ∈ D ∧ t.2 = f t.1.val) : s.card ≤ D.card := by
  apply card_le_card_of_injOn (fun t => t.1.val) (fun t ht => (h t ht).1)
  intro x hx y hy eq
  change x.1.val = y.1.val at eq
  apply Prod.ext (Fin.ext eq)
  rw [(h x hx).2,(h y hy).2,eq]

theorem ordinaryCount (k : ℕ) (E : Finset ℕ) (l r : Option ℕ) :
    (O k E l r).card ≤ k := by
  apply le_trans (cardBy _ (range k) (fun _ => false) ?_) (card_range _).le
  exact fun t ht => ⟨mem_range.mpr t.1.isLt,(mem_filter.mp ht).2.1⟩

private lemma extras (s : Finset (Idx k)) (f : ℕ → Bool) (u : Option ℕ)
    (count : E.card ≤ 2)
    (h : ∀ t ∈ s, t.2 = f t.1.val ∧ (t.1.val ∈ E ∨ u = some t.1.val)) :
    s.card ≤ 4 := by
  have cap := card_insert_le (u.getD 0) E
  apply le_trans (cardBy _ (insert (u.getD 0) E) f ?_) (by omega)
  intro t ht
  obtain ⟨b,d⟩ := h t ht
  refine ⟨mem_insert.mpr ?_,b⟩
  rcases d with p|p
  · exact Or.inr p
  · exact Or.inl (by rw [p]; rfl)

private lemma short {t : Idx a.b.k} {m : ℕ} (h : m ∈ small a E l r t)
    (p : label E l r t = .ordinary ∨ label E l r t = .marked ∨ label E l r t = .mixed) :
    log (m:ℝ) ≤ a.v / 10^14 := by
  unfold small at h
  rcases p with p|p|p
  · rw [p,exactSet] at h
    exact (Polynomial.ordinaryBound (mem_filter.mp h).1).2
  · rw [p,exactSet] at h
    exact (Polynomial.ordinaryBound (mem_filter.mp h).1).2
  · simp [p,exactSet] at h

theorem cutL (a : Main.Data) (l r : Option ℕ) (count : E.card ≤ 2) :
    Truncation.Cut (small a E l r) a.v (O a.b.k E l r) (L a.b.k l) := by
  constructor
  · intro t ht
    obtain ⟨b,_,n,_⟩ := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,b,n⟩
  · apply extras _ (fun _ => false) r count
    intro t ht
    obtain ⟨hl,no⟩ := mem_sdiff.mp ht
    obtain ⟨b,n⟩ := (mem_filter.mp hl).2
    refine ⟨b,?_⟩
    by_contra! hn
    exact no (mem_filter.mpr ⟨mem_univ _,b,hn.1,n,hn.2⟩)
  · intro t ht m hm
    obtain ⟨b,n⟩ := (mem_filter.mp (mem_sdiff.mp ht).1).2
    apply short hm
    by_cases e : t.1.val ∈ E
    · right; left; simp [label,b,e,n]
    · by_cases u : r = some t.1.val
      · right; right; simp [label,b,e,n,u]
      · left; simp [label,b,e,n,u]

private lemma rightBit {t : Idx k} (ht : t ∈ A k E r) :
    t.2 = decide (t.1.val ∈ E) := by
  have h := (mem_filter.mp ht).2.1
  exact Bool.eq_iff_iff.mpr (by simpa using h)

theorem cutA (a : Main.Data) (l r : Option ℕ) (count : E.card ≤ 2) :
    Truncation.Cut (small a E l r) a.v (O a.b.k E l r) (A a.b.k E r) := by
  constructor
  · intro t ht
    obtain ⟨b,h,_,p⟩ := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,by simp [b,h],p⟩
  · apply extras _ (fun i => decide (i ∈ E)) l count
    intro t ht
    obtain ⟨ha,no⟩ := mem_sdiff.mp ht
    have b := rightBit ha
    have u := (mem_filter.mp ha).2.2
    refine ⟨b,?_⟩
    by_contra! hn
    exact no (mem_filter.mpr ⟨mem_univ _,by simpa [hn.1] using b,hn.1,hn.2,u⟩)
  · intro t ht m hm
    have ha := (mem_sdiff.mp ht).1
    have b := rightBit ha
    have u := (mem_filter.mp ha).2.2
    apply short hm
    by_cases e : t.1.val ∈ E
    · right; left; simp [label,b,e,u]
    · by_cases n : l = some t.1.val
      · right; right; simp [label,b,e,n,u]
      · left; simp [label,b,e,n,u]

/-- Uniformly in both possible long positions, including marks, mismatches
and dummy positions. The error-prime comparison uses the larger support. -/
theorem massBounds (u : Estimates a) (count : E.card ≤ 2) (l r : Option ℕ) :
    base a E l r - base a E l r / 10^9 -
      (2*(a.b.k:ℝ))^2 / Setup.Z a.b.k * top a E l r ≤ mass a E l r ∧
      mass a E l r ≤ base a E l r := by
  let f := label (k := a.b.k) E l r
  have h := Truncation.compare (u.support f) (dominant a f u.hp)
    (u.control f (O a.b.k E l r) (ordinaryCount _ _ _ _) (fun _ ht => ordinary ht))
    (cutL a l r count) (cutA a l r count)
  have e : (Fintype.card (Idx a.b.k):ℝ) = 2*(a.b.k:ℝ) := by
    simp [Idx,Fintype.card_prod,mul_comm]
  rw [e] at h
  exact h

#print axioms ordinaryCount
#print axioms cutL
#print axioms cutA
#print axioms massBounds
end Gap287.G41.Slots
