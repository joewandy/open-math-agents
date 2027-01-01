import G41WordJoint

/-! At fixed auxiliary assignment and fixed marks, the complete modulus
recovers both retained words. -/
noncomputable section
namespace Gap287.G41.Word
open Finset Rosser
open scoped Classical
set_option maxHeartbeats 2000000

variable {S L J Q : Finset ℕ} {s l : List ℕ} {u v : Bool} {D E : ℝ}

theorem recover (b : Blocks S L J) (sub : Q ⊆ S)
    (hs : s ∈ rules S u D) (hl : l ∈ rules L v E) (d : Disjoint Q s.toFinset) :
    (modulus Q s l J).primeFactors ∩ (S \ Q) = s.toFinset ∧
    (modulus Q s l J).primeFactors ∩ L = l.toFinset := by
  rw [modulusFactors b sub hs hl d,support]
  have t := subset hs
  have q := subset hl
  constructor
  · ext p
    simp only [mem_inter,mem_sdiff,mem_union]
    constructor
    · rintro ⟨((h|h)|h)|h,hp,ne⟩
      · exact (ne h).elim
      · exact h
      · exact (disjoint_left.mp b.ranges hp (q h)).elim
      exact (disjoint_left.mp b.fresh (mem_union_left _ hp) h).elim
    intro h
    exact ⟨Or.inl (Or.inl (Or.inr h)),t h,disjoint_right.mp d h⟩
  ext p
  simp only [mem_inter,mem_union]
  constructor
  · rintro ⟨((h|h)|h)|h,hp⟩
    · exact (disjoint_right.mp b.ranges hp (sub h)).elim
    · exact (disjoint_right.mp b.ranges hp (t h)).elim
    · exact h
    exact (disjoint_left.mp b.fresh (mem_union_right _ hp) h).elim
  intro h
  exact ⟨Or.inl (Or.inr h),q h⟩

def pairs (Q S L : Finset ℕ) (u v : Bool) (D E : ℝ) :=
  ((rules S u D).filter fun s => Disjoint Q s.toFinset) ×ˢ rules L v E

theorem pairInjective (b : Blocks S L J) (sub : Q ⊆ S) (u v : Bool) (D E : ℝ) :
    Set.InjOn (fun w : List ℕ × List ℕ => modulus Q w.1 w.2 J) (↑(pairs Q S L u v D E)) := by
  intro x hx y hy e
  obtain ⟨f,g⟩ := mem_product.mp hx
  obtain ⟨a,c⟩ := mem_product.mp hy
  obtain ⟨f',d⟩ := mem_filter.mp f
  obtain ⟨a',r⟩ := mem_filter.mp a
  have t := recover b sub f' g d
  have z := recover b sub a' c r
  change modulus Q x.1 x.2 J = modulus Q y.1 y.2 J at e
  rw [e] at t
  exact Prod.ext (injective S u D f' a' (t.1.symm.trans z.1))
    (injective L v E g c (t.2.symm.trans z.2))

theorem filtered (Q S L J : Finset ℕ) (u v : Bool) (D E : ℝ) :
    (∑ s ∈ rules S u D, ∑ l ∈ rules L v E, entry Q s l J) =
    ∑ w ∈ pairs Q S L u v D E, sign w.1 w.2 / ((modulus Q w.1 w.2 J).totient:ℝ) := by
  rw [pairs,sum_product,sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases d : Disjoint Q s.toFinset
  · simp only [entry,d,if_true]
  simp [entry,d]

#print axioms recover
#print axioms pairInjective
#print axioms filtered
end Gap287.G41.Word
