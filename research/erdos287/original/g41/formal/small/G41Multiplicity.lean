import G41Arithmetic

/-! Multiplicity at a fixed positive complete modulus. Keep the ordered
marks, even when the same prime occurs more than once. The projection
of the auxiliary assignment is injective, and both retained words are
recovered after cancellation of the fixed progression factor. -/
noncomputable section
namespace Gap287.G41.Short
open Finset
open scoped Classical
set_option maxHeartbeats 2300000

variable {a : Main.Data} {v i j q L : ℕ} {A : Roots.Assignment}
variable {r : Term.Request} {J : Finset ℕ} {w u : Term.Pair}

theorem wordModulus (b : Term.Allowed a v r J) (h : Roots.Valid a v i j A)
    (m : w ∈ Term.words a v r A) :
    CRT.modulus a.b i A (Term.primes w J) =
      Setup.F a.b i * Word.modulus (A.image Prod.fst) w.1 w.2 J := by
  obtain ⟨hs,hl⟩ := mem_product.mp m
  obtain ⟨hu,d⟩ := mem_filter.mp hs
  rw [CRT.modulus,Term.union,Word.modulusEq b.blocks (Word.projected h) hu hl d]

theorem fixedWord (hi : i ∈ a.test.labels) (b : Term.Allowed a v r J)
    (h : Roots.Valid a v i j A) (qp : 0 < q)
    (m : w ∈ Term.words a v r A) (n : u ∈ Term.words a v r A)
    (f : CRT.modulus a.b i A (Term.primes w J) = q)
    (g : CRT.modulus a.b i A (Term.primes u J) = q) : w = u := by
  rw [wordModulus b h m] at f
  rw [wordModulus b h n] at g
  have wp : 0 < a.b.W := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [← f,Setup.F,z,mul_zero,zero_mul] at qp
    exact (lt_irrefl _ qp)
  have fp : 0 < Setup.F a.b i := Nat.mul_pos (Setup.slopeRange a.b hi).1 wp
  exact Word.pairInjective b.blocks (Word.projected h) r.early r.late
    (Rosser.shortLevel a.v) (r.d*a.v) m n (Nat.eq_of_mul_eq_mul_left fp (f.trans g.symm))

/-- Count the marks as an ordered tuple of divisors and the assignment as
a subset of all pairs of a prime divisor with a label. -/
theorem indexBound {k : ℕ} (U : Finset (List ℕ × Roots.Assignment)) (qp : 0 < q)
    (supp : ∀ x ∈ U, x.1.length = L ∧ (∀ p ∈ x.1, p ∈ q.divisors) ∧
      x.2 ⊆ q.primeFactors ×ˢ range k) :
    U.card ≤ q.divisors.card^(L+k) := by
  have inc : U ⊆ ((Marked.candidates L q).image List.ofFn) ×ˢ
      (q.primeFactors ×ˢ range k).powerset := by
    intro x hx
    obtain ⟨l,d,s⟩ := supp x hx
    refine mem_product.mpr ⟨?_,mem_powerset.mpr s⟩
    rw [← l]
    refine mem_image.mpr ⟨x.1.get,?_,List.ofFn_get _⟩
    exact Fintype.mem_piFinset.mpr fun n => d _ (List.get_mem _ n)
  apply (card_le_card inc).trans
  rw [card_product,card_powerset,card_product,card_range,pow_mul,pow_add]
  exact Nat.mul_le_mul (card_image_le.trans Marked.countCandidates.le)
    (Nat.pow_le_pow_left (Marked.divisorCount qp) k)

variable {F : Finset Roots.Assignment} {c : Roots.Assignment → ℝ}
variable {T : Finset (List ℕ)} {req : List ℕ → Term.Request}

theorem mult (hi : i ∈ a.test.labels) (e : Roots.Expansion a v i j F c)
    (qp : 0 < q) (len : L ≤ 5) (tlen : ∀ t ∈ T, t.length = L)
    (ok : ∀ t ∈ T, Term.Allowed a v (req t) t.toFinset) :
    (∑ t ∈ T, ∑ A ∈ F, ∑ w ∈ Term.words a v (req t) A,
      if CRT.modulus a.b i A (Term.primes w t.toFinset) = q then |c A| else 0) ≤
    Marked.loss a.b.k q * (1+a.v)^(2*a.b.k) := by
  let covers (x : List ℕ × Roots.Assignment) :=
    ∃ w ∈ Term.words a v (req x.1) x.2, CRT.modulus a.b i x.2 (Term.primes w x.1.toFinset) = q
  let U := (T ×ˢ F).filter covers
  have collapse : (∑ t ∈ T, ∑ A ∈ F, ∑ w ∈ Term.words a v (req t) A,
      if CRT.modulus a.b i A (Term.primes w t.toFinset) = q then |c A| else 0) =
      ∑ x ∈ U, |c x.2| := by
    unfold U
    rw [sum_filter,sum_product]
    apply sum_congr rfl
    intro t ht
    apply sum_congr rfl
    intro A hA
    rw [← sum_filter]
    by_cases hx : covers (t,A)
    · rw [if_pos hx]
      obtain ⟨w,m,f⟩ := hx
      apply sum_eq_single_of_mem w (mem_filter.mpr ⟨m,f⟩)
      intro u hu ne
      obtain ⟨n,g⟩ := mem_filter.mp hu
      exact (ne (fixedWord hi (ok t ht) (e.valid A hA) qp n m g f)).elim
    rw [if_neg hx]
    exact sum_eq_zero fun w hw => (hx ⟨w,mem_filter.mp hw⟩).elim
  have supp : ∀ x ∈ U, x.1.length = L ∧ (∀ p ∈ x.1, p ∈ q.divisors) ∧
      x.2 ⊆ q.primeFactors ×ˢ range a.b.k := by
    intro x hx
    obtain ⟨m,w,_,eq⟩ := mem_filter.mp hx
    obtain ⟨ht,hA⟩ := mem_product.mp m
    have h := e.valid x.2 hA
    have dvd (p) (hp : p ∈ x.2.image Prod.fst ∪ Term.primes w x.1.toFinset) : p ∣ q := by
      rw [← eq,CRT.modulus]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p) hp) _
    refine ⟨tlen _ ht,?_,?_⟩
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨dvd _ (mem_union_right _
        (mem_union_right _ (List.mem_toFinset.mpr hp))),qp.ne'⟩
    intro y hy
    exact mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.pr y hy,
      dvd _ (mem_union_left _ (mem_image_of_mem _ hy)),qp.ne'⟩,(mem_sdiff.mp (h.mem y hy).2).1⟩
  have cp : 0 ≤ (1+a.v)^(2*a.b.k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have count : (U.card:ℝ) ≤ (q.divisors.card:ℝ)^(L+a.b.k) := by
    exact_mod_cast indexBound U qp supp
  rw [collapse]
  apply (sum_le_card_nsmul _ _ ((q.divisors.card:ℝ)^2*(1+a.v)^(2*a.b.k)) ?_).trans
  · rw [nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right count (mul_nonneg (sq_nonneg _) cp)).trans
    rw [← mul_assoc,← pow_add,Marked.loss]
    have one : 1 ≤ (q.divisors.card:ℝ) := by
      exact_mod_cast (show 1 ≤ q.divisors.card from card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr qp.ne'⟩)
    have k := (Setup.sizeFacts a.b.size).1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by omega)) cp
  intro x hx
  have hA := (mem_product.mp (mem_filter.mp hx).1).2
  have bound : x.2.card ≤ q.primeFactors.card := by
    rw [← card_image_of_injOn (e.valid x.2 hA).inj]
    apply card_le_card
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact (mem_product.mp ((supp x hx).2.2 hy)).1
  have base : (2:ℝ)^x.2.card ≤ q.divisors.card := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) bound).trans (Marked.divisorCount qp)
  exact (e.bound x.2 hA).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) base 2) cp)

#print axioms wordModulus
#print axioms fixedWord
#print axioms indexBound
#print axioms mult
end Gap287.G41.Short
