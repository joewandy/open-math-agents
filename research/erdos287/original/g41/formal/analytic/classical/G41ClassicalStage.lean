import G41ClassicalKept
import G41SheetModulus

/-! A nonempty retained sheet of actual Rosser words gives the full
Stage data, including its exact divisor cutoff. The auxiliary residue
is fixed for each assignment. The same choice identifies the signed
arithmetic entry on every original record. -/
noncomputable section
namespace Gap287.G41.Slot.Deal
open Finset Real Setup Rosser
open scoped Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {m l v i j n h : ℕ} {a : Main.Data} {x : ℝ}
  {A : Finset (Record m l)} {q d : Roots.Assignment → ℕ}
  {t : Record m l} {s : List ℕ}

theorem kept_arithmetic (g : Genuine a.b v) (hi : i ∈ a.test.labels)
    (w : Cut.Kept a v i j x t s)
    (size : t.1.card = n ∧ s.length = h) (eq : auxiliary t.2 = Smooth.auxMod t.1) :
    cheap x (F a.b i) n h m l ∧
    (t.2 .short).divisors.card = 2^h ∧ (auxiliary t.2).divisors.card = 2^n ∧
    (∀ k ∈ slots m l, Nat.Prime (t.2 k)) ∧ Squarefree (whole t.2) := by
  obtain ⟨ok,nd,sh,⟨_,allow,hw⟩,main⟩ := w
  obtain ⟨a₀,hl⟩ := mem_product.mp hw
  obtain ⟨hs,dis⟩ := mem_filter.mp a₀
  have prod : (∏ p ∈ (primes t.2).toFinset, p) = (primes t.2).prod := by
    simpa using List.prod_toFinset (fun n : ℕ => n) nd
  have qeq : CRT.modulus a.b i t.1
      (Term.primes (s,late t.2) (primes t.2).toFinset) = F a.b i * whole t.2 := by
    rw [(measure g hi ok nd allow hw).1,whole_eq,← auxiliary,eq,sh]
  have range := (actual_range g hi ok t.2 x nd allow hw eq sh rfl).mp (by rw [qeq]; exact main)
  have sq := Word.modulusSquarefree allow.blocks (Word.projected ok) hs hl dis
  rw [Word.modulus,prod] at sq
  have spr : ∀ p ∈ s.toFinset, Nat.Prime p :=
    fun p hp => (blockSpec.mp ((ruleSpec.mp hs).1 p (List.mem_toFinset.mp hp))).1
  have apr : ∀ p ∈ t.1.image Prod.fst, Nat.Prime p :=
    fun _ hp => (blockSpec.mp (Word.projected ok hp)).1
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← size.1,← size.2]
    exact range.2.2
  · have ss : (∏ p ∈ s.toFinset, p) = s.prod := by
      simpa using List.prod_toFinset (fun n : ℕ => n) (Word.unique hs)
    have sn : s.Nodup := Word.unique hs
    rw [sh,← ss,prime_count spr,prod_const,List.toFinset_card_of_nodup sn,size.2]
  · rw [eq,Smooth.auxMod,prime_count apr,prod_const,card_image_of_injOn ok.inj,size.1]
  · intro k hk
    rcases List.mem_append.mp hk with mk|lk
    · exact (allow.marks _ (List.mem_toFinset.mpr (List.mem_map_of_mem mk))).1
    exact (blockSpec.mp ((ruleSpec.mp hl).1 _ (List.mem_map_of_mem lk))).1
  rw [whole_eq,← auxiliary,eq,sh]
  exact sq

theorem kept_test (g : Genuine a.b v) (hi : i ∈ a.test.labels)
    (hj : j ∈ a.test.labels) (ne : i ≠ j) (w : Cut.Kept a v i j x t s)
    {b : Roots.Assignment → ℕ} (u : Smooth.AuxClass a i j t.1 (b t.1)) :
    (F a.b i * a.b.c i * (Smooth.signedRoot a.b i j).natAbs).Coprime (coreSize t.2) ∧
    ∀ r, Center.test a i j t.1 (Term.primes (s,late t.2) (primes t.2).toFinset) r =
      test a i j b t r := by
  obtain ⟨ok,nd,sh,⟨_,allow,hw⟩,_⟩ := w
  have h := Smooth.AuxClass.actual g hi hj ne ok u allow hw
  have cp : Smooth.partnerMod (Term.primes (s,late t.2) (primes t.2).toFinset) =
      coreSize t.2 := Slot.partner g hi ok nd allow hw sh
  dsimp only at h
  rw [cp] at h
  exact ⟨Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_mul_iff_left.mp h.1.main).1,h.1.den⟩,h.1.num⟩,h.2⟩

theorem stage_of_kept (g : Genuine a.b v) (hi : i ∈ a.test.labels)
    (hj : j ∈ a.test.labels) (ne : i ≠ j) (nonempty : A.Nonempty)
    (s : Record m l → List ℕ) (words : ∀ t ∈ A, Cut.Kept a v i j x t (s t))
    (size : ∀ t ∈ A, t.1.card = n ∧ (s t).length = h)
    (al : Aligned A q d) (aux : ∀ t ∈ A, auxiliary t.2 = Smooth.auxMod t.1) :
    ∃ b, Stage a v i j x A q d b ∧ (∀ t ∈ A, Squarefree (whole t.2)) ∧
      ∀ t ∈ A, ∀ r, Center.test a i j t.1
        (Term.primes (s t,late t.2) (primes t.2).toFinset) r = test a i j b t r := by
  have e (E : Roots.Assignment) : ∃ b, Roots.Valid a v i j E → Smooth.AuxClass a i j E b := by
    by_cases ok : Roots.Valid a v i j E
    · obtain ⟨b,h⟩ := Smooth.auxiliary g hi hj ne ok
      exact ⟨b,fun _ => h⟩
    exact ⟨0,fun h => (ok h).elim⟩
  let b := fun E => Classical.choose (e E)
  have arith t ht := kept_arithmetic g hi (words t ht) (size t ht) (aux t ht)
  have tests t ht := kept_test g hi hj ne (words t ht) (b:=b)
    (Classical.choose_spec (e t.1) (words t ht).1)
  have valid : ∀ E ∈ A.image Prod.fst, Roots.Valid a v i j E := by
    intro E he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact (words t ht).1
  obtain ⟨t,ht⟩ := nonempty
  have actual : Original x (F a.b i) (a.b.c i) (Smooth.signedRoot a.b i j) n h A :=
    ⟨(arith t ht).1,fun _ hk => (arith _ hk).2.1,fun _ hk => (arith _ hk).2.2.1,
     fun _ hk => (arith _ hk).2.2.2.1,fun _ hk => (tests _ hk).1⟩
  refine ⟨b,⟨g,hi,hj,ne,al,valid,fun E he => Classical.choose_spec (e E) (valid E he),
       ?_,n,h,actual⟩,fun _ hk => (arith _ hk).2.2.2.2,fun _ hk => (tests _ hk).2⟩
  intro E he
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  rw [← (al _ hz).1,← (al _ hz).2]
  exact aux _ hz

#print axioms kept_arithmetic
#print axioms kept_test
#print axioms stage_of_kept
end Gap287.G41.Slot.Deal
end
