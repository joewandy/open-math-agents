import G41CRTGate

/-! A single reduced residue for compatible moving constraints.
The complete modulus uses the union of prime supports. Its totient
and the denominator identities also hold without compatibility. -/
noncomputable section
namespace Gap287.G41.CRT
open Finset Setup Roots
open scoped Classical
set_option maxHeartbeats 1900000

variable {b : Forms} {i j v p w a : ℕ} {A : Assignment} {Y P : Finset ℕ}

private lemma freshPrime (pp : p.Prime) (fresh : p ∉ P)
    (pr : ∀ q ∈ P, q.Prime) (cp : p.Coprime w) :
    p.Coprime (w * ∏ q ∈ P, q) :=
  Nat.coprime_mul_iff_right.mpr ⟨cp,Nat.coprime_prod_right_iff.mpr fun q h =>
    (Nat.coprime_primes pp (pr q h)).mpr fun e => fresh (e.symm ▸ h)⟩

private theorem combine {R : ℕ → ℕ → Prop} (unit : a.Coprime w)
    (pr : ∀ p ∈ P, p.Prime) (cop : ∀ p ∈ P, p.Coprime w)
    (roots : ∀ p ∈ P, ∃ r : ℕ, r.Coprime p ∧ ∀ u, R p u ↔ u ≡ r [MOD p]) :
    ∃ r : ℕ, r.Coprime (w * ∏ p ∈ P, p) ∧ r ≡ a [MOD w] ∧
      ∀ u, u ≡ a [MOD w] ∧ (∀ p ∈ P, R p u) ↔ u ≡ r [MOD w * ∏ p ∈ P, p] := by
  induction P using Finset.induction_on with
  | empty =>
    rw [prod_empty,mul_one]
    exact ⟨a,unit,Nat.ModEq.refl _,fun u => by simp⟩
  | @insert p P fresh ih =>
    have rest : ∀ q ∈ P, q.Prime := fun q h => pr q (mem_insert_of_mem h)
    have cp := freshPrime (pr p (mem_insert_self ..)) fresh rest (cop p (mem_insert_self ..))
    obtain ⟨l,hl,left⟩ := roots p (mem_insert_self ..)
    obtain ⟨r,hr,base,right⟩ := ih rest (fun q h => cop q (mem_insert_of_mem h))
      (fun q h => roots q (mem_insert_of_mem h))
    let t := Nat.chineseRemainder cp l r
    rw [prod_insert fresh,mul_left_comm w p]
    have tw := (t.property.2.of_dvd (dvd_mul_right w _)).trans base
    refine ⟨t.val,Nat.coprime_mul_iff_right.mpr
      ⟨Marked.unitLift t.property.1 hl,Marked.unitLift t.property.2 hr⟩,tw,?_⟩
    intro u
    rw [← Nat.modEq_and_modEq_iff_modEq_mul cp]
    constructor
    · rintro ⟨h,g⟩
      exact ⟨((left u).mp (g p (mem_insert_self ..))).trans t.property.1.symm,
        ((right u).mp ⟨h,fun q m => g q (mem_insert_of_mem m)⟩).trans t.property.2.symm⟩
    · rintro ⟨h,g⟩
      obtain ⟨e,v⟩ := (right u).mpr (g.trans t.property.2)
      refine ⟨e,?_⟩
      intro q m
      obtain rfl|hq := mem_insert.mp m
      · exact (left u).mpr (h.trans t.property.1)
      · exact v q hq

private def AtPrime (b : Forms) (i j : ℕ) (A : Assignment) (Y : Finset ℕ)
    (p u : ℕ) : Prop :=
  (∀ x ∈ A, x.1 = p → b.c i*u + b.h x.2 ≡ b.h i [MOD p]) ∧
  (p ∈ Y → b.c i*u + b.h j ≡ b.h i [MOD p])

private lemma gatePrimes (u : ℕ) :
    Gate b i j A Y u ↔ u ≡ b.T i b.r [MOD F b i] ∧
      ∀ p ∈ A.image Prod.fst ∪ Y, AtPrime b i j A Y p u := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro p _
    refine ⟨?_,h.2.2 p⟩
    intro x hx e
    rw [← e]
    exact h.2.1 x hx
  · rintro ⟨h,g⟩
    exact ⟨h,fun x hx => (g x.1 (mem_union_left _ (mem_image_of_mem _ hx))).1 x hx rfl,
      fun p hp => (g p (mem_union_right _ hp)).2 hp⟩

private lemma totientProduct (pr : ∀ p ∈ P, p.Prime) (cop : ∀ p ∈ P, p.Coprime w) :
    (w * ∏ p ∈ P, p).totient = w.totient * ∏ p ∈ P, (p-1) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P fresh ih =>
    have pp := pr p (mem_insert_self ..)
    have rest : ∀ q ∈ P, q.Prime := fun q h => pr q (mem_insert_of_mem h)
    have cp := freshPrime pp fresh rest (cop p (mem_insert_self ..))
    rw [prod_insert fresh,prod_insert fresh,mul_left_comm w p,Nat.totient_mul cp,
      Nat.totient_prime pp,ih rest (fun q h => cop q (mem_insert_of_mem h))]
    ac_rfl

variable (s : Genuine b v) (hi : i ∈ range b.k) (hj : j ∈ range b.k) (ne : i ≠ j)
variable (labs : ∀ x ∈ A, x.2 ∈ range b.k \ {i,j})
variable (pr : ∀ p ∈ A.image Prod.fst ∪ Y, p.Prime ∧ Z b.k < p ∧ p ≠ v)
variable (disj : Disjoint (A.image Prod.fst) Y)
variable (inj : Set.InjOn Prod.fst (↑A : Set (ℕ × ℕ)))
include disj inj in
theorem splitModulus (b : Forms) (i : ℕ) :
    modulus b i A Y = F b i * (∏ x ∈ A, x.1) * ∏ p ∈ Y, p := by
  rw [modulus,prod_union disj,prod_image inj,mul_assoc]

include s hi pr

theorem positive : 0 < modulus b i A Y :=
  Nat.mul_pos (Nat.mul_pos (slopeRange b hi).1 ((Nat.zero_le _).trans_lt s.interval.2))
    (prod_pos fun p h => (pr p h).1.pos)

theorem totient :
    (modulus b i A Y).totient =
      (F b i).totient * ∏ p ∈ A.image Prod.fst ∪ Y, (p-1) :=
  totientProduct (fun p h => (pr p h).1)
    (fun p h => (free s hi (pr p h).1 (pr p h).2.1).2)

theorem denominator (L : ℝ) :
    L / ((modulus b i A Y).totient:ℝ) =
      L / ((F b i).totient:ℝ) * ∏ p ∈ A.image Prod.fst ∪ Y, 1/((p:ℝ)-1) := by
  have e : (↑(∏ p ∈ A.image Prod.fst ∪ Y, (p-1):ℕ):ℝ) =
      ∏ p ∈ A.image Prod.fst ∪ Y, ((p:ℝ)-1) := by
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro p h
    rw [Nat.cast_sub (pr p h).1.pos,Nat.cast_one]
  rw [totient s hi pr,Nat.cast_mul,e]
  simp only [div_eq_mul_inv,mul_inv,prod_inv_distrib,one_mul,mul_assoc]

include disj inj in
theorem splitDenominator (L : ℝ) :
    L / ((modulus b i A Y).totient:ℝ) =
      L / ((F b i).totient:ℝ) * (∏ x ∈ A, 1/((x.1:ℝ)-1)) * ∏ p ∈ Y, 1/((p:ℝ)-1) := by
  rw [denominator s hi pr,prod_union disj,prod_image inj,mul_assoc]

include hj ne labs disj inj

private lemma targets :
    ∀ p ∈ A.image Prod.fst ∪ Y, ∃ r : ℕ, r.Coprime p ∧
      ∀ u, AtPrime b i j A Y p u ↔ u ≡ r [MOD p] := by
  intro p hp
  obtain ⟨r,_,spec⟩ := primeRoots s hi (pr p hp).1 (pr p hp).2.1
  rcases mem_union.mp hp with a|y
  · have miss := disjoint_left.mp disj a
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨hl,skip⟩ := mem_sdiff.mp (labs x hx)
    have dif : x.2 ≠ i := fun e => skip (by simp [e])
    obtain ⟨_,pos,eq,_⟩ := spec x.2 hl
    refine ⟨r x.2,pos dif,?_⟩
    intro u
    rw [← eq]
    refine ⟨fun h => h.1 x hx rfl,fun h => ⟨?_,fun m => False.elim (miss m)⟩⟩
    intro z hz e
    have ze : z = x := inj hz hx e
    rw [ze]
    exact h
  · have miss : p ∉ A.image Prod.fst := fun m => disjoint_left.mp disj m y
    obtain ⟨_,pos,eq,_⟩ := spec j hj
    refine ⟨r j,pos ne.symm,?_⟩
    intro u
    rw [← eq]
    exact ⟨fun h => h.2 y,fun h =>
      ⟨fun x hx e => False.elim (miss (mem_image.mpr ⟨x,hx,e⟩)),fun _ => h⟩⟩

theorem residue :
    ∃ r : ℕ, r.Coprime (modulus b i A Y) ∧ r ≡ b.T i b.r [MOD F b i] ∧
      (∀ u, Gate b i j A Y u ↔ u ≡ r [MOD modulus b i A Y]) ∧
      (∀ t, zone b i j A Y t = Marked.classSet (modulus b i A Y) r t) := by
  obtain ⟨r,unit,base,eq⟩ := combine (w := F b i) (s.reduced hi).1
    (fun p h => (pr p h).1) (fun p h => (free s hi (pr p h).1 (pr p h).2.1).2)
    (targets s hi hj ne labs pr disj inj)
  have g (u) : Gate b i j A Y u ↔ u ≡ r [MOD modulus b i A Y] :=
    (gatePrimes u).trans (eq u)
  refine ⟨r,unit,base,g,?_⟩
  intro t
  ext u
  rw [zone,Marked.classSet,mem_filter,mem_filter,g]

#print axioms splitModulus
#print axioms positive
#print axioms totient
#print axioms denominator
#print axioms splitDenominator
#print axioms residue
end Gap287.G41.CRT
