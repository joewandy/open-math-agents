import G41RootRange

/-! Distinct roots for the genuine forms give a deterministic selector at
every integer. Any unsupported assignment would require two different
values of that selector at a common prime. -/
noncomputable section
namespace Gap287.G41.Roots
open Finset Rounding Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 2400000

variable {k R v i j : ℕ} {V : ℝ} {b : Forms} {a : Main.Data} {P : Finset ℕ}

private lemma selector (s : Setup.Genuine b v) (V : ℝ) (t : ℕ) :
    ∃ f : ℕ → ℕ, ∀ p ∈ Rosser.short (Setup.Z b.k) v V, ∀ q ∈ range b.k,
      q = f p ↔ p ∣ b.T q t := by
  have pick (p : ℕ) (hp : p ∈ Rosser.short (Setup.Z b.k) v V) :
      ∃ l : ℕ, ∀ q ∈ range b.k, q = l ↔ p ∣ b.T q t := by
    obtain ⟨pr,z,_⟩ := Rosser.blockSpec.mp hp
    have free : ¬p ∣ b.D := by
      intro d
      have le := ((s.primes pr).1.mp (s.fixed pr d).1).1
      exact z.not_ge (Nat.le_floor le)
    obtain ⟨r,inj,_,e⟩ := allRoots s pr free
    by_cases hit : ∃ i : Fin b.k, p ∣ b.T i.val t
    · obtain ⟨i,d⟩ := hit
      refine ⟨i.val,fun q hq => ⟨fun eq => eq.symm ▸ d,?_⟩⟩
      intro dq
      let j : Fin b.k := ⟨q,mem_range.mp hq⟩
      exact congrArg Fin.val (inj (((e j t).mp dq).symm.trans ((e i t).mp d)))
    exact ⟨b.k,fun q hq => ⟨fun eq => ((mem_range.mp hq).ne eq).elim,
      fun d => (hit ⟨⟨q,mem_range.mp hq⟩,d⟩).elim⟩⟩
  choose! f good using pick
  exact ⟨f,good⟩

private lemma polynomial {T : ℕ → ℕ → ℕ} {f : ℕ → ℕ} {t : ℕ}
    (sub : ∀ m ∈ rows k V R none, support m ⊆ P)
    (agree : ∀ p ∈ P, ∀ q ∈ range k, q = f p ↔ p ∣ T q t) (E : Finset ℕ) :
    poly k V R T none E t = raw k V R E f := by
  apply sum_congr rfl
  intro m hm
  have sqr := rowSquarefree hm
  rw [prod_mul_distrib,rowWeight,termAt,support_eq sqr,prod_biUnion (support_split sqr)]
  congr 1
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro p hp
  have member : p ∈ support m := by
    rw [support_eq sqr]
    exact mem_biUnion.mpr ⟨i,mem_univ _,hp⟩
  have o := (owner_iff sqr (Nat.prime_of_mem_primeFactors hp)).mpr (Nat.dvd_of_mem_primeFactors hp)
  simp only [o,atSome,Polynomial.factor,agree p (sub m hm member) i.val (mem_range.mpr i.isLt)]

theorem sampleEquation (s : Setup.Genuine a.b v)
    (sub : ∀ m ∈ rows a.b.k a.v a.R none, support m ⊆ Rosser.short (Setup.Z a.b.k) v a.v)
    (i j t : ℕ) :
    (a.unmarked {i,j} t)^2 = ∑ A ∈ joins (family a.b.k a.v a.R {i,j}),
      convolution (family a.b.k a.v a.R {i,j}) (coeff a.b.k a.v a.R {i,j}) A * actual a A t := by
  obtain ⟨f,agree⟩ := selector s a.v t
  rw [Main.Data.unmarked,polynomial sub agree,rawSquare]
  apply sum_congr rfl
  intro A ha
  congr 1
  apply prod_congr rfl
  intro x hx
  obtain ⟨p,q⟩ := (joinedValid sub ha).mem x hx
  exact if_congr (agree x.1 p x.2 (mem_sdiff.mp q).1) rfl rfl

#print axioms sampleEquation
end Gap287.G41.Roots
