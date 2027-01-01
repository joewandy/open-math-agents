import G41HBProjection

/-! Active moving moduli inherited from the nonexceptional part of the
actual CRT expansion. A selected subproduct only needs residues at its own
primes, even when the original label contains more factors. -/
noncomputable section
namespace Gap287.G41.HB.Shifts
open Finset Real
open scoped Classical
set_option maxHeartbeats 2000000

variable {v x : ℝ} {b : Forms} {i j q d c m n : ℕ}
  {H Y : Finset ℕ} {A : Roots.Assignment}

structure Modulus (b : Forms) (i : ℕ) (v : ℝ) (q c : ℕ) : Prop where
  sq : Squarefree q
  rank : (q.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ)
  root : ∀ p ∈ q.primeFactors, ∃ t ∈ range b.k, c+b.h t ≡ b.h i [MOD p]

theorem Modulus.dvd (g : Modulus b i v q c) (div : d ∣ q) : Modulus b i v d c := by
  have qp := Nat.pos_of_ne_zero g.sq.ne_zero
  refine ⟨g.sq.squarefree_of_dvd div,rankDvd qp div g.rank,?_⟩
  intro p hp
  obtain ⟨pr,dp,-⟩ := Nat.mem_primeFactors.mp hp
  exact g.root p (Nat.mem_primeFactors.mpr ⟨pr,dp.trans div,qp.ne'⟩)

theorem Modulus.ofProduct (pr : ∀ p ∈ H, Nat.Prime p) (sub : q ∣ ∏ p ∈ H, p)
    (mp : 0 < m) (small : ¬ Large.exceptional v m) (full : q ∣ m)
    (roots : ∀ p ∈ H, p ∣ q → ∃ t ∈ range b.k, c+b.h t ≡ b.h i [MOD p]) :
    Modulus b i v q c := by
  have sq := Word.squarefreeProduct (P:=H) pr
  refine ⟨sq.squarefree_of_dvd sub,inherited mp small full,?_⟩
  intro p hp
  obtain ⟨prime,dvd,-⟩ := Nat.mem_primeFactors.mp hp
  have mem := Nat.mem_primeFactors.mpr ⟨prime,dvd.trans sub,sq.ne_zero⟩
  rw [Nat.primeFactors_prod pr] at mem
  exact roots p mem dvd

theorem Modulus.ofCRT (hj : j ∈ range b.k)
    (labels : ∀ t ∈ A, t.2 ∈ range b.k)
    (pr : ∀ p ∈ A.image Prod.fst ∪ Y, Nat.Prime p)
    (main : CRT.modulus b i A Y ∈ Large.mainRange x)
    (sub : q ∣ ∏ p ∈ A.image Prod.fst ∪ Y, p)
    (aux : ∀ t ∈ A, t.1 ∣ q → c+b.h t.2 ≡ b.h i [MOD t.1])
    (partner : ∀ p ∈ Y, p ∣ q → c+b.h j ≡ b.h i [MOD p]) :
    Modulus b i (log x) q c := by
  obtain ⟨hm,small⟩ := mem_filter.mp main
  have mp := (mem_Icc.mp (mem_sdiff.mp hm).1).1
  apply Modulus.ofProduct pr sub mp small (dvd_mul_of_dvd_right sub _)
  intro p hp dvd
  rcases mem_union.mp hp with a|y
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp a
    exact ⟨t.2,labels _ ht,aux t ht dvd⟩
  exact ⟨j,hj,partner p y dvd⟩

theorem Modulus.ofValid {a : Main.Data} {r : ℕ} (hj : j ∈ a.test.labels)
    (valid : Roots.Valid a r i j A) (pr : ∀ p ∈ Y, Nat.Prime p)
    (main : CRT.modulus a.b i A Y ∈ Large.mainRange x)
    (sub : q ∣ ∏ p ∈ A.image Prod.fst ∪ Y, p)
    (aux : ∀ t ∈ A, t.1 ∣ q → c+a.b.h t.2 ≡ a.b.h i [MOD t.1])
    (partner : ∀ p ∈ Y, p ∣ q → c+a.b.h j ≡ a.b.h i [MOD p]) :
    Modulus a.b i (log x) q c := by
  apply Modulus.ofCRT hj (fun _ ht => (mem_sdiff.mp (valid.mem _ ht).2).1) _ main sub aux partner
  intro p hp
  rcases mem_union.mp hp with u|y
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp u
    exact valid.pr t ht
  exact pr p y

theorem Modulus.ofGate {a : Main.Data} {r : ℕ} (hj : j ∈ a.test.labels)
    (valid : Roots.Valid a r i j A) (pr : ∀ p ∈ Y, Nat.Prime p)
    (main : CRT.modulus a.b i A Y ∈ Large.mainRange x)
    (sub : q ∣ ∏ p ∈ A.image Prod.fst ∪ Y, p)
    (gate : CRT.Gate a.b i j A Y n) (res : c ≡ a.b.c i*n [MOD q]) :
    Modulus a.b i (log x) q c := by
  apply Modulus.ofValid hj valid pr main sub
  · exact fun t ht dv => ((res.of_dvd dv).add_right _).trans (gate.2.1 t ht)
  exact fun p hp dv => ((res.of_dvd dv).add_right _).trans (gate.2.2 p hp)

theorem Modulus.price (g : Modulus b i v q c) (h : Marked.Height b.k v) :
    (q.divisors.card:ℝ) ≤ cost v :=
  costOfRank h g.sq g.rank

#print axioms Modulus.dvd
#print axioms Modulus.ofProduct
#print axioms Modulus.ofCRT
#print axioms Modulus.ofValid
#print axioms Modulus.ofGate
#print axioms Modulus.price
end Gap287.G41.HB.Shifts
end
