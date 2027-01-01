import G41TiltSquare
import G41Univariate

/-! The actual short polynomial. Extend every pair of supports to one
common pool, then apply the square comparison with the original row weights. -/
noncomputable section
namespace Gap287.G41.Tilt
open Finset Rounding
open scoped Classical
set_option maxHeartbeats 2600000

variable {k R : ℕ} {E H : Finset ℕ}

private def pool (k : ℕ) (V : ℝ) (R : ℕ) :=
  (Polynomial.rows k V R none).biUnion support

private lemma allLarge (V : ℝ) (guard : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ R) :
    ∀ p ∈ pool k V R, k < p := by
  intro p hp
  obtain ⟨m,hm,h⟩ := mem_biUnion.mp hp
  have pp := Nat.prime_of_mem_primeFactors h
  by_contra! le
  have v := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h) (guard p pp le)
  rw [(rowCoprime hm).gcd_eq_one] at v
  exact pp.not_dvd_one v

private lemma common (k : ℕ) (V : ℝ) (R : ℕ) (E H : Finset ℕ) :
    hitModel k V R E H =
      quadratic (Polynomial.rows k V R none) E H (pool k V R) (rowWeight V none) := by
  unfold hitModel quadratic
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  apply congrArg (rowWeight V none m * rowWeight V none n * ·)
  have sub : support m ∪ support n ⊆ pool k V R :=
    union_subset (fun _ hp => mem_biUnion.mpr ⟨m,hm,hp⟩)
      (fun _ hp => mem_biUnion.mpr ⟨n,hn,hp⟩)
  change (∏ p ∈ support m ∪ support n, entry E H m n p) = _
  apply prod_subset sub
  intro p hp out
  obtain ⟨_,_,q⟩ := mem_biUnion.mp hp
  have pp := Nat.prime_of_mem_primeFactors q
  rw [entry,(owner_none (rowSquarefree hm) pp).mpr (fun u => out (mem_union_left _ u)),
    (owner_none (rowSquarefree hn) pp).mpr (fun u => out (mem_union_right _ u))]
  simp [Local.factor,Local.joint,Local.root,Local.active]

/-- Only primes in row supports need the wheel condition. No root
independence hypothesis on primes in a sampled progression is used. -/
theorem bounds (V : ℝ) (guard : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ R)
    (sub : E ⊆ range k) (ec : E.card = 2) (large : ∀ p ∈ H, k < p) :
    0 ≤ hitModel k V R E H ∧
    hitModel k V R E H ≤
      (∏ p ∈ H, ((p:ℝ)-2)/((p:ℝ)-k)) * Local.model k V R E none none := by
  rw [common,← empty k V R E,common k V R E ∅]
  have rough := allLarge V guard
  exact ⟨nonnegative _ sub ec rough H _,compare _ sub ec rough large _⟩

/-- At the two tested labels of the actual sample, all necessary
small primes are already excluded by R. -/
theorem pair {a : Main.Data} {i j : ℕ} (u : Univariate.Estimates a)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j)
    (large : ∀ p ∈ H, a.b.k < p) :
    0 ≤ hitModel a.b.k a.v a.R {i,j} H ∧
    hitModel a.b.k a.v a.R {i,j} H ≤
      (∏ p ∈ H, ((p:ℝ)-2)/((p:ℝ)-a.b.k)) *
        Local.model a.b.k a.v a.R {i,j} none none := by
  have kp : 1 ≤ a.b.k := le_trans (by decide) a.b.kLower
  have z : a.b.k ≤ Setup.Z a.b.k := by
    apply le_trans _ (Setup.belowZ a.b.size)
    simpa using Nat.pow_le_pow_right kp (show 1 ≤ 902*a.b.k by omega)
  exact bounds a.v (fun p pp le => u.primes p pp (le.trans z))
    (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp [ne]) large

#print axioms bounds
#print axioms pair
end Gap287.G41.Tilt
