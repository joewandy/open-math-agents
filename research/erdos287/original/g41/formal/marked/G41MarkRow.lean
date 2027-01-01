import G41MarkRange
import G41PrimeMean

/-! One ordinary row and one possibly long row, tested at label i.
Each excluded root contributes zero because its prime is below the test form. -/
noncomputable section
namespace Gap287.G41.Marked
open Finset Real Setup Length Rounding Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 2200000

variable {b : Forms} {i v M : ℕ} {r : Option ℕ} {m n : Fin b.k → ℕ}

def pairMean (i : ℕ) {k : ℕ} (m n : Fin k → ℕ) : ℝ :=
  ∏ p ∈ support m ∪ support n, Local.joint {i} p (owner m p) (owner n p)

def expected (b : Forms) (M : ℕ) : ℝ := Length.mass b M / ((b.W.totient:ℝ)/b.W)

def actualPair (b : Forms) (M i : ℕ) (m n : Fin b.k → ℕ) : ℝ :=
  ∑ u ∈ b.sample M, theta (b.T i u) * (term b.T m u * term b.T n u)

theorem testRoot (s : Genuine b v) {p : ℕ} (pr : p.Prime) (nd : ¬p ∣ b.D)
    (i t y : ℕ) : b.T i t ≡ b.T i y [MOD p] ↔ t ≡ y [MOD p] := by
  rw [s.modulus] at nd
  rw [s.forms]
  exact cancelForm pr nd

theorem thetaZero {p n : ℕ} (pp : p.Prime) (lt : p < n) (d : p ∣ n) : theta n = 0 := by
  have miss : ¬ n.Prime := fun np => lt.ne ((Nat.prime_dvd_prime_iff_eq pp np).mp d)
  rw [theta,if_neg miss]

variable (s : Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
variable (hi : i ∈ range b.k)
variable {L U : ℕ → ℝ}
variable (low : Weighted b.k v (x b M i 2.997) L)
variable (top : Weighted b.k v (x b M i 2.999) U)
variable (hm : m ∈ rows b.k (V b M) (b.W.lcm v) none)
variable (hn : n ∈ rows b.k (V b M) (b.W.lcm v) r)
include s big hi low top hm hn

theorem markedRow :
    |actualPair b M i m n - expected b M * pairMean i m n| ≤
      (2:ℝ)^(support m ∪ support n).card * (U (modulus b i m n) + L (modulus b i m n)) := by
  let P := support m ∪ support n
  let Q := modulus b i m n
  let j : Fin b.k := ⟨i,mem_range.mp hi⟩
  have lower : Q ∈ moduli v (x b M i 2.997) :=
    admissible s big hi hm hn (by norm_num) (by norm_num)
  have upper : Q ∈ moduli v (x b M i 2.999) :=
    admissible s big hi hm hn (by norm_num) (by norm_num)
  have good := fun p (hp : p ∈ P) => bothFree s hm hn hp
  have cp : ∀ p ∈ P, Nat.Coprime p (F b i) :=
    fun p h => fixedFree hi (good p h).1 (good p h).2.1 (good p h).2.2.1
  choose! f inj small exactRoot using fun p (hp : p ∈ P) =>
    allRoots s (good p hp).1 (good p hp).2.2.1
  let g := fun p y => value (f p) p (owner m p) y * value (f p) p (owner n p) y
  let z := fun p => f p j
  have zero : ∀ p ∈ P, ∀ u ∈ b.sample M, u%p = z p → theta (b.T i u) = 0 :=
    fun p hp u hu e => thetaZero (good p hp).1 (primeLarger s big hi hm hn hp hu)
      ((exactRoot p hp j u).mpr e)
  have unit : ∀ p ∈ P, ∀ y ∈ (range p).erase (z p), (b.T i y).Coprime p := by
    intro p hp y hy
    apply Nat.Coprime.symm
    apply (good p hp).1.coprime_iff_not_dvd.mpr
    intro d
    exact (mem_erase.mp hy).1 ((Nat.mod_eq_of_lt (mem_range.mp (mem_erase.mp hy).2)).symm.trans
      ((exactRoot p hp j y).mp d))
  have div : F b i ∣ Q := dvd_mul_left ..
  have h := weightedCRT (P := P) (T := b.T i) (fun _ h => (good _ h).1) cp
    (a := b.T i b.r) (s.reduced hi).1 (fun n => theta (b.T i n)) g z zero unit
    (fun p hp => testRoot s (good p hp).1 (good p hp).2.2.1 i)
    (x b M i 2.999 - x b M i 2.997) (U Q + L Q)
    (fun _ cop e => testedBound s hi big div e cop low.1 top.1 lower upper)
  have av : (∏ p ∈ P, (∑ y ∈ (range p).erase (z p), g p y)/((p:ℝ)-1)) = pairMean i m n :=
    prod_congr rfl fun p hp => jointMean j (good p hp).1 (inj p hp) (small p hp) _ _
  have exactSum : (∑ u ∈ b.sample M, theta (b.T i u) * ∏ p ∈ P, g p (u%p)) =
      actualPair b M i m n := by
    apply sum_congr rfl
    intro u _
    rw [combine _ _ (rowSquarefree hm) (rowSquarefree hn)]
    congr 1
    apply prod_congr rfl
    intro p hp
    rw [pairTerm,actualValue (exactRoot p hp),actualValue (exactRoot p hp)]
  rw [totalSample s hi,exactSum,av,s.intervalMass hi M] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (top.1 _ upper).1 (low.1 _ lower).1)
  rw [← prod_const]
  apply prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  intro p hp
  have mass := pairMass (good p hp).1 (small p hp)
    (coverage (rowSquarefree hm) (rowSquarefree hn) hp)
  exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => abs_nonneg _)).trans mass

theorem weightedRow :
    |rowWeight (V b M) none m * rowWeight (V b M) r n * actualPair b M i m n -
      expected b M * (rowWeight (V b M) none m * rowWeight (V b M) r n * pairMean i m n)| ≤
    (2:ℝ)^(support m ∪ support n).card * (U (modulus b i m n) + L (modulus b i m n)) := by
  have vp := logPower b big
  have el : 19 < log (b.k:ℝ) := by linarith only [(Rate.logs b.size).1]
  obtain ⟨ml,mu⟩ := rowWeightBound vp el hm
  obtain ⟨nl,nu⟩ := rowWeightBound vp el hn
  rw [mul_left_comm (expected b M),← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg ml nl)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ mu nl nu)).trans
  exact markedRow s big hi low top hm hn

#print axioms testRoot
#print axioms thetaZero
#print axioms markedRow
#print axioms weightedRow
end Gap287.G41.Marked
