import G32Core

/-! The same progression and linear forms for every denominator cap.
Only prime hits in this interval and residue class enter the counts. -/
namespace Gap287.G41
open Finset

structure Forms where
  k : ℕ
  S : ℕ
  D : ℕ
  u : ℕ
  W : ℕ
  r : ℕ
  g : ℕ → ℕ
  h : ℕ → ℕ
  c : ℕ → ℕ
  T : ℕ → ℕ → ℕ
  size : k = 11 * 2^4079
  sp : 0 < S
  dp : 17*S < D
  up : u ≤ D
  db : D < k^(1000*k^3)
  rangeG : ∀ i ∈ range k, g i < 11
  shift : ∀ i ∈ range k, g i*S ≤ h i ∧ 10000*h i < 10000*(g i*S)+S
  cp : ∀ i ∈ range k, 0 < c i
  cb : ∀ i ∈ range k, c i < k^(1000*k^2)
  eqn : ∀ i ∈ range k, ∀ n, c i * T i n = D*n + (u+h i)
  diff : ∀ i ∈ range k, ∀ j ∈ range k, g i < g j →
    (h j-h i) ∣ c i ∧ (h j-h i) ∣ c j

namespace Forms
variable (b : Forms) {M n i j : ℕ}

def sample (M : ℕ) : Finset ℕ :=
  (range (3*(b.S*M) + 1)).filter fun n =>
    n % b.W = b.r ∧ 2997*(b.S*M) < 1000*(b.D*n) ∧ 1000*(b.D*n) ≤ 2999*(b.S*M)

noncomputable def count (n j : ℕ) : ℝ :=
  (((range b.k).filter fun i => b.g i = j ∧ (b.T i n).Prime).card : ℝ)

theorem mem : n ∈ b.sample M ↔
    n % b.W = b.r ∧ 2997*(b.S*M) < 1000*(b.D*n) ∧ 1000*(b.D*n) ≤ 2999*(b.S*M) := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  intro h
  have d := b.dp
  have bound := Nat.mul_le_mul_right n (show 1 ≤ b.D by omega)
  rw [one_mul] at bound
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩

theorem interval (hn : n ∈ b.sample M) :
    2997*(b.S*M) < 1000*(b.D*n) ∧ 1000*(b.D*n) ≤ 2999*(b.S*M) := ((b.mem).mp hn).2

theorem label (hn : b.count n j ≠ 0) :
    ∃ i ∈ range b.k, b.g i = j ∧ (b.T i n).Prime := by
  have pos : 0 < ((range b.k).filter fun i => b.g i = j ∧ (b.T i n).Prime).card := by
    by_contra! z
    exact hn (by unfold count; rw [Nat.eq_zero_of_le_zero z, Nat.cast_zero])
  obtain ⟨i,h⟩ := card_pos.mp pos
  exact ⟨i, mem_filter.mp h⟩

theorem shortShift (hi : i ∈ range b.k) : b.h i < 11*b.S := by
  have h := (b.shift i hi).2
  have bound := Nat.mul_le_mul_right b.S (show b.g i ≤ 10 from Nat.le_of_lt_succ (b.rangeG i hi))
  omega

#print axioms mem
#print axioms interval
#print axioms label
#print axioms shortShift
end Forms
end Gap287.G41
