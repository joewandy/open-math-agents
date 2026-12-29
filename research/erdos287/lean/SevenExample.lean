import SharedChoice
import Signed
import GridStep

/-! Convert two requirements on consecutive pairs and arithmetic information
about an exact sum to five inequalities on a shared choice of denominators. -/

namespace Gap287.G23a.Linear
open Matrix Finset
variable {S : Finset ℕ} {a b u v e : ℕ}

def bit (s : Finset ℕ) (i : ℕ) : ℚ := if i ∈ s then 1 else 0

def encode (s : Finset ℕ) (u a b v : ℕ) : Fin 4 → ℚ :=
  ![bit s u,bit s a,bit s b,bit s v]

theorem transfer (absu : u ∉ S) (absv : v ∉ S) (both : a ∈ S → b ∈ S → False)
    (h : u ∈ S ∨ a ∈ S) (k : b ∈ S ∨ v ∈ S) :
    L *ᵥ encode S u a b v ≤ rhs := by
  intro i
  fin_cases i <;>
    norm_num [L,rhs,encode,bit,mulVec,dotProduct,Fin.sum_univ_succ,absu,absv] <;>
    split_ifs <;> norm_num <;> tauto

theorem pair_cut (absu : u ∉ S) (absv : v ∉ S) (both : a ∈ S → b ∈ S → False) :
    (u ∉ S ∧ a ∉ S) ∨ (b ∉ S ∧ v ∉ S) := by
  by_contra bad
  have h : u ∈ S ∨ a ∈ S := by tauto
  have k : b ∈ S ∨ v ∈ S := by tauto
  exact impossible five_rows _ (transfer absu absv both h k)

/-- Apply the cut to any two exclusions around 2q and 3q at any exponent.
The useful choices for u and v are immediate neighbours of these multiples. -/
theorem missing_scaled (he : 0 < e) (one : mass S = 1) (pos : ∀ i ∈ S, 0 < i)
    (cap : ∀ i ∈ S, i < 5 * 7^e) (absu : u ∉ S) (absv : v ∉ S) :
    (u ∉ S ∧ 2 * 7^e ∉ S) ∨ (3 * 7^e ∉ S ∧ v ∉ S) :=
  pair_cut absu absv (seven he one pos cap)

/-- When every adjacent pair in the interval must be hit, both neighbours
of at least one of these multiples must be chosen simultaneously. -/
theorem forced_neighbours (he : 0 < e) (one : mass S = 1) (pos : ∀ i ∈ S, 0 < i)
    (cap : ∀ i ∈ S, i < 5 * 7^e)
    (meet : ∀ i, 2 * 7^e - 1 ≤ i → i ≤ 3 * 7^e → i ∈ S ∨ i+1 ∈ S) :
    (2 * 7^e - 1 ∈ S ∧ 2 * 7^e + 1 ∈ S) ∨
    (3 * 7^e - 1 ∈ S ∧ 3 * 7^e + 1 ∈ S) := by
  have qp : 0 < 7^e := pow_pos (by decide) _
  have around (n : ℕ) (lo : 2 * 7^e ≤ n) (hi : n ≤ 3 * 7^e) (no : n ∉ S) :
      n-1 ∈ S ∧ n+1 ∈ S := by
    have left := meet (n-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at left
    exact ⟨left.resolve_right no,(meet n (by omega) hi).resolve_left no⟩
  by_cases a : 2 * 7^e ∈ S
  · exact .inr (around _ (by omega) le_rfl (seven he one pos cap a))
  · exact .inl (around _ le_rfl (by omega) a)

/-- The full interval does not contain enough mass if it starts at 2q or later. -/
theorem early_start {q M : ℕ} (large : 7 ≤ q) (lo : 3*q < M) (hi : M < 5*q)
    (one : mass S = 1) (cap : ∀ n ∈ S, n ≤ M) : ∃ n ∈ S, n ≤ 2*q-1 := by
  by_contra! bad
  let z := 2*q-1
  have zp : 0 < z := by unfold z; omega
  have inc : S ⊆ Ioc z M := fun n hn => mem_Ioc.mpr ⟨bad n hn,cap n hn⟩
  have mass_le : mass S ≤ ∑ i ∈ Ioc z M, 1/(i:ℝ) :=
    sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => by positivity)
  rw [one] at mass_le
  have logs := mass_le.trans (window zp (by unfold z; omega))
  have positive : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have zpos : (0:ℝ) < z := by exact_mod_cast zp
  rw [← Real.log_div positive.ne' zpos.ne',Real.le_log_iff_exp_le (by positivity),
      le_div_iff₀ zpos] at logs
  have upper : 10 * (M:ℝ) < 27*z := by
    exact_mod_cast (show 10*M < 27*z by unfold z; omega)
  have lower : 2.7 < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  linarith only [logs,upper,mul_lt_mul_of_pos_right lower zpos]

/-- Every possible counterexample with a maximum in this band has
a pair of selected neighbours on opposite sides of at least one multiple.
There is no assumption on the minimum beyond the original problem. -/
theorem on_word {A M : ℕ} (he : 0 < e) (word : Shrink.Word A M S) (one : mass S = 1)
    (lo : 3 * 7^e < M) (hi : M < 5 * 7^e) :
    (2 * 7^e - 1 ∈ S ∧ 2 * 7^e + 1 ∈ S) ∨
    (3 * 7^e - 1 ∈ S ∧ 3 * 7^e + 1 ∈ S) := by
  have cap : ∀ i ∈ S, i ≤ M := fun _ h => (mem_Icc.mp (word.inside h)).2
  have large : 7 ≤ 7 ^ e := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 7) (show 1 ≤ e from he)
  obtain ⟨n,sel,le⟩ := early_start large lo hi one cap
  have low : A ≤ 2 * 7^e - 1 := (mem_Icc.mp (word.inside sel)).1.trans le
  have pos : ∀ i ∈ S, 0 < i := fun _ h =>
    (zero_lt_one.trans word.start).trans_le (mem_Icc.mp (word.inside h)).1
  exact forced_neighbours he one pos (fun i h => (cap i h).trans_lt hi)
    (fun i hl hr => word.meet i (low.trans hl) (hr.trans_lt lo))

theorem endpoints_absent (one : mass S = 1) (pos : ∀ i ∈ S, 0 < i)
    (cap : ∀ i ∈ S, i ≤ 32) : 13 ∉ S ∧ 22 ∉ S := by
  constructor
  · intro h
    exact absent one pos (p:=13) (e:=1) (K:=2) (by norm_num) (by decide)
      (fun i hi => by have := cap i hi; norm_num; omega) (by decide) 13 h (by decide)
  · intro h
    exact absent one pos (p:=11) (e:=1) (K:=2) (by norm_num) (by decide)
      (fun i hi => by have := cap i hi; norm_num; omega) (by decide) 22 h (by decide)

/-- Every exact sum of distinct positive unit fractions with denominators
bounded by 32 misses at least one of the two displayed pairs completely. -/
theorem one_pair_missing (one : mass S = 1) (pos : ∀ i ∈ S, 0 < i)
    (cap : ∀ i ∈ S, i ≤ 32) :
    (13 ∉ S ∧ 14 ∉ S) ∨ (21 ∉ S ∧ 22 ∉ S) := by
  obtain ⟨u,v⟩ := endpoints_absent one pos cap
  exact missing_scaled (e:=1) (by decide) one pos
    (fun i h => (cap i h).trans_lt (by decide)) u v

#print axioms transfer
#print axioms pair_cut
#print axioms missing_scaled
#print axioms forced_neighbours
#print axioms early_start
#print axioms on_word
#print axioms endpoints_absent
#print axioms one_pair_missing
end Gap287.G23a.Linear
