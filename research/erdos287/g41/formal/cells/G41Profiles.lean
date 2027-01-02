import G41Table
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-! A direct support argument for the switched profiles.
Use all bin multiplicities in the signed subset coefficient. -/
namespace Gap287.G41.Cells
set_option maxHeartbeats 3000000

abbrev Entry := List ℕ × ℤ

def table : List Entry := signedRows.map fun a => (a.bins,a.numerator)

/-- Number of choices of the prescribed multiplicities among the labelled
occurrences. Missing bins contribute a zero factor. -/
def selections (x y : List ℕ) : ℕ :=
  ∏ j ∈ y.toFinset, Nat.choose (x.count j) (y.count j)

def contribution (x : List ℕ) (a : Entry) : ℤ := a.2 * (selections x a.1 : ℤ)

def score (x : List ℕ) : ℤ := (table.map (contribution x)).sum

def correction (x : List ℕ) : ℤ := max 0 (-score x)

def highBins (a : Entry) : Bool := a.1.all fun i => decide (15 ≤ i)

set_option maxRecDepth 32000 in
theorem largeEntries : table.filter highBins =
    [([],100000000),([15],-33333332),([16],-25253484)] := by rfl

private lemma filtered {x : List ℕ} (hx : ∀ i ∈ x, 15 ≤ i) (t : List Entry) :
    (t.map (contribution x)).sum = ((t.filter highBins).map (contribution x)).sum := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    by_cases h : highBins a = true
    · rw [List.filter_cons_of_pos h,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
    · have m : ∃ j ∈ a.1, j ∉ x := by
        by_contra hm
        apply h
        apply List.all_eq_true.mpr
        intro j hj
        exact decide_eq_true (hx _ (by by_contra z; exact hm ⟨_,hj,z⟩))
      obtain ⟨j,hj,hxj⟩ := m
      have e : selections x a.1 = 0 := by
        apply Finset.prod_eq_zero (List.mem_toFinset.mpr hj)
        apply Nat.choose_eq_zero_of_lt
        rw [List.count_eq_zero_of_not_mem hxj]
        exact List.count_pos_iff.mpr hj
      have z : contribution x a = 0 := by simp [contribution,e]
      rw [List.filter_cons_of_neg h,List.map_cons,List.sum_cons,z,zero_add,ih]

theorem highScore {x : List ℕ} (hx : ∀ i ∈ x, 15 ≤ i) :
    score x = 100000000 - 33333332*(x.count 15 : ℤ) - 25253484*(x.count 16 : ℤ) := by
  rw [score,filtered hx,largeEntries]
  simp [contribution,selections]
  ring

theorem primeScore {i : ℕ} (h : 17 ≤ i) :
    score [i] = 100000000 ∧ correction [i] = 0 := by
  have u : ∀ j ∈ [i], 15 ≤ j := by simpa using (show 15 ≤ i by omega)
  have a : i ≠ 15 := by omega
  have b : i ≠ 16 := by omega
  simp [correction,highScore u,a,b]

theorem corrected (x : List ℕ) : 0 ≤ score x + correction x := by
  unfold correction
  linarith [le_max_right (0:ℤ) (-score x)]

theorem lowerSum {x : List ℕ} {n : ℕ} (hx : ∀ i ∈ x, n ≤ i) :
    n*x.length ≤ x.sum := by
  induction x with
  | nil => simp
  | cons i x ih =>
    rw [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one,add_comm i]
    exact Nat.add_le_add (ih (fun j h => hx j (.tail _ h))) (hx i (.head _))

private lemma twoBins (x : List ℕ) :
    x.count 15 + x.count 16 ≤ x.length ∧
    (x.count 15 + x.count 16 = x.length → x.sum ≤ 16*x.length) := by
  induction x with
  | nil => simp
  | cons i x ih =>
    rw [List.count_cons,List.count_cons,List.sum_cons,List.length_cons]
    simp only [beq_iff_eq]
    split_ifs <;> omega

/-- Four factors of bins 15 or 16 alone cannot reach total exponent one.
Three such factors cannot pay the empty coefficient. -/
theorem negativeMinimum {x : List ℕ}
    (rough : ∀ i ∈ x, 4 ≤ i) (lo : 68 < x.sum+x.length) (hi : x.sum ≤ 68)
    (neg : score x < 0) :
    ∃ i ∈ x, (∀ j ∈ x, i ≤ j) ∧ 4 ≤ i ∧ i ≤ 14 := by
  have low : ∃ i ∈ x, i ≤ 14 := by
    by_contra hl
    have all : ∀ i ∈ x, 15 ≤ i := by
      intro i h
      have u : ¬i ≤ 14 := fun e => hl ⟨i,h,e⟩
      omega
    have short := lowerSum all
    obtain ⟨count,bound⟩ := twoBins x
    have k : x.count 15 + x.count 16 ≤ 3 := by omega
    rw [highScore all] at neg
    omega
  obtain ⟨i,hi',h⟩ := low
  have ne : x.toFinset.Nonempty := ⟨i,List.mem_toFinset.mpr hi'⟩
  have m := List.mem_toFinset.mp (Finset.min'_mem x.toFinset ne)
  exact ⟨_,m,fun j hj => Finset.min'_le _ j (List.mem_toFinset.mpr hj),rough _ m,
    (Finset.min'_le _ i (List.mem_toFinset.mpr hi')).trans h⟩

#print axioms largeEntries
#print axioms highScore
#print axioms primeScore
#print axioms corrected
#print axioms lowerSum
#print axioms negativeMinimum
end Gap287.G41.Cells
