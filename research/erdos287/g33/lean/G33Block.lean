import G33Count
import Mathlib.Data.Finset.Max

/-! Two consequences of a common omission and of incompatibility between separated maxima. -/

namespace Gap287.G33
open Finset

/-- The transfer interval for z overlaps [X,2X] in at least 0.04 X consecutive integers. -/
theorem block {X z : ℕ} (hx : 0 < X) (miss : Omitted (2*X) z) (lo : 100*z ≤ 196*X)
    (hi : 1000*(104*X) ≤ 2718*(100*z)) :
    ∃ l r : ℕ, X ≤ l ∧ l ≤ r ∧ r ≤ 2*X ∧ 4*X ≤ 100*(r-l+1) ∧
      ∀ M ∈ Icc l r, Safe M := by
  let l := max X z
  let r := min (2*X) (2718*z / 1000)
  have span : 100*l + 4*X ≤ 100*(r+1) := by
    unfold l r
    omega
  refine ⟨l,r,le_max_left ..,by omega,min_le_left ..,by omega,?_⟩
  intro M hm
  obtain ⟨lm,mr⟩ := mem_Icc.mp hm
  exact saved miss ((le_max_right ..).trans lm) (mr.trans (min_le_left ..))
    (by unfold r at mr; omega)

/-- Two maxima in [X,Y] cannot both fail when the smaller is at most
53 percent of the larger. -/
def Separated (X Y : ℕ) : Prop :=
  ∀ m U : ℕ, X ≤ m → m ≤ U → U ≤ Y → 100*m ≤ 53*U → Safe m ∨ Safe U

/-- All failures in [X,T) lie in (⌊53U/100⌋,U] for their largest member U.
Using U ≤ T−1 leaves at most 52 hundredths of rounding error. -/
private theorem coverage_aux {X Y T : ℕ} (h : Separated X Y) (ht : T ≤ Y+1) :
    53*T ≤ 100*(safeCount X T + X) + 52 := by
  classical
  let B := (Ico X T).filter fun n => ¬ Safe n
  have parts : safeCount X T + B.card = T - X := by
    unfold safeCount B
    rw [card_filter_add_card_filter_not,Nat.card_Ico]
  by_cases nonempty : B.Nonempty
  · let U := B.max' nonempty
    have hu : U ∈ B := B.max'_mem nonempty
    obtain ⟨rangeU,badU⟩ := mem_filter.mp hu
    have ut := (mem_Ico.mp rangeU).2
    have sub : B ⊆ Ioc (53*U / 100) U := by
      intro m hm
      have mu : m ≤ U := B.le_max' m hm
      obtain ⟨rangeM,badM⟩ := mem_filter.mp hm
      have lower : ¬ 100*m ≤ 53*U := fun le =>
        (h m U (mem_Ico.mp rangeM).1 mu (by omega) le).elim badM badU
      exact mem_Ioc.mpr ⟨by omega,mu⟩
    have size := card_le_card sub
    rw [Nat.card_Ioc] at size
    omega
  · have empty : B = ∅ := not_nonempty_iff_eq_empty.mp nonempty
    rw [empty,card_empty] at parts
    omega

/-- Half-open count with the endpoint rounding error retained explicitly. -/
theorem coverage {X Y : ℕ} (h : Separated X Y) :
    53*Y ≤ 100*(safeCount X Y + X) + 52 :=
  coverage_aux h (Nat.le_succ _)

/-- On the closed interval [X,Y], the count plus X strictly exceeds 0.53 Y. -/
theorem coverageClosed {X Y : ℕ} (h : Separated X Y) :
    53*Y + 1 ≤ 100*(safeCount X (Y+1) + X) := by
  have := coverage_aux h le_rfl
  omega

#print axioms block
#print axioms coverage
#print axioms coverageClosed

end Gap287.G33
