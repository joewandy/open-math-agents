import G33Block
import Mathlib.Tactic.NormNum

/-! Explicit configurations of six centres for the two coverage conclusions. -/

namespace Gap287.G33
open Finset

/-- The placement hypothesis uses a single omitted pair for whichever two
centres it selects. No choice of the successful indices is assumed. -/
def Placements (N : ℕ) : Prop :=
  ∀ (a : ℝ), (a = 0.965 ∨ a = 0.98) → ∀ c : Fin 6 → ℝ,
    (∀ i, 0 ≤ c i ∧ c i ≤ 10005) →
    (∀ i j, i < j → 1 ≤ c j - c i) →
    ∃ (i j : Fin 6) (z : ℕ), i < j ∧ Omitted N z ∧
      a * N < (c j - c i + 0.0001) * z ∧
      (c j - c i - 0.0001) * ((z : ℝ)+1) < (a+0.0101) * N

private noncomputable def point (i : Fin 6) : ℝ := i.val

private lemma pointBounds (i : Fin 6) : 0 ≤ point i ∧ point i ≤ 5 := by
  unfold point
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast (show i.val ≤ 5 by omega)⟩

private lemma pointRange (i : Fin 6) : 0 ≤ point i ∧ point i ≤ 10005 := by
  obtain ⟨low,high⟩ := pointBounds i
  exact ⟨low,by linarith⟩

private lemma pointStep (i j : Fin 6) (ij : i < j) : 1 ≤ point j - point i := by
  rw [le_sub_iff_add_le]
  unfold point
  exact_mod_cast (show 1 + i.val ≤ j.val by omega)

private lemma shortStep {i j : Fin 6} (le : j.val ≤ i.val + 2) :
    point j - point i ≤ 2 := by
  rw [sub_le_iff_le_add]
  unfold point
  exact_mod_cast (show j.val ≤ 2 + i.val by omega)

/-- Distances 1 through 5 fit the two margins of the dyadic block. -/
theorem blockFromPlacement {X : ℕ} (hx : 0 < X) (place : Placements (2*X)) :
    ∃ l r : ℕ, X ≤ l ∧ l ≤ r ∧ r ≤ 2*X ∧ 4*X ≤ 100*(r-l+1) ∧
      ∀ M ∈ Icc l r, Safe M := by
  obtain ⟨i,j,z,ij,miss,lower,upper⟩ := place 0.965 (.inl rfl) point pointRange pointStep
  push_cast at lower upper
  have xp : (0 : ℝ) < X := by exact_mod_cast hx
  have step := pointStep i j ij
  have far : point j - point i ≤ 5 := by linarith [(pointBounds i).1,(pointBounds j).2]
  have lo : 100*(z : ℝ) ≤ 196*X := by
    have := mul_le_mul_of_nonneg_right step (show 0 ≤ (z : ℝ) + 1 by positivity)
    linarith
  have hi : 1000*(104*(X : ℝ)) ≤ 2718*(100*(z : ℝ)) := by
    have := mul_le_mul_of_nonneg_right far (Nat.cast_nonneg (α := ℝ) z)
    linarith
  exact block hx miss (by exact_mod_cast lo) (by exact_mod_cast hi)

/-- If dM lies between U and 2.65 U, the two placement errors still leave
both inequalities needed to apply the harmonic transfer at M. -/
private theorem savedAt {U M z : ℕ} {d : ℝ} (miss : Omitted U z) (bound : M ≤ U)
    (hd : 1 ≤ d) (lower : 0.98 * U < (d + 0.0001) * z)
    (upper : (d - 0.0001) * ((z : ℝ)+1) < (0.98+0.0101) * U)
    (left : (U : ℝ) ≤ d*M) (right : d*M ≤ 2.65*U) : Safe M := by
  have mt : (M : ℝ) ≤ U := by exact_mod_cast bound
  have up : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have lo : (z : ℝ) ≤ M := by
    by_contra! no
    have := mul_lt_mul_of_pos_left no (show 0 < d - 0.0001 by linarith)
    linarith
  have hi : 1000*(M : ℝ) ≤ 2718*z := by
    by_contra! no
    have := mul_lt_mul_of_pos_left no (show 0 < d + 0.0001 by linarith)
    linarith
  exact saved miss (by exact_mod_cast lo) bound (by exact_mod_cast hi)

/-- The two triples are (0,1,2) and (s+2,s+3,s+4). -/
private noncomputable def triples (s : ℝ) (i : Fin 6) : ℝ :=
  if i.val < 3 then point i else s + point i - 1

private lemma tripleRange {s : ℝ} (low : 1 ≤ s) (high : s ≤ 1000) (i : Fin 6) :
    0 ≤ triples s i ∧ triples s i ≤ 10005 := by
  obtain ⟨bot,top⟩ := pointBounds i
  unfold triples
  split <;> constructor <;> linarith

private lemma tripleStep (s : ℝ) (i j : Fin 6) (ij : i < j) :
    (1 ≤ triples s j - triples s i ∧ triples s j - triples s i ≤ 2) ∨
    (s ≤ triples s j - triples s i ∧ triples s j - triples s i ≤ s + 4) := by
  have unit := pointStep i j ij
  by_cases hi : i.val < 3
  · by_cases hj : j.val < 3
    · simp only [triples,if_pos hi,if_pos hj]
      exact .inl ⟨unit,shortStep (by omega)⟩
    · simp only [triples,if_pos hi,if_neg hj]
      right
      constructor <;> linarith [(pointBounds i).1,(pointBounds j).2]
  · have hj : ¬ j.val < 3 := by omega
    have small : point j - point i ≤ 2 := shortStep (by omega)
    simp only [triples,if_neg hi,if_neg hj]
    left
    constructor <;> linarith

/-- For nearby scales use the integer grid. For distant scales use triples,
so every distance either fits U directly or fits m after multiplication by m. -/
private lemma centres {m U : ℝ} (mp : 0 < m) (ratio : 100*m ≤ 53*U) (bound : U ≤ 1000*m) :
    ∃ c : Fin 6 → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 10005) ∧
      ∀ i j, i < j → 1 ≤ c j - c i ∧
        (c j - c i ≤ 2 ∨ (U ≤ (c j - c i)*m ∧ (c j - c i)*m ≤ 2.65*U)) := by
  by_cases near : 100*U ≤ 265*m
  · refine ⟨point,pointRange,?_⟩
    intro i j ij
    refine ⟨pointStep i j ij,?_⟩
    by_cases close : j.val ≤ i.val + 2
    · exact .inl (shortStep close)
    · have gap : 3 ≤ point j - point i := by
        rw [le_sub_iff_add_le]
        unfold point
        exact_mod_cast (show 3 + i.val ≤ j.val by omega)
      have far : point j - point i ≤ 5 := by linarith [(pointBounds i).1,(pointBounds j).2]
      right
      exact ⟨by linarith [mul_le_mul_of_nonneg_right gap mp.le],
        by linarith [mul_le_mul_of_nonneg_right far mp.le]⟩
  · let s := U / m
    have sm : s * m = U := div_mul_cancel₀ _ mp.ne'
    have low : 1 ≤ s := (le_div_iff₀ mp).mpr (by linarith)
    have high : s ≤ 1000 := (div_le_iff₀ mp).mpr bound
    refine ⟨triples s,tripleRange low high,?_⟩
    intro i j ij
    rcases tripleStep s i j ij with ⟨unit,close⟩ | ⟨left,right⟩
    · exact ⟨unit,.inl close⟩
    · refine ⟨low.trans left,.inr ⟨?_,?_⟩⟩
      · linarith [mul_le_mul_of_nonneg_right left mp.le]
      · linarith [mul_le_mul_of_nonneg_right right mp.le]

/-- Every pair of sufficiently separated maxima in the prescribed range
contains a safe one. The placement is only invoked at the larger maximum. -/
theorem separatedFromPlacement {X Y : ℕ} (hx : 0 < X) (hy : Y ≤ 1000*X)
    (place : ∀ U : ℕ, X ≤ U → U ≤ Y → Placements U) : Separated X Y := by
  intro m U xm mu uy ratio
  obtain ⟨c,rangeC,steps⟩ := centres (m := (m : ℝ)) (U := (U : ℝ))
    (by exact_mod_cast hx.trans_le xm) (by exact_mod_cast ratio)
    (by exact_mod_cast (show U ≤ 1000*m by omega))
  obtain ⟨i,j,z,ij,miss,lower,upper⟩ := place U (xm.trans mu) uy 0.98 (.inr rfl)
    c rangeC (fun i j ij => (steps i j ij).1)
  obtain ⟨unit,close | wide⟩ := steps i j ij
  · have up : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    right
    exact savedAt miss le_rfl unit lower upper
      (by linarith [mul_le_mul_of_nonneg_right unit up])
      (by linarith [mul_le_mul_of_nonneg_right close up])
  · exact .inl (savedAt miss mu unit lower upper wide.1 wide.2)

#print axioms blockFromPlacement
#print axioms separatedFromPlacement

end Gap287.G33
