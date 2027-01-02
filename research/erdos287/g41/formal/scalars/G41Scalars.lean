import G41ScalarModel
import G41Marked
import G41Reference

/-! Numerical margins for the five sampled estimates. The error of
each model is combined with its own transfer to the progression. -/
noncomputable section
namespace Gap287.G41.Scalars
open Finset Univariate
set_option maxHeartbeats 2400000

variable {a : Main.Data} {M v : ℕ} {b : Forms}

private lemma nonnegative (u : Estimates a) : 0 ≤ a.d :=
  div_nonneg (sq_nonneg _) (mul_nonneg (mul_pos u.h.wp u.h.vp).le
    (zero_le_one.trans u.IJ.1))

/-- Both estimates can use the quadratic rounding margin. On the diagonal
the retained and enlarged long sums give different sides of the bound. -/
private lemma envelope (u : Estimates a) (i j : ℕ) :
    centre a i j + 0.00000001*cap a i j + 0.0000001*a.d^2 ≤
      (if i = j then 0.47401*a.d else 0) + 0.00001*a.d^2 ∧
    (if i = j then 0.473991*a.d else 0) - 0.00001*a.d^2 ≤
      centre a i j - 0.00000001*cap a i j - 0.0000001*a.d^2 := by
  have dp := nonnegative u
  have ds := sq_nonneg a.d
  unfold centre cap
  by_cases e : i = j
  · simp only [if_pos e]
    obtain ⟨lo,mid,hi⟩ := u.rangeLong
    have p := mul_pos u.h.wp u.h.vp
    have l := mul_le_mul_of_nonneg_left ((le_div_iff₀ p).mpr lo) dp
    have m := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right mid p.le) dp
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ p).mpr hi) dp
    constructor <;> linarith only [l,m,h,dp,ds]
  simp only [if_neg e]
  constructor <;> linarith only [ds]

theorem singleOf (u : Estimates a) (m : Compared a)
    (plain : Rounding.Transfer a) (marked : Marked.Transfer a)
    (margin : Rounding.error a.b.k ≤ 0.0000001 ∧
      Rounding.error a.b.k ≤ 0.0000001*a.d ∧ Rounding.error a.b.k ≤ 0.0000001*a.d^2) :
    Main.Single a := by
  obtain ⟨e₀,e₁,e₂⟩ := margin
  have dp := nonnegative u
  refine ⟨?_,?_,?_,?_,?_⟩
  · have r := (abs_le.mp plain.mass).2
    have h := (abs_le.mp (massModel u m)).2
    linarith only [e₀,r,h]
  · intro i hi
    obtain ⟨l,r⟩ := abs_le.mp (marked.single i hi)
    obtain ⟨t,h⟩ := abs_le.mp (singleModel u m hi)
    constructor <;> linarith only [e₁,dp,l,r,t,h]
  · intro i hi
    have r := (abs_le.mp (plain.cross i)).2
    have h := (abs_le.mp (crossModel u m hi)).2
    linarith only [e₁,dp,r,h]
  · intro i hi j hj
    have r := (abs_le.mp (plain.extra i j)).2
    have h := (abs_le.mp (extraModel u m hi hj)).2
    linarith only [e₂,r,h,(envelope u i j).1]
  intro i hi j hj
  have l := (abs_le.mp (marked.mixed i hi j hj)).1
  have t := (abs_le.mp (mixedModel u m hi hj)).1
  linarith only [e₂,l,t,(envelope u i j).2]

/-- The two-mark short model has the same relative error at the square
of the intensity. No transfer to a sampled pair is asserted here. -/
theorem pair (u : Estimates a) {i j : ℕ}
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j) :
    |(1 / (a.w*a.v))^2 * (Local.model a.b.k a.v a.R {i,j} none none / a.I^a.b.k) -
      a.d^2| ≤ 0.00000001*a.d^2 :=
  pairModel u (Reference.close u) hi hj ne

/-- On the genuine progression only the two marked transfers remain. -/
theorem single (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (marked : Marked.Transfer (Progression.data M s)) :
    Main.Single (Progression.data M s) := by
  have u := Univariate.data s big
  exact singleOf u (Reference.close u) (Rounding.transfer s big) marked (Rounding.margin s big)

#print axioms singleOf
#print axioms pair
#print axioms single
end Gap287.G41.Scalars
