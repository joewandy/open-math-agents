import G41RosserDelay

/-! Change the lag by one using a finite exponential series. The
difference of two adjacent slices cancels before summation, so no
rearrangement of infinite series is needed. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset Real Filter
open scoped Topology
set_option maxHeartbeats 2000000

def slice (n j : ℕ) (m : ℤ) :=
  term n j * extended (n+1) (m - (j:ℤ)*((n:ℤ)+1))

private def series (n J : ℕ) (m : ℤ) :=
  ∑ j ∈ range (J+1), slice n j m

private theorem firstSlice (n : ℕ) (m : ℤ) : slice n 0 m = extended (n+1) m := by
  simp [slice,term]

private theorem advanceSlice (n j : ℕ) (m : ℤ) :
    (m:ℝ) * (slice n (j+1) m - slice n (j+1) (m-1)) =
      slice n (j+1) (m-((n:ℤ)+1)-1) +
        (slice n j (m-((n:ℤ)+1)) - slice n j (m-((n:ℤ)+1)-1)) := by
  let v := m - ((j+1:ℕ):ℤ)*((n:ℤ)+1)
  have h : (m:ℝ) = (v:ℝ)+((j:ℝ)+1)*((n:ℝ)+1) := by unfold v;push_cast;ring
  unfold slice
  rw [show m-1-((j+1:ℕ):ℤ)*((n:ℤ)+1) = v-1 by unfold v;ring,
    show m-((n:ℤ)+1)-1-((j+1:ℕ):ℤ)*((n:ℤ)+1) =
      v-(((n+1:ℕ):ℤ)+1) by unfold v;push_cast;ring,
    show m-((n:ℤ)+1)-(j:ℤ)*((n:ℤ)+1) = v by unfold v;push_cast;ring,
    show m-((n:ℤ)+1)-1-(j:ℤ)*((n:ℤ)+1) = v-1 by unfold v;push_cast;ring,
    h]
  let w := extended (n+1) v - extended (n+1) (v-1)
  calc
    _ = term n (j+1) * ((v:ℝ) * w) +
        ((j:ℝ)+1)*((n:ℝ)+1)*term n (j+1) * w := by
      unfold w v
      ring
    _ = _ := by unfold w;rw [delayed,termStep];ring

private theorem seriesStep (n J : ℕ) (m : ℤ) :
    (m:ℝ) * (series n J m - series n J (m-1)) =
      series n J (m-((n:ℤ)+1)) - slice n J (m-((n:ℤ)+1)) +
      slice n J (m-((n:ℤ)+1)-1) := by
  induction J with
  | zero =>
    simp only [series,sum_range_one,firstSlice,sub_self,zero_add,delayed]
    congr 1
    push_cast
    ring
  | succ J ih =>
    have next (x : ℤ) : series n (J+1) x = series n J x + slice n (J+1) x :=
      sum_range_succ _ _
    rw [next,next,next]
    linarith only [ih,advanceSlice n J m]

private theorem sliceZero {m : ℤ} {j : ℕ} (n : ℕ) (h : m < j) : slice n j m = 0 := by
  have s : m < (j:ℤ)*((n:ℤ)+1) :=
    h.trans_le (le_mul_of_one_le_right (by omega) (by omega))
  rw [slice,extended,if_neg (by omega),mul_zero]

private theorem seriesRec {m : ℤ} {J : ℕ} (n : ℕ) (h : m ≤ J) :
    (m:ℝ) * (series n J m - series n J (m-1)) = series n J (m-((n:ℤ)+1)) := by
  rw [seriesStep,sliceZero n (by omega),sliceZero n (by omega),sub_zero,add_zero]

private theorem seriesNeg {m : ℤ} (n J : ℕ) (h : m < 0) : series n J m = 0 := by
  exact sum_eq_zero fun j _ => sliceZero n (by omega)

private theorem seriesStart (n J : ℕ) : series n J 0 = 1 := by
  rw [series,sum_eq_single 0,firstSlice,extended,if_pos le_rfl,Int.toNat_zero,discrete]
  · exact fun j _ h => sliceZero n (by omega)
  simp

private theorem agreeSeries {J m : ℕ} (n : ℕ) (h : m ≤ J) :
    series n J m = extended n m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases z : m = 0
    · subst m;rw [Nat.cast_zero,seriesStart,extended,if_pos le_rfl,Int.toNat_zero,discrete]
    have smaller (x : ℤ) (lt : x < m) : series n J x = extended n x := by
      rcases lt_or_ge x 0 with neg|pos
      · rw [seriesNeg n J neg,extended,if_neg neg.not_ge]
      simpa only [Int.toNat_of_nonneg pos] using ih x.toNat (by omega) (by omega)
    have t := seriesRec n (m := (m:ℤ)) (J := J) (by omega)
    rw [smaller ((m:ℤ)-1) (by omega),smaller ((m:ℤ)-((n:ℤ)+1)) (by omega),← delayed] at t
    have p : 0 < ((m:ℤ):ℝ) := by exact_mod_cast (by omega : 0 < m)
    linarith only [mul_left_cancel₀ p.ne' t]

theorem changeLag {M J : ℕ} (n : ℕ) (h : M ≤ J) :
    discrete n M = ∑ j ∈ range (J+1), slice n j M := by
  rw [← extendedNat n M,← agreeSeries n h]
  rfl

#print axioms changeLag
end Gap287.G41.Rosser
