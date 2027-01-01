import G41ProfileRate
import G41Envelope

/-! Reversed correction on the whole one-sided interval. The complete
sum uses all nondecreasing profiles in arbitrary length. Only the support
proof reduces it to the finite certificate. -/
open MeasureTheory
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 6000000

theorem densitySupport {x : List ℕ} {s : ℝ} (h : logDensity x s ≠ 0) :
    0 ≤ s ∧ s < x.length := by
  induction x generalizing s with
  | nil => simp [logDensity] at h
  | cons a x ih =>
    by_cases e : x = []
    · subst x
      rw [logDensity,window] at h
      have b : s ∈ Set.Ico (0:ℝ) 1 := by
        by_contra k
        exact h (Set.indicator_of_notMem k _)
      simpa using (show 0 ≤ s ∧ s < 1 from b)
    by_contra k
    apply h
    rw [logStep a e]
    have z : (∫⁻ _ in Set.Ico (0:ℝ) 1, (0:ℝ≥0∞)) = 0 := by simp
    refine Eq.trans ?_ z
    apply setLIntegral_congr_fun measurableSet_Ico
    intro t ht
    dsimp only
    have g : logDensity x (s-t) = 0 := by
      by_contra ng
      obtain ⟨p,q⟩ := ih ng
      rw [Set.mem_Ico] at ht
      apply k
      rw [List.length_cons,Nat.cast_succ]
      constructor <;> linarith
    rw [g,mul_zero]

theorem rateSupport {x : List ℕ} {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001)
    (h : rate x t ≠ 0) :
    x.sum ≤ 68 ∧ 68 < x.sum + x.length := by
  rw [changeBins] at h
  have k : logDensity x (68*t-x.sum) ≠ 0 := fun g => h (by rw [g,mul_zero])
  obtain ⟨a,b⟩ := densitySupport k
  constructor
  · by_contra nf
    have i : (69:ℝ) ≤ x.sum := by exact_mod_cast (show 69 ≤ x.sum by omega)
    linarith
  · have d : (68:ℝ) < x.sum + (x.length:ℝ) := by linarith
    exact_mod_cast d

def canonical (x : List ℕ) : Prop := x.Pairwise (· ≤ ·) ∧ good x ∧ 2 ≤ x.length

theorem rateProfile {x : List ℕ} {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001)
    (c : canonical x) (h : rate x t ≠ 0) : x ∈ profiles :=
  fullRange.mpr ⟨c.1,c.2.1,c.2.2,rateSupport lo hi h⟩

noncomputable def piece (T : Book) (t : ℝ) (x : List ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((loss T x : ℝ) / (100000000 * repetition x)) * rate x t

noncomputable def nu (T : Book) (t : ℝ) : ℝ≥0∞ := by
  classical
  exact ∑' x : List ℕ, if canonical x then piece T t x else 0

theorem fullNu (T : Book) {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001) :
    nu T t = (profiles.map (piece T t)).sum := by
  classical
  unfold nu
  rw [tsum_eq_sum (s := profiles.toFinset),← List.sum_toFinset _ uniqueProfiles]
  · apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨p,g,k,_⟩ := fullRange.mp (List.mem_toFinset.mp hx)
    exact if_pos (show canonical x from ⟨p,g,k⟩)
  · intro x hx
    by_cases c : canonical x
    · have z : rate x t = 0 := by
        by_contra h
        exact hx (List.mem_toFinset.mpr (rateProfile lo hi c h))
      rw [if_pos c,piece,z,mul_zero]
    · rw [if_neg c]

theorem displacement {x : List ℕ} (m : x ∈ profiles) (t : ℝ) :
    68*t-x.sum = ((68-x.sum : ℕ):ℝ)+68*(t-1) := by
  have a := (fullRange.mp m).2.2.2.1
  rw [Nat.cast_sub a]
  push_cast
  ring

private lemma rewriteAtom (T : Book) (δ : ℝ) (x : List ℕ) :
    profilePrice T δ x = ((loss T x:ℝ) / (100000000 * repetition x)) *
      (68 * (vertex x (68-x.sum) * slice (x.length-1) ((68-x.sum:ℕ)+δ))) := by
  unfold profilePrice atom vertex
  rw [denominator,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem pieceUpper (T : Book) {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001)
    {x : List ℕ} (m : x ∈ profiles) :
    piece T t x ≤ ENNReal.ofReal (profilePrice T (68*(t-1)) x) := by
  obtain ⟨_,g,_,a,b⟩ := fullRange.mp m
  have z := densityBound g (by omega : 68-x.sum < x.length)
    (by linarith : 0 ≤ 68*(t-1)) (by linarith)
  rw [piece,changeBins,displacement m,rewriteAtom,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num)]
  norm_num only [ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (mul_le_mul_right z _) _

private lemma pricesNonnegative (T : Book) (δ : ℝ) (x : List ℕ) : 0 ≤ profilePrice T δ x := by
  unfold profilePrice atom
  have h := sliceNonneg (x.length-1) ((68-x.sum:ℕ)+δ)
  positivity

private lemma sumBounded (T : Book) {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001)
    (xs : List (List ℕ)) (h : ∀ x ∈ xs, x ∈ profiles) :
    0 ≤ (xs.map (profilePrice T (68*(t-1)))).sum ∧
    (xs.map (piece T t)).sum ≤ ENNReal.ofReal (xs.map (profilePrice T (68*(t-1)))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,k⟩ := ih (fun y m => h y (.tail _ m))
    have p := pricesNonnegative T (68*(t-1)) x
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ENNReal.ofReal_add p a]
    exact ⟨add_nonneg p a,add_le_add (pieceUpper T lo hi (h x (.head _))) k⟩

theorem nuUpper (T : Book) {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001) :
    nu T t ≤ ENNReal.ofReal (envelope T (68*(t-1))) := by
  rw [fullNu T lo hi]
  exact (sumBounded T lo hi profiles (fun _ m => m)).2

theorem reversedBound {T : Book} (h : (profiles.map (accounted T)).sum = stated)
    {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001) :
    nu T t < ENNReal.ofReal 0.035254 :=
  (nuUpper T lo hi).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    (uniformBudget h lo hi))

#print axioms densitySupport
#print axioms rateSupport
#print axioms rateProfile
#print axioms fullNu
#print axioms displacement
#print axioms pieceUpper
#print axioms nuUpper
#print axioms reversedBound
end Gap287.G41.Reverse
