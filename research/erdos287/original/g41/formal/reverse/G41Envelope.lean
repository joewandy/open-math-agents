import G41Slice
import G41Readout

/-! Resource-independent comparison between the exact real-valued
vertex envelope and the certified integer charges. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 4000000

private lemma ceilUp (m d : ℕ) (hd : 0 < d) : m ≤ (m+d-1)/d*d := by
  have h := Nat.div_add_mod (m+d-1) d
  have r := Nat.mod_lt (m+d-1) hd
  rw [Nat.mul_comm]
  omega

theorem vertexPositive {x : List ℕ} (a : ∀ i ∈ x, 4 ≤ i) : 0 < vertexDen x := by
  induction x with
  | nil => exact Nat.zero_lt_one
  | cons i x ih =>
    have h := a i (.head _)
    have k := ih (fun j hj => a j (.tail _ hj))
    rw [vertexDen]
    positivity

noncomputable def atom (r j e a b : ℕ) (δ : ℝ) : ℝ :=
  68 * (e:ℝ) * a * slice (r-1) (j+δ) /
    ((b:ℝ) * Nat.choose r j * 100000000)

theorem feeUpper {r j b : ℕ} (e a : ℕ) (hj : j < r) (hb : 0 < b)
    {δ : ℝ} (lo : 0 ≤ δ) (hi : δ*D ≤ 1) :
    atom r j e a b δ ≤ (fee r j e a b : ℝ) / UnitCost := by
  have hp := Nat.choose_pos (Nat.le_of_lt hj)
  have hs := scalePos (r-1)
  let u := 68*e*a*upper (r-1) j*UnitCost
  let d := b * Nat.choose r j * 100000000 * scale (r-1)
  have h₁ : u ≤ fee r j e a b * d := by
    have hd : 0 < d := by unfold d; positivity
    have h := ceilUp u d hd
    unfold d scale at h ⊢
    unfold fee
    simp only [← Nat.mul_assoc] at h ⊢
    exact h
  have h₂ : (u:ℝ) ≤ (fee r j e a b:ℝ) * d := by exact_mod_cast h₁
  unfold atom
  have up : 0 < (UnitCost:ℝ) := by norm_num [UnitCost]
  apply (div_le_div_iff₀ (by positivity) up).mpr
  apply le_of_mul_le_mul_right _ (show 0 < (scale (r-1):ℝ) by positivity)
  calc
    _ = 68 * (e:ℝ) * a * UnitCost * (slice (r-1) (j+δ)*scale (r-1)) := by ring
    _ ≤ 68 * (e:ℝ) * a * UnitCost * (upper (r-1) j : ℝ) :=
      mul_le_mul_of_nonneg_left (sliceUpper _ _ lo hi) (by positivity)
    _ = (u : ℝ) := by unfold u; push_cast; ring
    _ ≤ (fee r j e a b:ℝ) * d := h₂
    _ = _ := by unfold d; push_cast; ring

noncomputable def profilePrice (t : Book) (δ : ℝ) (x : List ℕ) : ℝ :=
  atom x.length (68-x.sum) (loss t x) (coeff x (68-x.sum)) (vertexDen x) δ

noncomputable def envelope (t : Book) (δ : ℝ) : ℝ :=
  (profiles.map (profilePrice t δ)).sum

theorem priceBound {t : Book} {δ : ℝ} (lo : 0 ≤ δ) (hi : δ*D ≤ 1)
    {x : List ℕ} (m : x ∈ profiles) :
    profilePrice t δ x ≤ (charge t x : ℝ) / UnitCost := by
  obtain ⟨_,a,_,s,h⟩ := fullRange.mp m
  exact feeUpper _ _ (by omega : 68-x.sum < x.length) (vertexPositive a) lo hi

private lemma totalBound (t : Book) {δ : ℝ} (lo : 0 ≤ δ) (hi : δ*D ≤ 1)
    (xs : List (List ℕ)) (a : ∀ x ∈ xs, x ∈ profiles) :
    (xs.map (profilePrice t δ)).sum ≤ ((xs.map (charge t)).sum:ℝ) / UnitCost := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    exact add_le_add (priceBound lo hi (a x (.head _))) (ih fun y m => a y (.tail _ m))

theorem exactBudget {t : Book} (h : (profiles.map (accounted t)).sum = stated)
    {δ : ℝ} (lo : 0 ≤ δ) (hi : δ*D ≤ 1) :
    envelope t δ ≤ (checkedCost:ℝ) / UnitCost := by
  have z := totalBound t lo hi profiles (fun _ m => m)
  rw [chargeTotal (readout h).2.2.2.2] at z
  exact z

theorem uniformBudget {t : Book} (h : (profiles.map (accounted t)).sum = stated)
    {u : ℝ} (lo : 1 ≤ u) (hi : u ≤ 1+0.0000000001) :
    envelope t (68*(u-1)) < 0.035254 := by
  have a : 68*(u-1) * D ≤ 1 := by unfold D; norm_num; linarith
  exact (exactBudget h (by linarith) a).trans_lt (by norm_num [UnitCost,checkedCost])

#print axioms vertexPositive
#print axioms feeUpper
#print axioms priceBound
#print axioms exactBudget
#print axioms uniformBudget
end Gap287.G41.Reverse
