import G41ClassicalReturn

/-! Uniformly charge the complete G39 price. Keep its zero term,
frequency tail, spectral constant, divisor cost and exact log count. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI.CorrectedBound
open Gap287.Signed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
attribute [local irreducible] DICutoff.order

variable {R H : Finset ℕ} {A : ℤ} {r h : ℕ} {K M ε X U V V' D C T T' E F P : ℝ}
  {J : Type} {s : Slice} {u : ℕ+} {S : Finset Cell}

/-- The signed nonzero part uses the two length monomials of (S).
The third one, D²TU, comes from the separate first summand of endTerms. -/
def ordinaryCap (U V D C F E : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ ((2 : ℝ) ^ (10 ^ 24 : ℕ)) * F *
    (U * V) ^ (5 * ((1 : ℝ) / 10 ^ 15)) * (1 + Real.log (2 * (V * C * Real.sqrt U))) ^ 2 *
    (C * D * U ^ 2 * V ^ 2 + C ^ 2 * D * U * V * Real.sqrt V) * E)

def oneCost (ε X U V D C T F E : ℝ) : ℝ :=
  endTerms ε X U V D T E + 2 * (indices ε X V C D).card * ordinaryCap U V D C F E

def budget (r h : ℕ) (A : ℤ) (K M ε X U D C F : ℝ) : ℝ :=
  diagonalCost r h K M D C +
    (4 * ((Nat.log 2 (topT r h A):ℝ)+1)) *
      oneCost ε X U (2*(r:ℝ)^2) D C (topT r h A) F (energyCap K M r h)

theorem height_le (hv : 1 ≤ V) (hc : 1 ≤ C) (hp : 1 ≤ P) (ht : 1 ≤ T) (vv : V ≤ V') :
    height U V C P T ≤ V' * C * Real.sqrt U := by
  have c := zero_lt_one.trans_le hc
  have v := zero_lt_one.trans_le hv
  have lower : 1 ≤ 2 * Real.pi * Real.sqrt (P * T) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [Real.pi_gt_three])
      (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hp ht))
  exact (div_le_self (by positivity : 0 ≤ V*C*Real.sqrt U) lower).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right vv c.le) (Real.sqrt_nonneg _))

theorem ordinary_le (ok : s.Valid ε X U D C F) (e : 0 ≤ E) (vv : s.V ≤ V')
    (hp : 1 ≤ P) (hP : P ≤ 30 * X ^ ε * max 1 (s.V * C / D)) :
    ordinary U s.V D C s.T F E P ≤ ordinaryCap U V' D C F E := by
  have ru := zero_lt_one.trans ok.1.u
  have v := zero_lt_one.trans_le ok.1.v
  have v' := v.trans_le vv
  have d := zero_lt_one.trans_le ok.1.d
  have c := zero_lt_one.trans_le ok.1.c
  have f := zero_lt_one.trans_le ok.2.1.1
  have y := (ok.2.2.1 P hp hP).1
  have lo : 1 ≤ 2 * height U s.V C P s.T := by
    linarith only [y,Real.add_one_le_exp 6]
  have hi := height_le (U := U) ok.1.v ok.1.c hp ok.1.t vv
  have lg := Real.log_nonneg lo
  have log_le := Real.log_le_log (zero_lt_one.trans_le lo)
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
  have pow_le : (U * s.V) ^ (5 * ((1:ℝ)/10^15)) ≤
      (U * V') ^ (5 * ((1:ℝ)/10^15)) :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left vv ru.le) (by positivity)
  have lsq := pow_le_pow_left₀ (add_nonneg zero_le_one lg)
    (add_le_add le_rfl log_le) 2
  have length : C * D * U ^ 2 * s.V ^ 2 + C ^ 2 * D * U * s.V * Real.sqrt s.V ≤
      C * D * U ^ 2 * V' ^ 2 + C ^ 2 * D * U * V' * Real.sqrt V' := by gcongr
  unfold ordinary ordinaryCap
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right _ e
  apply mul_le_mul _ length (by positivity) (by positivity)
  apply mul_le_mul _ lsq (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left pow_le (by positivity)

theorem ends_le (w : Ranges ε X U V D C T) (e : 0 ≤ E) (vv : V ≤ V') (tt : T ≤ T') :
    endTerms ε X U V D T E ≤ endTerms ε X U V' D T' E := by
  have u := zero_lt_one.trans w.u
  have v := zero_lt_one.trans_le w.v
  have t := zero_lt_one.trans_le w.t
  have v' := v.trans_le vv
  have t' := t.trans_le tt
  have vl := Real.log_nonneg (show 1 ≤ 4*V by linarith only [w.v])
  have tl := Real.log_nonneg (show 1 ≤ 2*T by linarith only [w.t])
  have vh := Real.log_le_log (by positivity : (0:ℝ) < 4*V)
    (mul_le_mul_of_nonneg_left vv (by norm_num : (0:ℝ) ≤ 4))
  have th := Real.log_le_log (by positivity : (0:ℝ) < 2*T)
    (mul_le_mul_of_nonneg_left tt (by norm_num : (0:ℝ) ≤ 2))
  have vl' := vl.trans vh
  have tl' := tl.trans th
  unfold endTerms
  apply add_le_add _ le_rfl
  apply Real.sqrt_le_sqrt
  gcongr

theorem indices_le (w : Ranges ε X U V D C T) (vv : V ≤ V') :
    (indices ε X V C D).card ≤ (indices ε X V' C D).card := by
  have x := zero_lt_one.trans_le w.cap
  have c := zero_lt_one.trans_le w.c
  have d := zero_lt_one.trans_le w.d
  simp only [indices,card_range,secondHRoundIndex]
  apply Nat.add_le_add_right
  apply Nat.log_mono_right
  apply Nat.floor_mono
  unfold completionHeight
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right vv c.le) d.le)) (by positivity)

theorem slice_cost_le (ok : s.Valid ε X U D C F) (e : 0 ≤ E) (vv : s.V ≤ V') (tt : s.T ≤ T') :
    s.cost ε X U D C F E ≤ oneCost ε X U V' D C T' F E := by
  unfold Slice.cost price oneCost
  apply add_le_add (ends_le ok.1 e vv tt)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ _j ∈ indices ε X s.V C D, ordinaryCap U V' D C F E :=
      sum_le_sum fun j hj => ordinary_le ok e vv (in_range ok.1 hj).1 (in_range ok.1 hj).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (indices_le ok.1 vv))
        (Real.sqrt_nonneg _)

theorem total_le (rp : 0 < r) (g : Guard r h A ε X U D C F) :
    totalCost r h A K M ε X U D C F ≤ budget r h A K M ε X U D C F := by
  unfold totalCost budget
  apply add_le_add le_rfl
  have e : 0 ≤ energyCap K M r h := by unfold energyCap; positivity
  calc
    _ ≤ ∑ _i ∈ buckets r h A, oneCost ε X U (2*(r:ℝ)^2) D C (topT r h A) F
        (energyCap K M r h) :=
      sum_le_sum fun i hi => slice_cost_le (g.valid rp hi) e (limits hi).2.1 (limits hi).2.2.2
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,buckets_card,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_add,Nat.cast_one]

theorem square_budget [Fintype J] (b : Box R H A r h K) (label : Row → J) (a : Row → ℂ)
    (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M)
    (hu : u ∈ posWin U) (g : Guard r h A ε X U D C F) (inside : Inside D C S) :
    (∑ p ∈ S, ∑ j : J, ‖row R H A u label a p j‖ ^ 2) ≤ budget r h A K M ε X U D C F :=
  (square_bound b label a ha hu g inside).trans (total_le b.pos g)

#print axioms height_le
#print axioms ordinary_le
#print axioms ends_le
#print axioms indices_le
#print axioms slice_cost_le
#print axioms total_le
#print axioms square_budget
end Gap287.G41.Smooth
end
