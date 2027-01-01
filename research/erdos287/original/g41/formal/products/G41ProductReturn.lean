import G41OnePrime
import G41Substitution
import G41ProductPrice
import G41SquareCost

/-! Normalize the unrestricted labelled product count. Keep all
factorials and pay for endpoints of every residual prime interval. -/
noncomputable section
namespace Gap287.G41.ProductReturn
open Finset Real PrimeMass Switched Reverse Substitution
open scoped ENNReal Classical
set_option maxHeartbeats 3300000

variable {V l r : ℝ} {x : List ℕ}

theorem coefficient (hx : x ∈ profiles) : Switched.weight x ≤ 131072 := by
  have l := (profileSize hx).2.1
  have h : (Cells.correction x:ℝ) ≤ 100000000*(2:ℝ)^x.length := by
    exact_mod_cast crudeCorrection x
  have rp : (1:ℝ) ≤ repetition x := by exact_mod_cast repeatPositive x
  have p : (0:ℝ) < repetition x := by linarith
  rw [Switched.weight,div_le_iff₀ (by positivity)]
  have bound := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) l
  linarith only [bound,h,rp]

theorem weightTotal :
    (∑ x ∈ profiles.toFinset, Switched.weight x) ≤ 20000000000 := by
  have card : profiles.toFinset.card ≤ 151788 :=
    (List.toFinset_card_le profiles).trans counts.1.le
  calc
    _ ≤ ∑ _ ∈ profiles.toFinset, (131072:ℝ) :=
      sum_le_sum fun _ hx => coefficient (List.mem_toFinset.mp hx)
    _ ≤ 20000000000 := by
      rw [sum_const,nsmul_eq_mul]
      linarith only [show (profiles.toFinset.card:ℝ) ≤ 151788 by exact_mod_cast card]

def bulk (V l r : ℝ) :=
  ∑ y ∈ negativeSet, Switched.weight y * ((hits V y l r).card:ℝ)

def lossBound (V r : ℝ) := 17*(4*δ V)*r*(2*V)^16

theorem countBound (bv : BV.Input) (v : High V) (lp : 0 < l) (lr : l < r) :
    ENNReal.ofReal (bulk V l r) ≤ productCorrection V l r +
      ENNReal.ofReal (20000000000*lossBound V r) := by
  have vp := zero_lt_one.trans_le v.vp
  have rp := lp.trans lr
  have dp : 0 ≤ δ V := by unfold δ;positivity
  have ep : 0 ≤ lossBound V r := by unfold lossBound;positivity
  rw [bulk,← labelledSum V lp.le rp.le,labelledMass V lp.le rp.le]
  have each (x : List ℕ) (hx : x ∈ profiles.toFinset) :
      productWeight x * ((hits V x l r).card:ℝ≥0∞) ≤
        productWeight x * productMass V x l r +
          ENNReal.ofReal (Switched.weight x * lossBound V r) := by
    rw [ENNReal.ofReal_mul (weightNonneg x),sameWeight,← mul_add]
    exact mul_le_mul_of_nonneg_left (Substitution.profile v.vp (by positivity) (onePrime bv v)
      (List.mem_toFinset.mp hx) lp lr) zero_le
  apply (sum_le_sum each).trans
  rw [sum_add_distrib,← ENNReal.ofReal_sum_of_nonneg
    (fun x _ => mul_nonneg (weightNonneg x) ep),← sum_mul]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right weightTotal ep))

theorem lossSmall (v : High V) (rp : 0 < r) (ratio : r ≤ 5000*(r-l)) :
    20000000000*lossBound V r ≤ (r-l)*0.0000000001/V := by
  have vp := zero_lt_one.trans_le v.vp
  have high : 200000000 < V := v.guard.trans_le (log_le_self vp.le)
  have c : (200000000:ℝ)^6 ≤ V^83 :=
    (pow_le_pow_left₀ (by norm_num) high.le 6).trans
      (pow_le_pow_right₀ v.vp (by decide))
  have h : (0:ℝ) < r-l := by linarith only [rp,ratio]
  have a : 20000000000*(17*(4*(1/V^100))*5000*(2*V)^16) ≤ 0.0000000001/V := by
    field_simp
    nlinarith only [c]
  apply le_trans _ (show (0.0000000001/V)*(r-l) ≤ (r-l)*0.0000000001/V from le_of_eq (by ring))
  apply le_trans _ (mul_le_mul_of_nonneg_right a h.le)
  unfold lossBound δ
  calc
    _ ≤ 20000000000*(17*(4*(1/V^100))*(5000*(r-l))*(2*V)^16) := by gcongr
    _ = _ := by ring

theorem unweighted (bv : BV.Input) (v : High V) (lp : 0 < l) (lr : l < r)
    (lo : V ≤ log l) (hi : log r ≤ (1+0.0000000001)*V) (ratio : r ≤ 5000*(r-l)) :
    V/(r-l) * bulk V l r ≤ 0.0352540001 := by
  have vp := zero_lt_one.trans_le v.vp
  have rp := lp.trans lr
  have d := sub_pos.mpr lr
  have a := (productPrice vp lp lr lo hi).1
  have b := ENNReal.ofReal_le_ofReal (lossSmall v rp ratio)
  have chk := (countBound bv v lp lr).trans (add_le_add a b)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← add_div,← mul_add,ENNReal.ofReal_le_ofReal_iff (by positivity)] at chk
  apply le_trans (mul_le_mul_of_nonneg_left chk (by positivity : 0 ≤ V/(r-l)))
  field_simp
  norm_num

open Setup Length

structure Window (V l r : ℝ) : Prop where
  lp : 0 < l
  lr : l < r
  lo : V ≤ log l
  hi : log r ≤ (1+0.0000000001)*V
  ratio : r ≤ 5000*(r-l)

variable (b : Forms) {M i j : ℕ}

theorem interval (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hj : j ∈ range b.k) : Window (Length.V b M) (Setup.x b M j 2.997) (Setup.x b M j 2.999) := by
  have positive := endpoint b (show 0 < M by have := Forms.large big;omega)
  have h := Marked.baseHeight b big
  have high : log (10*(b.D:ℝ)) ≤ 0.0000000001 * Length.V b M := by
    have a := h.large
    nlinarith only [h.small,h.pay,a,workingD b big]
  have d : (0:ℝ) < b.D := Nat.cast_pos.mpr (denominator b)
  have dBound : 10*(b.D:ℝ) ≤ X b M := by
    rw [← log_le_log_iff (by positivity) positive]
    change _ ≤ Length.V b M
    linarith only [high,h.vp]
  have ap : (1:ℝ) ≤ A b j := by exact_mod_cast (slopeRange b hj).1
  have prod := le_mul_of_one_le_left positive.le ap
  have bnd : (b.T j 0:ℝ) ≤ 2*b.D := by
    have eq := b.eqn j hj 0
    rw [mul_zero,zero_add] at eq
    have m := Nat.le_mul_of_pos_left (b.T j 0) (b.cp j hj)
    have f := b.shortShift hj
    have := b.dp
    have := b.up
    exact_mod_cast (show b.T j 0 ≤ 2*b.D by omega)
  have l := (endpointBounds b big hj (s:=2.997) (by norm_num) (by norm_num)).1
  have u := (endpointBounds b big hj (s:=2.999) (by norm_num) (by norm_num))
  refine ⟨positive.trans_le l,?_,log_le_log positive l,?_,?_⟩
  · unfold Setup.x;linarith only [prod,positive]
  · apply (log_le_log (positive.trans_le u.1) u.2).trans
    rw [log_mul (by positivity) positive.ne']
    change _ + Length.V b M ≤ _
    linarith only [high]
  · unfold Setup.x;linarith only [prod,bnd,dBound,positive]

theorem bulkActual (bv : BV.Input) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hj : j ∈ range b.k) :
    Length.V b M / (Setup.x b M j 2.999 - Setup.x b M j 2.997) *
      bulk (Length.V b M) (Setup.x b M j 2.997) (Setup.x b M j 2.999) ≤ 0.0352540001 := by
  have h := interval b big hj
  exact unweighted bv (PrimeMass.base b big) h.lp h.lr h.lo h.hi h.ratio

#print axioms coefficient
#print axioms weightTotal
#print axioms countBound
#print axioms lossSmall
#print axioms unweighted
#print axioms interval
#print axioms bulkActual
end Gap287.G41.ProductReturn
