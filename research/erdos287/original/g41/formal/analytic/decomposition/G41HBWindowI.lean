import G41HBOverlap
import Erdos287.AffineDivisorMean.CoefficientCost

/-! Type I as an ordinary pair of integer intervals, with explicit
lengths, a fixed smooth coefficient and moments on the opposite side. -/
noncomputable section
namespace Gap287.G41.HB.WindowI
open Finset Real Erdos287.PairPrimeMoment Overlap
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2900000

def top {r : ℕ} (b : Fin r → ℕ) (s : Finset (Fin r)) :=
  ∏ i ∈ s, (2^(b i+1)-1 : ℕ)

private theorem lo_pos {r : ℕ} (b : Fin r → ℕ) (s : Finset (Fin r)) :
    0 < boxSelectedLower b s := prod_pos (fun i _ => Nat.two_pow_pos (b i))

private theorem top_le {r : ℕ} (b : Fin r → ℕ) (s : Finset (Fin r)) :
    top b s ≤ boxSelectedLower b s * 2^s.card := by
  have l : boxSelectedLower b s ≤ top b s := by
    unfold boxSelectedLower top
    apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro i _
    rw [pow_succ]
    have := Nat.two_pow_pos (b i)
    omega
  exact (inSide (show top b s ∈ side b s from mem_Icc.mpr ⟨l,le_rfl⟩)).2

section Definitions
variable (x : ℝ) (j : ℕ) (b : Box x j)

def M := boxSelectedLower b (outer j b)
def N := boxSelectedLower b (outer j b)ᶜ
def loU (δ t : ℝ) := max (M x j b) ⌈exp (t-δ)⌉₊
def hiU (t : ℝ) := min (top b (outer j b)) (⌈exp t⌉₊-1)
def loV (Y δ t : ℝ) := max (N x j b) (⌊256*Y * exp δ / exp t⌋₊+1)
def hiV (t : ℝ) := min (top b (outer j b)ᶜ) ⌊x / exp t⌋₊
def coeff (n : ℕ) := right x j b n

theorem positiveM : 0 < M x j b := lo_pos _ _
theorem positiveN : 0 < N x j b := lo_pos _ _
theorem product : M x j b * N x j b = factorBoxLower b := prod_mul_prod_compl _ _

theorem longEq (δ t : ℝ) : long (side b (outer j b)) δ t =
    Icc (loU x j b δ t) (hiU x j b t) :=
  longIcc (b := top b (outer j b)) (positiveM x j b) δ t

theorem shortEq {Y : ℝ} (hx : 0 < x) (hy : 0 < Y) (δ t : ℝ) :
    short (side b (outer j b)ᶜ) x Y δ t =
      Icc (loV x j b Y δ t) (hiV x j b t) :=
  shortIcc (b := top b (outer j b)ᶜ) (positiveN x j b) hx hy δ t

end Definitions

variable {x Y δ t : ℝ} {j : ℕ} {b : Box x j}

def Smooth (f : ℕ → ℝ) : Prop := f = (fun _ => 1) ∨ f = (fun n : ℕ => log n)

/-- The same choice between one and the real logarithm works for every
cut, every window width and every kernel. -/
theorem formula (hx : 0 < x) (hy : 0 < Y) (hI : TypeI x j b) :
    ∃ f : ℕ → ℝ, Smooth f ∧ ∀ (δ t : ℝ) (K : ℕ → ℝ),
      rectangle x Y δ j b K t =
        ∑ v ∈ Icc (loV x j b Y δ t) (hiV x j b t), coeff x j b v *
          ∑ u ∈ Icc (loU x j b δ t) (hiU x j b t), f u * K (u*v) := by
  obtain ⟨i,_,_,_,g⟩ := hI
  refine ⟨fun n : ℕ => if i.val = j+(j-1) then log n else 1,?_,?_⟩
  · by_cases a : i.val = j+(j-1)
    · exact Or.inr (funext fun _ => ite_eq_left a)
    exact Or.inl (funext fun _ => ite_eq_right a)
  intro δ t K
  rw [rectangle,piece,longEq,shortEq x j b hx hy,sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [← longEq] at hu
  rw [(g u (mem_filter.mp hu).1).2,coeff]
  ring

theorem ranges (hj : 1 ≤ j) (hj4 : j ≤ 4) (hI : TypeI x j b) (Y δ t : ℝ) :
    M x j b ≤ loU x j b δ t ∧ hiU x j b t < 2 * M x j b ∧
      N x j b ≤ loV x j b Y δ t ∧ hiV x j b t ≤ 128 * N x j b := by
  obtain ⟨i,oi,_,_,_⟩ := hI
  have card : (outer j b).card + (outer j b)ᶜ.card ≤ 8 := by
    rw [card_add_card_compl,Fintype.card_fin]
    exact slots x hj hj4
  have c : (outer j b)ᶜ.card ≤ 7 := by
    have s : (outer j b).card = 1 := by rw [oi,card_singleton]
    omega
  refine ⟨le_max_left _ _,lt_of_le_of_lt (min_le_left _ _) ?_,
    le_max_left _ _,(min_le_left _ _).trans ?_⟩
  · rw [M,oi,top,boxSelectedLower,prod_singleton,prod_singleton,pow_succ]
    have := Nat.two_pow_pos (b i)
    omega
  apply (top_le _ _).trans
  rw [N,Nat.mul_comm 128]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) c)

/-- The long interval has ratio strictly below exp δ whenever occupied. -/
theorem thin (x : ℝ) (j : ℕ) (b : Box x j) (δ t : ℝ) :
    (hiU x j b t:ℝ) < exp δ * (loU x j b δ t:ℝ) := by
  have p := Nat.ceil_pos.mpr (exp_pos t)
  have a : (hiU x j b t:ℝ) < exp t := Nat.lt_ceil.mp
    ((min_le_right _ _).trans_lt (show ⌈exp t⌉₊-1 < ⌈exp t⌉₊ by omega))
  have z : exp (t-δ) ≤ (loU x j b δ t:ℝ) := Nat.ceil_le.mp (le_max_right _ _)
  apply a.trans_le
  apply le_trans _ (mul_le_mul_of_nonneg_left z (exp_pos δ).le)
  rw [← exp_add,show δ + (t-δ) = t by ring]

/-- The full interval product is strictly inside the target span. -/
theorem inside (hx : 0 < x) (hy : 0 < Y) {u v : ℕ}
    (hu : u ∈ Icc (loU x j b δ t) (hiU x j b t))
    (hv : v ∈ Icc (loV x j b Y δ t) (hiV x j b t)) :
    256*Y < (u:ℝ)*v ∧ (u:ℝ)*v < x := by
  rw [← longEq] at hu
  rw [← shortEq x j b hx hy] at hv
  obtain ⟨u₀,u₁,u₂⟩ := mem_filter.mp hu
  obtain ⟨v₀,v₁,v₂⟩ := mem_filter.mp hv
  have up : (0:ℝ) < u := Nat.cast_pos.mpr (positive u₀)
  have vp : (0:ℝ) < v := Nat.cast_pos.mpr (positive v₀)
  have uvp := mul_pos up vp
  rw [← log_lt_log_iff (by positivity : 0 < 256*Y) uvp,← log_lt_log_iff uvp hx,
    log_mul up.ne' vp.ne']
  constructor <;> linarith only [u₁,u₂,v₁,v₂]

/-- M and N are the actual lower products before the interval cuts. -/
theorem scales (hx : 1 ≤ x) (hy : 1 ≤ Y) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (hb : b ∈ active x Y j) (hI : TypeI x j b) :
    Y < (M x j b:ℝ) * N x j b ∧ (M x j b:ℝ) * N x j b ≤ x ∧
      Y^(0.465:ℝ) ≤ (M x j b:ℝ) ∧ (N x j b:ℝ) ≤ x^(0.535:ℝ) := by
  obtain ⟨i,oi,_,e,_⟩ := hI
  obtain ⟨l,u⟩ := bounds (zero_le_one.trans hx) hj hj4 hb
  have hL := hy.trans_lt l
  have lp := zero_lt_one.trans hL
  have pr : (M x j b:ℝ) * N x j b = (factorBoxLower b:ℝ) := by
    exact_mod_cast product x j b
  have m : (factorBoxLower b:ℝ)^(0.465:ℝ) ≤ M x j b := by
    have v : (factorBoxLower b:ℝ)^(∑ k ∈ outer j b, exponent b k) = (M x j b:ℝ) :=
      boxSelectedLower_eq_rpow hL b (outer j b)
    rw [oi,sum_singleton] at v
    exact (rpow_le_rpow_of_exponent_le hL.le e).trans_eq v
  have n : (N x j b:ℝ) ≤ (factorBoxLower b:ℝ)^(0.535:ℝ) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (positiveM x j b) : (0:ℝ) < M x j b)
    rw [pr]
    have z : (factorBoxLower b:ℝ)^(0.465:ℝ) * (factorBoxLower b:ℝ)^(0.535:ℝ) =
        (factorBoxLower b:ℝ) := by
      rw [← rpow_add lp,show (0.465:ℝ) + 0.535 = 1 by norm_num,rpow_one]
    exact z.ge.trans (mul_le_mul_of_nonneg_right m (rpow_nonneg lp.le _))
  rw [pr]
  exact ⟨l,u,(rpow_le_rpow (zero_le_one.trans hy) l.le (by norm_num)).trans m,
    n.trans (rpow_le_rpow lp.le u (by norm_num))⟩

theorem pointwise (hx : 1 ≤ x) (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x Y j)
    (v : ℕ) :
    |coeff x j b v| ≤ (2 + log x)^8 * (v.divisors.card:ℝ)^8 :=
  (coefficients hj hj4 hb v).2.trans (envelope_le hx v)

/-- The opposite coefficient on the exact interval has all integral
moments at the scale of its actual upper endpoint, even for empty cuts. -/
theorem moment (hx : 1 ≤ x) (hy : 1 ≤ Y) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (hb : b ∈ active x Y j) (hI : TypeI x j b) (δ t : ℝ) (p : ℕ) :
    (∑ v ∈ Icc (loV x j b Y δ t) (hiV x j b t), |coeff x j b v|^p) ≤
      (2 + log x)^(8*p) * ((hiV x j b t:ℝ) * (1 + log (128*x))^(2^(8*p):ℕ)) := by
  have h0 := log_nonneg hx
  obtain ⟨_,_,lv,hv⟩ := ranges hj hj4 hI Y δ t
  have sub : Icc (loV x j b Y δ t) (hiV x j b t) ⊆ Icc 1 (hiV x j b t) :=
    Icc_subset_Icc ((positiveN x j b).trans_le lv) le_rfl
  have nv : (N x j b:ℝ) ≤ x := by
    have m : (1:ℝ) ≤ M x j b := by exact_mod_cast positiveM x j b
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) m).trans (scales hx hy hj hj4 hb hI).2.1
  have hi : (hiV x j b t:ℝ) ≤ 128*x :=
    (show (hiV x j b t:ℝ) ≤ 128*(N x j b:ℝ) by exact_mod_cast hv).trans
      (mul_le_mul_of_nonneg_left nv (by norm_num))
  have d := Erdos287.AffineDivisorMean.sum_divisor_pow_log_scale (8*p) (hiV x j b t)
    (by linarith only [hx] : 1 ≤ 128*x) hi
  calc
    _ ≤ ∑ v ∈ Icc 1 (hiV x j b t), |coeff x j b v|^p :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ v ∈ Icc 1 (hiV x j b t), (2+log x)^(8*p) * (v.divisors.card:ℝ)^(8*p) := by
      refine sum_le_sum fun v _ => ?_
      have z := pow_le_pow_left₀ (abs_nonneg _) (pointwise hx hj hj4 hb v) p
      rw [mul_pow,← pow_mul,← pow_mul] at z
      exact z
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left d (by positivity)

#print axioms longEq
#print axioms shortEq
#print axioms formula
#print axioms ranges
#print axioms thin
#print axioms inside
#print axioms scales
#print axioms pointwise
#print axioms moment
end Gap287.G41.HB.WindowI
end
