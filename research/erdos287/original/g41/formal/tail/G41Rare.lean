import G41Cap
import G41SBVCost

/-! Remove complete moduli of exceptionally high divisor multiplicity at
the actual endpoint. This is an absolute bound and requires no estimates
for progressions above the square root. -/
noncomputable section
namespace Gap287.G41.Large
open Finset Real
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2900000

variable {k q : ℕ} {x m : ℝ} {wt : ℕ → ℝ} {D : Finset ℕ}

/-- The same envelope works for the prime weight and the ordered list count. -/
structure Light (wt : ℕ → ℝ) (x m : ℝ) : Prop where
  mass : 0 ≤ m ∧ m ≤ log x * x
  size : ∀ n ∈ Icc 1 ⌊x⌋₊, 0 ≤ wt n ∧ wt n ≤ log x

theorem lambdaLight (xp : 0 < x) (lx : 1 ≤ log x) :
    Light (fun n => Λ n) x x := by
  refine ⟨⟨xp.le, le_mul_of_one_le_left xp.le lx⟩,?_⟩
  intro n hn
  obtain ⟨a,b⟩ := mem_Icc.mp hn
  exact ⟨ArithmeticFunction.vonMangoldt_nonneg,
    ArithmeticFunction.vonMangoldt_le_log.trans
      (log_le_log (Nat.cast_pos.mpr a) ((Nat.cast_le.mpr b).trans (Nat.floor_le xp.le)))⟩

theorem countLight (h : Marked.Height k (log x)) (xp : 0 < x)
    (nn : ∀ n, 0 ≤ wt n) (bd : ∀ n, wt n ≤ 10^16) :
    Light wt x (∑ n ∈ Ioc 0 ⌊x⌋₊, wt n) := by
  have p : 10^16 ≤ log x := by
    have u := h.large
    nlinarith only [u,h.pay,h.small]
  refine ⟨⟨sum_nonneg (fun n _ => nn n),?_⟩,fun n _ => ⟨nn n,(bd n).trans p⟩⟩
  refine (sum_le_sum fun n _ => (bd n).trans p).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le xp.le) (zero_le_one.trans h.vp)

private lemma cards (X q t : ℕ) :
    ((Icc 1 X).filter fun n => n ≡ t [MOD q]).card ≤ X/q+1 := by
  let S := (Icc 1 X).filter fun n => n ≡ t [MOD q]
  have h : Set.InjOn (fun n => n/q) S := by
    intro m hm n hn e
    have z : m % q = n % q := (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
    change m/q = n/q at e
    have t := Nat.mod_add_div m q
    rwa [z,e,Nat.mod_add_div,eq_comm] at t
  rw [← card_image_of_injOn h]
  apply le_trans _ (card_range (X/q+1)).le
  apply card_le_card
  intro m hm
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
  exact mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))

theorem discrepancy (xp : 0 < x) (lx : 1 ≤ log x) (z : Light wt x m)
    (qp : 0 < q) (qx : (q:ℝ) ≤ x) (t : ℕ) :
    |Marked.prior wt q t x - m/(q.totient:ℝ)| ≤ 2*log x*x/(q.totient:ℝ) := by
  have lp := zero_le_one.trans lx
  have φ : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp)
  have n : (↑(Marked.classSet q t x).card:ℝ) * q.totient ≤ x+x := by
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le q))
      (Nat.cast_nonneg (α:=ℝ) _)).trans
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cards ⌊x⌋₊ q t))
      (Nat.cast_nonneg (α:=ℝ) _)).trans
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← Nat.cast_mul]
    exact add_le_add ((Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans
      (Nat.floor_le xp.le)) qx
  have v : 0 ≤ Marked.prior wt q t x :=
    sum_nonneg fun i hi => (z.size i (mem_filter.mp hi).1).1
  have u : Marked.prior wt q t x ≤ 2*log x*x/(q.totient:ℝ) := by
    apply (sum_le_sum fun i hi => (z.size i (mem_filter.mp hi).1).2).trans
    rw [sum_const,nsmul_eq_mul,le_div_iff₀ φ]
    unfold Marked.classSet at n
    linarith only [mul_le_mul_of_nonneg_left n lp]
  have s := div_le_div_of_nonneg_right (z.mass.2.trans
    (show log x * x ≤ 2*log x*x by nlinarith only [mul_nonneg lp xp.le])) φ.le
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (div_nonneg z.mass.1 φ.le)).trans u,
    (sub_le_self _ v).trans s⟩


def cutoff (v : ℝ) := exp (v^(0.03:ℝ))

theorem divCost {v : ℝ} (h : Marked.Height k v) :
    2*v*(1+v)^(2^(4*k+3):ℕ) / cutoff v ≤ exp (-(v^(0.01:ℝ))/4) := by
  have vp := zero_lt_one.trans_le h.vp
  have a : log v ≤ 200*v^(0.005:ℝ) := by
    have t := log_le_self (rpow_pos_of_pos vp (0.005:ℝ)).le
    rw [log_rpow vp] at t
    linarith only [t]
  have b : log (1+v) ≤ 2+200*v^(0.005:ℝ) := by
    refine (log_le_log (by positivity) (show 1+v ≤ 2*v by linarith only [h.vp])).trans ?_
    rw [log_mul (by norm_num) vp.ne']
    exact add_le_add (log_le_self (by norm_num)) a
  have c := mul_le_mul h.loss.le b (log_nonneg (show 1 ≤ 1+v by linarith only [vp]))
    (rpow_pos_of_pos vp _).le
  have j : v^(0.01:ℝ) = (v^(0.005:ℝ))^2 := by
    rw [sq,← rpow_add vp]
    norm_num
  have d : 100000*(v^(0.005:ℝ))^2 ≤ v^(0.03:ℝ) := by
    have w : (v^(0.005:ℝ))^2 * v^(0.005:ℝ) ≤ v^(0.03:ℝ) := by
      rw [sq,← rpow_add vp,← rpow_add vp]
      exact rpow_le_rpow_of_exponent_le h.vp (by norm_num)
    exact le_trans (by rw [mul_comm];gcongr;exact h.large.le) w
  unfold cutoff
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) vp.ne',log_pow,log_exp,log_exp]
  push_cast
  nlinarith only [a,c,j,d,h.large,log_le_self (by norm_num : (0:ℝ) ≤ 2)]


def exceptional (v : ℝ) (q : ℕ) : Prop := cutoff v ≤ q.divisors.card

theorem paysRare (h : Marked.Height k (log x)) (xp : 0 < x) (z : Light wt x m)
    (range : D ⊆ Icc 1 ⌊x⌋₊) (bad : ∀ q ∈ D, exceptional (log x) q) :
    Short.Average k D wt x m (Error.loss x) := by
  have lx := zero_le_one.trans h.vp
  let v := log x
  let A : ℝ := 2*v*x / cutoff v
  have cp : 0 < cutoff v := exp_pos _
  have vn : 0 ≤ v := lx
  have ap : 0 ≤ A := by unfold A; positivity
  let E (q : ℕ) := 2*v*x/(q.totient:ℝ)
  let U (q : ℕ) := (q.divisors.card:ℝ)^(4*k+2) / (q.totient:ℝ)
  refine ⟨E,?_,?_⟩
  · intro q hq
    obtain ⟨p,b⟩ := mem_Icc.mp (range hq)
    exact ⟨by unfold E; positivity,fun t _ => discrepancy xp h.vp z p
      ((Nat.cast_le.mpr b).trans (Nat.floor_le xp.le)) t⟩
  have step (q : ℕ) (hq : q ∈ D) : Marked.loss k q * E q ≤ A * U q := by
    have d : 0 < q := (mem_Icc.mp (range hq)).1
    have ge : (1:ℝ) ≤ q.divisors.card := by
      have u : 0 < q.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,d.ne'⟩⟩
      exact_mod_cast (show 1 ≤ q.divisors.card from u)
    have kq : cutoff v ≤ Marked.loss k q := (bad q hq).trans
      (le_self_pow₀ ge (by omega : 2*k+1 ≠ 0))
    have t : (Marked.loss k q) * cutoff v ≤ (q.divisors.card:ℝ)^(4*k+2) := by
      refine (mul_le_mul_of_nonneg_left kq (by unfold Marked.loss;positivity)).trans ?_
      rw [Marked.loss,← pow_add,show (2*k+1)+(2*k+1)=4*k+2 by omega]
    calc
      _ = A * ((Marked.loss k q * cutoff v) / (q.totient:ℝ)) := by
        unfold E A
        have u : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr d)
        field_simp
      _ ≤ A * U q := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right t (by positivity)) ap
  have xf : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one]
    exact (one_le_exp lx).trans (exp_log xp).le)
  have u : (1+log ⌊x⌋₊)^(2^(4*k+3):ℕ) ≤ (1+v)^(2^(4*k+3):ℕ) := by
    have e : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast xf
    apply pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg e))
    exact add_le_add le_rfl (log_le_log (zero_lt_one.trans_le e) (Nat.floor_le xp.le))
  calc
    _ ≤ ∑ q ∈ D, A * U q := sum_le_sum step
    _ ≤ ∑ q ∈ Icc 1 ⌊x⌋₊, A * U q :=
      sum_le_sum_of_subset_of_nonneg range (fun q _ _ => by unfold U;positivity)
    _ ≤ A * (1+v)^(2^(4*k+3):ℕ) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Erdos287.WeightedBV.sum_divisor_pow_div_totient_le (4*k+2) ⌊x⌋₊).trans u) ap
    _ = x * (2*v*(1+v)^(2^(4*k+3):ℕ) / cutoff v) := by unfold A;ring
    _ ≤ Error.loss x := mul_le_mul_of_nonneg_left (divCost h) xp.le


#print axioms lambdaLight
#print axioms countLight
#print axioms discrepancy
#print axioms divCost
#print axioms paysRare
end Gap287.G41.Large
