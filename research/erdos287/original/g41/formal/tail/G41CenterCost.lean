import G41SBVAverage
import G41Divide
import BombieriVinogradov.Helpers.ArithmeticFunction.NonCoprimeMangoldtBound

/-! Subtract the mass of the actual weight on units in the fixed
class. Both endpoint counts and both choices of weight are exact. -/
noncomputable section
namespace Gap287.G41.Center
open Real Finset Large
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2800000

def budget (V x : ℝ) := 10^20 * (2+2*V)^17 * x * exp (-0.01*V^(0.1:ℝ))

def adjusted (x : ℝ) (wt : ℕ → ℝ) (F t q : ℕ) :=
  (F.totient:ℝ) * ∑ n ∈ Marked.classSet F t x with n.Coprime q, wt n

def cost (x : ℝ) (q : ℕ) :=
  (2*log x*x / cutoff (log x))/(q.totient:ℝ)

structure Scale (k : ℕ) (V x : ℝ) (F t : ℕ) : Prop where
  height : Marked.Height k V
  pos : 0 < x
  lo : V ≤ log x
  hi : log x ≤ 2*V
  fp : 0 < F
  fs : (F:ℝ) ≤ exp (V^(0.005:ℝ))
  cop : t.Coprime F

variable {k F t q : ℕ} {V x m : ℝ} {wt : ℕ → ℝ} {y : List ℕ}
variable (s : Scale k V x F t)
include s

theorem Scale.last : Marked.Height k (log x) :=
  ⟨s.height.kp,s.height.vp.trans s.lo,
    s.height.guard.trans_le (log_le_log (zero_lt_one.trans_le s.height.vp) s.lo)⟩

theorem budget_bound :
    (F.totient:ℝ) * budget V x ≤ log x*x / cutoff (log x) := by
  have h := s.height
  have e := s.pos
  have p := zero_lt_one.trans_le h.vp
  have lx := p.trans_le s.lo
  have a : (log x)^(0.03:ℝ) ≤ 0.001*V^(0.1:ℝ) := by
    have aux : 100000*V^(0.03:ℝ) ≤ V^(0.1:ℝ) := by
      apply (mul_le_mul_of_nonneg_right h.large.le
        (rpow_pos_of_pos p (0.03:ℝ)).le).trans
      rw [← rpow_add p]
      exact rpow_le_rpow_of_exponent_le h.vp (by norm_num)
    apply (rpow_le_rpow lx.le s.hi (by norm_num : (0:ℝ) ≤ 0.03)).trans
    rw [mul_rpow (by norm_num) p.le]
    apply (mul_le_mul_of_nonneg_right
      (rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0.03:ℝ) ≤ 1))
      (rpow_pos_of_pos p _).le).trans
    linarith only [aux,rpow_pos_of_pos p (0.03:ℝ)]
  have b : log (2+2*V) ≤ 4+200*V^(0.005:ℝ) := by
    have a' := log_le_self (rpow_pos_of_pos p (0.005:ℝ)).le
    rw [log_rpow p] at a'
    apply (log_le_log (by positivity) (show 2+2*V ≤ 4*V by linarith only [h.vp])).trans
    rw [log_mul (by norm_num) p.ne']
    linarith only [a',log_le_self (by norm_num : (0:ℝ) ≤ 4)]
  have bu : 0 ≤ budget V x := by unfold budget;positivity
  apply (mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α:=ℝ) |>.mpr (Nat.totient_le F)).trans s.fs) bu).trans
  unfold budget cutoff
  rw [← log_le_log_iff (by positivity) (by positivity)]
  repeat' first | rw [log_mul (by positivity) (by positivity)] | rw [log_pow] | rw [log_exp] |
    rw [log_div (by positivity) (by positivity)]
  push_cast
  nlinarith only [h.large,h.pay,a,b,log_nonneg (h.vp.trans s.lo),
    log_le_self (by norm_num : (0:ℝ) ≤ 10)]

theorem primeBase (bv : BV.Input) :
    |Marked.prior (fun n => Λ n) F t x - x/(F.totient:ℝ)| ≤ budget V x := by
  have h := s.height
  have xp := s.pos
  have p := zero_lt_one.trans_le h.vp
  have le : F ∈ Marked.moduli 1 x := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨s.fp,Nat.le_floor (s.fs.trans (exp_le_exp.mpr ?_))⟩,
      Or.inl rfl⟩
    linarith only [s.lo,tiny h,p]
  obtain ⟨E,ctrl,total⟩ := BV.fromHeight bv xp s.last
  apply ((ctrl _ le).2 t s.cop).trans
  apply (single_le_sum (fun q hq => (ctrl q hq).1) le).trans
  apply total.trans
  have u : x^(1-0.0005:ℝ) ≤ x*exp (-0.01*V^(0.1:ℝ)) := by
    conv_rhs => lhs; rw [← exp_log xp]
    rw [rpow_def_of_pos xp,← exp_add,exp_le_exp]
    linarith only [s.lo,h.small,rpow_pos_of_pos p (0.1:ℝ)]
  have z : (1+log x)^8 ≤ (2+2*V)^17 :=
    (pow_le_pow_left₀ (by linarith only [p,s.lo] : 0 ≤ 1+log x)
      (by linarith only [s.hi] : 1+log x ≤ 2+2*V) 8).trans
      (pow_le_pow_right₀ (by linarith only [p]) (by decide))
  unfold budget
  rw [mul_assoc _ x]
  apply mul_le_mul _ u (by positivity) (by positivity)
  exact mul_le_mul (by norm_num) z (by positivity) (by norm_num)

theorem listBase (h : Short.First k V) (hy : y ∈ Switched.negativeSet) :
    |Marked.prior (Term.count V y) F t x - Term.mass V y x/(F.totient:ℝ)| ≤ budget V x := by
  have p := zero_lt_one.trans_le s.height.vp
  have xp := s.pos
  obtain ⟨E,ctrl,total⟩ := Short.product s.height.vp h hy xp
  have le : F ∈ Short.small V := mem_Icc.mpr ⟨s.fp,Nat.le_floor
    (s.fs.trans (exp_le_exp.mpr (by linarith only [tiny s.height,p])))⟩
  have ge : 1 ≤ Marked.loss k F := by
    apply one_le_pow₀
    exact_mod_cast card_pos.mpr (show F.divisors.Nonempty from
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,s.fp.ne'⟩⟩)
  apply ((ctrl _ le).2 t s.cop).trans
  apply (le_mul_of_one_le_left (ctrl _ le).1 ge).trans
  apply (single_le_sum (s := Short.small V) (f := fun q => Marked.loss k q * E q)
    (fun q hq => mul_nonneg (by unfold Marked.loss;positivity) (ctrl q hq).1) le).trans
  apply total.trans
  unfold budget Short.pay
  calc
    _ = 100*(2+V)^17*x*exp (-0.01*V^(0.1:ℝ)) := by ring
    _ ≤ _ := by gcongr <;> linarith


theorem primeOmit (qp : 0 < q) (qx : (q:ℝ) ≤ x) :
    SBV.missing ⌊x⌋₊ (fun n => Λ n) q ≤ budget V x := by
  have h := s.height
  have xp := s.pos
  have p := zero_lt_one.trans_le h.vp
  have xl : 1 ≤ x := (one_le_exp (p.le.trans s.lo)).trans (exp_log xp).le
  have f : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using xl)
  have v : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast f
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from qp)
  apply (BombieriVinogradov.nonCoprimeMangoldtSum_le_log_mul_log qp.ne' f).trans
  have l : (1:ℝ)/2 ≤ log 2 := by
    have d := Real.le_log_one_add_of_nonneg (x := (1:ℝ)) (by norm_num)
    norm_num at d ⊢
    linarith only [d]
  have z : 1 ≤ x*exp (-0.01*V^(0.1:ℝ)) := by
    conv_rhs => lhs; rw [← exp_log xp]
    rw [← exp_add,one_le_exp_iff]
    linarith only [h.small,s.lo,p]
  have r : log q * log ⌊x⌋₊ / log 2 ≤ 2*(2+2*V)^2 := by
    rw [div_le_iff₀ (by linarith only [l] : 0 < log 2)]
    apply (mul_le_mul
      ((log_le_log (zero_lt_one.trans_le q1) qx).trans (s.hi.trans
        (by linarith : 2*V ≤ 2+2*V)))
      ((log_le_log (zero_lt_one.trans_le v) (Nat.floor_le xp.le)).trans
        (s.hi.trans (by linarith : 2*V ≤ 2+2*V)))
      (log_nonneg v) (by positivity)).trans
    nlinarith only [mul_le_mul_of_nonneg_left l (sq_nonneg (2+2*V))]
  unfold budget
  rw [mul_assoc _ x]
  apply r.trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity) z)
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by linarith only [p]) (by decide))
    (sq_nonneg _) (by norm_num)

theorem listOmit (hy : y ∈ Switched.negativeSet) (qp : 0 < q) (qx : (q:ℝ) ≤ x) :
    SBV.missing ⌊x⌋₊ (Term.count V y) q ≤ budget V x := by
  have h := s.height
  have xp := s.pos
  have p := zero_lt_one.trans_le h.vp
  have a := SBV.arrays p (edgeData h xp s.lo s.hi).2.2.2.2.1 ⌊x⌋₊ hy
  obtain ⟨rp,rl⟩ := SBV.lowerReserve h
  apply (SBV.nonunit (Nat.floor_le xp.le) (by omega : 1 ≤ SBV.reserve V)
    qp qx a.positive a.bounded a.rough).trans
  have u : exp (0.01*V^(0.1:ℝ)) ≤ 4*(SBV.reserve V:ℝ)^2 := by
    rw [show (0.01:ℝ) = 0.005+0.005 by norm_num,add_mul,exp_add]
    exact (mul_self_le_mul_self (by positivity) rl).trans_eq (by ring)
  have tp : (0:ℝ) < SBV.reserve V := Nat.cast_pos.mpr (by omega)
  have z : log x ≤ (2+2*V)^17 := s.hi.trans
    ((show 2*V ≤ 2+2*V by linarith).trans (le_self_pow₀ (by linarith only [p]) (by decide)))
  unfold budget
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_left u
    (show 0 ≤ 2*10^16*log x*x by have := p.trans_le s.lo;positivity)).trans
  rw [← mul_assoc _ 4]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right z xp.le,mul_nonneg
    (pow_nonneg (show 0 ≤ 2+2*V by positivity) 17) xp.le]


/-- This loss depends on the complete modulus. It has no dependence
on the site, the weight, or the word giving that modulus. -/
theorem adjust (pos : ∀ n, 0 ≤ wt n)
    (a : |Marked.prior wt F t x - m/(F.totient:ℝ)| ≤ budget V x)
    (b : SBV.missing ⌊x⌋₊ wt q ≤ budget V x) :
    |(adjusted x wt F t q - m)/(q.totient:ℝ)| ≤ cost x q := by
  let U := (Marked.classSet F t x).filter (fun n => n.Coprime q)
  let Z := (Marked.classSet F t x).filter (fun n => ¬n.Coprime q)
  have eq : (∑ n ∈ U, wt n) + ∑ n ∈ Z, wt n = Marked.prior wt F t x :=
    sum_filter_add_sum_filter_not _ _ _
  have bs : ∑ n ∈ Z, wt n ≤ budget V x := by
    apply le_trans _ b
    apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => pos n)
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
  have h : |(∑ n ∈ U, wt n) - m/(F.totient:ℝ)| ≤ budget V x + budget V x := by
    rw [← eq] at a
    rw [abs_le] at a ⊢
    have z := sum_nonneg (fun n (_ : n ∈ Z) => pos n)
    constructor <;> linarith only [a,bs,z]
  have p : 0 < (F.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr s.fp)
  have u : adjusted x wt F t q - m =
      (F.totient:ℝ) * ((∑ n ∈ U, wt n)-m/(F.totient:ℝ)) := by
    unfold adjusted U
    rw [mul_sub,mul_div_cancel₀ _ p.ne']
  rw [cost,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),u,abs_mul,abs_of_pos p]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_left h p.le).trans
  rw [mul_add]
  exact (add_le_add (budget_bound s) (budget_bound s)).trans_eq (by ring)

theorem prime (bv : BV.Input) (qp : 0 < q) (qx : (q:ℝ) ≤ x) :
    |(adjusted x (fun n => Λ n) F t q - x)/(q.totient:ℝ)| ≤ cost x q :=
  adjust s (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    (primeBase s bv) (primeOmit s qp qx)

theorem product (h : Short.First k V) (hy : y ∈ Switched.negativeSet)
    (qp : 0 < q) (qx : (q:ℝ) ≤ x) :
    |(adjusted x (Term.count V y) F t q - Term.mass V y x)/(q.totient:ℝ)| ≤ cost x q :=
  adjust s (SBV.countPos _ _) (listBase s h hy) (listOmit s hy qp qx)


omit s in
theorem complete {D : Finset ℕ} (h : Marked.Height k (log x)) (xp : 0 < x)
    (range : D ⊆ Icc 1 ⌊x⌋₊) :
    ∑ q ∈ D, Marked.loss k q * cost x q ≤ Error.loss x := by
  let A := 2*log x*x / cutoff (log x)
  let U (q : ℕ) := (q.divisors.card:ℝ)^(4*k+2) / (q.totient:ℝ)
  have lx := zero_le_one.trans h.vp
  have ap : 0 ≤ A := by unfold A cutoff; positivity
  have step (q : ℕ) (hq : q ∈ D) : Marked.loss k q * cost x q ≤ A * U q := by
    have d : 0 < q := (mem_Icc.mp (range hq)).1
    have ge : (1:ℝ) ≤ q.divisors.card := by
      have u : 0 < q.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,d.ne'⟩⟩
      exact_mod_cast (show 1 ≤ q.divisors.card from u)
    change Marked.loss k q * (A / _) ≤ A * _
    rw [← mul_div_assoc,mul_comm (Marked.loss ..),mul_div_assoc]
    unfold U Marked.loss
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ ge (by omega)) (Nat.cast_nonneg _)) ap
  have xf : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one]
    exact (one_le_exp lx).trans (exp_log xp).le)
  have u : (1+log ⌊x⌋₊)^(2^(4*k+3):ℕ) ≤ (1+log x)^(2^(4*k+3):ℕ) := by
    have e : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast xf
    apply pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg e))
    exact add_le_add le_rfl (log_le_log (zero_lt_one.trans_le e) (Nat.floor_le xp.le))
  calc
    _ ≤ ∑ q ∈ D, A * U q := sum_le_sum step
    _ ≤ ∑ q ∈ Icc 1 ⌊x⌋₊, A * U q :=
      sum_le_sum_of_subset_of_nonneg range (fun q _ _ => by unfold U;positivity)
    _ ≤ A * (1+log x)^(2^(4*k+3):ℕ) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Erdos287.WeightedBV.sum_divisor_pow_div_totient_le (4*k+2) ⌊x⌋₊).trans u) ap
    _ = x * (2*log x*(1+log x)^(2^(4*k+3):ℕ) / cutoff (log x)) := by unfold A; ring
    _ ≤ Error.loss x := mul_le_mul_of_nonneg_left (divCost h) xp.le

omit s in
theorem range_bound (xp : 0 < x) (lx : 1 ≤ log x) :
    mainRange x ⊆ Icc 1 ⌊x⌋₊ := by
  have hx := (one_le_exp (zero_le_one.trans lx)).trans_eq (exp_log xp)
  intro l hl
  exact Icc_subset_Icc le_rfl (Nat.floor_mono (rpow_le_self_of_one_le hx (by norm_num)))
    (mem_sdiff.mp (mem_filter.mp hl).1).1


#print axioms Scale.last
#print axioms budget_bound
#print axioms primeBase
#print axioms listBase
#print axioms primeOmit
#print axioms listOmit
#print axioms adjust
#print axioms prime
#print axioms product
#print axioms complete
#print axioms range_bound
end Gap287.G41.Center
