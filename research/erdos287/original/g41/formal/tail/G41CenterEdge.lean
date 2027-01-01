import G41CenterThin

/-! Common taper, with no loss from the number of factorizations.
Both exceptional bands are charged after returning to the full
coefficient at each integer. -/
noncomputable section
namespace Gap287.G41.Thin
open Real Finset Center Term Large
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2300000

def delta (x : ℝ) := 1 / cutoff (log x)^2

def Y (x : ℝ) := x / exp ((log x)^(0.04:ℝ))

variable {x : ℝ} {k : ℕ} {S : Finset ℕ}

theorem diameter (sub : S ⊆ Icc 1 ⌊x⌋₊)
    (dif : ∀ n ∈ S, ∀ m ∈ S, (n:ℝ) - m ≤ width x) : Band x S := by
  by_cases h : S.Nonempty
  · refine ⟨sub,S.min' h,fun n hn => ?_⟩
    have e := min'_le S n hn
    rw [Nat.cast_sub e]
    exact ⟨e,dif n hn _ (min'_mem S h)⟩
  simp [Band,not_nonempty_iff_eq_empty.mp h]

theorem scale (h : Marked.Height k (log x)) (xp : 0 < x) :
    x^(0.99:ℝ) ≤ Y x ∧ 1024*Y x ≤ width x := by
  have p := zero_lt_one.trans_le h.vp
  have small := h.small
  have l : (log x)^(0.04:ℝ) ≤ (log x)^(0.1:ℝ) :=
    rpow_le_rpow_of_exponent_le h.vp (by norm_num)
  have w : 100000*(log x)^(0.03:ℝ) ≤ (log x)^(0.04:ℝ) := by
    apply (mul_le_mul_of_nonneg_right h.large.le (rpow_pos_of_pos p (0.03:ℝ)).le).trans
    rw [← rpow_add p]
    exact rpow_le_rpow_of_exponent_le h.vp (by norm_num)
  have t : 1 ≤ (log x)^(0.03:ℝ) := one_le_rpow h.vp (by norm_num)
  unfold width cutoff Y
  constructor
  all_goals
    rw [← log_le_log_iff (by positivity) (by positivity)]
    repeat' first | rw [log_div (by positivity) (by positivity)] |
      rw [log_mul (by positivity) (by positivity)] | rw [log_pow] | rw [log_rpow xp] | rw [log_exp]
    push_cast
    linarith only [small,t,w,l,log_le_self (by norm_num : (0:ℝ) ≤ 1024)]

theorem delta_le (h : Marked.Height k (log x)) : 0 < delta x ∧ delta x ≤ 1 := by
  have p := zero_lt_one.trans_le h.vp
  have l : 1 ≤ cutoff (log x) := one_le_exp (by positivity)
  have w : 0 < cutoff (log x) := zero_lt_one.trans_le l
  exact ⟨one_div_pos.mpr (by positivity),(div_le_one (by positivity)).mpr (one_le_pow₀ l)⟩

theorem left (h : Marked.Height k (log x)) (xp : 0 < x)
    (sub : S ⊆ Icc 1 ⌊x⌋₊)
    (small : ∀ n ∈ S, (n:ℝ) ≤ 256*Y x*exp (delta x)) : Band x S := by
  have d := (delta_le h).2
  have b := (exp_le_exp.mpr d).trans (show exp 1 ≤ 4 by linarith only [exp_one_lt_d9])
  have p : 0 < Y x := div_pos xp (exp_pos _)
  apply diameter sub
  intro n hn m _
  have u := (small n hn).trans (mul_le_mul_of_nonneg_left b (by positivity))
  linarith only [u,(scale h xp).2,Nat.cast_nonneg (α:=ℝ) m]

theorem right (xp : 0 < x) (sub : S ⊆ Icc 1 ⌊x⌋₊)
    (large : ∀ n ∈ S, x * exp (-delta x) ≤ (n:ℝ)) : Band x S := by
  apply diameter sub
  intro n hn m hm
  have upper := (Nat.cast_le.mpr (mem_Icc.mp (sub hn)).2).trans (Nat.floor_le xp.le)
  have b := (mul_le_mul_of_nonneg_left (add_one_le_exp (-delta x)) xp.le).trans (large m hm)
  rw [show width x = x * delta x by unfold delta width;ring]
  linarith only [upper,b]


theorem huge (h : Marked.Height k (log x)) : 10^16 ≤ log x := by
  nlinarith only [h.large,h.pay,h.small]

theorem payWindows (h : Marked.Height k (log x)) (xp : 0 < x)
    {d b : ℝ} (db : d ≤ 15*(1+2*log x)^8) (d0 : 0 ≤ d) (bb : b ≤ log x) :
    d * ((1+b/delta x)*Y x) ≤ Error.loss x := by
  let v := log x
  let C := cutoff v
  have p : 0 < v := zero_lt_one.trans_le h.vp
  have a : 100000*v^(0.03:ℝ) ≤ v^(0.04:ℝ) := by
    apply (mul_le_mul_of_nonneg_right h.large.le (rpow_pos_of_pos p (0.03:ℝ)).le).trans
    rw [← rpow_add p]
    exact rpow_le_rpow_of_exponent_le h.vp (by norm_num)
  have b' : v^(0.01:ℝ) ≤ v^(0.03:ℝ) :=
    rpow_le_rpow_of_exponent_le h.vp (by norm_num)
  have t : 1 ≤ v^(0.03:ℝ) := one_le_rpow h.vp (by norm_num)
  have cv : v ≤ C := by
    have e := log_le_sub_one_of_pos (rpow_pos_of_pos p (0.005:ℝ))
    rw [log_rpow p] at e
    have y : 100000*v^(0.005:ℝ) ≤ v^(0.03:ℝ) := by
      apply (mul_le_mul_of_nonneg_right h.large.le (rpow_pos_of_pos p (0.005:ℝ)).le).trans
      rw [← rpow_add p]
      exact rpow_le_rpow_of_exponent_le h.vp (by norm_num)
    rw [← log_le_log_iff p (show 0 < C from exp_pos _)]
    unfold C cutoff
    rw [log_exp]
    linarith only [e,y,t]
  have ch : 10^16 ≤ C := (huge h).trans cv
  have cp : 0 < C := p.trans_le cv
  have c : 1 ≤ C := h.vp.trans cv
  have cy : 0 < Y x := div_pos xp (exp_pos _)
  have price : d ≤ C^17 := by
    have f : 1+2*log x ≤ C^2 := by linarith only [ch,sq_nonneg (C-2),show log x ≤ C from cv]
    exact db.trans ((mul_le_mul (show 15 ≤ C by linarith only [ch])
      (pow_le_pow_left₀ (by have : 0 < log x := p;positivity) f 8)
      (by positivity) cp.le).trans_eq (by ring))
  have s : 1+b/delta x ≤ C^4 := by
    change 1+b/(1/C^2) ≤ _
    rw [div_div_eq_mul_div,div_one]
    have r := mul_le_mul_of_nonneg_right (bb.trans cv) (sq_nonneg C)
    have e := mul_le_mul_of_nonneg_left (show 2 ≤ C by linarith only [ch])
      (show 0 ≤ C^3 by positivity)
    linarith only [r,e,one_le_pow₀ c (n:=3)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s cy.le) d0).trans
  apply (mul_le_mul_of_nonneg_right price (by positivity : 0 ≤ C^4*Y x)).trans
  rw [← mul_assoc,← pow_add]
  unfold C cutoff Y Error.loss v
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_exp,log_div xp.ne' (by positivity),
    log_exp,log_mul xp.ne' (by positivity),log_exp]
  push_cast
  change 21*v^(0.03:ℝ) + (v-v^(0.04:ℝ)) ≤ v + -(v^(0.01:ℝ))/4
  linarith only [a,b',t]

theorem sumBands (h : Marked.Height k (log x)) (xp : 0 < x)
    (sub : S ⊆ Icc 1 ⌊x⌋₊)
    (edges : ∀ n ∈ S, (n:ℝ) < 256*Y x*exp (delta x) ∨ x/exp (delta x) < (n:ℝ))
    (K : ℕ → ℝ) (A : ℝ)
    (pay : ∀ B, Band x B → log x * (∑ n ∈ B, |K n|) ≤ A) :
    log x * (∑ n ∈ S, |K n|) ≤ A + A := by
  let p := fun n : ℕ => (n:ℝ) < 256*Y x*exp (delta x)
  have l := left h xp ((filter_subset p S).trans sub) (fun _ u => (mem_filter.mp u).2.le)
  have r : Band x (S.filter fun n => ¬p n) := by
    apply right xp ((filter_subset _ _).trans sub)
    intro n u
    obtain ⟨m,c⟩ := mem_filter.mp u
    rw [exp_neg,← div_eq_mul_inv]
    exact ((edges n m).resolve_left c).le
  rw [← sum_filter_add_sum_filter_not S p,mul_add]
  exact add_le_add (pay _ l) (pay _ r)


variable {a : Main.Data}

def Cheap (a : Main.Data) (x : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ B, Band x B → log x * (∑ n ∈ B, |K n|) ≤ allowance a x/1000000

theorem costed (vp : 1 ≤ a.v) (h : Marked.Height k (log x)) (xp : 0 < x)
    (K : ℕ → ℝ) (pay : Cheap a x K)
    (sub : S ⊆ Icc 1 ⌊x⌋₊)
    (edges : ∀ n ∈ S, (n:ℝ) < 256*Y x*exp (delta x) ∨ x/exp (delta x) < (n:ℝ)) :
    log x * ((∑ n ∈ Icc 1 ⌊256*Y x⌋₊, |K n|) + ∑ n ∈ S, |K n|) + Error.loss x ≤
      allowance a x /8 := by
  have b := pay _ (low h xp)
  have c := sumBands h xp sub edges K _ pay
  have l : 0 < Error.loss x := mul_pos xp (exp_pos _)
  have d := le_mul_of_one_le_right l.le (one_le_pow₀ (show 1 ≤ 1+a.v by linarith only [vp])
    (n := 2*a.b.k))
  rw [mul_add]
  unfold Y
  linarith only [b,c,l,d,bill (a:=a) vp xp]


#print axioms diameter
#print axioms scale
#print axioms delta_le
#print axioms left
#print axioms right
#print axioms huge
#print axioms payWindows
#print axioms sumBands
#print axioms costed
end Gap287.G41.Thin
