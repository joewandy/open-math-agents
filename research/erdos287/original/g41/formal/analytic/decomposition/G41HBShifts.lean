import G41HBDilation

/-! Sparse supports for actual hits in the dilated first square.
This includes n = 1 and the entire nonzero support of the long majorant.
The shift product need not be squarefree. Only the counted moduli do. -/
noncomputable section
namespace Gap287.G41.HB.Shifts
open Finset Real Windows
open scoped Classical
set_option maxHeartbeats 2500000

variable {v x : ℝ} {k M U N r i w u n : ℕ} {b : Forms} {H : Finset ℕ}

def cost (v : ℝ) := exp (v^(0.035:ℝ))
def allowance (v : ℝ) := exp (v^(0.037:ℝ))

theorem price (h : Marked.Height k v) :
    exp (1 + 8*v^(0.03:ℝ)*log v) ≤ cost v := by
  have vp := zero_lt_one.trans_le h.vp
  have l : 10 * log v ≤ v^(0.005:ℝ) := by
    have a := log_le_self (rpow_pos_of_pos vp (0.001:ℝ)).le
    rw [log_rpow vp] at a
    have e : 10000 ≤ v^(0.004:ℝ) := by
      rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos vp _),log_rpow vp]
      nlinarith only [h.guard,h.kp,log_le_self (by norm_num : (0:ℝ) ≤ 10000)]
    have y := mul_le_mul_of_nonneg_right e (rpow_pos_of_pos vp (0.001:ℝ)).le
    rw [← rpow_add vp,show (0.004:ℝ)+0.001=0.005 by norm_num] at y
    linarith only [a,y]
  have e := mul_le_mul_of_nonneg_left l (rpow_pos_of_pos vp (0.03:ℝ)).le
  rw [← rpow_add vp,show (0.03:ℝ)+0.005=0.035 by norm_num] at e
  exact exp_le_exp.mpr (by linarith only [e,h.large,
    rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.005:ℝ) ≤ 0.035)])

theorem fit (h : Marked.Height k v) : cost v * allowance v ≤ exp (v^(0.038:ℝ)) := by
  have vp := zero_lt_one.trans_le h.vp
  have e : 2 ≤ v^(0.001:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos vp _),log_rpow vp]
    nlinarith only [h.guard,h.kp,log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  have t := mul_le_mul_of_nonneg_right e (rpow_pos_of_pos vp (0.037:ℝ)).le
  rw [← rpow_add vp,show (0.001:ℝ)+0.037=0.038 by norm_num] at t
  rw [cost,allowance,← exp_add,exp_le_exp]
  linarith only [t,rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.035:ℝ) ≤ 0.037)]

theorem sparseCount (h : Marked.Height k v) (m : (H.card:ℝ) ≤ v^4) :
    ((Cap.sparse v H).card:ℝ) ≤ cost v := by
  let t := exp (-(4*log v))
  have vp := zero_lt_one.trans_le h.vp
  have l := log_nonneg h.vp
  have tp : 0 < t := exp_pos _
  have small : (H.card:ℝ)*t ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right m tp.le).trans_eq
    have e : exp (4*log v) = v^4 := by
      rw [← show (↑(4:ℕ):ℝ) = 4 by norm_num,exp_nat_mul,exp_log vp]
    rw [← e,show t = exp (-(4*log v)) from rfl,← exp_add,add_neg_cancel,exp_zero]
  have big (A : Finset ℕ) (hc : (A.card:ℝ) ≤ 2*v^(0.03:ℝ)) : exp (8*v^(0.03:ℝ)*log v) * t^A.card ≥ 1 := by
    unfold t
    rw [← exp_nat_mul,← exp_add]
    exact one_le_exp (by linarith only [mul_le_mul_of_nonneg_right hc l])
  have bound : (∑ A ∈ H.powerset, t^A.card) ≤ exp 1 := by
    have e := Finset.prod_one_add (f:=fun _ : ℕ => t) H
    simp only [prod_const] at e
    rw [← e]
    have t1 : 1+t ≤ exp t := by rw [add_comm]; exact add_one_le_exp t
    apply (pow_le_pow_left₀ (by positivity) t1 _).trans
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr small
  apply le_trans _ (price h)
  calc
    _ = ∑ _A ∈ Cap.sparse v H, (1:ℝ) := by simp
    _ ≤ ∑ A ∈ Cap.sparse v H, exp (8*v^(0.03:ℝ)*log v) * t^A.card :=
      sum_le_sum fun A ha => big A (mem_filter.mp ha).2
    _ ≤ ∑ A ∈ H.powerset, exp (8*v^(0.03:ℝ)*log v) * t^A.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ exp (8*v^(0.03:ℝ)*log v) * exp 1 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left bound (exp_pos _).le
    _ = _ := by rw [← exp_add,add_comm]

theorem count (h : Marked.Height k v) (m : (H.card:ℝ) ≤ v^4) (F : ℕ) :
    ((Cap.moduli F v H).card:ℝ) ≤ cost v :=
  (Nat.cast_le.mpr card_image_le).trans (sparseCount h m)

theorem member (sq : Squarefree r) (rank : (r.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ))
    (sub : r.primeFactors ⊆ H) : r ∈ Cap.moduli 1 v H := by
  refine mem_image.mpr ⟨r.primeFactors,mem_filter.mpr ⟨mem_powerset.mpr sub,rank⟩,?_⟩
  rw [one_mul,Nat.prod_primeFactors_of_squarefree sq]

theorem distinct (h : Marked.Height k v) (m : (H.card:ℝ) ≤ v^4) {P : Finset ℕ}
    (ok : ∀ r ∈ P, Squarefree r ∧ (r.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ) ∧
      r.primeFactors ⊆ H) : (P.card:ℝ) ≤ cost v := by
  apply le_trans _ (count h m 1)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro r hr
  obtain ⟨sq,rank,sub⟩ := ok r hr
  exact member sq rank sub

theorem inherited {q : ℕ} (qp : 0 < q) (small : ¬ Large.exceptional v q) (d : r ∣ q) :
    (r.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ) := by
  apply le_trans _ (Cap.smallRank qp small)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨pr,dp,-⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨pr,dp.trans d,qp.ne'⟩

def value (b : Forms) (i t w : ℕ) := w + b.h t - b.h i
def product (b : Forms) (i w : ℕ) := ∏ t ∈ range b.k, value b i t w

/-- Strict at the lower edge of the entire smooth support. -/
structure Range (b : Forms) (i : ℕ) (x : ℝ) (w : ℕ) : Prop where
  lo : b.h i < w
  hi : (w:ℝ) ≤ exp (3*log x)

theorem longLower (h : Marked.Height k (log x)) (xp : 0 < x) (s : Size x M U N) :
    2*exp ((log x)^(0.005:ℝ)) < M := by
  have np : (0:ℝ) < N := Nat.cast_pos.mpr s.np
  apply lt_of_mul_lt_mul_right _ np.le
  apply lt_of_le_of_lt _ s.low
  rw [Thin.Y,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) np.ne',log_mul (by norm_num) (exp_pos _).ne',
    log_mul (by norm_num) (by positivity),log_div xp.ne' (exp_pos _).ne',
    log_exp,log_exp]
  linarith only [s.hi,h.small,OrderBox.large h,log_two_lt_d9,
    log_nonneg (by norm_num : (1:ℝ) ≤ 256),
    rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.005:ℝ) ≤ 0.1),
    rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.04:ℝ) ≤ 0.1)]

theorem longUpper (h : Marked.Height b.k (log x)) (xp : 0 < x)
    (hi : i ∈ range b.k) (s : Size x M U N) :
    5*((b.c i:ℝ)*M)*N ≤ exp (3*log x) := by
  calc
    _ = 5*(b.c i:ℝ)*((M:ℝ)*N) := by ring
    _ ≤ 5*exp ((log x)^(0.005:ℝ))*(256*x) := by
      have c := Dilated.slope h hi
      have t := s.top.le
      gcongr
    _ ≤ _ := by
      rw [← log_le_log_iff (by positivity) (exp_pos _),
        log_mul (by positivity) (by positivity),
        log_mul (by norm_num) (exp_pos _).ne',log_mul (by norm_num) xp.ne',
        log_exp,log_exp]
      linarith only [h.large,rpow_le_self_of_one_le h.vp (by norm_num : (0.005:ℝ) ≤ 1),
        log_le_self (by norm_num : (0:ℝ) ≤ 5),log_le_self (by norm_num : (0:ℝ) ≤ 256)]

theorem scaledMax (h : Marked.Height b.k (log x)) (xp : 0 < x)
    (hi : i ∈ range b.k) (s : Size x M U N) : (b.c i:ℝ)*M ≤ exp (3*log x) := by
  apply le_trans _ (longUpper h xp hi s)
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 5)).trans
    (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr s.np))

theorem onSupport (h : Marked.Height b.k (log x)) (xp : 0 < x) (hi : i ∈ range b.k)
    (s : Size x M U N) (lower : (b.c i:ℝ)*M/2 < u) (upper : (u:ℝ) ≤ 5*((b.c i:ℝ)*M))
    (hn : n ∈ Icc 1 N) : Range b i x (u*n) := by
  have c := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) M) (Nat.one_le_cast.mpr (b.cp i hi))
  have t : (b.h i:ℝ) < u := by
    linarith only [Dilated.shift h hi,longLower h xp s,c,lower]
  obtain ⟨l,r⟩ := mem_Icc.mp hn
  refine ⟨(Nat.cast_lt.mp t).trans_le (Nat.le_mul_of_pos_right _ l),?_⟩
  rw [Nat.cast_mul]
  exact (mul_le_mul upper (Nat.cast_le.mpr r) (Nat.cast_nonneg _) (by positivity)).trans
    (longUpper h xp hi s)

theorem Range.pos (e : Range b i x w) (t : ℕ) : 0 < value b i t w :=
  Nat.sub_pos_of_lt (e.lo.trans_le (Nat.le_add_right _ _))

theorem Range.nonzero (e : Range b i x w) : product b i w ≠ 0 :=
  (prod_pos fun t _ => e.pos t).ne'

theorem Range.size (e : Range b i x w) (h : Marked.Height b.k (log x))
    {t : ℕ} (ht : t ∈ range b.k) : (value b i t w:ℝ) ≤ exp (4*log x) := by
  have l : (b.h t:ℝ) ≤ exp (3*log x) :=
    (Dilated.shift h ht).trans (exp_le_exp.mpr (by
      linarith only [h.vp,rpow_le_self_of_one_le h.vp (by norm_num : (0.005:ℝ) ≤ 1)]))
  calc
    _ ≤ ((w+b.h t:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    _ ≤ 2*exp (3*log x) := by rw [Nat.cast_add]; linarith only [e.hi,l]
    _ ≤ _ := by
      rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by norm_num) (exp_pos _).ne',
        log_exp,log_exp]
      linarith only [h.vp,log_two_lt_d9]

theorem Range.card (e : Range b i x w) (h : Marked.Height b.k (log x)) :
    ((product b i w).primeFactors.card:ℝ) ≤ (log x)^4 := by
  let d := product b i w
  have l : 0 < d := Nat.pos_of_ne_zero e.nonzero
  have r : (2:ℝ)^d.primeFactors.card ≤ d := by
    exact_mod_cast (Marked.divisorCount l).trans (Nat.card_divisors_le_self _)
  have m : (d:ℝ) ≤ exp (4*log x)^b.k := by
    unfold d product
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _t ∈ range b.k, exp (4*log x) :=
        prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ ht => e.size h ht)
      _ = _ := by rw [prod_const,card_range]
  have q := log_le_log (by positivity) (r.trans m)
  rw [log_pow,log_pow,log_exp] at q
  have c := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) d.primeFactors.card)
  have kx : (b.k:ℝ) ≤ log x :=
    (Cap.dim' h).trans (rpow_le_self_of_one_le h.vp (by norm_num))
  have vp := zero_lt_one.trans_le h.vp
  have ge : 8 ≤ log x := by linarith only [OrderBox.large h]
  calc
    _ ≤ (b.k:ℝ)*(8*log x) := by
      change (d.primeFactors.card:ℝ) ≤ _
      linarith only [q,c,Nat.cast_nonneg (α:=ℝ) d.primeFactors.card]
    _ ≤ log x*(log x*log x) := by gcongr
    _ = (log x)^3 := by ring
    _ ≤ (log x)^4 := pow_le_pow_right₀ h.vp (by decide)

theorem Range.roots (e : Range b i x w) {c : ℕ} (hit : w ≡ c [MOD r])
    (root : ∀ p ∈ r.primeFactors, ∃ t ∈ range b.k, c+b.h t ≡ b.h i [MOD p]) :
    r.primeFactors ⊆ (product b i w).primeFactors := by
  intro p hp
  obtain ⟨t,ht,z⟩ := root p hp
  obtain ⟨pr,dp,-⟩ := Nat.mem_primeFactors.mp hp
  have m : b.h i ≤ w+b.h t := (e.lo.trans_le (Nat.le_add_right _ _)).le
  have d : p ∣ value b i t w :=
    (Nat.modEq_iff_dvd' m).mp (((hit.of_dvd dp).add_right (b.h t)).trans z).symm
  exact Nat.mem_primeFactors.mpr ⟨pr,d.trans (dvd_prod_of_mem (value b i · w) ht),e.nonzero⟩

theorem Range.divisors (e : Range b i x w) (h : Marked.Height b.k (log x))
    {T : Finset ℕ} (ok : ∀ r ∈ T,
      Squarefree r ∧ (r.primeFactors.card:ℝ) ≤ 2*(log x)^(0.03:ℝ) ∧ r ∣ product b i w) :
    (T.card:ℝ) ≤ cost (log x) := by
  apply distinct h (e.card h)
  intro r hr
  obtain ⟨sq,rank,d⟩ := ok r hr
  refine ⟨sq,rank,?_⟩
  intro p hp
  obtain ⟨pr,dp,-⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨pr,dp.trans d,e.nonzero⟩

#print axioms sparseCount
#print axioms count
#print axioms distinct
#print axioms fit
#print axioms inherited
#print axioms scaledMax
#print axioms onSupport
#print axioms Range.card
#print axioms Range.roots
#print axioms Range.divisors
end Gap287.G41.HB.Shifts
end
