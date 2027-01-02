import ReserveDivisors
import G41BV
import G41EndpointPrimes
import G41MarkNorm
import G41Scalars

/-! Only the complete moduli avoiding one common reservation at the
two actual endpoints are requested. No unrestricted BV assumption. -/
noncomputable section
namespace Gap287.G41.Reservation
open Finset Real Setup Length Marked
open scoped Classical
set_option maxHeartbeats 2000000

def mean (v : ℕ) (x : ℝ) : Prop :=
  ∑ q ∈ moduli v x, BV.sup x q ≤ x * exp (-0.8 * (log x)^(0.1:ℝ))

def capped (x : ℝ) (q : ℕ) : ℝ :=
  min (BV.sup x q + 2*√x*log x) (2*log x*x / q.totient)

variable {k v q : ℕ} {x : ℝ}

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

private theorem envelope (xp : 0 < x) (lx : 1 ≤ log x) (qp : 0 < q)
    (qx : (q:ℝ) ≤ x) (t : ℕ) :
    |prior theta q t x - x/(q.totient:ℝ)| ≤ 2*log x*x/(q.totient:ℝ) := by
  have lp := zero_le_one.trans lx
  have φ : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp)
  have n : (↑(classSet q t x).card:ℝ) * q.totient ≤ x+x := by
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le q))
      (Nat.cast_nonneg (α:=ℝ) _)).trans
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cards ⌊x⌋₊ q t))
      (Nat.cast_nonneg (α:=ℝ) _)).trans
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← Nat.cast_mul]
    exact add_le_add ((Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans
      (Nat.floor_le xp.le)) qx
  have weight : ∀ i ∈ classSet q t x, 0 ≤ theta i ∧ theta i ≤ log x := by
    intro i hi
    obtain ⟨⟨ip,ix⟩,_⟩ := (memClass xp.le).mp hi
    unfold theta
    split
    · exact ⟨log_nonneg (by exact_mod_cast ip),log_le_log (Nat.cast_pos.mpr ip) ix⟩
    · exact ⟨le_rfl,lp⟩
  have w : 0 ≤ prior theta q t x := sum_nonneg fun i hi => (weight i hi).1
  have u : prior theta q t x ≤ 2*log x*x/(q.totient:ℝ) := by
    apply (sum_le_sum fun i hi => (weight i hi).2).trans
    rw [sum_const,nsmul_eq_mul,le_div_iff₀ φ]
    linarith only [mul_le_mul_of_nonneg_left n lp]
  have s := div_le_div_of_nonneg_right
    (show x ≤ 2*log x*x by nlinarith only [lx,xp]) φ.le
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (div_nonneg xp.le φ.le)).trans u,
    (sub_le_self _ w).trans s⟩

private theorem level (xp : 0 < x) (lp : 1 ≤ log x) :
    exp (0.4995*log x) ≤ x := by
  rw [← le_log_iff_exp_le xp]
  linarith only [lp]

theorem controls (xp : 0 < x) (lp : 1 ≤ log x) (v : ℕ) :
    Controls v x theta (capped x) := by
  intro q hq
  obtain ⟨⟨qp,lim⟩,_⟩ := memModuli.mp hq
  have hx : 1 ≤ x := (log_nonneg_iff xp).mp (zero_le_one.trans lp)
  have bound : ∀ t : ℕ, t.Coprime q →
      |prior theta q t x - x/(q.totient:ℝ)| ≤ capped x q := by
    intro t ht
    refine le_min ?_ (envelope xp lp qp (lim.trans (level xp lp)) t)
    rw [show prior theta q t x - x/(q.totient:ℝ) =
      (prior ArithmeticFunction.vonMangoldt q t x - x/(q.totient:ℝ)) -
      (prior ArithmeticFunction.vonMangoldt q t x - prior theta q t x) by ring]
    exact (abs_sub ..).trans (add_le_add (BV.unit x qp ht) (Endpoint.powers hx q t))
  exact ⟨(abs_nonneg _).trans (bound 1 (Nat.coprime_one_left _)),bound⟩

private theorem logCost {u : ℝ} (h : Height k u) :
    log u ≤ 200*u^(0.005:ℝ) := by
  have up := zero_lt_one.trans_le h.vp
  have b := log_le_self (rpow_pos_of_pos up (0.005:ℝ)).le
  rw [log_rpow up] at b
  linarith only [b]

private theorem charge (h : Height k (log x)) (xp : 0 < x) (v : ℕ) :
    ((moduli v x).card:ℝ) * (2*√x*log x) ≤ x * exp (-0.8*(log x)^(0.1:ℝ)) := by
  have lp := zero_lt_one.trans_le h.vp
  have count : ((moduli v x).card:ℝ) ≤ exp (0.4995*log x) := by
    apply (Nat.le_floor_iff (exp_pos _).le).mp
    unfold moduli
    exact (card_filter_le ..).trans (by rw [Nat.card_Icc]; omega)
  apply (mul_le_mul_of_nonneg_right count
    (show 0 ≤ 2*√x*log x by positivity)).trans
  rw [sqrt_eq_rpow,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) lp.ne',log_mul (by norm_num) (by positivity),
    log_rpow xp,log_mul xp.ne' (by positivity),log_exp]
  nlinarith only [logCost h,h.large,h.pay,h.small,
    log_le_self (by norm_num : (0:ℝ) ≤ 2)]

private theorem budget (h : Height k (log x)) (xp : 0 < x) :
    (2*x * exp (-0.8*(log x)^(0.1:ℝ))) *
      (2*log x*x*(1+log x)^(2^(4*k+3):ℕ)) ≤ (allowance x)^2 := by
  have lp := zero_lt_one.trans_le h.vp
  have z : log (1+log x) ≤ 2+200*(log x)^(0.005:ℝ) := by
    apply (log_le_log (by positivity)
      (show 1+log x ≤ 2*log x by linarith only [h.vp])).trans
    rw [log_mul (by norm_num) lp.ne']
    exact add_le_add (log_le_self (by norm_num)) (logCost h)
  have e := mul_le_mul h.loss.le z (log_nonneg (by linarith only [lp]))
    (by positivity)
  unfold allowance
  rw [← log_le_log_iff (by positivity) (by positivity)]
  repeat' first | rw [log_mul (by positivity) (by positivity)] | rw [log_pow] | rw [log_exp]
  push_cast
  nlinarith only [e,logCost h,h.large,h.pay,log_le_self (by norm_num : (0:ℝ) ≤ 2)]

theorem weighted (h : Height k (log x)) (xp : 0 < x) (hyp : mean v x) :
    Weighted k v x (capped x) := by
  have ctrl := controls xp h.vp v
  refine ⟨ctrl,?_⟩
  have lp := zero_lt_one.trans_le h.vp
  have raw : ∑ q ∈ moduli v x, capped x q ≤ 2*x * exp (-0.8*(log x)^(0.1:ℝ)) := by
    refine (sum_le_sum (s := moduli v x) fun q _ =>
      (min_le_left (BV.sup x q + 2*√x*log x) (2*log x*x/q.totient))).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    unfold mean at hyp
    linarith only [hyp,charge h xp v]
  let G (q : ℕ) := 2*log x*x*((q.divisors.card:ℝ)^(4*k+2) / (q.totient:ℝ))
  have gp : ∀ q, 0 ≤ G q := fun _ => by unfold G; positivity
  have step : ∀ q ∈ moduli v x, (loss k q * capped x q)^2 ≤ capped x q * G q := by
    intro q hq
    have non := (ctrl q hq).1
    have lim : capped x q ≤ 2*log x*x/(q.totient:ℝ) := min_le_right ..
    calc
      _ = (capped x q * loss k q ^ 2) * capped x q := by ring
      _ ≤ (capped x q * loss k q ^ 2) * (2*log x*x/(q.totient:ℝ)) :=
        mul_le_mul_of_nonneg_left lim (by positivity)
      _ = capped x q * G q := by
        unfold G loss
        rw [← pow_mul,show (2*k+1)*2 = 4*k+2 by omega]
        ring
  have f : ∑ q ∈ moduli v x, G q ≤ 2*log x*x*(1+log x)^(2^(4*k+3):ℕ) := by
    have sub : moduli v x ⊆ Icc 1 ⌊x⌋₊ := by
      intro q hq
      obtain ⟨⟨qp,lim⟩,_⟩ := memModuli.mp hq
      exact mem_Icc.mpr ⟨qp,Nat.le_floor (lim.trans (level xp h.vp))⟩
    apply (sum_le_sum_of_subset_of_nonneg sub fun q _ _ => gp q).trans
    unfold G
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (divisor_moment ⌊x⌋₊ (4*k+2)).trans
    have hx : 1 ≤ x := (log_nonneg_iff xp).mp lp.le
    have pos : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg pos))
      (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le pos) (Nat.floor_le xp.le))) _
  have c := sum_sq_le_sum_mul_sum_of_sq_le_mul (moduli v x)
    (fun q hq => (ctrl q hq).1) (fun q _ => gp q) step
  have b := (c.trans (mul_le_mul raw f (sum_nonneg fun q _ => gp q) (by positivity))).trans
    (budget h xp)
  exact le_of_sq_le_sq b (mul_pos xp (exp_pos _)).le

variable {b : Forms} {M i : ℕ} {c : ℝ}

theorem instanceAt (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) (l : 1 ≤ c) (u : c ≤ 3)
    (hyp : mean v (Setup.x b M i c)) : ∃ E, Weighted b.k v (Setup.x b M i c) E := by
  have ht := endHeight b big hi l u
  have xp := (endpoint b (show 0 < M by have := Forms.large big;omega)).trans_le
    (endpointBounds b big hi l u).1
  exact ⟨_,weighted ht xp hyp⟩

/-- The two hypotheses are equation (3) of Removal at the transformed endpoints.
They permit the same omitted prime chosen before constructing the forms. -/
theorem single (s : Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (left : ∀ i ∈ range b.k, mean v (Setup.x b M i 2.997))
    (right : ∀ i ∈ range b.k, mean v (Setup.x b M i 2.999)) :
    Main.Single (Progression.data M s) := by
  apply Scalars.single s big
  apply Marked.transfer s big
  · exact fun i hi => instanceAt big hi (by norm_num) (by norm_num) (left i hi)
  · exact fun i hi => instanceAt big hi (by norm_num) (by norm_num) (right i hi)

#print axioms weighted
#print axioms single
end Gap287.G41.Reservation
