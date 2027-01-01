import G41Boxes

/-! Quantitative bounds for the physical kernel before the first square.
All complete moduli already obey the nonexceptional divisor cutoff. -/
noncomputable section
namespace Gap287.G41.HB.Cap
open Finset Real
open scoped Classical
set_option maxHeartbeats 2200000

def price (v : ℝ) := exp (2000*v^(0.035:ℝ))

variable {v x V : ℝ} {k q : ℕ}

theorem pos (v : ℝ) : 0 < price v := exp_pos _

theorem two (n : ℕ) : n+1 ≤ (2:ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

section Scale
variable (h : Marked.Height k v)
include h

theorem dim : 2*(k:ℝ)+1 ≤ v^(0.005:ℝ) := by
  have e : 2*k+1 ≤ (2:ℕ)^(4*k+3) := le_trans (by omega) (two (4*k+3))
  have a : 2*(k:ℝ)+1 ≤ (2:ℝ)^(4*k+3) := by exact_mod_cast e
  exact a.trans h.loss.le

theorem dim' : (k:ℝ) ≤ v^(0.005:ℝ) :=
  le_trans (by linarith only [h.kp]) (dim h)

theorem vl : log v ≤ 200*v^(0.005:ℝ) := by
  have p := zero_lt_one.trans_le h.vp
  have a := log_le_self (rpow_pos_of_pos p (0.005:ℝ)).le
  rw [log_rpow p] at a
  linarith only [a]

theorem mul : v^(0.005:ℝ) * v^(0.03:ℝ) = v^(0.035:ℝ) := by
  rw [← rpow_add (zero_lt_one.trans_le h.vp)]
  norm_num

theorem small : v^(0.005:ℝ) ≤ 2000*v^(0.035:ℝ) := by
  have p := rpow_pos_of_pos (zero_lt_one.trans_le h.vp) (0.005:ℝ)
  linarith only [p,rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.005:ℝ) ≤ 0.035)]

theorem absorb : 6*(price v)^3 ≤ exp (v^(0.038:ℝ)) := by
  have p := zero_lt_one.trans_le h.vp
  have e : 10000 ≤ v^(0.003:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos p _),log_rpow p]
    nlinarith only [h.guard,h.kp,log_le_self (by norm_num : (0:ℝ) ≤ 10000)]
  have d : 10000*v^(0.035:ℝ) ≤ v^(0.038:ℝ) := by
    apply (mul_le_mul_of_nonneg_right e (rpow_pos_of_pos p _).le).trans
    rw [← rpow_add p]
    norm_num
  unfold price
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by norm_num) (by positivity),
    log_pow,log_exp,log_exp]
  push_cast
  linarith only [d,one_le_rpow h.vp (by norm_num : (0:ℝ) ≤ 0.035),
    log_le_self (by norm_num : (0:ℝ) ≤ 6)]

theorem countPrice : exp (1 + 8*v^(0.03:ℝ)*log v) ≤ price v := by
  have p := rpow_pos_of_pos (zero_lt_one.trans_le h.vp) (0.03:ℝ)
  have r := mul_le_mul_of_nonneg_right (vl h) p.le
  rw [mul_assoc,mul h] at r
  exact exp_le_exp.mpr (by linarith only [r,one_le_rpow h.vp (by norm_num : (0:ℝ) ≤ 0.035)])

theorem poly {m : ℕ} (hm : (m:ℝ) ≤ v^(0.005:ℝ)) :
    (1+v)^m ≤ price v := by
  have p := zero_lt_one.trans_le h.vp
  have l : log (1+v) ≤ 202*v^(0.03:ℝ) := by
    apply (log_le_log (by positivity) (show 1+v ≤ 2*v by linarith only [h.vp])).trans
    rw [log_mul (by norm_num) p.ne']
    linarith only [vl h,log_le_self (by norm_num : (0:ℝ) ≤ 2),h.large,
      rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.005:ℝ) ≤ 0.03)]
  have e := mul_le_mul hm l (log_nonneg (show 1 ≤ 1+v by linarith)) (rpow_pos_of_pos p _).le
  rw [mul_left_comm _ (202:ℝ),mul h] at e
  rw [← log_le_log_iff (by positivity) (pos v),log_pow,price,log_exp]
  linarith only [e,rpow_pos_of_pos p (0.035:ℝ)]

theorem weight (u : V ≤ v) (l : 1 ≤ V) : (1+V)^(2*k) ≤ price v := by
  have t := dim h
  have g : ((2*k:ℕ):ℝ) ≤ v^(0.005:ℝ) := by push_cast; linarith only [t]
  apply le_trans _ (poly h g)
  exact pow_le_pow_left₀ (by linarith) (add_le_add le_rfl u) _

theorem loss (r : ¬ Large.exceptional v q) : Marked.loss k q ≤ price v := by
  have p := zero_lt_one.trans_le h.vp
  have b : (q.divisors.card:ℝ) ≤ exp (v^(0.03:ℝ)) := (lt_of_not_ge r).le
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) b (2*k+1)).trans
  rw [← log_le_log_iff (by positivity) (pos v),log_pow,log_exp,price,log_exp]
  push_cast
  have e := mul_le_mul_of_nonneg_right (dim h) (rpow_pos_of_pos p (0.03:ℝ)).le
  rw [mul h] at e
  linarith only [e,rpow_pos_of_pos p (0.035:ℝ)]

omit h in
theorem smallRank (qp : 0 < q) (r : ¬ Large.exceptional v q) :
    (q.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ) := by
  have u : (2:ℝ)^q.primeFactors.card ≤ q.divisors.card := by
    exact_mod_cast Marked.divisorCount qp
  have b : (q.divisors.card:ℝ) ≤ exp (v^(0.03:ℝ)) := (lt_of_not_ge r).le
  have e := log_le_log (by positivity) (u.trans b)
  rw [log_pow,log_exp] at e
  have c := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) q.primeFactors.card)
  linarith only [e,c,Nat.cast_nonneg (α:=ℝ) q.primeFactors.card]

end Scale

theorem reciprocal (h : Marked.Height k (log x)) (xp : 0 < x) :
    (∑ q ∈ Large.mainRange x, Marked.loss k q / (q.totient:ℝ)) ≤ price (log x) := by
  have l := Center.range_bound xp h.vp
  have u : (1+log ⌊x⌋₊)^(2^(2*k+2):ℕ) ≤ (1+log x)^(2^(2*k+2):ℕ) := by
    have a : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by
      rw [Nat.cast_one]
      exact (one_le_exp (zero_le_one.trans h.vp)).trans (exp_log xp).le)
    have e : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast a
    apply pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg e))
    exact add_le_add le_rfl (log_le_log (zero_lt_one.trans_le e) (Nat.floor_le xp.le))
  have t : (((2:ℕ)^(2*k+2):ℕ):ℝ) ≤ (log x)^(0.005:ℝ) := by
    push_cast
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2*k+2 ≤ 4*k+3 by omega)).trans h.loss.le
  unfold Marked.loss
  apply (sum_le_sum_of_subset_of_nonneg l (by intros; positivity)).trans
  exact (Erdos287.WeightedBV.sum_divisor_pow_div_totient_le (2*k+1) ⌊x⌋₊).trans
    (u.trans (poly h t))

#print axioms dim
#print axioms absorb
#print axioms countPrice
#print axioms weight
#print axioms loss
#print axioms smallRank
#print axioms reciprocal
end Gap287.G41.HB.Cap
end

/-! A short Rankin argument counts small subsets of a physical prime set.
The bound counts supports, even when more than one labelled assignment
has the same support. -/
noncomputable section
namespace Gap287.G41.HB.Cap
open Finset Real
open scoped Classical
set_option maxHeartbeats 2400000

variable {v x : ℝ} {k F : ℕ} {H A : Finset ℕ}

def sparse (v : ℝ) (H : Finset ℕ) :=
  H.powerset.filter (fun A => (A.card:ℝ) ≤ 2*v^(0.03:ℝ))

def moduli (F : ℕ) (v : ℝ) (H : Finset ℕ) :=
  (sparse v H).image fun A => F * ∏ p ∈ A, p

theorem sparse_count (h : Marked.Height k v) (m : (H.card:ℝ) ≤ v^4) :
    ((sparse v H).card:ℝ) ≤ price v := by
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
  apply le_trans _ (countPrice h)
  calc
    _ = ∑ _A ∈ sparse v H, (1:ℝ) := by simp
    _ ≤ ∑ A ∈ sparse v H, exp (8*v^(0.03:ℝ)*log v) * t^A.card :=
      sum_le_sum fun A ha => big A (mem_filter.mp ha).2
    _ ≤ ∑ A ∈ H.powerset, exp (8*v^(0.03:ℝ)*log v) * t^A.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ exp (8*v^(0.03:ℝ)*log v) * exp 1 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left bound (exp_pos _).le
    _ = _ := by rw [← exp_add,add_comm]

theorem moduli_count (h : Marked.Height k v) (m : (H.card:ℝ) ≤ v^4) (F : ℕ) :
    ((moduli F v H).card:ℝ) ≤ price v :=
  (Nat.cast_le.mpr card_image_le).trans (sparse_count h m)

theorem moduli_mem {q : ℕ} (r : ¬ Large.exceptional v q) (qp : 0 < q)
    (e : q = F * ∏ p ∈ A, p) (sub : A ⊆ H) (pr : ∀ p ∈ A, p.Prime) :
    q ∈ moduli F v H := by
  have h : A ⊆ q.primeFactors := by
    intro p hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨pr p hp,?_,qp.ne'⟩
    rw [e]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun x => x) hp) _
  exact mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_powerset.mpr sub,
    (Nat.cast_le.mpr (card_le_card h)).trans (smallRank qp r)⟩,e.symm⟩

#print axioms sparse_count
#print axioms moduli_count
#print axioms moduli_mem
end Gap287.G41.HB.Cap
end

/-! At one physical input all the possible supporting primes occur on
the actual shifted linear forms. We only use this beyond the low cutoff,
where all these integers are strictly positive. -/
noncomputable section
namespace Gap287.G41.HB.Cap
open Finset Real
open scoped Classical
set_option maxHeartbeats 2400000

variable {b : Forms} {v x : ℝ} {i j n : ℕ}

def linear (b : Forms) (i j n : ℕ) := b.c i*n+b.h j-b.h i

def pool (b : Forms) (i n : ℕ) :=
  (range b.k).biUnion fun j => (linear b i j n).primeFactors

theorem coef (h : Marked.Height b.k (log x)) (xp : 0 < x) :
    ((b.k:ℝ)^(1000*b.k^3:ℕ)) ≤ Thin.Y x := by
  let v := log x
  let w := v^(0.005:ℝ)
  have vp := zero_lt_one.trans_le h.vp
  have kp : (0:ℝ) < b.k := by linarith only [h.kp]
  have wp : 0 < w := rpow_pos_of_pos vp _
  have kw : (b.k:ℝ) ≤ w := dim' h
  have c : log (b.k:ℝ) ≤ w := (log_le_self kp.le).trans kw
  have l : 0 ≤ log (b.k:ℝ) := log_nonneg (by linarith only [h.kp])
  have t : 1000*(b.k:ℝ)^3*log (b.k:ℝ) ≤ w^5 := by
    calc
      _ ≤ w*w^3*w := by
        have a : 1000 ≤ w := by unfold w v; linarith only [h.large]
        gcongr
      _ = _ := by ring
  have q : w^5 ≤ (log x)^(0.1:ℝ) := by
    unfold w v
    rw [← rpow_mul_natCast vp.le]
    exact rpow_le_rpow_of_exponent_le h.vp (by norm_num)
  have r := rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.04:ℝ) ≤ 0.1)
  have yp : 0 < Thin.Y x := div_pos xp (exp_pos _)
  rw [← log_le_log_iff (by positivity) yp,log_pow,Thin.Y,log_div xp.ne' (exp_pos _).ne',log_exp]
  push_cast
  linarith only [t,q,r,h.small,rpow_pos_of_pos vp (0.1:ℝ)]

theorem shift (h : Marked.Height b.k (log x)) (xp : 0 < x) (hi : i ∈ range b.k) :
    (b.h i:ℝ) ≤ Thin.Y x := by
  have d : b.h i ≤ b.k^(1000*b.k^3) :=
    ((b.shortShift hi).trans ((show 11*b.S < b.D by have := b.dp; omega).trans b.db)).le
  exact (Nat.cast_le.mpr d).trans (by rw [Nat.cast_pow]; exact coef h xp)

theorem slope (h : Marked.Height b.k (log x)) (xp : 0 < x) (hi : i ∈ range b.k) :
    (b.c i:ℝ) ≤ Thin.Y x := by
  have a : b.k^2 ≤ b.k^3 := Nat.pow_le_pow_right
    (show 0 < b.k by have := b.kLower;omega) (by decide)
  have d : b.c i ≤ b.k^(1000*b.k^3) :=
    (b.cb i hi).le.trans (Nat.pow_le_pow_right
      (show 0 < b.k by have := b.kLower;omega) (Nat.mul_le_mul_left _ a))
  exact (Nat.cast_le.mpr d).trans (by rw [Nat.cast_pow]; exact coef h xp)

section
variable (h : Marked.Height b.k (log x)) (xp : 0 < x)
  (hi : i ∈ range b.k) (low : 256*Thin.Y x < n)
include h xp hi low

theorem above : b.h i < b.c i*n := by
  have yp : 0 < Thin.Y x := div_pos xp (exp_pos _)
  have l : (b.h i:ℝ) < n := by linarith only [yp,low,shift h xp hi]
  exact (Nat.cast_lt.mp l).trans_le (Nat.le_mul_of_pos_left n (b.cp i hi))

theorem linearPos (j : ℕ) : 0 < linear b i j n :=
  Nat.sub_pos_of_lt ((above h xp hi low).trans_le (Nat.le_add_right _ _))

theorem linearPrimes (up : (n:ℝ) < x) (hj : j ∈ range b.k) :
    ((linear b i j n).primeFactors.card:ℝ) ≤ 6*log x := by
  have l := linearPos h xp hi low j
  have a : (2:ℝ)^(linear b i j n).primeFactors.card ≤ linear b i j n := by
    exact_mod_cast (Marked.divisorCount l).trans (Nat.card_divisors_le_self _)
  have t : Thin.Y x ≤ x :=
    div_le_self xp.le (one_le_exp (rpow_nonneg (zero_le_one.trans h.vp) _))
  have bnd : (linear b i j n:ℝ) ≤ x^3 := by
    have p := mul_le_mul ((slope h xp hi).trans t) up.le (Nat.cast_nonneg _) xp.le
    have x2 : 2 ≤ x := by linarith only [h.vp,h.large,
      rpow_le_self_of_one_le h.vp (by norm_num : (0.005:ℝ) ≤ 1),log_le_self xp.le]
    calc
      _ ≤ ((b.c i*n+b.h j:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      _ ≤ x*x+x := by rw [Nat.cast_add,Nat.cast_mul]; exact add_le_add p ((shift h xp hj).trans t)
      _ ≤ x^3 := by nlinarith only [xp,mul_le_mul_of_nonneg_right x2 xp.le,
        mul_le_mul_of_nonneg_right x2 (sq_nonneg x)]
  have e := log_le_log (by positivity) (a.trans bnd)
  rw [log_pow,log_pow] at e
  push_cast at e
  have c := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (linear b i j n).primeFactors.card)
  linarith only [e,c,Nat.cast_nonneg (α:=ℝ) (linear b i j n).primeFactors.card]

theorem poolSize (up : (n:ℝ) < x) : ((pool b i n).card:ℝ) ≤ (log x)^4 := by
  have vp := zero_lt_one.trans_le h.vp
  have kx : (b.k:ℝ) ≤ log x :=
    (dim' h).trans (rpow_le_self_of_one_le h.vp (by norm_num))
  have ge : 6 ≤ log x := by
    linarith only [h.large,rpow_le_self_of_one_le h.vp (by norm_num : (0.005:ℝ) ≤ 1)]
  calc
    _ ≤ ∑ j ∈ range b.k, ((linear b i j n).primeFactors.card:ℝ) := by
      unfold pool
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _j ∈ range b.k, 6*log x := sum_le_sum fun _ hj => linearPrimes h xp hi low up hj
    _ = (b.k:ℝ)*(6*log x) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ log x*(log x*log x) := by gcongr
    _ = (log x)^3 := by ring
    _ ≤ (log x)^4 := pow_le_pow_right₀ h.vp (by decide)

theorem inPool {p : ℕ} (hj : j ∈ range b.k) (pr : p.Prime)
    (e : b.c i*n + b.h j ≡ b.h i [MOD p]) : p ∈ pool b i n := by
  have l := (above h xp hi low).trans_le (Nat.le_add_right _ (b.h j))
  exact mem_biUnion.mpr ⟨j,hj,Nat.mem_primeFactors.mpr
    ⟨pr,(Nat.modEq_iff_dvd' l.le).mp e.symm,(linearPos h xp hi low j).ne'⟩⟩

end

variable {a : Main.Data} {u : ℕ} {A : Roots.Assignment} {J : Finset ℕ}
  {r : Term.Request} {w : Term.Pair}

theorem gate (h : Marked.Height a.b.k (log x)) (xp : 0 < x)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (low : 256*Thin.Y x < n)
    (ok : Term.Allowed a u r J) (valid : Roots.Valid a u i j A)
    (hw : w ∈ Term.words a u r A)
    (main : CRT.modulus a.b i A (Term.primes w J) ∈ Large.mainRange x)
    (g : CRT.Gate a.b i j A (Term.primes w J) n) :
    CRT.modulus a.b i A (Term.primes w J) ∈ moduli (Setup.F a.b i) (log x) (pool a.b i n) := by
  have sub := Term.supported ok valid hw
  apply moduli_mem (mem_filter.mp main).2 (Thin.range h xp main).1
    (F:=Setup.F a.b i) (A:=A.image Prod.fst ∪ Term.primes w J) rfl _ (fun p hp => (sub p hp).1)
  intro p hp
  have pr := (sub p hp).1
  rcases mem_union.mp hp with e|e
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp e
    exact inPool h xp hi low (mem_sdiff.mp (valid.mem z hz).2).1 pr (g.2.1 z hz)
  exact inPool h xp hi low hj pr (g.2.2 p e)

#print axioms coef
#print axioms linearPrimes
#print axioms poolSize
#print axioms inPool
#print axioms gate
end Gap287.G41.HB.Cap
end

/-! Uniform control of the centred kernel on actual products beyond the
low cutoff. True congruences use the sparse support count. The subtracted
mean uses the reciprocal-totient divisor moment on the complete modulus. -/
noncomputable section
namespace Gap287.G41.HB.Cap
open Finset Real Term
open scoped Classical
set_option maxHeartbeats 3100000

variable {a : Main.Data} {i j n L v q : ℕ} {x : ℝ} {P : Finset Roots.Assignment}
  {c : Roots.Assignment → ℝ} {J : Finset ℕ} {A : Roots.Assignment}
  {r : Request} {w : Term.Pair} {y : List ℕ}

def hits (a : Main.Data) (i : ℕ) (x : ℝ) (n : ℕ) :=
  moduli (Setup.F a.b i) (log x) (pool a.b i n)

def fee (a : Main.Data) (i : ℕ) (x : ℝ) (n q : ℕ) :=
  (if q ∈ hits a i x n then (1:ℝ) else 0) + ((Setup.F a.b i).totient:ℝ) / q.totient

theorem fee_nonneg (a : Main.Data) (i : ℕ) (x : ℝ) (n q : ℕ) : 0 ≤ fee a i x n q := by
  unfold fee
  split <;> positivity

theorem single (h : Marked.Height a.b.k (log x)) (xp : 0 < x)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (low : 256*Thin.Y x < n)
    (ok : Allowed a v r J) (valid : Roots.Valid a v i j A) (hw : w ∈ words a v r A)
    (main : CRT.modulus a.b i A (primes w J) ∈ Large.mainRange x) :
    |Center.test a i j A (primes w J) n| ≤
      fee a i x n (CRT.modulus a.b i A (primes w J)) := by
  unfold Center.test fee
  apply (abs_sub ..).trans
  apply add_le_add
  · split
    · rename_i g
      have t : CRT.modulus a.b i A (primes w J) ∈ hits a i x n :=
        gate h xp hi hj low ok valid hw main g
      rw [ite_eq_left t,abs_one]
    rw [abs_zero]
    split <;> norm_num
  split
  · exact le_of_eq (abs_of_nonneg (by positivity))
  rw [abs_zero]
  positivity

theorem charge (s : Center.Context a i x) (hi : i ∈ a.test.labels)
    (low : 256*Thin.Y x < n) (up : (n:ℝ) < x) :
    (∑ q ∈ Large.mainRange x, Marked.loss a.b.k q * fee a i x n q) ≤ 2*price (log x)^2 := by
  have l := s.last
  have p := pos (log x)
  have h : ((hits a i x n).card:ℝ) ≤ price (log x) :=
    moduli_count l (poolSize l s.pos hi low up) _
  have d : ((Setup.F a.b i).totient:ℝ) ≤ price (log x) := by
    apply (Nat.cast_le.mpr (Nat.totient_le _)).trans
    apply s.fs.trans
    exact exp_le_exp.mpr ((rpow_le_rpow (zero_le_one.trans s.height.vp) s.lo
      (by norm_num : (0:ℝ) ≤ 0.005)).trans (small l))
  simp only [fee,mul_add,sum_add_distrib,mul_ite,mul_zero,mul_one]
  rw [← sum_filter,two_mul]
  apply add_le_add
  · calc
      _ ≤ ∑ _q ∈ (Large.mainRange x).filter (fun q => q ∈ hits a i x n), price (log x) :=
        sum_le_sum fun _ hq => loss l (mem_filter.mp (mem_filter.mp hq).1).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,sq]
        apply mul_le_mul_of_nonneg_right _ p.le
        exact (Nat.cast_le.mpr (card_le_card (fun _ hq => (mem_filter.mp hq).2))).trans h
  calc
    _ = ((Setup.F a.b i).totient:ℝ) *
        ∑ q ∈ Large.mainRange x, Marked.loss a.b.k q / (q.totient:ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by ring
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul d (reciprocal l s.pos)
        (sum_nonneg fun _ _ => by unfold Marked.loss; positivity) p.le

/-- Rotate the existing labelled sum without quotienting assignments. -/
private theorem regroup {T : Finset (List ℕ)} (req : List ℕ → Request)
    (E : ℕ → ℝ) (D : Finset ℕ) :
    (∑ t ∈ T, ∑ A ∈ P, |c A| * ∑ w ∈ words a v (req t) A, ∑ d ∈ D,
       if CRT.modulus a.b i A (primes w t.toFinset) = d then E d else 0) =
    ∑ d ∈ D, (∑ t ∈ T, ∑ A ∈ P, ∑ w ∈ words a v (req t) A,
       if CRT.modulus a.b i A (primes w t.toFinset) = d then |c A| else 0) * E d := by
  conv_rhs => enter [2,d]; rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs => enter [2,d]; rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  conv_rhs => enter [2,d]; rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun d _ => by split <;> simp

theorem aggregate {T : Finset (List ℕ)} {req : List ℕ → Request}
    (s : Center.Context a i x) (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels)
    (e : Roots.Expansion a v i j P c) (low : 256*Thin.Y x < n) (up : (n:ℝ) < x)
    (len : L ≤ 5) (tlen : ∀ t ∈ T, t.length = L)
    (ok : ∀ t ∈ T, Allowed a v (req t) t.toFinset) :
    (∑ t ∈ T, |Center.kernel a v i j P c t.toFinset x (req t) n|) ≤
      2*price (log x)^3 := by
  have h := s.last
  have p := pos (log x)
  calc
    _ ≤ ∑ t ∈ T, ∑ A ∈ P, |c A| * ∑ w ∈ words a v (req t) A, ∑ d ∈ Large.mainRange x,
       if CRT.modulus a.b i A (primes w t.toFinset) = d then fee a i x n d else 0 := by
        apply sum_le_sum
        intro t ht
        unfold Center.kernel
        apply (abs_sum_le_sum_abs ..).trans
        apply sum_le_sum
        intro A ha
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply (abs_sum_le_sum_abs ..).trans
        refine sum_le_sum fun w hw => ?_
        rw [sum_ite_eq]
        split
        · rename_i u
          rw [abs_mul,Word.sign,abs_pow,abs_neg,abs_one,one_pow,one_mul]
          exact single h s.pos hi hj low (ok t ht) (e.valid A ha) hw u
        simp
    _ = ∑ d ∈ Large.mainRange x, (∑ t ∈ T, ∑ A ∈ P, ∑ w ∈ words a v (req t) A,
       if CRT.modulus a.b i A (primes w t.toFinset) = d then |c A| else 0) * fee a i x n d :=
      regroup req (fee a i x n) _
    _ ≤ ∑ d ∈ Large.mainRange x, Marked.loss a.b.k d * fee a i x n d * (1+a.v)^(2*a.b.k) := by
        apply sum_le_sum
        intro d hd
        rw [mul_right_comm (Marked.loss ..)]
        exact mul_le_mul_of_nonneg_right
          (Short.mult hi e (Thin.range h s.pos hd).1 len tlen ok) (fee_nonneg ..)
    _ ≤ 2*price (log x)^2*price (log x) := by
        rw [← sum_mul]
        have vp := zero_lt_one.trans_le s.height.vp
        exact mul_le_mul (charge s hi low up) (weight h s.lo s.height.vp)
          (by positivity) (by positivity)
    _ = _ := by ring

theorem direct {r : Cells.Row}
    (s : Center.Context a i x) (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels)
    (e : Roots.Expansion a v i j P c)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (sv : ReservedSmall a v) (hr : r ∈ Cells.signedRows) (hy : y ∈ Price.pieces r.bins)
    (low : 256*Thin.Y x < n) (up : (n:ℝ) < x) :
    |Center.directKernel a v i j P c r y x n| ≤ exp ((log x)^(0.038:ℝ)) := by
  have vp := zero_lt_one.trans_le s.height.vp
  have p := pos (log x)
  unfold Center.directKernel
  apply le_trans (Center.total _ (P:=2*price (log x)^3) (by positivity) ?_)
  · rw [← mul_assoc,show (3:ℝ)*2=6 by norm_num]
    exact absorb s.last
  intro req z
  apply aggregate s hi hj e low up (LogSwap.cellRange hr hy).2.1
  · intro t ht
    have m := (DirectTerms.slots vp (mem_filter.mp ht).1 hy).2.1
    simpa only [List.length_map] using congrArg List.length m
  intro t ht
  exact allowed big sv hr hy (mem_filter.mp ht).1 (z t)

#print axioms single
#print axioms charge
#print axioms aggregate
#print axioms direct
end Gap287.G41.HB.Cap
end
