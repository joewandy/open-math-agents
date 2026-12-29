import Mathlib

/-!
# Twenty-four intervals beyond Sloan's day 27 cutoff for Erdős 287

@joewandy, with OpenAI Codex. Lean 4.33.1 and Mathlib
0df444a360eaa60ab8c11dca51a86af692955474. Apache-2.0.

Only Mathlib is imported. See `Gap287.Day27.gap` for the statement
about consecutive denominators, `Gap287.Day27.extension` for the new
interval and `Gap287.Day27.middle_iff` for the bounded integer problem.
The conjecture remains open. This proof begins at Sloan's cutoff.
It needs no assumption about earlier maxima and no proof of the upper tail.

The first interval reuses @sloan111's last prime pair. A complementary
sum test extends its cofactor cap. Twenty-three further intervals each
have endpoint ratio 5/2. For each of them the consecutive sites have
the form 14 p^367 and 14 p^367 + 1. All witnesses are included below.

Sources and adaptations
* joewandy/open-math-agents at 4022b2bdc603b18e8375714306ed6c6645cea940,
  research/erdos287. Selected arithmetic lemmas and checks, combined here.
* @sloan111's day 27 data at cc705481dd87ac689b74a6c1aa26f9a39122944b
  in sloan111/open-math-agents, research/erdos287/day27/certificate.txt.
* The bounded test, clearing lemmas and cover argument use and adapt
  @sloan111's reductions R1.H2.R3.H3.R2 and R1.H2.R3.H3.R2.H2.R1
  in lefttosolve2/open-math-agents at ffebb1318fba23eb53bdfc17e93a91486048fb0e.
  Copyright 2026 Guillaume Baud and Left to Solve contributors, Apache-2.0.
  The reductions build on @marcusbuffett and David Rosa.
-/


namespace Gap287.G23.RenewRow

open Finset
set_option exponentiation.threshold 10000

variable {K D : ℕ}

structure Cap (K D : ℕ) : Prop where
  pos : 0 < D
  clears : ∀ j : ℕ, 1 ≤ j → j ≤ K → j ∣ D

def check (D : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (Nat.mod D (n+1) = 0) && check D n

theorem check_sound (h : check D K = true) :
    ∀ j : ℕ, 1 ≤ j → j ≤ K → j ∣ D := by
  induction K with
  | zero => intro j _ _; omega
  | succ n ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj hu
    rcases Nat.eq_or_lt_of_le hu with rfl | lt
    · exact Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 j hj (Nat.le_of_lt_succ lt)
end Gap287.G23.RenewRow

namespace Gap287.G23.LocalPower
open Finset

def Excluded (M y : ℕ) : Prop :=
  ∃ p D : ℕ, Nat.Prime p ∧ p ∣ y ∧ p ∣ D ∧
    (∀ n ∈ Finset.Icc 2 M, n ∣ D) ∧
    (∀ n ∈ Finset.Icc 2 M, ¬ p ∣ n → p ∣ D / n) ∧
    ∀ W : Finset ℕ, W ⊆ Finset.Icc 2 M → (∀ n ∈ W, p ∣ n) →
      y ∈ W → ¬ p ∣ (∑ n ∈ W, D / n)

def unitPart (M p : ℕ) := ∏ n ∈ (Icc 1 M).filter (fun n => ¬ p ∣ n), n

variable {M y p K D g n C : ℕ}

theorem unit_free (M : ℕ) (hp : p.Prime) : ¬ p ∣ unitPart M p :=
  hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr fun _ hn =>
    hp.coprime_iff_not_dvd.mpr (mem_filter.mp hn).2)

theorem unit_clears (hn : n ∈ Icc 1 M) (free : ¬ p ∣ n) : n ∣ unitPart M p :=
  dvd_prod_of_mem (fun n => n) (mem_filter.mpr ⟨hn,free⟩)

/-- Below the chosen power, clearing leaves at least one factor p. -/
theorem lower (hp : p.Prime) (hn : n ∈ Icc 1 M) (below : ¬ p^g ∣ n) :
    n*p ∣ p^g * unitPart M p := by
  induction g generalizing n with
  | zero => exact (below (by simp)).elim
  | succ g ih =>
    rw [pow_succ',mul_assoc]
    by_cases hit : p ∣ n
    · obtain ⟨m,rfl⟩ := hit
      obtain ⟨lo,hi⟩ := mem_Icc.mp hn
      have hm : m ∈ Icc 1 M :=
        mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left lo,(Nat.le_mul_of_pos_left _ hp.pos).trans hi⟩
      have small : ¬ p^g ∣ m := by
        intro dv
        apply below
        rw [pow_succ']
        exact mul_dvd_mul_left p dv
      rw [mul_assoc]
      exact mul_dvd_mul_left p (ih hm small)
    · rw [mul_comm n p]
      exact mul_dvd_mul_left p (dvd_mul_of_dvd_right (unit_clears hn hit) _)

theorem bounds (hp : p.Prime) (upper : M < (K+1)*p^g)
    (hn : n ∈ Icc 2 M) (dv : p^g ∣ n) : n/p^g ∈ Icc 1 K := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  have pos := pow_pos hp.pos g
  exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) dv) pos,
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr (hi.trans_lt upper))⟩

theorem cofactor_safe (cap : RenewRow.Cap K D) (lp : K*D < p)
    (J : Finset ℕ) (sub : J ⊆ Icc 1 K) (some : J.Nonempty) :
    ¬ p ∣ ∑ j ∈ J, D/j := by
  have pos : 0 < ∑ j ∈ J, D/j := by
    refine sum_pos (fun j hj => ?_) some
    obtain ⟨lo,hi⟩ := mem_Icc.mp (sub hj)
    exact Nat.div_pos (Nat.le_of_dvd cap.pos (cap.clears j lo hi)) lo
  have le : (∑ j ∈ Icc 1 K, D/j) ≤ K*D := by
    calc
      _ ≤ ∑ _ ∈ Icc 1 K, D := sum_le_sum (fun _ _ => Nat.div_le_self _ _)
      _ = K*D := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul]
  exact Nat.not_dvd_of_pos_of_lt pos ((sum_le_sum_of_subset sub).trans_lt (le.trans_lt lp))


/-- Any nonzero-subset criterion on the exact cofactor indices suffices. -/
theorem top_of_subsets (hp : p.Prime) (hg : 0 < g) (upper : M < (K+1)*p^g)
    (dy : p^g ∣ y) (clear : ∀ j ∈ Icc 1 K, j ∣ D)
    (safe : ∀ J : Finset ℕ, J ⊆ Icc 1 K → J.Nonempty → ¬ p ∣ ∑ j ∈ J, D/j) :
    Excluded M y := by
  let C := unitPart M p
  let F := p^g * (C*D)
  have pg : p ∣ p^g := dvd_pow_self p hg.ne'
  have low {n : ℕ} (hn : n ∈ Icc 2 M) (below : ¬ p^g ∣ n) : n*p ∣ F := by
    have member : n ∈ Icc 1 M :=
      mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩
    unfold F
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (lower hp member below) _
  have vanish {n : ℕ} (hn : n ∈ Icc 2 M) (below : ¬ p^g ∣ n) : p ∣ F/n :=
    Nat.dvd_div_of_mul_dvd (low hn below)
  refine ⟨p,F,hp,pg.trans dy,dvd_mul_of_dvd_left pg _,?_,?_,?_⟩
  · intro n hn
    by_cases dv : p^g ∣ n
    · have h := mul_dvd_mul_left (p^g) (dvd_mul_of_dvd_right
        (clear _ (bounds hp upper hn dv)) C)
      rwa [Nat.mul_div_cancel' dv] at h
    · exact (dvd_mul_right n p).trans (low hn dv)
  · exact fun _ hn miss => vanish hn (fun dv => miss (pg.trans dv))
  · intro W sub _ hy bad
    let T := W.filter (fun n => p^g ∣ n)
    have bottom : p ∣ ∑ n ∈ W.filter (fun n => ¬ p^g ∣ n), F/n := by
      exact dvd_sum fun _ hn =>
        vanish (sub (mem_filter.mp hn).1) (mem_filter.mp hn).2
    rw [← sum_filter_add_sum_filter_not W (fun n => p^g ∣ n)] at bad
    have hit : p ∣ ∑ n ∈ T, F/n := (Nat.dvd_add_iff_left bottom).mpr bad
    have div {n : ℕ} (hn : n ∈ T) : p^g ∣ n := (mem_filter.mp hn).2
    have co {n : ℕ} (hn : n ∈ T) : n / p^g ∈ Icc 1 K :=
      bounds hp upper (sub (mem_filter.mp hn).1) (div hn)
    let J := T.image (fun n => n / p^g)
    have small : J ⊆ Icc 1 K := by
      intro j hj
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
      exact co hn
    have nonempty : J.Nonempty :=
      ⟨y / p^g,mem_image_of_mem _ (show y ∈ T from mem_filter.mpr ⟨hy,dy⟩)⟩
    have inj : Set.InjOn (fun n => n / p^g) ↑T := by
      intro n hn m hm eq
      change n / p^g = m / p^g at eq
      rw [← Nat.div_mul_cancel (div hn),← Nat.div_mul_cancel (div hm),eq]
    have transform : (∑ n ∈ T, F/n) = C * ∑ j ∈ J, D/j := by
      unfold J
      rw [sum_image inj,mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [← Nat.mul_div_assoc C (clear _ (co hn))]
      exact (congrArg (fun z => F/z) (Nat.mul_div_cancel' (div hn)).symm).trans
        (Nat.mul_div_mul_left _ _ (pow_pos hp.pos g))
    rw [transform] at hit
    exact safe J small nonempty ((hp.dvd_mul.mp hit).resolve_left (unit_free M hp))

theorem top {M y p K D g : ℕ} (cap : RenewRow.Cap K D) (hp : p.Prime) (hg : 0 < g)
    (lp : K*D < p) (upper : M < (K+1)*p^g) (dy : p^g ∣ y) : Excluded M y :=
  top_of_subsets hp hg upper dy
    (fun j hj => cap.clears j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
    (cofactor_safe cap lp)

end Gap287.G23.LocalPower

namespace Gap287.G24
open Finset G23.RenewRow

variable {K D E P i j a p u v C g z M : ℕ}

/-- Any common divisor of two different cofactors is at most half the cap. -/
theorem half {d : ℕ} (lo : i ∈ Icc 1 K) (hi : j ∈ Icc 1 K) (ne : i ≠ j)
    (di : d ∣ i) (dj : d ∣ j) : d ≤ K/2 := by
  obtain ⟨ip, iu⟩ := mem_Icc.mp lo
  obtain ⟨jp, ju⟩ := mem_Icc.mp hi
  rcases ne.lt_or_gt with lt | gt
  · have := Nat.le_of_dvd ip di
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub dj di)
    omega
  · have := Nat.le_of_dvd jp dj
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) (Nat.dvd_sub di dj)
    omega

/-- The two weights have product divisible by D/E. -/
theorem cross (cap : Cap K D) (mid : Cap (K/2) E) (eq : D = P*E)
    (lo : i ∈ Icc 1 K) (hi : j ∈ Icc 1 K) (ne : i ≠ j) :
    P ∣ (D/i)*(D/j) := by
  have ip := (mem_Icc.mp lo).1
  have jp := (mem_Icc.mp hi).1
  have di := cap.clears _ ip (mem_Icc.mp lo).2
  have dj := cap.clears _ jp (mem_Icc.mp hi).2
  have gd : Nat.gcd i j ∣ E :=
    mid.clears _ (Nat.gcd_pos_of_pos_left _ ip)
      (half lo hi ne (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
  have dv : i*j ∣ E*D := by
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_dvd_mul gd (Nat.lcm_dvd di dj)
  apply (Nat.mul_dvd_mul_iff_left (Nat.mul_pos ip jp)).mp
  rw [mul_mul_mul_comm i j, Nat.mul_div_cancel' di, Nat.mul_div_cancel' dj,
      mul_comm (i*j), ← (show P*(E*D) = D*D by rw [← mul_assoc, ← eq])]
  exact Nat.mul_dvd_mul_left P dv

/-- Pair every selected cofactor with every missing cofactor. -/
theorem split_product {J : Finset ℕ} (cap : Cap K D) (mid : Cap (K/2) E)
    (eq : D = P*E) (sub : J ⊆ Icc 1 K) :
    P ∣ (∑ i ∈ J, D/i) * (∑ j ∈ Icc 1 K \ J, D/j) := by
  rw [sum_mul]
  refine Finset.dvd_sum fun i hi => ?_
  rw [mul_sum]
  refine Finset.dvd_sum fun j hj => ?_
  obtain ⟨hj, out⟩ := mem_sdiff.mp hj
  exact cross cap mid eq (sub hi) hj (fun e => out (e ▸ hi))

/-- The modular calculation uses no squarefreeness or factorisation assumption. -/
theorem eliminate {R : ℕ} (cop : Nat.Coprime P p) (eq : C = p*a+R)
    (product : P ∣ p*a*R) (res : P ∣ u*C+v*p) :
    P ∣ a*(a*u+v) := by
  rw [mul_assoc] at product
  have d := cop.dvd_of_dvd_mul_left product
  have h := dvd_mul_of_dvd_right res a
  rw [show a*(u*C+v*p) = a*R*u + p*(a*(a*u+v)) by rw [eq]; ring] at h
  exact cop.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left d u)).mpr h)

/-- Computable version of the sum over the entire cofactor interval. -/
def whole (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (whole D k) (Nat.div D (k+1))

theorem whole_sum : whole D K = ∑ j ∈ Icc 1 K, D/j := by
  induction K with
  | zero => simp [whole]
  | succ k ih =>
    change whole D k + D/(k+1) = _
    rw [ih, sum_Icc_succ_top (by omega : 1 ≤ k+1)]

/-- Certificate applicable to every selection including the empty one. -/
theorem only_zero {J : Finset ℕ} (cap : Cap K D) (mid : Cap (K/2) E)
    (eq : D = P*E) (sum : whole D K = C) (cop : Nat.Coprime P p)
    (hp : 0 < p) (vp : 0 < v) (res : P ∣ u*C+v*p)
    (size : C/p*(C/p*u+v) < P)
    (sub : J ⊆ Icc 1 K) (legal : p ∣ ∑ j ∈ J, D/j) : (∑ j ∈ J, D/j) = 0 := by
  have h := split_product cap mid eq sub
  have cut : C = (∑ i ∈ J, D/i) + (∑ j ∈ Icc 1 K \ J, D/j) := by
    rw [← sum, whole_sum, add_comm]
    exact (sum_sdiff sub).symm
  obtain ⟨a, ha⟩ := legal
  rw [ha] at h cut ⊢
  have dv := eliminate cop cut h res
  have bound : a ≤ C/p := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; omega)
  by_contra hne
  have ap : 0 < a := Nat.pos_of_ne_zero (fun e => hne (by rw [e, mul_zero]))
  have small : a*(a*u+v) ≤ C/p*(C/p*u+v) :=
    Nat.mul_le_mul bound (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _)
  exact (small.trans_lt size).not_ge (Nat.le_of_dvd (Nat.mul_pos ap (by omega)) dv)
end Gap287.G24

namespace Gap287.G23.CubicPrime

-- Modular powering and the order calculation adapt the checked
-- prefix certificate in sloan/finite/Prefix.lean, lines 20–104.
/-- Six modular squarings per digit. Using the primitive Nat operations
    allows reduction of certificates directly in the kernel. -/
def digits (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, d =>
    -- Compute y^64 * a^(d%64) mod n, reducing after each square.
    Nat.mod (Nat.mul
      (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
        (Nat.mod (Nat.pow (Nat.mod (Nat.pow (digits n a j (Nat.div d 64)) 2) n)
          2) n) 2) n) 2) n) 2) n) 2)
      (Nat.pow a (Nat.mod d 64))) n

private theorem digits_spec (n a j d : ℕ) (hn : 1 < n) (hd : d < 64 ^ j) :
    digits n a j d = a^d % n := by
  induction j generalizing d with
  | zero =>
    have : d = 0 := by simpa using hd
    simp [this, digits, Nat.mod_eq_of_lt hn]
  | succ j ih =>
    rw [pow_succ] at hd
    have hi : d / 64 < 64 ^ j := by omega
    rw [digits]
    change (((((((digits n a j (d/64))^2 % n)^2 % n)^2 % n)^2 % n)^2 % n)^2 *
      a^(d%64)) % n = _
    rw [ih _ hi, Nat.mul_mod]
    simp only [← Nat.pow_mod, ← pow_mul, Nat.mul_assoc]
    rw [← Nat.mul_mod, ← pow_add]
    exact congrArg (fun e => a^e % n) (Nat.div_add_mod' d 64)

def mp (n a d : ℕ) : ℕ := digits n a (d.log2/6+1) d

theorem mp_spec {n : ℕ} (hn : 1 < n) (a d : ℕ) : mp n a d = a^d % n := by
  apply digits_spec _ _ _ _ hn
  rw [show (64:ℕ) = 2^6 by decide, ← pow_mul]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- The half-power identity forces each prime divisor to be 1 modulo 2^e. -/
theorem divisor {n e a r : ℕ} (hn : 1 < n) (he : 0 < e) (hd : 2^e ∣ n - 1)
    (hc : a ^ ((n - 1) / 2) % n = n - 1) (hr : r.Prime) (hdiv : r ∣ n) :
    2 ^ e ∣ r - 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have h2 : 2 ∣ n - 1 := dvd_trans (dvd_pow_self 2 he.ne') hd
  have hr2 : 2 < r := by
    have := hr.two_le
    by_contra! hh
    rw [show r = 2 by omega] at hdiv
    omega
  have hm : (a : ZMod r)^((n-1)/2) = -1 := by
    rw [← Nat.cast_pow]
    have hmod : ((a^((n-1)/2) : ℕ) : ZMod r) = ((a^((n-1)/2) % n : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_mod_of_dvd _ hdiv).symm
    rw [hmod, hc, Nat.cast_sub (by omega), (ZMod.natCast_eq_zero_iff _ _).mpr hdiv]
    simp
  have hfull : (a : ZMod r)^(n-1) = 1 := by
    calc
      _ = ((a : ZMod r)^((n-1)/2))^2 := by rw [← pow_mul, Nat.div_mul_cancel h2]
      _ = 1 := by rw [hm]; ring
  have ha : (a : ZMod r) ≠ 0 := by
    intro heq
    rw [heq, zero_pow (by omega : n-1 ≠ 0)] at hfull
    exact zero_ne_one hfull
  obtain ⟨k,hk⟩ := orderOf_dvd_of_pow_eq_one hfull
  have hodd : ¬ 2 ∣ k := by
    rintro ⟨b,rfl⟩
    rw [hk, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_div_cancel _ (by decide : 0 < 2),
      pow_mul, pow_orderOf_eq_one, one_pow] at hm
    have hz : (2 : ZMod r) = 0 := by
      have := congrArg (fun u : ZMod r => u + 1) hm
      simp only [neg_add_cancel] at this
      simpa only [one_add_one_eq_two] using this
    have hrd : r ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hz)
    exact (Nat.le_of_dvd (by decide : 0 < 2) hrd).not_gt hr2
  rw [hk] at hd
  have ho := ZMod.orderOf_dvd_card_sub_one ha
  exact (((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left e).dvd_of_dvd_mul_right hd).trans ho

/-- In the smaller range the prime divisors are already too large
for a composite. No discriminant test is needed there. -/
theorem square_range {q F : ℕ} (hq : 1 < q) (cap : q ≤ F^2)
    (all : ∀ r : ℕ, r.Prime → r ∣ q → F ∣ r - 1) : q.Prime := by
  by_contra composite
  have hr := Nat.minFac_prime (by omega : q ≠ 1)
  have hd := all q.minFac hr (Nat.minFac_dvd q)
  have large := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hd
  have gt : F < q.minFac := by have := hr.one_lt; omega
  exact (Nat.pow_lt_pow_left gt (by decide : (2 : ℕ) ≠ 0)).not_ge
    ((Nat.minFac_sq_le_self (by omega) composite).trans cap)
end Gap287.G23.CubicPrime

namespace Gap287.G24
open G23.CubicPrime

/-- The order argument only uses the reduction modulo r of each
    certificate congruence. -/
theorem reducePower {q r : ℕ} (hq : 1 < q) (hd : r ∣ q) (a b : ℕ) :
    (mp q a b : ZMod r) = (a : ZMod r)^b := by
  rw [mp_spec hq, ← Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_mod_of_dvd _ hd)

theorem orderDivisor {q p t a h r : ℕ} (hq : 1 < q) (hp : p.Prime)
    (ht : 0 < t) (hh : h = mp q a (p^(t-1))) (pos : 0 < h)
    (cop : Nat.Coprime (h-1) q) (test : mp q h p = 1)
    (hr : r.Prime) (hd : r ∣ q) : p^t ∣ r-1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have half : (a : ZMod r) ^ (p^(t-1)) = h := by
    rw [← reducePower hq hd, ← hh]
  have nontrivial : (h : ZMod r) ≠ 1 := by
    intro eq
    have d : r ∣ h-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub pos, eq, Nat.cast_one, sub_self])
    exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt d hd cop
  have form : p^t = p^(t-1)*p := by rw [← pow_succ, Nat.sub_add_cancel ht]
  have full : (a : ZMod r) ^ (p^t) = 1 := by
    rw [form, pow_mul, half, ← reducePower hq hd, test, Nat.cast_one]
  have power : 0 < p^t := pow_pos hp.pos _
  have order : orderOf (a : ZMod r) = p^t := by
    apply orderOf_eq_of_pow_and_pow_div_prime power full
    intro s hs ds
    rw [(Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow ds),
      form, Nat.mul_div_cancel _ hp.pos, half]
    exact nontrivial
  have unit : (a : ZMod r) ≠ 0 := by
    intro he
    rw [he, zero_pow power.ne'] at full
    exact zero_ne_one full
  rw [← order]
  exact ZMod.orderOf_dvd_card_sub_one unit

def checkPrime (q p t a : ℕ) : Bool :=
  let h := mp q a (p^(t-1))
  decide (1 < q) && decide (0 < t) && decide (q ≤ (p^t)^2) &&
  decide (0 < h) && decide (Nat.gcd (h-1) q = 1) && decide (mp q h p = 1)

theorem checkedPrime {q p t a : ℕ} (hp : p.Prime)
    (h : checkPrime q p t a = true) : q.Prime := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hq, ht⟩, bound⟩, pos⟩, cop⟩, test⟩ := h
  exact square_range hq bound fun _ hr hd =>
    orderDivisor hq hp ht (a := a) rfl pos cop test hr hd

end Gap287.G24

namespace Gap287.G23.FinitePower

/-- Eight primitive modular squarings per recursive step. -/
def squares (n x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 =>
    Nat.mod (Nat.pow
      (Nat.mod (Nat.pow
        (Nat.mod (Nat.pow
          (Nat.mod (Nat.pow
            (Nat.mod (Nat.pow
              (Nat.mod (Nat.pow
                (Nat.mod (Nat.pow
                  (Nat.mod (Nat.pow (squares n x i) 2) n)
                2) n)
              2) n)
            2) n)
          2) n)
        2) n)
      2) n)
    2) n

theorem squares_spec (n a d i : ℕ) : squares n (a^d % n) i = a^(d * 2^(8*i)) % n := by
  induction i with
  | zero => simp [squares]
  | succ i ih =>
    rw [squares]
    change ((((((((squares n (a^d % n) i)^2 % n)^2 % n)^2 % n)^2 % n)^2 % n)^2 % n)^2 % n)^2 % n = _
    rw [ih,show 8*(i+1) = 8*i+8 by omega,pow_add (2:ℕ) (8*i) 8]
    simp only [← Nat.pow_mod,← pow_mul,Nat.mul_assoc]
    rfl

theorem half_factor {d e : ℕ} (he : 0 < e) (hd : 2^e ∣ d) :
    ((d/2)/2^(8*((e-1)/8))) * 2^(8*((e-1)/8)) = d/2 := by
  apply Nat.div_mul_cancel
  apply Nat.dvd_div_of_mul_dvd
  rw [← pow_succ']
  exact (pow_dvd_pow 2 (by omega)).trans hd

theorem half_power {q e : ℕ} (hq : 1 < q) (he : 0 < e) (hd : 2^e ∣ q-1) (a : ℕ) :
    squares q (CubicPrime.mp q a (((q-1)/2)/2^(8*((e-1)/8)))) ((e-1)/8) =
      a^((q-1)/2) % q := by
  rw [CubicPrime.mp_spec hq,squares_spec,half_factor he hd]

def test (q e a : ℕ) : Bool :=
  let F := 2^e
  let i := (e-1)/8
  decide (1 < q) && decide (0 < e) && decide ((q-1) % F = 0) &&
    decide (q ≤ F^2) && decide (squares q (CubicPrime.mp q a (((q-1)/2)/2^(8*i))) i = q-1)

theorem prime {q e a : ℕ} (h : test q e a = true) : q.Prime := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hq,he⟩,hd⟩,small⟩,power⟩ := h
  have dv := Nat.dvd_of_mod_eq_zero hd
  rw [half_power hq he dv] at power
  exact CubicPrime.square_range hq small fun _ hr hdiv =>
    CubicPrime.divisor hq he dv power hr hdiv

end Gap287.G23.FinitePower

namespace Gap287.Jump

/-- Six modular squarings per digit. Using the primitive Nat operations
    allows reduction of certificates directly in the kernel. -/
def digits (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, d =>
    -- Compute y^64 * a^(d%64) mod n, reducing after each square.
    Nat.mod (Nat.mul
      (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
        (Nat.mod (Nat.pow (Nat.mod (Nat.pow (digits n a j (Nat.div d 64)) 2) n)
          2) n) 2) n) 2) n) 2) n) 2)
      (Nat.pow a (Nat.mod d 64))) n

private theorem digits_spec (n a j d : ℕ) (hn : 1 < n) (hd : d < 64 ^ j) :
    digits n a j d = a^d % n := by
  induction j generalizing d with
  | zero =>
    have : d = 0 := by simpa using hd
    simp [this, digits, Nat.mod_eq_of_lt hn]
  | succ j ih =>
    rw [pow_succ] at hd
    have hi : d / 64 < 64 ^ j := by omega
    rw [digits]
    change (((((((digits n a j (d/64))^2 % n)^2 % n)^2 % n)^2 % n)^2 % n)^2 *
      a^(d%64)) % n = _
    rw [ih _ hi, Nat.mul_mod]
    simp only [← Nat.pow_mod, ← pow_mul, Nat.mul_assoc]
    rw [← Nat.mul_mod, ← pow_add]
    exact congrArg (fun e => a^e % n) (Nat.div_add_mod' d 64)

def mp (n a d : ℕ) : ℕ := digits n a (d.log2/6+1) d

private theorem mp_spec {n : ℕ} (hn : 1 < n) (a d : ℕ) : mp n a d = a^d % n := by
  apply digits_spec _ _ _ _ hn
  rw [show (64:ℕ) = 2^6 by decide, ← pow_mul]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem mp_cast {n : ℕ} (hn : 1 < n) (a d : ℕ) :
    (mp n a d : ZMod n) = (a : ZMod n)^d := by
  rw [mp_spec hn, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod _ _

private theorem mp_one {n : ℕ} (hn : 1 < n) (a d : ℕ) :
    mp n a d = 1 ↔ (a : ZMod n)^d = 1 := by
  rw [← mp_cast hn, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  rw [mp_spec hn, Nat.mod_mod, Nat.mod_eq_of_lt hn]

/-- The factors of n−1 are listed with multiplicity. -/
structure Pratt where
  n : ℕ
  a : ℕ
  factors : List ℕ

def Pratt.valid (r : Pratt) (known : List ℕ) : Bool :=
  decide (1 < r.n) && decide (r.factors.prod = r.n-1) &&
  decide (mp r.n r.a (r.n-1) = 1) &&
  r.factors.all fun p => decide (p ∈ known) && decide (mp r.n r.a ((r.n-1)/p) ≠ 1)

theorem Pratt.prime {r : Pratt} {known : List ℕ} (h : r.valid known = true)
    (hk : ∀ n ∈ known, Nat.Prime n) : r.n.Prime := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hn, he⟩, ha⟩, hall⟩ := h
  apply lucas_primality _ _ ((mp_one hn _ _).mp ha)
  intro p hp hd
  rw [← he] at hd
  obtain ⟨b,hb,hpb⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain ⟨hbk,hshort⟩ := hall b hb
  rw [(Nat.prime_dvd_prime_iff_eq hp (hk _ hbk)).mp hpb]
  exact fun h => hshort ((mp_one hn _ _).mpr h)

def proves (p : ℕ) : List ℕ → List Pratt → Bool
  | known, [] => decide (p ∈ known)
  | known, r::rs => r.valid known && proves p (r.n :: known) rs

theorem proves_prime {p : ℕ} {rs : List Pratt} (h : proves p [2] rs = true) :
    p.Prime := by
  suffices aux : ∀ ks, (∀ n ∈ ks, Nat.Prime n) → proves p ks rs = true → p.Prime by
    exact aux [2] (by simp [Nat.prime_two]) h
  clear h
  induction rs with
  | nil =>
    intro ks hk hk'
    exact hk _ (of_decide_eq_true hk')
  | cons r rs ih =>
    intro ks hk hc
    obtain ⟨hr,ht⟩ := Bool.and_eq_true _ _ |>.mp hc
    exact ih _ (List.forall_mem_cons.mpr ⟨Pratt.prime hr hk,hk⟩) ht
end Gap287.Jump

namespace Gap287.G23.LocalRange

open Finset

def Fixed (M : ℕ) : Prop :=
  ∃ x : ℕ, x + 1 ≤ M ∧ (∑ n ∈ Finset.Ioc x M, 1 / (n : ℝ)) < 1 ∧
    ∀ y : ℕ, (y = x ∨ y = x + 1) → LocalPower.Excluded M y

def Range (l u : ℕ) : Prop := ∀ M, l ≤ M → M ≤ u → Fixed M

theorem Range.join {a b c d : ℕ} (left : Range a b) (right : Range c d)
    (link : c ≤ b+1) : Range a d := by
  intro M hM hm
  by_cases h : M ≤ b
  · exact left M hM h
  · exact right M (by omega) hm

open Real
variable {z M : ℕ}

lemma window {z m : ℕ} (hz : 0 < z) (hm : z ≤ m) :
    ∑ n ∈ Ioc z m, 1/(n:ℝ) ≤ log m - log z := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm]
    have ha : (0:ℝ) < m := by exact_mod_cast hz.trans_le hm
    have hb : (0:ℝ) < ↑(m+1:ℕ) := by positivity
    have h := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at h
    have he : 1/(↑(m+1:ℕ):ℝ) + ((m:ℝ)/↑(m+1:ℕ)-1) = 0 := by
      push_cast
      field_simp
      ring
    linarith

theorem harmonic (pos : 0 < z) (lo : z ≤ M) (hi : M ≤ 2718*z/1000) :
    (∑ n ∈ Ioc z M, 1 / (n : ℝ)) < 1 := by
  have zp : (0:ℝ) < z := by exact_mod_cast pos
  have mp : (0:ℝ) < M := by exact_mod_cast (pos.trans_le lo)
  apply (window pos lo).trans_lt
  rw [← log_div mp.ne' zp.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ zp]
  have cut : 1000*(M:ℝ) ≤ 2718*z := by
    exact_mod_cast (show 1000*M ≤ 2718*z by omega)
  linarith only [mul_lt_mul_of_pos_right exp_one_gt_d9 zp, cut, zp]
end Gap287.G23.LocalRange

namespace Gap287.G24
open Finset G23 G23.RenewRow

/-- Every smaller maximum may use its own local multiplier. -/
def Blocked (B z : ℕ) : Prop := ∀ M, M ≤ B → LocalPower.Excluded M z

theorem blocked {K D E P C u v p g B z : ℕ}
    (c : Cap K D) (mid : Cap (K/2) E) (eq : D = P*E) (sum : whole D K = C)
    (pp : 0 < P) (small : P < p) (vp : 0 < v) (res : P ∣ u*C+v*p)
    (size : C/p*(C/p*u+v) < P)
    (hp : p.Prime) (hg : 0 < g) (upper : B < (K+1)*p^g) (div : p^g ∣ z) :
    Blocked B z := by
  intro M hi
  have clear : ∀ j ∈ Icc 1 K, j ∣ D :=
    fun j hj => c.clears _ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  apply LocalPower.top_of_subsets hp hg (hi.trans_lt upper) div clear
  intro J sub some legal
  have cop := (hp.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ P from fun h => small.not_ge (Nat.le_of_dvd pp h))).symm
  have zero := only_zero c mid eq sum cop hp.pos vp res size sub legal
  obtain ⟨n,hn⟩ := some
  have pos : 0 < D/n := Nat.div_pos (Nat.le_of_dvd c.pos (clear _ (sub hn)))
    (mem_Icc.mp (sub hn)).1
  exact (pos.trans_le (single_le_sum (f := fun j => D/j)
    (fun _ _ => Nat.zero_le _) hn)).ne' zero

theorem pair {B L z : ℕ} (a : Blocked B z) (b : Blocked B (z+1))
    (pos : 0 < z) (lo : z+1 ≤ L) (hi : B ≤ 2718*z/1000) :
    LocalRange.Range L B := by
  intro M low high
  have right := lo.trans low
  refine ⟨z, right, LocalRange.harmonic pos (by omega) (high.trans hi), ?_⟩
  intro y hy
  rcases hy with rfl | rfl
  · exact a M high
  · exact b M high

def target (i : ℕ) : ℕ := 5^(i+1)*2^(16968-i)

def D37 : ℕ := 5342931457063200
def E37 : ℕ := 12252240
def P37 : ℕ := 436077930
def C37 : ℕ := 22448787204820163

def stepTest (i p u v : ℕ) : Bool :=
  let z := 14*p^367
  let m := target (i+1)
  decide (0 < v) && decide (P37 < p) && decide (P37 ∣ u*C37+v*p) &&
  decide (C37/p*(C37/p*u+v) < P37) &&
  decide (z+1 ≤ target i) && decide (m ≤ 2718*z/1000) &&
  decide (m < 38*p^367) && decide (m < 3*(z+1)) && decide (4 < z+1)

theorem step {i p u v : ℕ} (hp : p.Prime)
    (hq : checkPrime (14*p^367+1) p 367 16384 = true)
    (hs : stepTest i p u v = true) :
    LocalRange.Range (target i) (target (i+1)) := by
  simp only [stepTest, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨vp, small⟩, res⟩, size⟩, low⟩, high⟩, left⟩, right⟩, big⟩ := hs
  have cap : Cap 37 D37 := ⟨by decide, check_sound (by decide +kernel)⟩
  have mid : Cap (37/2) E37 := ⟨by decide, check_sound (by decide +kernel)⟩
  have two : Cap 2 2 := ⟨by decide, check_sound (by decide)⟩
  have a : Blocked (target (i+1)) (14*p^367) :=
    blocked cap mid (by decide) (by decide +kernel) (by decide) small vp res size hp
      (g := 367) (by decide) left (dvd_mul_left _ _)
  have b : Blocked (target (i+1)) (14*p^367+1) := by
    intro M hi
    apply LocalPower.top two (checkedPrime hp hq) (g := 1) (by decide) big
    · rw [pow_one]
      exact hi.trans_lt right
    · rw [pow_one]
  exact pair a b (by omega) low high

end Gap287.G24

namespace Gap287.G23.SLDay27

set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option exponentiation.threshold 40000

/-- Inclusive day 27 endpoint. Division in ℕ rounds down. -/
def X : ℕ := 1053741 * 2^16970 / 1000000

def coefficient : ℕ :=
  3961260235720942504380477586178142197438157394671853134645014854140224612591081214221905661358920323979562759938153927147520000

def p : ℕ := 1 + coefficient * 2^16536

def q : ℕ := 1 + (coefficient / 5395 * 5396) * 2^16536

theorem terminalP : p.Prime :=
  FinitePower.prime (e := 16536) (a := 257) (by decide +kernel)

theorem terminalQ : q.Prime :=
  FinitePower.prime (e := 16536) (a := 83) (by decide +kernel)

theorem floors : X / p = 11800 ∧ X / q = 11798 := by decide +kernel

theorem adjacent : 5395 * q + 1 = 5396 * p := by decide +kernel
end Gap287.G23.SLDay27

namespace Gap287.G24
open G23 G23.RenewRow
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open G23.SLDay27

def D0 : ℕ := 365537923031923292324258556223092981715710748382075804563229321906987815094770153046325431973960715622631043240372269196944667663270439427156103769597430866801935221735462667176338480533872759577960321764561248066063073479029004317545861554647576789812453816558119999964942627271213761029075341589211325563015000471708386450711505601978706942448432961902656805003162007439080678400033675949703268163875330503900107760171571503162948243115940971254918569530267085125263526675369697681768670651448005367866648721575414569416640522292534497418910928762605110238265692631032569355665585022078376209365225051653090555735975419897912953416169186182310030599205080784197324385886598142397597898655245591086416203548698193454119376245199606115403651619649281942502173357169734770482431751430464477096431158661502233954780502012511370467822118262837137581991644958387290355057677861384066188083192294926471028206517311578815556387317592380076960135194464150859946782942289825496863853591178286147164271458288343297367121961965458837836733745538078206098656436459238991030813851440044815997411722358436138351557730356959360674333862691347936332825723967218635632465017319000749147894597911969226471351137646840129425437179428479874768695508675606036243241747187584288711240002380344719205925368732828738209461743010166951139625911060777892718005833921076617842729247502946096440002630352299788083153290739003450677293028560745918598554275889974787631146490775156525206877819865373487570626740841053648025434200920185981077609624194591325473156990619808028790390421485342907660568324117619472086362688104158371232315824062873760526500074521364253178541872236713748942627469549279023990905527110360579786301065254912956398701262291334719256942610176687589291754139024695423836367951151914595637820267463701397272659740611193132124241241991481488988921517786807391750328696443503446456513412505878511874130129971398388902223479611997663582009626309394574842735914314850903468011411859051993919872459152255083698826718215822054455686549070075033105798877515279424840002818813562635515073180274472658052220674413446893080995897754495329797009557793036600135210138808224276605902700944845049797820643336816173830858716450179902383983881980816834825396727327863971120227355344566100184723240487838338285788409838424326463230513019563986466377148696722864877552701304570441572929189180220525784969083437801245125313162455559890154946902733245621191977997702187153003455736538790878480247222976841966589464729056209197295160941344687707198658511022511305859648379766927728585311358700061256786137311972509081224975968397350072126916045847884242285576395296730561271055235627862488575536583636656743016926446410713494289775915059949177736735660462130924870832102229275426496835292499566744516439613787172575772312785619933736916529868760654846908975484867455326160399135039016699937167819353691969909779737897470894559395662910708206242693652212159358741395454953673665326219210962647668296009272313620729622824125170579881879582526519047907718835037906035493992364458094625995430662949994329600172561100575585373895867214576708839325802333347787811243340576021331937814631537981387089370130453359258003473104765149285144097885899594783710373798476353540358787533115064920806099402956286411335627626817520771379315012432123618765597224349123001550703443833015039346146254995511674327287935134874275368972397976201126879744985563805007518117581741655148866342936534394549528088229849393161577937961357714514220073583454973797508281438267869799401086295454166619481496222300067452368345910776700867580848082306810785198250951373753766760464062012200443775847507197721019244104530875106558316953807345956897708334324895576240648264672280889170143084161029924013926479401170622950082974303036981845698544666519493408701488388320358725569139160101769625938448132553888606938187262548505952416129617809228591502511519857309917165887662125672355883167287115672488722895813833731515283288432829939962823285644485998992596188971699942518720663980729864511141083393357448156995117506396172972933218787990258785310683338731482680262147906626520811697613024888369630053501065265368131020110623676204599955994807847390748230346479834002526375769110578377664716060655609684977152910570713073578524746920976637692170730043088915909410828230232779277701782807645964244104504005740837989519337350264668732656181497410696704140360950395886119948327703796463378874821560644266043560499530229654637309757547175379454733723519952583311820082713318319047361555517157179124018091979265601738694726256152075592640517537176404511702091970337366261029024933544003281034169338691795378930495990568522173974662191744518981103068231312452962336432655097626739670319892191009815355351791156244443884540748819852419373393510290681499235326825731203124813322071379423343732185525278929990182009477447410629823360218504170677794151349119480610647310412102534275984440357216086146233564917039707119940270043247310270635147274296623877462236593057883131634800957370494055613805832157035378626627299375412233818673976550310725601360774286600484582488824417883703662346380660830783596087044967162170832091383400493983613465578183189941973083627156831847854142584313193432529290631220351805249205015339468473730177562796093231265771090814951800239982765352474953654343482174570472046822900666498656200532066638337992351476219946439134100703110069141608086380231963216773580004072807847355437125998432871935493413825402623728065349219958440456967054137612192106694989082590098997914082416501992150274256877022312201277594315117501359504697797793795745561007024375804982595568298411455003882615759814798049393934480035543157503961864368212256922634884951164234148032896782682293220389355009580945810968665055166023409280114520576251106652790064901794954529298401388461141455315979440497795614938201605281497388922660263434791277138943193880605108454058850211361706552164965537030310391970149519602172478473987063331310889981170947867068923459098725024628268050499712500695412077721988519584910447576197627665881272225381436373691617735215058312801089317913600000
def E0 : ℕ := 6155923816963532039180699286675353534349066687512252458709159516204778843879310564237757882496032608952006325215884262515247078359249363913309685816582880212398431334567901511512152026700203683188517869678850812119932348880009156061661977949572769133293845515531549287435345561455237672144746620013383918673093112841980721676959863847900055744308236087281904428443668642008428720905586136160157699967861601561157606659810700338646448909134342951105454450891535968618357820754963998820821582860219802754136967703746450294859030199639421347138288016515851106146819367406068033214450158156663253551433362727245706703298107639934720098841219695068827798613883672342411761493540983160483686114220225020501190590160446319441909518548704285458125282895636735279545456027154618939271955424736370112823359647229059294992870354305782606820578994444526151795195794885519746502600044348664855741492715493147196182122461522429208064332670354009572026301879537516920214556861380023257835862592753280559325146232803484089663778993678810434040474285724276025914395850643570672252983598019203134459306500315609851772464674945542555743190079134176750915936307835311911865220883738066676378434678973801926280656360049574723036239236339231337877808169172829034161977033498283494180003883861219532298557240498327667713511701707604900354792173808580042140769412264381046749327883206051635336839904283636726245716778016203012024316338095708968613031768629762891639985238308230134090588142386730581403759164328652939344230191689706143637539964476041088773177600007399488780948228576123527173203286421950656915028588898485620634173418877308632612284023694485711752816278316809506748385577273629130815752153863447699780865963705436979527177648225847695833420509628697290622583637527537977948685981996348581568901364796887009977227270152475706710358617975891744852885012314648984119979514023483117303278879944818537033381492262224145545219664083058302249606173024172051426219742504604086214986717993652726956428061753272955277028998620891140181301452903420999960673601542784295128373381661529163122842352153510488139141031825902459072559415314912519635130804345777458443510930861273578424795936588632692355280026806913281795733110678115372755326399936262692337780258439502748294852038502221462402334715311617126826419589858666800320319247846691364210909545950086006252315821523049246244681518032191254183583730403434721792759985071462474782107392387032533102882484113058088788248848944410280878900315266560146048613607754498548751674658066030917093067225486114680103035703833598380623262078887008325844474500230519949771710430079724497767134645109532489915222560105284569126661290969445419808314263011466514767454320815729891755191153601756830648770653214514994824337077596677978151340946437528418117911008806854236948252288576806962299452264519028607594362680752660978939666056786888847501056494337650823313953723672854109191196376627799211546816885511408023553253158636667029096303309256302281856774598012759613279139119421780755707381766316620127256968265776534605324654143557520934400000
def P0 : ℕ := 59379864647549902403491811377757018932302597354604083172084810138662762476409282702436451850361070899262768738790480351139352927870377557175481722728353034082455126554573949902289082834868837466468355854284707254684235637367843523109730838355179929717607048837863546603128165819504631247921280499137827812013326362172537994227060572566338048228315978366866589337192543050406642901603335711150791851651612793869843203316458060440949044704266567153047216234785926966747616545766011848527867713499783748284320130390795238056235317948385922533797558136684342086245455914993203963203693975421592474868251391615846311014552138940514975399866347451186868555865722834686447506720650383041721324997123881630296638795319141922472080553075162307207244612737807723305087454736261221600268727821056120700890543988061273234207196721905427533574846412794205938677290889829236278303314030273914374496459999135383515377397789691233078553341703239630456785686458231735488025973733909327840249518518100092004194107598469926007291261114079233661145818874984071921004597251481165004729206127285969162748450007969709343828857862353706146882559692623544523900343993783423888789743214352589145664187931392589015910285096783165966041975627331745526526293169985502270869777255639674807874845680844777893225020206640048002973235610306327724700518144895760391889707315327060871544144316736966520303429832667255727764166808890330209529425972285211113826131340059326982600958565347031152397328101684093624714184944196700521182834419607582498862733392107351598487933349431966212525731149097882231231972888271626437288673651021668412063580972204861758786105404150492534839581447351381501173744055883341518681484276235463927987871650213915250420486128311770929674670285494154758102790032670470235706375755006275048200965130960477032174554904892968911019872393809586457405424791369447969160331491644484879766638821802459263340647118696712807221063120347523265248359971217249737674045956857508127547626023034407678585787901272565295377888551891096193183386077995476346185376977220193112517717084111148337585056344294904582929127294051509764529862649010907933011720317756126100023417661849098083707899357988779258201762216087519104007997423005699326641687491487582157035080043381072358664035900448244128611349183204517375965517609255227451380761666496064823640420744753584227683194418400947075749007865607995836738178218839166027384820721999004429546800951294147178386065183156267212002551616854443282364527155928070881654087485902154412805899320358502678671065891053920335863771861359148105696623809443622760378385007221475349238712146783691645115336772803033206356076411532273424681566739951128777849844595098140436481945389733792555483327939352887849098578992175507855928905916884726997473207486829037482756527701314437821468900139590807626184110456466997313556994265011394201731742132257733507750520980533198429136423788865670268156191285781812057203097657049282645188995791968449766553936027422776088691344815807135494692140226416517295577755060625788188379777273778294
def C0 : ℕ := 3702032443005208123494670487775041539431575733927235483994029327212167999715203705839161052297538571472982274891238459607923541735866216220150915153076435103614461079791254988809564022290292082649320356615833428656227672885929501551655480532443468600598257507970132804556067198440115982669117992447446028411366791149050110804784614224101237734667563291019852002583223530789339790560499524523745103237461673328835053844529784300398201426581414295960383928130066024665143125681766398212293345209938915206843954978450245392405979380147271131501322745566255322418843402388839191026024229182343877756314996061495390243094514146245773254262949781823253831081069971423191919029642219761961530248425826488896388563350930761577030926672044429928372580087442878852583883827841253978454039275813256194879308655732730029720431032238049109218998270382726865647677061040799375133724569045952522845605716705213029964449251747699881658661834278677850162560816426570364919895999657843053623281179024480378891212892119473894571511739733066586374036542366505434544920468415244020036331183440617072780118277278735643971245879442443428053824758747098385430529933108714130105784395890097458959164513314031639989363506488411292614740661770130452615858556455441142617469504839796581608198381108952696939653727055819431537705980582708880672409654745687839925154100206837992937535424625075113559317906257676118402359957461515442581331329198535093254853687347531599352583820892132137842620564563993532295865260267474040023687216484987084405182681207724012063874893467330415650646542571578574100406211395570616252065896216815885196551994045780083023252153817296880886224761013866258824712368230515113181916007836362148359096453226165097721494334827939105651999138821430331719259329474632790429230501483735226089179235229801431104297854607950504561536140819064778195943732596237868666042770347576590998855615547674128322990571133738753802140743943517107220873760554452077229407959720288908748782902424389548638543951187944160240697735734308783327499223781993526737034926327264688593012282051680209996980743217714395970465842712045562221912325310332402123696901183575286559402576623530490727663813994941905946998944006024315688792504169007959306924784973835378518249676367986473467179608460791739258842346359939118304856975614340518587907078209654973308881796366099337469820729135487633803292861486923263487016568866998443185328967625288023497741722036913616272959184293007837915948441248135038342878830450980837304104343713586067424012370526372313375447454488237670865478036538862323355106865462410791037014475503848720849460283587164786805504522241950862872329895518547450704442464607399130505090088028242356565172963702919993882683566030060644097463908410034719313313657891065510191831206545758686866955607296251875614385097870690998215257787148673834395403038715507411940034821326714620647475820261226664505324015691550256575350032101872187079724462744519227323652539827872945305351632513903656425433482234925036004932048573868123968405790468635725953640210591408386963436986825499356299319362472526627324661252667459660626069422956945903311150149230245632799660625995114537555572698758825507650946736595581820605603496571137855133235241452038913423227198203601748154150826476901547375537733097551056642033286013991660183936367583672268855674084555232824409381110773569310319745766960345922253989796529262917577953876077569944534542121955202159592153742839811440142278300973129450346304691405146671999369360616539574152360626383594987623887672414434808052979843762159644342293998497092049037963373654787895676659638249983598692261983726813249915634745055498220048611007920999586166934070478992868093442961640243960480837160258106519602158020587195205163960664503347714948697428736089312263085693688363753029698655925092328780338225879242104528915244955001704523393883351609551281249532443716379115187809872490321874129932420768449063727569244195343558562485370364578718329642720030573903603585998725020417174366222871903996730260201678166195717241338049127766903609501114224722015169208393289482104109612006221593551990408297593517060708832526511407090928692699731618523627069534353427608471499546262024966075307456468301488078624025985532469000303258060201950362344019695752234388229791186347819419325039639947719077944924644582933974856288297531516626311020454799208780061361902123977867522421908069339369811145020682913392122874633870468883303702674090435963253798018670223833172667210843359985375115232998258955012614294270553317869375889852845574787185074770925525369035924029041159806421351835360282782504376847637679261771635680474548627226443883884804290743422277691449215588350169230344006806866739532527374001813204980173808113647022271370061889699077577009801900777094989163271268396800782469769474629718889901793217360611761317236690095243670197016778095063643108933969324265153984093629531671331190634777863181128661863733970564034810216256990479497772444295593257671135541822422974359510064346786747296313607090856395358372419880258413007291188879642699766935870835113614396409327988805761798392265118605618119360598604667564581225769248316356013709107751944934419454266771486546874074554102108690584099150611645481224462487207857319700372592434573940361515237094040829727534099839895465115862982489040891005703541693196766446720817545691922194978402471457696128834346662555926051755567658965253430542020227625647894281004848274872804298701136096092815128994134345895783060352875042500066665914809106408451137132740586890706042503636184533010339408445923027612414176364764435697117755319937762140552987346593261040910935758625756477246121483160114719332266040791186576145132723978552208460152652012854293039789609481430632226970506832546794957999223812191054541351405662958022912800528161819210725363532581555312386119479773951407399738495350638243273634423709540469096760068860384223363158354333776349018193520388950483902888060018087538530718021395636582922718463602495386190897537070602806467657059028840777690660858152375452416778359559919575129792720803050890887687519854596832024711367972370348897119210304865

theorem d0cap : Cap 14050 D0 :=
  ⟨by decide +kernel, check_sound (by decide +kernel)⟩

theorem e0cap : Cap (14050/2) E0 :=
  ⟨by decide +kernel, check_sound (by decide +kernel)⟩

theorem c0sum : whole D0 14050 = C0 := by decide +kernel

theorem firstLeft : Blocked (target 0) (5395*q) := by
  apply G24.blocked (P := P0) (u := 1785217430188011453183307764004137043700474672006538064478925282794772527009077120852694342556779217078814348260352620655773390637231633532319236419679131959377293505958546509854140540212401430274867025262444488541045554211942434252950400452235273835528997707599195692222957661809035455122545956804382082975310217171168593682980239292649253315853917267386330335554014394618122862297623928517839849872007442753958200064447186077230855400410068588186198414084052325387837305392799397498804983440644929644830211408720788017155797151277382680468270842897445814271954707491468775568156479717492889986583510113654100503851114926919738417219961496049551198392295154902229456775100325129793988806207998624881219005993690136337220779327526500053108133033659111505334701587082388172638617762434130687636492289000362946360322469389281808569791591057844577796425243282014601679960869099383628997439141371567196104594556232238270129400471812561559916012326951699848496886590542642896957688304695615675046473764733) (v := 8352879049671864039874082032563535567229527097760865794362356876167286068236652655904183140658602376104668073683019520150386509882286707641465621982312944722239443747420609524568092221364479725879111475690968042241461862084873502844056166761041868759551781605800870792476157387009574036688176991457680227107478533119259456338594733760746763738942571127144909733661139849730912713821367931678173170688354190948363248123279534488979889957962372554790090278464197822563747751382021179194208430213204716073678914990693728620255725198122885096658344081433650458557220522648586040797873669781231593186976755660261609382077139643229492357711646350823744932288879051622790620599528597666434599704429501091836970459007543154249480560114141052553935286943418552484248186159345614245397454350631461274988691706939899247895808345988050315385970373482300857239029634530121416340617214113125951178643561767576702720117966100246834910884916928395357965160120913466403499946062129927975534697243791358652811428761359346802627286762818370145298457670593227586837413592282829494765820932126518253372438490432850735225810376364916732258331877095089030098311416833444855033845294215921561762932391490916150486918276697639387214112338726279833204543808845921113963543404762067243713701876718344489918869831680262430290579738029436119039844701765958008627613263808044881679422202982756960016899131586792391731559717221487109532907885457429761657265928286353369097029857867990860672182672498828560205157309937213414723254643981513804814204459634008123807941817988615594411957873397466688916255055200163545597168311152074423346481948974930987042845250856418840445276018417423293414698515378112000269729570354319796435134119868608817312039861341472964012152565176058206644043257162075392041220025715425462273026996467994863552544766253415518768483574232890715722699114588241958929126668026486267561876100185638266059958907667290588227082409179069348358743300898997922901130069622528699321124104636252738929731295482466322176298647967363133354107566505245532776485) d0cap e0cap
    (by decide +kernel) c0sum (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) terminalQ
    (g := 1) (by decide) (by decide +kernel)
  rw [pow_one]
  exact dvd_mul_left _ _

theorem firstRight : Blocked (target 0) (5395*q+1) := by
  rw [adjacent]
  apply G24.blocked (P := P0) (u := 10499799744734523017586978189735562626535656759851617256546059517696445348740806932390326079475669315035659387329831299699579169446042073923094137732420215622945688587747688192264568393221015434602204664047147945195562203335277632052794132666535437836682548498285705640628546289321037001508145526795520881131629867692849068429242926328359317637946081515213395602939611809933431299116042649832135426856361237535872452709455493264629763265255832157769352989792226669117167849317654186699755976800131053275312685652133094524469704997408946420790960323210137355137599820239841824991442928627267809338897355771958056043043414102368899489177262217974241275140644068588322623675911121700337518640373443637429588269845320225018242244909232012468949453588826354738112916968289847729653783575145655670661857610138099032986904588035494005763717313973820253237922136790759863893624659474011418522011646590550134023920808412412615107025265990918691495320402632441565106100408143972157890942193117136890410186197) (v := 266223257492199997232821984146337858721917241808743593841238595834418286628588997758797907514953005207093017552439230106939580474759533084559835506492494111391336559731372818710560644126231057062121801924874179874198410469021948211650097189065241411785967427272910410043460506794965186939912098382181261304403580475951267822612274511030021472738332735507120068472915563645828110205372249006805557068855924835860406755367368114124021443974680084217521604876982910924333699879164244653270282281031532302467000785778854954447375105389295128622787158369238838039174546875834170487193879175995921437517330965153691763310585295648289122620265188815284669303714392583193479832414568002213211121453846737579216921786005005999174708516637691432666391041895948220431134446997542959537217636087613021260074248978707759688268302940038634121446829178107532507278110670917426859031096630768989538728214633428141679735438171817698102385687699819808484615024190572408572545765451679301795060238454896353815243899456101491896998599322504177152204116233030891297623138518571590990583138346087566759343891508641204713391546086503795224252405742648306323110032121932871233397666864305059536584289159213111972686009193153928822438679500301063769334890301478280171952472216421608527072385422012998800663780704924233757341261722094677376682758422577360863319393636721713573440998862552969582041400311610646519582821839583393631483462852861220599232734347695216646014334711289289487325523256961428718919798451523688024306950304121837590661972750776585875477042610358470652440771479177514560483707759746829037143698254073281985902501188775960799897001839787596704036906951884800294469613846855795696844052461976349524178708855958314332924704781114290971854280819609963098405724437033450207647599651767362071274375063214757766862667729447360483129470053981353618057421230908186674332370794716861407947708835466956077611715547177007699823735941601076071706686047523520661422363257171115739788281182025927064795767376096372187838641977535956924673027019094442871360807) d0cap e0cap
    (by decide +kernel) c0sum (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) terminalP
    (g := 1) (by decide) (by decide +kernel)
  rw [pow_one]
  exact dvd_mul_left _ _

theorem first : LocalRange.Range X (target 0) :=
  pair firstLeft firstRight (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Gap287.G24

namespace Gap287.G24
open G23 G23.RenewRow
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

theorem step0 : LocalRange.Range (target 0) (target (0+1)) :=
  step (p := 82540373815877) (u := 46) (v := 732596)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨5,2,[2,2]⟩,⟨41,6,[2,2,2,5]⟩,⟨83,2,[2,41]⟩,⟨167,5,[2,83]⟩,⟨2339,2,[2,7,167]⟩,⟨11,2,[2,5]⟩,⟨661,2,[2,2,3,5,11]⟩,⟨7933,2,[2,2,3,661]⟩,⟨113,3,[2,2,2,2,7]⟩,⟨6781,2,[2,2,3,5,113]⟩,⟨556043,2,[2,41,6781]⟩,⟨1112087,5,[2,556043]⟩,⟨82540373815877,2,[2,2,2339,7933,1112087]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step1 : LocalRange.Range (target 1) (target (1+1)) :=
  step (p := 82746710468249) (u := 247) (v := 526091)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨41,6,[2,2,2,5]⟩,⟨739,3,[2,3,3,41]⟩,⟨17,3,[2,2,2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨67,2,[2,3,11]⟩,⟨7,3,[2,3]⟩,⟨37,2,[2,2,3,3]⟩,⟨149,2,[2,2,37]⟩,⟨2087,5,[2,7,149]⟩,⟨279659,2,[2,67,2087]⟩,⟨559319,13,[2,279659]⟩,⟨51457349,7,[2,2,23,559319]⟩,⟨13996398929,6,[2,2,2,2,17,51457349]⟩,⟨82746710468249,3,[2,2,2,739,13996398929]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step2 : LocalRange.Range (target 2) (target (2+1)) :=
  step (p := 82953562448447) (u := 1580) (v := 133270)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨29,2,[2,2,7]⟩,⟨113,3,[2,2,2,2,7]⟩,⟨5,2,[2,2]⟩,⟨1201,11,[2,2,2,2,3,5,5]⟩,⟨814279,3,[2,3,113,1201]⟩,⟨17,3,[2,2,2,2]⟩,⟨41,6,[2,2,2,5]⟩,⟨878221,2,[2,2,3,3,5,7,17,41]⟩,⟨41476781224223,5,[2,29,814279,878221]⟩,⟨82953562448447,5,[2,41476781224223]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step3 : LocalRange.Range (target 3) (target (3+1)) :=
  step (p := 83160931805447) (u := 4) (v := 1001054)
    (Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨421,2,[2,2,3,5,7]⟩,⟨23,5,[2,11]⟩,⟨1013,3,[2,2,11,23]⟩,⟨20261,2,[2,2,5,1013]⟩,⟨577,5,[2,2,2,2,2,2,3,3]⟩,⟨27697,5,[2,2,2,2,3,577]⟩,⟨443153,3,[2,2,2,2,27697]⟩,⟨83160931805447,5,[2,11,421,20261,443153]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step4 : LocalRange.Range (target 4) (target (4+1)) :=
  step (p := 83368819510349) (u := 33) (v := 1511739)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨7,3,[2,3]⟩,⟨11,2,[2,5]⟩,⟨2311,3,[2,3,5,7,11]⟩,⟨251,6,[2,5,5,5]⟩,⟨503,5,[2,251]⟩,⟨7043,2,[2,7,503]⟩,⟨113,3,[2,2,2,2,7]⟩,⟨29,2,[2,2,7]⟩,⟨59,2,[2,29]⟩,⟨2833,5,[2,2,2,2,3,59]⟩,⟨640259,2,[2,113,2833]⟩,⟨1280519,7,[2,640259]⟩,⟨83368819510349,2,[2,2,2311,7043,1280519]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step5 : LocalRange.Range (target 5) (target (5+1)) :=
  step (p := 83577226892633) (u := 51) (v := 218949)
    (Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨47,5,[2,23]⟩,⟨89,3,[2,2,2,11]⟩,⟨179,2,[2,89]⟩,⟨359,7,[2,179]⟩,⟨719,11,[2,359]⟩,⟨3,2,[2]⟩,⟨751,3,[2,3,5,5,5]⟩,⟨7,3,[2,3]⟩,⟨37423,6,[2,3,3,3,3,3,7,11]⟩,⟨83577226892633,3,[2,2,2,11,47,719,751,37423]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step6 : LocalRange.Range (target 6) (target (6+1)) :=
  step (p := 83786155508537) (u := 116) (v := 952186)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨13,2,[2,2,3]⟩,⟨19,2,[2,3,3]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨89,3,[2,2,2,11]⟩,⟨601,7,[2,2,2,3,5,5]⟩,⟨6011,2,[2,5,601]⟩,⟨23,5,[2,11]⟩,⟨7,3,[2,3]⟩,⟨41,6,[2,2,2,5]⟩,⟨1723,3,[2,3,7,41]⟩,⟨79259,2,[2,23,1723]⟩,⟨83786155508537,3,[2,2,2,13,19,89,6011,79259]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step7 : LocalRange.Range (target 7) (target (7+1)) :=
  step (p := 83995606022843) (u := 232) (v := 58058)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨151,6,[2,3,5,5]⟩,⟨7,3,[2,3]⟩,⟨19,2,[2,3,3]⟩,⟨31,3,[2,3,5]⟩,⟨49477,11,[2,2,3,7,19,31]⟩,⟨17,3,[2,2,2,2]⟩,⟨239,7,[2,7,17]⟩,⟨40153,5,[2,2,2,3,7,239]⟩,⟨2810711,13,[2,5,7,40153]⟩,⟨5621423,5,[2,2810711]⟩,⟨83995606022843,2,[2,151,49477,5621423]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step8 : LocalRange.Range (target 8) (target (8+1)) :=
  step (p := 84205580372027) (u := 877) (v := 325247)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨433,5,[2,2,2,2,3,3,3]⟩,⟨97,5,[2,2,2,2,2,3]⟩,⟨193,5,[2,2,2,2,2,2,3]⟩,⟨112327,5,[2,3,97,193]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨67,2,[2,3,11]⟩,⟨269,2,[2,2,67]⟩,⟨1609,7,[2,2,2,3,67]⟩,⟨865643,2,[2,269,1609]⟩,⟨84205580372027,2,[2,433,112327,865643]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step9 : LocalRange.Range (target 9) (target (9+1)) :=
  step (p := 84416079542513) (u := 75) (v := 1264635)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨29,2,[2,2,7]⟩,⟨71,7,[2,5,7]⟩,⟨1902517,5,[2,2,3,7,11,29,71]⟩,⟨13,2,[2,2,3]⟩,⟨79,3,[2,3,13]⟩,⟨10271,7,[2,5,13,79]⟩,⟨2773171,2,[2,3,3,3,5,10271]⟩,⟨84416079542513,3,[2,2,2,2,1902517,2773171]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step10 : LocalRange.Range (target 10) (target (10+1)) :=
  step (p := 84627104868179) (u := 49) (v := 892697)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨7,3,[2,3]⟩,⟨127,3,[2,3,3,7]⟩,⟨33529,7,[2,2,2,3,11,127]⟩,⟨89,3,[2,2,2,11]⟩,⟨211,2,[2,3,5,7]⟩,⟨25321,19,[2,2,2,3,5,211]⟩,⟨1261998641,3,[2,2,2,2,5,7,89,25321]⟩,⟨84627104868179,2,[2,33529,1261998641]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step11 : LocalRange.Range (target 11) (target (11+1)) :=
  step (p := 84838657701509) (u := 230) (v := 200560)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨19,2,[2,3,3]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨47,5,[2,23]⟩,⟨283,3,[2,3,47]⟩,⟨751,3,[2,3,5,5,5]⟩,⟨61,2,[2,2,3,5]⟩,⟨977,3,[2,2,2,2,61]⟩,⟨31562000633,3,[2,2,2,19,283,751,977]⟩,⟨21209664425377,5,[2,2,2,2,2,3,7,31562000633]⟩,⟨84838657701509,2,[2,2,21209664425377]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step12 : LocalRange.Range (target 12) (target (12+1)) :=
  step (p := 85050739493033) (u := 361) (v := 830129)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨37,2,[2,2,3,3]⟩,⟨149,2,[2,2,37]⟩,⟨7,3,[2,3]⟩,⟨13,2,[2,2,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨443,2,[2,13,17]⟩,⟨6203,2,[2,7,443]⟩,⟨239,7,[2,7,17]⟩,⟨479,13,[2,239]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨29,2,[2,2,7]⟩,⟨12007,13,[2,3,3,23,29]⟩,⟨11502707,2,[2,479,12007]⟩,⟨85050739493033,3,[2,2,2,149,6203,11502707]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step13 : LocalRange.Range (target 13) (target (13+1)) :=
  step (p := 85263351356969) (u := 116) (v := 111418)
    (Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨3,2,[2]⟩,⟨19,2,[2,3,3]⟩,⟨7,3,[2,3]⟩,⟨29,2,[2,2,7]⟩,⟨31,3,[2,3,5]⟩,⟨1366481,3,[2,2,2,2,5,19,29,31]⟩,⟨2732963,2,[2,1366481]⟩,⟨13,2,[2,2,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨43,3,[2,3,7]⟩,⟨173,2,[2,2,43]⟩,⟨3899767,6,[2,3,13,17,17,173]⟩,⟨85263351356969,3,[2,2,2,2732963,3899767]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step14 : LocalRange.Range (target 14) (target (14+1)) :=
  step (p := 85476494685719) (u := 645) (v := 400275)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨19,2,[2,3,3]⟩,⟨457,13,[2,2,2,3,19]⟩,⟨17,3,[2,2,2,2]⟩,⟨3877,2,[2,2,3,17,19]⟩,⟨5,2,[2,2]⟩,⟨7,3,[2,3]⟩,⟨211,2,[2,3,5,7]⟩,⟨1429,6,[2,2,3,7,17]⟩,⟨12060761,3,[2,2,2,5,211,1429]⟩,⟨42738247342859,2,[2,457,3877,12060761]⟩,⟨85476494685719,7,[2,42738247342859]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step15 : LocalRange.Range (target 15) (target (15+1)) :=
  step (p := 85690171144493) (u := 546) (v := 745224)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨67,2,[2,3,11]⟩,⟨7,3,[2,3]⟩,⟨1373,2,[2,2,7,7,7]⟩,⟨49429,2,[2,2,3,3,1373]⟩,⟨6468661,7,[2,2,3,3,3,3,3,5,11,11,11]⟩,⟨85690171144493,2,[2,2,67,49429,6468661]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step16 : LocalRange.Range (target 16) (target (16+1)) :=
  step (p := 85904381283023) (u := 104) (v := 657646)
    (Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨211,2,[2,3,5,7]⟩,⟨2111,7,[2,5,211]⟩,⟨41,6,[2,2,2,5]⟩,⟨73,5,[2,2,2,3,3]⟩,⟨439,15,[2,3,73]⟩,⟨35999,13,[2,41,439]⟩,⟨71999,7,[2,35999]⟩,⟨101,2,[2,2,5,5]⟩,⟨29,2,[2,2,7]⟩,⟨233,3,[2,2,2,29]⟩,⟨1399,13,[2,3,233]⟩,⟨282599,7,[2,101,1399]⟩,⟨85904381283023,5,[2,2111,71999,282599]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step17 : LocalRange.Range (target 17) (target (17+1)) :=
  step (p := 86119127241779) (u := 133) (v := 9899)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨31,3,[2,3,5]⟩,⟨7,3,[2,3]⟩,⟨127,3,[2,3,3,7]⟩,⟨19,2,[2,3,3]⟩,⟨41,6,[2,2,2,5]⟩,⟨83,2,[2,41]⟩,⟨29,2,[2,2,7]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨47,5,[2,23]⟩,⟨13,2,[2,2,3]⟩,⟨53,2,[2,2,13]⟩,⟨14947,2,[2,3,47,53]⟩,⟨866927,5,[2,29,14947]⟩,⟨5468575517,2,[2,2,19,83,866927]⟩,⟨1389018181319,13,[2,127,5468575517]⟩,⟨86119127241779,2,[2,31,1389018181319]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step18 : LocalRange.Range (target 18) (target (18+1)) :=
  step (p := 86334409918739) (u := 405) (v := 409395)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨29,2,[2,2,7]⟩,⟨1567,3,[2,3,3,3,29]⟩,⟨6269,2,[2,2,1567]⟩,⟨5,2,[2,2]⟩,⟨73,5,[2,2,2,3,3]⟩,⟨31,3,[2,3,5]⟩,⟨311,17,[2,5,31]⟩,⟨337,10,[2,2,2,2,3,7]⟩,⟨6885819901,10,[2,2,3,3,5,5,73,311,337]⟩,⟨86334409918739,2,[2,6269,6885819901]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step19 : LocalRange.Range (target 19) (target (19+1)) :=
  step (p := 86550231499793) (u := 1829) (v := 171151)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨7,3,[2,3]⟩,⟨37,2,[2,2,3,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨23,5,[2,11]⟩,⟨277,5,[2,2,3,23]⟩,⟨65927,5,[2,7,17,277]⟩,⟨853754651,2,[2,5,5,7,37,65927]⟩,⟨5409389468737,5,[2,2,2,2,2,2,3,3,11,853754651]⟩,⟨86550231499793,3,[2,2,2,2,5409389468737]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step20 : LocalRange.Range (target 20) (target (20+1)) :=
  step (p := 86766591162089) (u := 259) (v := 348947)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨449,3,[2,2,2,2,2,2,7]⟩,⟨5,2,[2,2]⟩,⟨61,2,[2,2,3,5]⟩,⟨13177,5,[2,2,2,3,3,3,61]⟩,⟨13,2,[2,2,3]⟩,⟨11,2,[2,5]⟩,⟨89,3,[2,2,2,11]⟩,⟨3917,2,[2,2,11,89]⟩,⟨1833157,2,[2,2,3,3,13,3917]⟩,⟨86766591162089,3,[2,2,2,449,13177,1833157]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step21 : LocalRange.Range (target 21) (target (21+1)) :=
  step (p := 86983492346873) (u := 37) (v := 149813)
    (Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨3,2,[2]⟩,⟨41,6,[2,2,2,5]⟩,⟨13,2,[2,2,3]⟩,⟨131,2,[2,5,13]⟩,⟨263,5,[2,131]⟩,⟨1579,3,[2,3,263]⟩,⟨7,3,[2,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨424117,2,[2,2,3,3,3,3,7,11,17]⟩,⟨988448776669,2,[2,2,3,3,41,1579,424117]⟩,⟨86983492346873,3,[2,2,2,11,988448776669]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step22 : LocalRange.Range (target 22) (target (22+1)) :=
  step (p := 87200936056343) (u := 127) (v := 1477403)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨13,2,[2,2,3]⟩,⟨53,2,[2,2,13]⟩,⟨743,5,[2,7,53]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨139,2,[2,3,23]⟩,⟨257,3,[2,2,2,2,2,2,2,2]⟩,⟨300691,21,[2,3,3,5,13,257]⟩,⟨58681652797,2,[2,2,3,3,3,13,139,300691]⟩,⟨87200936056343,5,[2,743,58681652797]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem series : LocalRange.Range (target 0) (target 23) :=
  (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join step0 step1 (Nat.le_succ _)) step2 (Nat.le_succ _)) step3 (Nat.le_succ _)) step4 (Nat.le_succ _)) step5 (Nat.le_succ _)) step6 (Nat.le_succ _)) step7 (Nat.le_succ _)) step8 (Nat.le_succ _)) step9 (Nat.le_succ _)) step10 (Nat.le_succ _)) step11 (Nat.le_succ _)) step12 (Nat.le_succ _)) step13 (Nat.le_succ _)) step14 (Nat.le_succ _)) step15 (Nat.le_succ _)) step16 (Nat.le_succ _)) step17 (Nat.le_succ _)) step18 (Nat.le_succ _)) step19 (Nat.le_succ _)) step20 (Nat.le_succ _)) step21 (Nat.le_succ _)) step22 (Nat.le_succ _))

end Gap287.G24

namespace Gap287.Day27
open Finset
set_option maxRecDepth 160000
set_option exponentiation.threshold 100000

/-- The extension alone. Both endpoints are included. The pair works
    simultaneously for all admissible left endpoints. -/
theorem extension :
  ∀ B : ℕ, (1053741 * 2^16970 / 1000000) ≤ B → B ≤ (5^24 * 2^16945) →
    ∃ x : ℕ, x+1 ≤ B ∧ (∑ n ∈ Ioc x B, 1 / (n : ℝ)) < 1 ∧
      ∀ y : ℕ, (y = x ∨ y = x+1) →
        ∃ p D : ℕ, Nat.Prime p ∧ p ∣ y ∧ p ∣ D ∧
          (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
          (∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
          ∀ W : Finset ℕ, W ⊆ Finset.Icc 2 B → (∀ n ∈ W, p ∣ n) →
            y ∈ W → ¬ p ∣ (∑ n ∈ W, D / n) := by
  intro B lo hi
  exact (G23.LocalRange.Range.join G24.first G24.series (Nat.le_succ _)) B lo hi

/-- The endpoints differ by a factor strictly between these integers. -/
theorem ratio :
    1685762288 * (1053741 * 2^16970 / 1000000) < (5^24 * 2^16945) ∧
    (5^24 * 2^16945) < 1685762289 * (1053741 * 2^16970 / 1000000) := by decide +kernel

/-- The bounded problem at a variable lower cutoff. All other
    requirements are copied from Sloan's accepted H2. -/
def Middle (L : ℕ) : Prop :=
  ∀ A B : ℕ, 2 ≤ A → A ≤ B →
    L < B →
    B < ((2 : ℕ) ^ (2 ^ (262144 * (145 * 2^95000000000)^8 - 2)) * 2 ^ ((145 * 2^95000000000)^10)) →
    (Icc 2 B).lcm id ≤ (∑ n ∈ Icc A B, (Icc 2 B).lcm id / n) →
    ¬ ∃ S : Finset ℕ, S ⊆ Icc A B ∧
      (∀ j : ℕ, A ≤ j → j+1 ≤ B → j ∈ S ∨ j+1 ∈ S) ∧
      (∀ y ∈ S, ∀ p : ℕ, Nat.Prime p → p ∣ y →
        p ≤ ∑ j ∈ Icc 1 (B/p), (Icc 1 (B/p)).lcm id / j) ∧
      (∀ p ∈ (Icc 2 B).filter Nat.Prime,
        p ≤ (∑ j ∈ Icc 1 (B/p), (Icc 1 (B/p)).lcm id / j) →
        p ∣ ∑ n ∈ S, (Icc 2 B).lcm id / n)

/- The next six elementary lemmas are from the two Sloan reductions. -/
lemma cdvd {B n : ℕ} (hn : n ∈ Icc 2 B) : n ∣ ((Icc 2 B).lcm id) :=
  dvd_lcm (s := Icc 2 B) (f := id) hn

lemma scale {B p D : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Icc 2 B) (all : ∀ n ∈ Icc 2 B, n ∣ D)
    (good : p ∣ ∑ n ∈ S, ((Icc 2 B).lcm id) / n) :
    p ∣ ∑ n ∈ S, D / n := by
  have hh : ((Icc 2 B).lcm id) ∣ D := lcm_dvd (f := id) all
  obtain ⟨c,rfl⟩ := hh
  have e : (∑ n ∈ S, ((Icc 2 B).lcm id) * c / n) = c * ∑ n ∈ S, ((Icc 2 B).lcm id) / n := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i hi => by rw [Nat.mul_comm (((Icc 2 B).lcm id)), Nat.mul_div_assoc c (cdvd (hs hi))]
  rw [e]
  exact dvd_mul_of_dvd_right good c

lemma keep {B p D : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 2 B)
    (zero : ∀ n ∈ Icc 2 B, ¬ p ∣ n → p ∣ D / n)
    (good : p ∣ ∑ n ∈ S, D / n) :
    p ∣ ∑ n ∈ S.filter (fun n => p ∣ n), D / n := by
  rw [← sum_filter_add_sum_filter_not S (fun n => p ∣ n)] at good
  exact (Nat.dvd_add_iff_left (dvd_sum (fun n hn =>
    zero n (hs (mem_filter.mp hn).1) (mem_filter.mp hn).2))).mpr good

lemma lift {A B : ℕ} (ha : 2 ≤ A) : Icc A B ⊆ Icc 2 B :=
  fun _ hn => mem_Icc.mpr ⟨ha.trans (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩

lemma integer_mass {A B : ℕ} (ha : 2 ≤ A) :
    1 ≤ (∑ n ∈ Icc A B, 1 / (n : ℝ)) ↔
    (Icc 2 B).lcm id ≤ (∑ n ∈ Icc A B, (Icc 2 B).lcm id / n) := by
  let D := (Icc 2 B).lcm id
  have dp : 0 < D := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro j hj
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hj).1)
  have hd : 0 < (D : ℝ) := by exact_mod_cast dp
  have he : (∑ n ∈ Icc A B, ((D / n : ℕ) : ℝ)) =
      (D : ℝ) * (∑ n ∈ Icc A B, 1 / (n : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn2 := lift ha hn
    have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hn2).1
    have hnR : (n : ℝ) ≠ 0 := by positivity
    rw [mul_one_div, eq_div_iff hnR, ← Nat.cast_mul, Nat.div_mul_cancel (show n ∣ D from cdvd hn2)]
  rw [← mul_le_mul_iff_right₀ hd, mul_one, ← he]
  exact_mod_cast (Iff.rfl : D ≤ (∑ n ∈ Icc A B, D / n) ↔ D ≤ (∑ n ∈ Icc A B, D / n))

lemma inside {A B x : ℕ} (mass : 1 ≤ ∑ n ∈ Icc A B, 1 / (n : ℝ))
    (tail : (∑ n ∈ Ioc x B, 1 / (n : ℝ)) < 1) : A ≤ x := by
  by_contra no
  have sub : Icc A B ⊆ Ioc x B := fun n hn => mem_Ioc.mpr
    ⟨lt_of_lt_of_le (Nat.lt_of_not_ge no) (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ))
    sub (by intros; exact div_nonneg zero_le_one (Nat.cast_nonneg _))
  exact (not_lt_of_ge (mass.trans hle)) tail

/-- The larger cutoff is equivalent to the original bounded step.
    This does not assert that either side holds. -/
theorem middle_iff :
    Middle (1053741 * 2^16970 / 1000000) ↔ Middle (5^24 * 2^16945) := by
  constructor
  · intro old A B ha ab lo
    have lt : (1053741 * 2^16970 / 1000000) < (5^24 * 2^16945) := by decide +kernel
    exact old A B ha ab (lt.trans lo)
  · rintro rest A B ha ab lo hi mass ⟨S,sub,hit,sites,rows⟩
    by_cases done : B ≤ (5^24 * 2^16945)
    · obtain ⟨x,xr,xt,bad⟩ := extension B lo.le done
      have ss : S ⊆ Icc 2 B := fun _ hn => lift ha (sub hn)
      have miss (y : ℕ) (hy : y = x ∨ y = x+1) : y ∉ S := by
        obtain ⟨p,D,pp,py,_,all,zero,fail⟩ := bad y hy
        intro hym
        obtain ⟨l,r⟩ := mem_Icc.mp (ss hym)
        have pb : p ≤ B := (Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) l) py).trans r
        have pin : p ∈ (Icc 2 B).filter Nat.Prime :=
          mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,pb⟩,pp⟩
        have good := rows p pin (sites y hym p pp py)
        exact fail (S.filter (fun n => p ∣ n))
          (fun _ hn => ss (mem_filter.mp hn).1)
          (fun _ hn => (mem_filter.mp hn).2) (mem_filter.mpr ⟨hym,py⟩)
          (keep ss zero (scale ss all good))
      exact (hit x (inside ((integer_mass ha).mpr mass) xt) xr).elim
        (miss x (.inl rfl)) (miss (x+1) (.inr rfl))
    · exact rest A B ha ab (Nat.lt_of_not_ge done) hi mass ⟨S,sub,hit,sites,rows⟩

/-- A direct statement for Egyptian fractions. The two displayed members
    are consecutive in the ordered set and differ by at least three. -/
theorem gap {B : ℕ} {S : Finset ℕ}
    (lo : (1053741 * 2^16970 / 1000000) ≤ B) (hi : B ≤ (5^24 * 2^16945))
    (sub : S ⊆ Icc 2 B) (last : B ∈ S)
    (mass : (∑ n ∈ S, 1 / (n : ℝ)) = 1) :
    ∃ a ∈ S, ∃ b ∈ S, a + 3 ≤ b ∧ ∀ n ∈ S, n ≤ a ∨ b ≤ n := by
  obtain ⟨x,xr,xt,bad⟩ := extension B lo hi
  have miss (y : ℕ) (hy : y = x ∨ y = x+1) : y ∉ S := by
    obtain ⟨p,D,_,py,pD,all,zero,fail⟩ := bad y hy
    intro hym
    have total : (∑ n ∈ S, D / n) = D := by
      have he : ((∑ n ∈ S, D / n : ℕ) : ℝ) = (D : ℝ) := by
        calc
          _ = (D : ℝ) * ∑ n ∈ S, 1 / (n : ℝ) := by
            rw [Nat.cast_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n hn
            have pos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (sub hn)).1
            have nz : (n : ℝ) ≠ 0 := by positivity
            rw [mul_one_div, eq_div_iff nz, ← Nat.cast_mul, Nat.div_mul_cancel (all n (sub hn))]
          _ = _ := by rw [mass, mul_one]
      exact_mod_cast he
    exact fail (S.filter (fun n => p ∣ n))
      (fun _ hn => sub (mem_filter.mp hn).1)
      (fun _ hn => (mem_filter.mp hn).2) (mem_filter.mpr ⟨hym,py⟩)
      (keep sub zero (by rw [total]; exact pD))
  let left := S.filter (fun n => n ≤ x)
  let right := S.filter (fun n => x < n)
  have hl : left.Nonempty := by
    by_contra empty
    have bounds : S ⊆ Ioc x B := by
      intro n hn
      exact mem_Ioc.mpr ⟨Nat.lt_of_not_ge (fun h => empty ⟨n,mem_filter.mpr ⟨hn,h⟩⟩),
        (mem_Icc.mp (sub hn)).2⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ))
      bounds (by intros; exact div_nonneg zero_le_one (Nat.cast_nonneg _))
    exact (not_lt_of_ge (mass.ge.trans hle)) xt
  have hr : right.Nonempty := ⟨B,mem_filter.mpr ⟨last,xr⟩⟩
  obtain ⟨ha,ax⟩ := mem_filter.mp (left.max'_mem hl)
  obtain ⟨hb,xb⟩ := mem_filter.mp (right.min'_mem hr)
  have al : left.max' hl < x := lt_of_le_of_ne ax (fun e => miss x (.inl rfl) (e ▸ ha))
  have br : x + 1 < right.min' hr := lt_of_le_of_ne (Nat.succ_le_of_lt xb)
    (fun e => miss (x+1) (.inr rfl) (e.symm ▸ hb))
  refine ⟨_,ha,_,hb,?_,?_⟩
  · exact (Nat.add_le_add_right (Nat.succ_le_of_lt al) 2).trans (Nat.succ_le_of_lt br)
  · intro n hn
    rcases le_or_gt n x with h | h
    · exact Or.inl (left.le_max' n (mem_filter.mpr ⟨hn,h⟩))
    · exact Or.inr (right.min'_le n (mem_filter.mpr ⟨hn,h⟩))

end Gap287.Day27

#print axioms Gap287.Day27.extension
#print axioms Gap287.Day27.ratio
#print axioms Gap287.Day27.middle_iff
#print axioms Gap287.Day27.gap
