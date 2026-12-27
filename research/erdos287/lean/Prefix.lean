import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3_H2_R1
import Mathlib

-- Step Erdos287.erdos_287.R1.H2.R3.H2.R1.H1
-- Credit: @joewandy
/-!
A chain of pairs (2p-1, 2p) through 2^2202-1. Four explicit pairs
cover 38 through 277. The remaining data are rows 1 through 1676 of
@sloan111's research/erdos287/nine-hours/certificate.txt in
sloan111/open-math-agents, 840f9ed3b14f0e3a24888ba1f75d9031333ef1a6.
The primality checks for the first 19 rows use Lucas certificates.
For all other rows the kernel checks both modular exponentiations
with the witnesses from the source. Each block proves the range from
38 to its endpoint using the previous block and 12 or fewer new rows.
The modular arithmetic adapts our earlier work on Erdős 287 (#333010).
-/

namespace Sloan287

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

/-- A large power of two in n-1 and a witness for the half power suffice. -/
def test (n e a : ℕ) : Bool :=
  decide (2 < n) && decide (0 < e) && decide (2^e ∣ n-1) &&
  decide (n ≤ (2^e)^2) && decide (mp n a ((n-1)/2) = n-1)

theorem proth {n e a : ℕ} (h : test n e a = true) : n.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn,he⟩,hd⟩,hb⟩,hc⟩ := h
  by_contra hcomp
  let r := n.minFac
  have hr : Nat.Prime r := Nat.minFac_prime (by omega)
  have hdiv : r ∣ n := Nat.minFac_dvd n
  let _ : Fact r.Prime := ⟨hr⟩
  have h2 : 2 ∣ n - 1 := dvd_trans (dvd_pow_self 2 he.ne') hd
  have hr2 : 2 < r := by
    have := hr.two_le
    by_contra! hh
    rw [show r = 2 by omega] at hdiv
    omega
  have hm : (a : ZMod r)^((n-1)/2) = -1 := by
    rw [mp_spec (by omega) _ _] at hc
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
  have hf := (((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left e).dvd_of_dvd_mul_right hd).trans ho
  have hl := lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hf)
    (Nat.sub_lt hr.pos (by decide : 0 < 1))
  exact (Nat.pow_lt_pow_left hl (by decide : (2:ℕ) ≠ 0)).not_ge
    ((Nat.minFac_sq_le_self (by omega) hcomp).trans hb)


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


def build (known : List ℕ) : List Pratt → List ℕ
  | [] => known
  | r::rs => if r.valid known then build (r.n :: known) rs else []

theorem certified (rs : List Pratt) :
    ∀ ks, (∀ n ∈ ks, Nat.Prime n) → ∀ n ∈ build ks rs, Nat.Prime n := by
  induction rs with
  | nil => intro ks h; exact h
  | cons r rs ih =>
    intro ks h
    rw [build]
    split
    · next ht => exact ih _ (List.forall_mem_cons.mpr ⟨Pratt.prime ht h,h⟩)
    · simp

/-- Pratt certificates for the trial division rows and their factors. -/
def initial : List ℕ := build [2] [
  ⟨3,2,[2]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨139,2,[2,3,23]⟩,
  ⟨277,5,[2,2,3,23]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨307,5,[2,3,3,17]⟩,
  ⟨613,2,[2,2,3,3,17]⟩,
  ⟨103,5,[2,3,17]⟩,
  ⟨619,2,[2,3,103]⟩,
  ⟨1237,2,[2,2,3,103]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨71,7,[2,5,7]⟩,
  ⟨1279,3,[2,3,3,71]⟩,
  ⟨2557,2,[2,2,3,3,71]⟩,
  ⟨109,6,[2,2,3,3,3]⟩,
  ⟨2617,5,[2,2,2,3,109]⟩,
  ⟨5233,10,[2,2,2,2,3,109]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨5419,3,[2,3,3,7,43]⟩,
  ⟨10837,2,[2,2,3,3,7,43]⟩,
  ⟨101,2,[2,2,5,5]⟩,
  ⟨10909,2,[2,2,3,3,3,101]⟩,
  ⟨21817,7,[2,2,2,3,3,3,101]⟩,
  ⟨607,3,[2,3,101]⟩,
  ⟨3643,2,[2,3,607]⟩,
  ⟨21859,2,[2,3,3643]⟩,
  ⟨43717,5,[2,2,3,3643]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨43759,3,[2,3,3,11,13,17]⟩,
  ⟨87517,2,[2,2,3,3,11,13,17]⟩,
  ⟨1459,3,[2,3,3,3,3,3,3]⟩,
  ⟨87541,18,[2,2,3,5,1459]⟩,
  ⟨175081,31,[2,2,2,3,5,1459]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨7297,5,[2,2,2,2,2,2,2,3,19]⟩,
  ⟨175129,7,[2,2,2,3,7297]⟩,
  ⟨350257,10,[2,2,2,2,3,7297]⟩,
  ⟨350281,22,[2,2,2,3,3,5,7,139]⟩,
  ⟨700561,43,[2,2,2,2,3,3,5,7,139]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨700801,21,[2,2,2,2,2,2,2,3,5,5,73]⟩,
  ⟨1401601,7,[2,2,2,2,2,2,2,2,3,5,5,73]⟩,
  ⟨257,3,[2,2,2,2,2,2,2,2]⟩,
  ⟨1401679,3,[2,3,3,3,101,257]⟩,
  ⟨2803357,5,[2,2,3,3,3,101,257]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨59,2,[2,29]⟩,
  ⟨31153,10,[2,2,2,2,3,11,59]⟩,
  ⟨2803771,10,[2,3,3,5,31153]⟩,
  ⟨5607541,2,[2,2,3,3,5,31153]⟩,
  ⟨4673,3,[2,2,2,2,2,2,73]⟩,
  ⟨5607601,7,[2,2,2,2,3,5,5,4673]⟩,
  ⟨11215201,11,[2,2,2,2,2,3,5,5,4673]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨1559,19,[2,19,41]⟩,
  ⟨11215447,5,[2,3,11,109,1559]⟩,
  ⟨22430893,5,[2,2,3,11,109,1559]⟩,
  ⟨163,2,[2,3,3,3,3]⟩,
  ⟨5869,2,[2,2,3,3,163]⟩,
  ⟨22431319,7,[2,3,7,7,13,5869]⟩,
  ⟨44862637,2,[2,2,3,7,7,13,5869]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨149,2,[2,2,37]⟩,
  ⟨2281,7,[2,2,2,3,5,19]⟩,
  ⟨44862709,2,[2,2,3,11,149,2281]⟩,
  ⟨89725417,10,[2,2,2,3,11,149,2281]⟩]
theorem initial_prime : ∀ n ∈ initial, Nat.Prime n := certified _ _ (by simp [Nat.prime_two])
open Finset

def Good (B : ℕ) : Prop :=
  ∃ x : ℕ, x + 1 ≤ B ∧ 10 * B ≤ 27 * x ∧
    ∀ y : ℕ, (y = x ∨ y = x + 1) →
      ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ y ∧ B < p * (K + 1) ∧
        0 < D ∧ (∀ j ∈ Finset.Icc 1 K, j ∣ D) ∧
        (∑ j ∈ Finset.Icc 1 K, D / j) < p

private theorem small {B x p q : ℕ} (hl : x + 1 ≤ B) (hr : 10 * B ≤ 27 * x)
    (hp : p.Prime) (hq : q.Prime) (hpx : p ∣ x) (hqx : q ∣ x + 1)
    (hpb : 11 < p ∧ B < p * 4) (hqb : 11 < q ∧ B < q * 4) : Good B := by
  have hd : ∀ j ∈ Finset.Icc 1 3, j ∣ (6 : ℕ) := by
    intro j hj
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hj
    interval_cases j <;> decide
  have hs : (∑ j ∈ Finset.Icc 1 3, (6 : ℕ) / j) = 11 := by decide +kernel
  refine ⟨x, hl, hr, ?_⟩
  rintro y (rfl | rfl)
  · exact ⟨p,3,6,hp,hpx,hpb.2,by decide,hd,by rw [hs]; exact hpb.1⟩
  · exact ⟨q,3,6,hq,hqx,hqb.2,by decide,hd,by rw [hs]; exact hqb.1⟩

theorem start (B : ℕ) (h : 38 ≤ B) (h' : B ≤ 277) : Good B := by
  by_cases h1 : B ≤ 75
  · apply small (x := 37) (p := 37) (q := 19) <;> first | omega | decide +kernel
  by_cases h2 : B ≤ 147
  · apply small (x := 73) (p := 73) (q := 37) <;> first | omega | decide +kernel
  by_cases h3 : B ≤ 211
  · apply small (x := 106) (p := 53) (q := 107) <;> first | omega | decide +kernel
  apply small (x := 193) (p := 193) (q := 97) <;> first | omega | decide +kernel

/-- Rows in the first part of the certificate give p and 2p-1 prime.
    The five cofactors through 5 have cleared sum 137, less than either. -/
theorem window {p B : ℕ} (hp : p.Prime) (hq : (2*p-1).Prime)
    (hb : 137 < p) (hl : 2*p ≤ B) (hr : B ≤ 27*(2*p-1)/10) : Good B := by
  have hd : ∀ j ∈ Finset.Icc 1 5, j ∣ (60 : ℕ) := by
    intro j hj
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hj
    interval_cases j <;> decide
  have hs : (∑ j ∈ Finset.Icc 1 5, (60 : ℕ) / j) = 137 := by decide +kernel
  refine ⟨2*p-1, by omega, by omega, ?_⟩
  rintro y (rfl | rfl)
  · exact ⟨_,5,60,hq,dvd_refl _,by omega, by decide,hd,by omega⟩
  · exact ⟨_,5,60,hp,by rw [Nat.sub_add_cancel (by omega)]; exact dvd_mul_left _ _,
      by omega, by decide,hd,by omega⟩

structure Row where
  t : ℕ
  e : ℕ
  a : ℕ
  b : ℕ

def Row.p (r : Row) : ℕ := if r.e = 0 then r.t else r.t * 2^r.e + 1

def Row.ok (r : Row) : Bool :=
  decide (137 < r.p) &&
  if r.e = 0 then decide (r.p ∈ initial) && decide (2*r.p-1 ∈ initial)
  else test r.p r.e r.a && test (2*r.p-1) (r.e+1) r.b

theorem Row.sound {r : Row} (h : r.ok = true) :
    137 < r.p ∧ r.p.Prime ∧ (2*r.p-1).Prime := by
  rw [Row.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have h' := h.2
  split at h'
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact ⟨initial_prime _ h'.1,initial_prime _ h'.2⟩
  · obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h'
    exact ⟨proth ha, proth hb⟩

def check (top : ℕ) : ℕ → List Row → Bool
  | lo, [] => decide (top ≤ lo)
  | lo, r::rs =>
    decide (2*r.p ≤ lo+1) && r.ok && check top (27*(2*r.p-1)/10) rs

def Covered (endpt : ℕ) : Prop := ∀ B, 38 ≤ B → B ≤ endpt → Good B

theorem join {a b : ℕ} (h : Covered a) (rs : List Row)
    (hc : check b a rs = true) : Covered b := by
  induction rs generalizing a with
  | nil =>
    simp only [check, decide_eq_true_eq] at hc
    exact fun B hl hu => h B hl (hu.trans hc)
  | cons r rs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hl,hp⟩,hs⟩ := hc
    apply ih _ hs
    intro B hlo hhi
    by_cases he : B ≤ a
    · exact h B hlo he
    · obtain ⟨hm,hprime,hq⟩ := Row.sound hp
      exact window hprime hq hm (by omega) hhi


private structure Certified (b : ℕ) : Type where
  bound : Covered b

private def c0 : Certified 277 := ⟨start⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c12 : Certified (27*(2*350281-1)/10) := ⟨join c0.bound
  [⟨139,0,0,0⟩,
   ⟨307,0,0,0⟩,
   ⟨619,0,0,0⟩,
   ⟨1279,0,0,0⟩,
   ⟨2617,0,0,0⟩,
   ⟨5419,0,0,0⟩,
   ⟨10909,0,0,0⟩,
   ⟨21859,0,0,0⟩,
   ⟨43759,0,0,0⟩,
   ⟨87541,0,0,0⟩,
   ⟨175129,0,0,0⟩,
   ⟨350281,0,0,0⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c24 : Certified (27*(2*(11769*2^17+1)-1)/10) := ⟨join c12.bound
  [⟨700801,0,0,0⟩,
   ⟨1401679,0,0,0⟩,
   ⟨2803771,0,0,0⟩,
   ⟨5607601,0,0,0⟩,
   ⟨11215447,0,0,0⟩,
   ⟨22431319,0,0,0⟩,
   ⟨44862709,0,0,0⟩,
   ⟨2802,15,5,5⟩,
   ⟨5661,15,7,5⟩,
   ⟨5760,16,7,11⟩,
   ⟨11760,16,11,11⟩,
   ⟨11769,17,17,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c36 : Certified (27*(2*(784611*2^23+1)-1)/10) := ⟨join c24.bound
  [⟨23814,17,13,5⟩,
   ⟨24255,18,19,13⟩,
   ⟨48720,18,13,11⟩,
   ⟨48777,19,5,5⟩,
   ⟨97776,19,13,5⟩,
   ⟨97821,20,5,5⟩,
   ⟨195870,20,7,19⟩,
   ⟨195924,21,11,5⟩,
   ⟨391875,21,43,7⟩,
   ⟨392007,22,23,5⟩,
   ⟨784149,22,5,5⟩,
   ⟨784611,23,17,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c48 : Certified (27*(2*(50285844*2^29+1)-1)/10) := ⟨join c36.bound
  [⟨1569555,23,7,11⟩,
   ⟨1569846,24,5,5⟩,
   ⟨3140811,24,5,5⟩,
   ⟨3141048,25,5,5⟩,
   ⟨6282423,25,5,5⟩,
   ⟨6284280,26,11,7⟩,
   ⟨12569007,26,7,5⟩,
   ⟨12570177,27,5,5⟩,
   ⟨25141005,27,23,7⟩,
   ⟨25141995,28,17,7⟩,
   ⟨50284380,28,7,11⟩,
   ⟨50285844,29,13,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c60 : Certified (27*(2*(3218418960*2^35+1)-1)/10) := ⟨join c48.bound
  [⟨100573530,29,7,29⟩,
   ⟨100574775,30,23,17⟩,
   ⟨201150117,30,13,5⟩,
   ⟨201150147,31,5,5⟩,
   ⟨402300501,31,7,5⟩,
   ⟨402300633,32,17,5⟩,
   ⟨804601851,32,5,5⟩,
   ⟨804602703,33,5,5⟩,
   ⟨1609208700,33,13,7⟩,
   ⟨1609208985,34,7,11⟩,
   ⟨3218418762,34,7,5⟩,
   ⟨3218418960,35,7,17⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c72 : Certified (27*(2*(205978913529*2^41+1)-1)/10) := ⟨join c60.bound
  [⟨6436838787,35,5,5⟩,
   ⟨6436838805,36,7,11⟩,
   ⟨12873678963,36,7,5⟩,
   ⟨12873679098,37,5,5⟩,
   ⟨25747360143,37,5,5⟩,
   ⟨25747360170,38,11,13⟩,
   ⟨51494721357,38,11,5⟩,
   ⟨51494724810,39,7,11⟩,
   ⟨102989453967,39,5,5⟩,
   ⟨102989456343,40,17,5⟩,
   ⟨205978912818,40,17,5⟩,
   ⟨205978913529,41,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c84 : Certified (27*(2*(13182650639085*2^47+1)-1)/10) := ⟨join c72.bound
  [⟨411957827964,41,7,5⟩,
   ⟨411957828849,42,5,5⟩,
   ⟨823915660365,42,47,17⟩,
   ⟨823915661190,43,7,19⟩,
   ⟨1647831326631,43,17,5⟩,
   ⟨1647831328110,44,17,7⟩,
   ⟨3295662657315,44,13,11⟩,
   ⟨3295662657540,45,13,7⟩,
   ⟨6591325317249,45,11,5⟩,
   ⟨6591325319007,46,7,5⟩,
   ⟨13182650638950,46,7,11⟩,
   ⟨13182650639085,47,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c96 : Certified (27*(2*(843689641118775*2^53+1)-1)/10) := ⟨join c84.bound
  [⟨26365301279790,47,7,7⟩,
   ⟨26365301280528,48,19,5⟩,
   ⟨52730602565706,48,5,5⟩,
   ⟨52730602567980,49,7,7⟩,
   ⟨105461205137358,49,5,5⟩,
   ⟨105461205138447,50,7,5⟩,
   ⟨210922410277134,50,5,5⟩,
   ⟨210922410277395,51,7,11⟩,
   ⟨421844820557706,51,17,5⟩,
   ⟨421844820559341,52,5,5⟩,
   ⟨843689641118685,52,13,7⟩,
   ⟨843689641118775,53,7,13⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c108 : Certified (27*(2*(53996137031822112*2^59+1)-1)/10) := ⟨join c96.bound
  [⟨1687379282238519,53,13,5⟩,
   ⟨1687379282239695,54,7,7⟩,
   ⟨3374758564480104,54,5,5⟩,
   ⟨3374758564487241,55,7,5⟩,
   ⟨6749517128974977,55,5,5⟩,
   ⟨6749517128975208,56,11,5⟩,
   ⟨13499034257952285,56,13,19⟩,
   ⟨13499034257953143,57,5,5⟩,
   ⟨26998068515907735,57,11,7⟩,
   ⟨26998068515910615,58,11,7⟩,
   ⟨53996137031821377,58,7,5⟩,
   ⟨53996137031822112,59,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c120 : Certified (27*(2*(3455752770037352529*2^65+1)-1)/10) := ⟨join c108.bound
  [⟨107992274063657571,59,17,5⟩,
   ⟨107992274063661783,60,7,5⟩,
   ⟨215984548127323875,60,7,11⟩,
   ⟨215984548127324019,61,7,5⟩,
   ⟨431969096254651155,61,13,7⟩,
   ⟨431969096254664370,62,7,13⟩,
   ⟨863938192509329994,62,5,5⟩,
   ⟨863938192509335361,63,7,5⟩,
   ⟨1727876385018673152,63,5,5⟩,
   ⟨1727876385018674643,64,13,5⟩,
   ⟨3455752770037349481,64,5,5⟩,
   ⟨3455752770037352529,65,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c132 : Certified (27*(2*(2705660289*2^110+1)-1)/10) := ⟨join c120.bound
  [⟨6911505540074707455,65,11,7⟩,
   ⟨2147485830,97,11,11⟩,
   ⟨2705660982,98,7,5⟩,
   ⟨3408918081,99,7,5⟩,
   ⟨2147484489,101,7,5⟩,
   ⟨2705661684,102,5,5⟩,
   ⟨3408918786,103,11,5⟩,
   ⟨2147490723,105,5,5⟩,
   ⟨2705660430,106,17,7⟩,
   ⟨3408925320,107,7,11⟩,
   ⟨2147483970,109,7,11⟩,
   ⟨2705660289,110,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c144 : Certified (27*(2*(2705661564*2^126+1)-1)/10) := ⟨join c132.bound
  [⟨3408919455,111,7,11⟩,
   ⟨2147484648,113,5,5⟩,
   ⟨2705665674,114,5,5⟩,
   ⟨3408921816,115,7,5⟩,
   ⟨2147484609,117,7,5⟩,
   ⟨2705660619,118,5,5⟩,
   ⟨3408924306,119,7,5⟩,
   ⟨2147491353,121,5,5⟩,
   ⟨2705662302,122,13,5⟩,
   ⟨3408927180,123,13,7⟩,
   ⟨2147484969,125,13,5⟩,
   ⟨2705661564,126,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c156 : Certified (27*(2*(2705663937*2^142+1)-1)/10) := ⟨join c144.bound
  [⟨3408922731,127,13,5⟩,
   ⟨2147486478,129,5,5⟩,
   ⟨2705659872,130,7,5⟩,
   ⟨3408927630,131,7,13⟩,
   ⟨2147491224,133,17,5⟩,
   ⟨2705661060,134,7,7⟩,
   ⟨3408918510,135,7,11⟩,
   ⟨2147497620,137,11,7⟩,
   ⟨2705666682,138,7,5⟩,
   ⟨3408919185,139,11,11⟩,
   ⟨2147494179,141,7,5⟩,
   ⟨2705663937,142,13,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c168 : Certified (27*(2*(2705662185*2^158+1)-1)/10) := ⟨join c156.bound
  [⟨3408918171,143,7,5⟩,
   ⟨2147484999,145,7,5⟩,
   ⟨2705668200,146,7,7⟩,
   ⟨3408917925,147,11,11⟩,
   ⟨2147483880,149,7,13⟩,
   ⟨2705664084,150,5,5⟩,
   ⟨3408927405,151,7,11⟩,
   ⟨2147488518,153,5,5⟩,
   ⟨2705672397,154,7,5⟩,
   ⟨3408920691,155,7,5⟩,
   ⟨2147489775,157,13,7⟩,
   ⟨2705662185,158,11,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c180 : Certified (27*(2*(2705663499*2^174+1)-1)/10) := ⟨join c168.bound
  [⟨3408918195,159,7,11⟩,
   ⟨2147484180,161,11,7⟩,
   ⟨2705659959,162,5,5⟩,
   ⟨3408919662,163,5,5⟩,
   ⟨2147486343,165,5,5⟩,
   ⟨2705669364,166,5,5⟩,
   ⟨3408923007,167,5,5⟩,
   ⟨2147484648,169,5,5⟩,
   ⟨2705662494,170,5,5⟩,
   ⟨3408918090,171,7,13⟩,
   ⟨2147492418,173,5,5⟩,
   ⟨2705663499,174,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c192 : Certified (27*(2*(2705660742*2^190+1)-1)/10) := ⟨join c180.bound
  [⟨3408918972,175,5,5⟩,
   ⟨2147497989,177,17,5⟩,
   ⟨2705661750,178,7,7⟩,
   ⟨3408922212,179,5,5⟩,
   ⟨2147484543,181,5,5⟩,
   ⟨2705661189,182,5,5⟩,
   ⟨3408948267,183,5,5⟩,
   ⟨2147484069,185,7,5⟩,
   ⟨2705661057,186,13,5⟩,
   ⟨3408945750,187,11,13⟩,
   ⟨2147490273,189,5,5⟩,
   ⟨2705660742,190,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c204 : Certified (27*(2*(2705668575*2^206+1)-1)/10) := ⟨join c192.bound
  [⟨3408958875,191,11,11⟩,
   ⟨2147494479,193,11,5⟩,
   ⟨2705664594,194,5,5⟩,
   ⟨3408925947,195,5,5⟩,
   ⟨2147498733,197,5,5⟩,
   ⟨2705668389,198,5,5⟩,
   ⟨3408920946,199,11,5⟩,
   ⟨2147485299,201,11,5⟩,
   ⟨2705661900,202,11,7⟩,
   ⟨3408931437,203,5,5⟩,
   ⟨2147533023,205,5,5⟩,
   ⟨2705668575,206,7,13⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c216 : Certified (27*(2*(2705687805*2^222+1)-1)/10) := ⟨join c204.bound
  [⟨3408940470,207,7,19⟩,
   ⟨2147487378,209,5,5⟩,
   ⟨2705666475,210,11,7⟩,
   ⟨3408917967,211,5,5⟩,
   ⟨2147489919,213,23,5⟩,
   ⟨2705684559,214,5,5⟩,
   ⟨3408941187,215,5,5⟩,
   ⟨2147485029,217,11,5⟩,
   ⟨2705660925,218,47,7⟩,
   ⟨3408935481,219,17,5⟩,
   ⟨2147496159,221,7,5⟩,
   ⟨2705687805,222,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c228 : Certified (27*(2*(2705675505*2^238+1)-1)/10) := ⟨join c216.bound
  [⟨3408921690,223,7,11⟩,
   ⟨2147522718,225,5,5⟩,
   ⟨2705666550,226,7,11⟩,
   ⟨3408935055,227,7,11⟩,
   ⟨2147483928,229,5,5⟩,
   ⟨2705678955,230,11,13⟩,
   ⟨3408918951,231,7,5⟩,
   ⟨2147484018,233,5,5⟩,
   ⟨2705665674,234,5,5⟩,
   ⟨3408939267,235,5,5⟩,
   ⟨2147497935,237,7,7⟩,
   ⟨2705675505,238,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c240 : Certified (27*(2*(2705713290*2^254+1)-1)/10) := ⟨join c228.bound
  [⟨3408942642,239,5,5⟩,
   ⟨2147492445,241,11,11⟩,
   ⟨2705670249,242,5,5⟩,
   ⟨3408932937,243,5,5⟩,
   ⟨2147510178,245,5,5⟩,
   ⟨2705669439,246,5,5⟩,
   ⟨3408942597,247,5,5⟩,
   ⟨2147487255,249,7,11⟩,
   ⟨2705661819,250,5,5⟩,
   ⟨3408925026,251,7,5⟩,
   ⟨2147508624,253,7,5⟩,
   ⟨2705713290,254,31,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c252 : Certified (27*(2*(2705676519*2^270+1)-1)/10) := ⟨join c240.bound
  [⟨3408918780,255,13,7⟩,
   ⟨2147495505,257,7,13⟩,
   ⟨2705676264,258,5,5⟩,
   ⟨3408934515,259,17,13⟩,
   ⟨2147507154,261,7,5⟩,
   ⟨2705670762,262,11,5⟩,
   ⟨3408920322,263,5,5⟩,
   ⟨2147493144,265,7,5⟩,
   ⟨2705666847,266,19,5⟩,
   ⟨3408947547,267,5,5⟩,
   ⟨2147487828,269,5,5⟩,
   ⟨2705676519,270,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c264 : Certified (27*(2*(2705683785*2^286+1)-1)/10) := ⟨join c252.bound
  [⟨3408972426,271,7,5⟩,
   ⟨2147484159,273,7,5⟩,
   ⟨2705662350,274,7,11⟩,
   ⟨3408941601,275,11,5⟩,
   ⟨2147497533,277,5,5⟩,
   ⟨2705665974,278,5,5⟩,
   ⟨3408933837,279,5,5⟩,
   ⟨2147488665,281,11,11⟩,
   ⟨2705689380,282,7,7⟩,
   ⟨3408925575,283,7,13⟩,
   ⟨2147485173,285,5,5⟩,
   ⟨2705683785,286,11,13⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c276 : Certified (27*(2*(2705687925*2^302+1)-1)/10) := ⟨join c264.bound
  [⟨3408931926,287,7,5⟩,
   ⟨2147495454,289,7,5⟩,
   ⟨2705685384,290,5,5⟩,
   ⟨3408946566,291,7,5⟩,
   ⟨2147487255,293,7,7⟩,
   ⟨2705660199,294,5,5⟩,
   ⟨3408923256,295,11,5⟩,
   ⟨2147487504,297,11,5⟩,
   ⟨2705664774,298,5,5⟩,
   ⟨3408935952,299,5,5⟩,
   ⟨2147485074,301,11,5⟩,
   ⟨2705687925,302,7,13⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c288 : Certified (27*(2*(2705663205*2^318+1)-1)/10) := ⟨join c276.bound
  [⟨3408925146,303,7,5⟩,
   ⟨2147516109,305,7,5⟩,
   ⟨2705669670,306,7,17⟩,
   ⟨3408922365,307,7,11⟩,
   ⟨2147539983,309,5,5⟩,
   ⟨2705771424,310,5,5⟩,
   ⟨3408970635,311,19,11⟩,
   ⟨2147522763,313,5,5⟩,
   ⟨2705683017,314,11,5⟩,
   ⟨3408922290,315,7,19⟩,
   ⟨2147488458,317,5,5⟩,
   ⟨2705663205,318,11,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c300 : Certified (27*(2*(2705732205*2^334+1)-1)/10) := ⟨join c288.bound
  [⟨3408944517,319,5,5⟩,
   ⟨2147489079,321,11,5⟩,
   ⟨2705683827,322,13,5⟩,
   ⟨3408930141,323,7,5⟩,
   ⟨2147516538,325,5,5⟩,
   ⟨2705724087,326,7,5⟩,
   ⟨3408932367,327,5,5⟩,
   ⟨2147487150,329,7,7⟩,
   ⟨2705730300,330,11,11⟩,
   ⟨3408929637,331,5,5⟩,
   ⟨2147488953,333,5,5⟩,
   ⟨2705732205,334,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c312 : Certified (27*(2*(2705675484*2^350+1)-1)/10) := ⟨join c300.bound
  [⟨3409022625,335,7,11⟩,
   ⟨2147508339,337,13,5⟩,
   ⟨2705680329,338,5,5⟩,
   ⟨3408944562,339,5,5⟩,
   ⟨2147489919,341,7,5⟩,
   ⟨2705672664,342,5,5⟩,
   ⟨3408928905,343,11,7⟩,
   ⟨2147485065,345,7,13⟩,
   ⟨2705677227,346,7,5⟩,
   ⟨3408919860,347,7,17⟩,
   ⟨2147510805,349,7,13⟩,
   ⟨2705675484,350,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c324 : Certified (27*(2*(2705679522*2^366+1)-1)/10) := ⟨join c312.bound
  [⟨3408927522,351,5,5⟩,
   ⟨2147509029,353,7,5⟩,
   ⟨2705682999,354,5,5⟩,
   ⟨3408941880,355,7,7⟩,
   ⟨2147487435,357,7,7⟩,
   ⟨2705701089,358,5,5⟩,
   ⟨3408949392,359,5,5⟩,
   ⟨2147500929,361,13,5⟩,
   ⟨2705663055,362,7,7⟩,
   ⟨3408931041,363,7,5⟩,
   ⟨2147497374,365,7,5⟩,
   ⟨2705679522,366,17,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c336 : Certified (27*(2*(2705705652*2^382+1)-1)/10) := ⟨join c324.bound
  [⟨3408955347,367,5,5⟩,
   ⟨2147508738,369,5,5⟩,
   ⟨2705666205,370,17,7⟩,
   ⟨3408958791,371,17,5⟩,
   ⟨2147498628,373,5,5⟩,
   ⟨2705777859,374,5,5⟩,
   ⟨3408967080,375,11,7⟩,
   ⟨2147506404,377,7,5⟩,
   ⟨2705672907,378,11,5⟩,
   ⟨3408969036,379,19,5⟩,
   ⟨2147488698,381,5,5⟩,
   ⟨2705705652,382,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c348 : Certified (27*(2*(2705674995*2^398+1)-1)/10) := ⟨join c336.bound
  [⟨3408927237,383,5,5⟩,
   ⟨2147484534,385,7,5⟩,
   ⟨2705685105,386,7,7⟩,
   ⟨3408975927,387,5,5⟩,
   ⟨2147500293,389,5,5⟩,
   ⟨2705692155,390,7,13⟩,
   ⟨3408924831,391,17,5⟩,
   ⟨2147494269,393,7,5⟩,
   ⟨2705677605,394,7,7⟩,
   ⟨3409005435,395,7,13⟩,
   ⟨2147486349,397,7,5⟩,
   ⟨2705674995,398,13,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c360 : Certified (27*(2*(2705682624*2^414+1)-1)/10) := ⟨join c348.bound
  [⟨3408929652,399,5,5⟩,
   ⟨2147512920,401,11,11⟩,
   ⟨2705684595,402,7,11⟩,
   ⟨3408925041,403,11,5⟩,
   ⟨2147603880,405,7,7⟩,
   ⟨2705664975,406,7,17⟩,
   ⟨3408942615,407,7,19⟩,
   ⟨2147517210,409,7,19⟩,
   ⟨2705703039,410,5,5⟩,
   ⟨3408929055,411,13,11⟩,
   ⟨2147525229,413,7,5⟩,
   ⟨2705682624,414,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c372 : Certified (27*(2*(2705660409*2^430+1)-1)/10) := ⟨join c360.bound
  [⟨3408928536,415,7,5⟩,
   ⟨2147490459,417,7,5⟩,
   ⟨2705737740,418,7,11⟩,
   ⟨3408918585,419,13,7⟩,
   ⟨2147514153,421,5,5⟩,
   ⟨2705680035,422,11,7⟩,
   ⟨3408942345,423,7,17⟩,
   ⟨2147511060,425,11,7⟩,
   ⟨2705710350,426,11,19⟩,
   ⟨3409042575,427,7,7⟩,
   ⟨2147530569,429,7,5⟩,
   ⟨2705660409,430,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c384 : Certified (27*(2*(2705686677*2^446+1)-1)/10) := ⟨join c372.bound
  [⟨3408937065,431,11,7⟩,
   ⟨2147492235,433,11,11⟩,
   ⟨2705687880,434,17,11⟩,
   ⟨3408947886,435,23,5⟩,
   ⟨2147511258,437,5,5⟩,
   ⟨2705662299,438,5,5⟩,
   ⟨3408962682,439,5,5⟩,
   ⟨2147492958,441,5,5⟩,
   ⟨2705660022,442,7,5⟩,
   ⟨3409157181,443,7,5⟩,
   ⟨2147489439,445,17,5⟩,
   ⟨2705686677,446,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c396 : Certified (27*(2*(2705717760*2^462+1)-1)/10) := ⟨join c384.bound
  [⟨3408952722,447,5,5⟩,
   ⟨2147498409,449,11,5⟩,
   ⟨2705667609,450,5,5⟩,
   ⟨3409082292,451,5,5⟩,
   ⟨2147501013,453,5,5⟩,
   ⟨2705736147,454,7,5⟩,
   ⟨3408939240,455,19,11⟩,
   ⟨2147511825,457,11,7⟩,
   ⟨2705683227,458,17,5⟩,
   ⟨3408921612,459,5,5⟩,
   ⟨2147507328,461,5,5⟩,
   ⟨2705717760,462,7,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c408 : Certified (27*(2*(2705664912*2^478+1)-1)/10) := ⟨join c396.bound
  [⟨3408964260,463,7,11⟩,
   ⟨2147575878,465,5,5⟩,
   ⟨2705671725,466,7,7⟩,
   ⟨3408964812,467,5,5⟩,
   ⟨2147534034,469,7,5⟩,
   ⟨2705673432,470,19,5⟩,
   ⟨3408919311,471,11,5⟩,
   ⟨2147511474,473,7,5⟩,
   ⟨2705679645,474,7,13⟩,
   ⟨3409172622,475,5,5⟩,
   ⟨2147523354,477,7,5⟩,
   ⟨2705664912,478,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c420 : Certified (27*(2*(2705680995*2^494+1)-1)/10) := ⟨join c408.bound
  [⟨3408926202,479,5,5⟩,
   ⟨2147498235,481,7,7⟩,
   ⟨2705700594,482,5,5⟩,
   ⟨3408957960,483,7,7⟩,
   ⟨2147535999,485,11,5⟩,
   ⟨2705759529,486,5,5⟩,
   ⟨3408955356,487,7,5⟩,
   ⟨2147492988,489,5,5⟩,
   ⟨2705689482,490,7,5⟩,
   ⟨3408940956,491,7,5⟩,
   ⟨2147500989,493,11,5⟩,
   ⟨2705680995,494,7,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c432 : Certified (27*(2*(2705679174*2^510+1)-1)/10) := ⟨join c420.bound
  [⟨3409030515,495,7,7⟩,
   ⟨2147752065,497,7,7⟩,
   ⟨2705660994,498,5,5⟩,
   ⟨3408945201,499,11,5⟩,
   ⟨2147564115,501,7,11⟩,
   ⟨2705699640,502,13,13⟩,
   ⟨3408972612,503,5,5⟩,
   ⟨2147503779,505,7,5⟩,
   ⟨2705754270,506,13,7⟩,
   ⟨3408982950,507,7,7⟩,
   ⟨2147593665,509,17,13⟩,
   ⟨2705679174,510,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c444 : Certified (27*(2*(2705662962*2^526+1)-1)/10) := ⟨join c432.bound
  [⟨3408952107,511,5,5⟩,
   ⟨2147544165,513,7,11⟩,
   ⟨2705666355,514,13,13⟩,
   ⟨3408939237,515,5,5⟩,
   ⟨2147545134,517,13,5⟩,
   ⟨2705671524,518,5,5⟩,
   ⟨3408921555,519,7,11⟩,
   ⟨2147538450,521,7,19⟩,
   ⟨2705694849,522,5,5⟩,
   ⟨3409041885,523,11,7⟩,
   ⟨2147543295,525,7,7⟩,
   ⟨2705662962,526,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c456 : Certified (27*(2*(2705698977*2^542+1)-1)/10) := ⟨join c444.bound
  [⟨3408958350,527,11,11⟩,
   ⟨2147494533,529,5,5⟩,
   ⟨2705824737,530,13,5⟩,
   ⟨3408959127,531,5,5⟩,
   ⟨2147580870,533,7,13⟩,
   ⟨2705770155,534,7,13⟩,
   ⟨3408931056,535,7,5⟩,
   ⟨2147559849,537,11,5⟩,
   ⟨2705737605,538,17,7⟩,
   ⟨3409124007,539,5,5⟩,
   ⟨2147514084,541,7,5⟩,
   ⟨2705698977,542,11,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c468 : Certified (27*(2*(2705764395*2^558+1)-1)/10) := ⟨join c456.bound
  [⟨3408995931,543,7,5⟩,
   ⟨2147498154,545,7,5⟩,
   ⟨2705663742,546,7,5⟩,
   ⟨3408957327,547,5,5⟩,
   ⟨2147530830,549,7,11⟩,
   ⟨2705663529,550,5,5⟩,
   ⟨3408949506,551,7,5⟩,
   ⟨2147487420,553,7,7⟩,
   ⟨2705702499,554,5,5⟩,
   ⟨3408945660,555,11,7⟩,
   ⟨2147525775,557,7,17⟩,
   ⟨2705764395,558,7,17⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c480 : Certified (27*(2*(2705699310*2^574+1)-1)/10) := ⟨join c468.bound
  [⟨3408923277,559,5,5⟩,
   ⟨2147736864,561,11,5⟩,
   ⟨2705765934,562,5,5⟩,
   ⟨3408934341,563,7,5⟩,
   ⟨2147511519,565,7,5⟩,
   ⟨2705712060,566,17,7⟩,
   ⟨3408956271,567,11,5⟩,
   ⟨2147554920,569,19,11⟩,
   ⟨2705693832,570,7,5⟩,
   ⟨3409023675,571,7,7⟩,
   ⟨2147513730,573,7,11⟩,
   ⟨2705699310,574,7,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c492 : Certified (27*(2*(2705697612*2^590+1)-1)/10) := ⟨join c480.bound
  [⟨3408921321,575,7,5⟩,
   ⟨2147502270,577,11,7⟩,
   ⟨2705675385,578,11,19⟩,
   ⟨3408964200,579,7,17⟩,
   ⟨2147555259,581,7,5⟩,
   ⟨2705728470,582,7,11⟩,
   ⟨3408927642,583,5,5⟩,
   ⟨2147562384,585,7,5⟩,
   ⟨2705863302,586,7,5⟩,
   ⟨3408950142,587,5,5⟩,
   ⟨2147592504,589,7,5⟩,
   ⟨2705697612,590,17,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c504 : Certified (27*(2*(2705684979*2^606+1)-1)/10) := ⟨join c492.bound
  [⟨3409046457,591,5,5⟩,
   ⟨2147609529,593,17,5⟩,
   ⟨2705742669,594,5,5⟩,
   ⟨3408962682,595,5,5⟩,
   ⟨2147506359,597,7,5⟩,
   ⟨2705767875,598,7,17⟩,
   ⟨3408929616,599,7,5⟩,
   ⟨2147485299,601,7,5⟩,
   ⟨2705878254,602,5,5⟩,
   ⟨3408921510,603,11,7⟩,
   ⟨2147589663,605,5,5⟩,
   ⟨2705684979,606,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c516 : Certified (27*(2*(2705667000*2^622+1)-1)/10) := ⟨join c504.bound
  [⟨3408987861,607,7,5⟩,
   ⟨2147541849,609,7,5⟩,
   ⟨2705674572,610,7,5⟩,
   ⟨3409031061,611,13,5⟩,
   ⟨2147698233,613,5,5⟩,
   ⟨2705699172,614,7,5⟩,
   ⟨3408965190,615,11,7⟩,
   ⟨2147559570,617,19,7⟩,
   ⟨2705697219,618,5,5⟩,
   ⟨3409035426,619,7,5⟩,
   ⟨2147587563,621,5,5⟩,
   ⟨2705667000,622,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c528 : Certified (27*(2*(2705712279*2^638+1)-1)/10) := ⟨join c516.bound
  [⟨3408971556,623,7,5⟩,
   ⟨2147505774,625,7,5⟩,
   ⟨2705709525,626,7,13⟩,
   ⟨3409080045,627,11,19⟩,
   ⟨2147691228,629,5,5⟩,
   ⟨2705729730,630,7,23⟩,
   ⟨3408929685,631,17,11⟩,
   ⟨2147573838,633,5,5⟩,
   ⟨2705785839,634,5,5⟩,
   ⟨3408918675,635,7,11⟩,
   ⟨2147491278,637,5,5⟩,
   ⟨2705712279,638,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c540 : Certified (27*(2*(2705672544*2^654+1)-1)/10) := ⟨join c528.bound
  [⟨3408968406,639,7,5⟩,
   ⟨2147513748,641,5,5⟩,
   ⟨2705674620,642,7,19⟩,
   ⟨3408935172,643,5,5⟩,
   ⟨2147574549,645,11,5⟩,
   ⟨2705725989,646,5,5⟩,
   ⟨3408920145,647,7,11⟩,
   ⟨2147530503,649,5,5⟩,
   ⟨2705660799,650,5,5⟩,
   ⟨3408943830,651,7,13⟩,
   ⟨2147637174,653,7,5⟩,
   ⟨2705672544,654,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c552 : Certified (27*(2*(2706001599*2^670+1)-1)/10) := ⟨join c540.bound
  [⟨3408921702,655,5,5⟩,
   ⟨2147507724,657,7,5⟩,
   ⟨2705664627,658,7,5⟩,
   ⟨3408922227,659,5,5⟩,
   ⟨2147502744,661,7,5⟩,
   ⟨2705812449,662,5,5⟩,
   ⟨3408919095,663,19,7⟩,
   ⟨2147559243,665,5,5⟩,
   ⟨2705708895,666,13,7⟩,
   ⟨3408937170,667,7,13⟩,
   ⟨2147566449,669,13,5⟩,
   ⟨2706001599,670,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c564 : Certified (27*(2*(2705700285*2^686+1)-1)/10) := ⟨join c552.bound
  [⟨3408935616,671,11,5⟩,
   ⟨2147571504,673,7,5⟩,
   ⟨2705675115,674,7,17⟩,
   ⟨3408979677,675,5,5⟩,
   ⟨2147832885,677,13,7⟩,
   ⟨2705799327,678,31,5⟩,
   ⟨3408942891,679,11,5⟩,
   ⟨2147681163,681,5,5⟩,
   ⟨2705756295,682,29,7⟩,
   ⟨3409052325,683,11,11⟩,
   ⟨2147627889,685,7,5⟩,
   ⟨2705700285,686,7,17⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c576 : Certified (27*(2*(2705720430*2^702+1)-1)/10) := ⟨join c564.bound
  [⟨3409126305,687,7,11⟩,
   ⟨2147600679,689,13,5⟩,
   ⟨2705665845,690,13,7⟩,
   ⟨3408980106,691,17,5⟩,
   ⟨2147487570,693,7,11⟩,
   ⟨2705671515,694,7,7⟩,
   ⟨3409251255,695,7,7⟩,
   ⟨2147621940,697,7,11⟩,
   ⟨2705738505,698,7,17⟩,
   ⟨3409423011,699,13,5⟩,
   ⟨2147514054,701,17,5⟩,
   ⟨2705720430,702,23,13⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c588 : Certified (27*(2*(2705692059*2^718+1)-1)/10) := ⟨join c576.bound
  [⟨3409032360,703,7,11⟩,
   ⟨2147624745,705,11,11⟩,
   ⟨2706349029,706,5,5⟩,
   ⟨3408964575,707,17,7⟩,
   ⟨2147497695,709,11,13⟩,
   ⟨2705691474,710,5,5⟩,
   ⟨3408985020,711,13,13⟩,
   ⟨2147527389,713,11,5⟩,
   ⟨2705932650,714,17,7⟩,
   ⟨3408938817,715,5,5⟩,
   ⟨2147538453,717,5,5⟩,
   ⟨2705692059,718,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c600 : Certified (27*(2*(2705744022*2^734+1)-1)/10) := ⟨join c588.bound
  [⟨3408958722,719,5,5⟩,
   ⟨2147507529,721,7,5⟩,
   ⟨2705663247,722,13,5⟩,
   ⟨3408944847,723,5,5⟩,
   ⟨2147547654,725,11,5⟩,
   ⟨2705788824,726,5,5⟩,
   ⟨3409069560,727,7,7⟩,
   ⟨2147666319,729,11,5⟩,
   ⟨2705668482,730,7,5⟩,
   ⟨3409009527,731,5,5⟩,
   ⟨2147565144,733,13,5⟩,
   ⟨2705744022,734,17,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c612 : Certified (27*(2*(2705753079*2^750+1)-1)/10) := ⟨join c600.bound
  [⟨3408918501,735,7,5⟩,
   ⟨2147570118,737,5,5⟩,
   ⟨2705659962,738,7,5⟩,
   ⟨3408994341,739,19,5⟩,
   ⟨2147645124,741,7,5⟩,
   ⟨2705678604,742,5,5⟩,
   ⟨3408972675,743,7,11⟩,
   ⟨2147818875,745,7,31⟩,
   ⟨2705726727,746,7,5⟩,
   ⟨3409159962,747,5,5⟩,
   ⟨2147521854,749,17,5⟩,
   ⟨2705753079,750,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c624 : Certified (27*(2*(2706064209*2^766+1)-1)/10) := ⟨join c612.bound
  [⟨3408978972,751,5,5⟩,
   ⟨2147510190,753,17,11⟩,
   ⟨2705913162,754,7,5⟩,
   ⟨3408932667,755,5,5⟩,
   ⟨2147656260,757,7,7⟩,
   ⟨2705814330,758,13,7⟩,
   ⟨3409056081,759,7,5⟩,
   ⟨2147494743,761,5,5⟩,
   ⟨2705783382,762,11,5⟩,
   ⟨3409157322,763,5,5⟩,
   ⟨2147633994,765,7,5⟩,
   ⟨2706064209,766,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c636 : Certified (27*(2*(2705863959*2^782+1)-1)/10) := ⟨join c624.bound
  [⟨3408929226,767,7,5⟩,
   ⟨2147516925,769,7,7⟩,
   ⟨2705663622,770,7,5⟩,
   ⟨3408973902,771,5,5⟩,
   ⟨2147713299,773,7,5⟩,
   ⟨2705691102,774,7,5⟩,
   ⟨3408922206,775,23,5⟩,
   ⟨2147636283,777,5,5⟩,
   ⟨2706140679,778,5,5⟩,
   ⟨3409189137,779,5,5⟩,
   ⟨2147512479,781,19,5⟩,
   ⟨2705863959,782,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c648 : Certified (27*(2*(2705694705*2^798+1)-1)/10) := ⟨join c636.bound
  [⟨3409174671,783,17,5⟩,
   ⟨2147592960,785,13,7⟩,
   ⟨2705741127,786,7,5⟩,
   ⟨3408961767,787,5,5⟩,
   ⟨2147667075,789,13,7⟩,
   ⟨2705948622,790,7,5⟩,
   ⟨3408940242,791,5,5⟩,
   ⟨2147567394,793,11,5⟩,
   ⟨2705691552,794,7,5⟩,
   ⟨3409051335,795,7,11⟩,
   ⟨2147617830,797,7,11⟩,
   ⟨2705694705,798,13,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c660 : Certified (27*(2*(2705691879*2^814+1)-1)/10) := ⟨join c648.bound
  [⟨3409054146,799,7,5⟩,
   ⟨2147501475,801,11,13⟩,
   ⟨2705669805,802,7,13⟩,
   ⟨3409056417,803,5,5⟩,
   ⟨2147569530,805,7,7⟩,
   ⟨2705978970,806,11,7⟩,
   ⟨3408953352,807,5,5⟩,
   ⟨2147492949,809,17,5⟩,
   ⟨2705745144,810,5,5⟩,
   ⟨3408929280,811,7,7⟩,
   ⟨2147833878,813,5,5⟩,
   ⟨2705691879,814,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c672 : Certified (27*(2*(2705866467*2^830+1)-1)/10) := ⟨join c660.bound
  [⟨3408938712,815,5,5⟩,
   ⟨2147789820,817,7,7⟩,
   ⟨2705733669,818,5,5⟩,
   ⟨3409228092,819,5,5⟩,
   ⟨2147487594,821,11,5⟩,
   ⟨2705704842,822,11,5⟩,
   ⟨3409042071,823,7,5⟩,
   ⟨2147627925,825,7,7⟩,
   ⟨2705833134,826,5,5⟩,
   ⟨3408943665,827,7,11⟩,
   ⟨2147944068,829,5,5⟩,
   ⟨2705866467,830,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c684 : Certified (27*(2*(2705746719*2^846+1)-1)/10) := ⟨join c672.bound
  [⟨3409088937,831,5,5⟩,
   ⟨2147602788,833,5,5⟩,
   ⟨2705839305,834,11,7⟩,
   ⟨3409043085,835,13,11⟩,
   ⟨2147536434,837,13,5⟩,
   ⟨2705721270,838,19,11⟩,
   ⟨3408996690,839,7,19⟩,
   ⟨2147557218,841,5,5⟩,
   ⟨2705678679,842,5,5⟩,
   ⟨3409067967,843,5,5⟩,
   ⟨2147522154,845,7,5⟩,
   ⟨2705746719,846,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c696 : Certified (27*(2*(2705689197*2^862+1)-1)/10) := ⟨join c684.bound
  [⟨3409142010,847,7,7⟩,
   ⟨2147666694,849,7,5⟩,
   ⟨2705696235,850,17,7⟩,
   ⟨3408936342,851,5,5⟩,
   ⟨2147595108,853,5,5⟩,
   ⟨2705708772,854,7,5⟩,
   ⟨3409233630,855,7,13⟩,
   ⟨2147509260,857,7,11⟩,
   ⟨2705730279,858,5,5⟩,
   ⟨3408958041,859,7,5⟩,
   ⟨2147505435,861,7,17⟩,
   ⟨2705689197,862,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c708 : Certified (27*(2*(2705807409*2^878+1)-1)/10) := ⟨join c696.bound
  [⟨3408954480,863,7,11⟩,
   ⟨2147526768,865,5,5⟩,
   ⟨2705722224,866,5,5⟩,
   ⟨3409207872,867,5,5⟩,
   ⟨2147512143,869,5,5⟩,
   ⟨2705753400,870,11,11⟩,
   ⟨3409014225,871,7,7⟩,
   ⟨2148156039,873,11,5⟩,
   ⟨2705906142,874,7,5⟩,
   ⟨3409299225,875,7,11⟩,
   ⟨2147601534,877,7,5⟩,
   ⟨2705807409,878,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c720 : Certified (27*(2*(2705665824*2^894+1)-1)/10) := ⟨join c708.bound
  [⟨3409147821,879,7,5⟩,
   ⟨2147544315,881,17,11⟩,
   ⟨2705801709,882,5,5⟩,
   ⟨3408947661,883,11,5⟩,
   ⟨2147550948,885,5,5⟩,
   ⟨2706160002,886,17,5⟩,
   ⟨3409012275,887,7,7⟩,
   ⟨2147576214,889,11,5⟩,
   ⟨2705944014,890,5,5⟩,
   ⟨3409038516,891,7,5⟩,
   ⟨2147574240,893,11,11⟩,
   ⟨2705665824,894,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c732 : Certified (27*(2*(2705729835*2^910+1)-1)/10) := ⟨join c720.bound
  [⟨3408995037,895,5,5⟩,
   ⟨2147577663,897,5,5⟩,
   ⟨2705758542,898,11,5⟩,
   ⟨3409020387,899,5,5⟩,
   ⟨2147541858,901,5,5⟩,
   ⟨2705780967,902,7,5⟩,
   ⟨3409009125,903,7,13⟩,
   ⟨2147852430,905,7,13⟩,
   ⟨2705771919,906,5,5⟩,
   ⟨3409134261,907,7,5⟩,
   ⟨2147883138,909,5,5⟩,
   ⟨2705729835,910,11,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c744 : Certified (27*(2*(2705774892*2^926+1)-1)/10) := ⟨join c732.bound
  [⟨3409506165,911,11,7⟩,
   ⟨2147493720,913,7,7⟩,
   ⟨2705918427,914,19,5⟩,
   ⟨3408965736,915,13,5⟩,
   ⟨2147508045,917,7,7⟩,
   ⟨2706067977,918,7,5⟩,
   ⟨3409161837,919,5,5⟩,
   ⟨2147571018,921,5,5⟩,
   ⟨2705799537,922,17,5⟩,
   ⟨3409175511,923,11,5⟩,
   ⟨2147746953,925,5,5⟩,
   ⟨2705774892,926,17,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c756 : Certified (27*(2*(2706022740*2^942+1)-1)/10) := ⟨join c744.bound
  [⟨3409022997,927,5,5⟩,
   ⟨2147607885,929,7,11⟩,
   ⟨2705897124,930,5,5⟩,
   ⟨3408933606,931,7,5⟩,
   ⟨2147689728,933,5,5⟩,
   ⟨2705795334,934,5,5⟩,
   ⟨3409294161,935,19,5⟩,
   ⟨2147548803,937,5,5⟩,
   ⟨2705997165,938,7,7⟩,
   ⟨3408966066,939,7,5⟩,
   ⟨2147612958,941,5,5⟩,
   ⟨2706022740,942,11,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c768 : Certified (27*(2*(2705660160*2^958+1)-1)/10) := ⟨join c756.bound
  [⟨3409405875,943,7,7⟩,
   ⟨2147566425,945,7,13⟩,
   ⟨2706237732,946,7,5⟩,
   ⟨3409106295,947,11,13⟩,
   ⟨2147621988,949,5,5⟩,
   ⟨2705783325,950,13,11⟩,
   ⟨3408945447,951,5,5⟩,
   ⟨2147608779,953,7,5⟩,
   ⟨2705667462,954,17,5⟩,
   ⟨3409050357,955,5,5⟩,
   ⟨2147578419,957,11,5⟩,
   ⟨2705660160,958,19,13⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c780 : Certified (27*(2*(2705762364*2^974+1)-1)/10) := ⟨join c768.bound
  [⟨3408986661,959,7,5⟩,
   ⟨2147535909,961,7,5⟩,
   ⟨2705699322,962,7,5⟩,
   ⟨3408954900,963,17,7⟩,
   ⟨2147484084,965,7,5⟩,
   ⟨2705975535,966,7,13⟩,
   ⟨3409011846,967,7,5⟩,
   ⟨2147820360,969,17,29⟩,
   ⟨2705911695,970,23,7⟩,
   ⟨3408982437,971,5,5⟩,
   ⟨2147507790,973,7,7⟩,
   ⟨2705762364,974,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c792 : Certified (27*(2*(2705716017*2^990+1)-1)/10) := ⟨join c780.bound
  [⟨3408939630,975,7,11⟩,
   ⟨2147768940,977,13,7⟩,
   ⟨2705732334,978,5,5⟩,
   ⟨3409684362,979,5,5⟩,
   ⟨2147678478,981,5,5⟩,
   ⟨2705838717,982,7,5⟩,
   ⟨3408978426,983,11,5⟩,
   ⟨2147645214,985,7,5⟩,
   ⟨2705900997,986,11,5⟩,
   ⟨3409803780,987,7,11⟩,
   ⟨2147870970,989,11,17⟩,
   ⟨2705716017,990,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c804 : Certified (27*(2*(2705742120*2^1006+1)-1)/10) := ⟨join c792.bound
  [⟨3409086696,991,7,5⟩,
   ⟨2147494158,993,5,5⟩,
   ⟨2705854029,994,5,5⟩,
   ⟨3408919770,995,7,7⟩,
   ⟨2147906763,997,5,5⟩,
   ⟨2706245172,998,7,5⟩,
   ⟨3408997740,999,13,7⟩,
   ⟨2147506890,1001,7,7⟩,
   ⟨2706107622,1002,23,5⟩,
   ⟨3408953325,1003,7,7⟩,
   ⟨2147607795,1005,7,11⟩,
   ⟨2705742120,1006,13,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c816 : Certified (27*(2*(2706354042*2^1022+1)-1)/10) := ⟨join c804.bound
  [⟨3409256466,1007,29,5⟩,
   ⟨2147506218,1009,5,5⟩,
   ⟨2705836389,1010,5,5⟩,
   ⟨3409020561,1011,7,5⟩,
   ⟨2147518824,1013,7,5⟩,
   ⟨2705775699,1014,5,5⟩,
   ⟨3409623492,1015,5,5⟩,
   ⟨2147535285,1017,19,23⟩,
   ⟨2706029865,1018,19,19⟩,
   ⟨3409150767,1019,5,5⟩,
   ⟨2147511465,1021,7,7⟩,
   ⟨2706354042,1022,11,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c828 : Certified (27*(2*(2705801145*2^1038+1)-1)/10) := ⟨join c816.bound
  [⟨3409014621,1023,7,5⟩,
   ⟨2147870670,1025,7,17⟩,
   ⟨2705893257,1026,7,5⟩,
   ⟨3408995787,1027,5,5⟩,
   ⟨2147679039,1029,7,5⟩,
   ⟨2705999199,1030,5,5⟩,
   ⟨3408927246,1031,7,5⟩,
   ⟨2147548008,1033,5,5⟩,
   ⟨2705724630,1034,11,11⟩,
   ⟨3409212051,1035,13,5⟩,
   ⟨2147644338,1037,5,5⟩,
   ⟨2705801145,1038,7,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c840 : Certified (27*(2*(2705813604*2^1054+1)-1)/10) := ⟨join c828.bound
  [⟨3408942741,1039,7,5⟩,
   ⟨2147499663,1041,5,5⟩,
   ⟨2705960880,1042,11,11⟩,
   ⟨3409363512,1043,5,5⟩,
   ⟨2147599035,1045,7,7⟩,
   ⟨2705987385,1046,7,17⟩,
   ⟨3408946542,1047,5,5⟩,
   ⟨2147499435,1049,7,7⟩,
   ⟨2705690325,1050,7,7⟩,
   ⟨3410202720,1051,7,7⟩,
   ⟨2147639163,1053,5,5⟩,
   ⟨2705813604,1054,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c852 : Certified (27*(2*(2705734887*2^1070+1)-1)/10) := ⟨join c840.bound
  [⟨3408988557,1055,5,5⟩,
   ⟨2147520138,1057,5,5⟩,
   ⟨2705726829,1058,5,5⟩,
   ⟨3408964881,1059,11,5⟩,
   ⟨2147485599,1061,11,5⟩,
   ⟨2705766702,1062,7,5⟩,
   ⟨3409231956,1063,11,5⟩,
   ⟨2147776113,1065,5,5⟩,
   ⟨2706332727,1066,13,5⟩,
   ⟨3409203696,1067,7,5⟩,
   ⟨2147723475,1069,7,11⟩,
   ⟨2705734887,1070,11,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c864 : Certified (27*(2*(2705998797*2^1086+1)-1)/10) := ⟨join c852.bound
  [⟨3408981486,1071,11,5⟩,
   ⟨2147552043,1073,5,5⟩,
   ⟨2705752770,1074,13,11⟩,
   ⟨3409137642,1075,5,5⟩,
   ⟨2147817639,1077,7,5⟩,
   ⟨2705731170,1078,7,11⟩,
   ⟨3408979380,1079,13,7⟩,
   ⟨2148537819,1081,7,5⟩,
   ⟨2706431232,1082,7,5⟩,
   ⟨3408988692,1083,5,5⟩,
   ⟨2147593260,1085,7,13⟩,
   ⟨2705998797,1086,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c876 : Certified (27*(2*(2705890020*2^1102+1)-1)/10) := ⟨join c864.bound
  [⟨3408982542,1087,5,5⟩,
   ⟨2147863128,1089,5,5⟩,
   ⟨2706072804,1090,5,5⟩,
   ⟨3409082835,1091,7,7⟩,
   ⟨2147533320,1093,7,11⟩,
   ⟨2705849262,1094,7,5⟩,
   ⟨3409470765,1095,13,7⟩,
   ⟨2147523408,1097,5,5⟩,
   ⟨2705738040,1098,7,23⟩,
   ⟨3408952845,1099,11,7⟩,
   ⟨2147501640,1101,7,13⟩,
   ⟨2705890020,1102,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c888 : Certified (27*(2*(2705686929*2^1118+1)-1)/10) := ⟨join c876.bound
  [⟨3409090617,1103,5,5⟩,
   ⟨2148440340,1105,11,7⟩,
   ⟨2705747769,1106,5,5⟩,
   ⟨3408995037,1107,5,5⟩,
   ⟨2148189885,1109,17,7⟩,
   ⟨2705806629,1110,5,5⟩,
   ⟨3408996285,1111,7,17⟩,
   ⟨2148203649,1113,7,5⟩,
   ⟨2705685429,1114,5,5⟩,
   ⟨3410048727,1115,5,5⟩,
   ⟨2147685843,1117,5,5⟩,
   ⟨2705686929,1118,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c900 : Certified (27*(2*(2705727684*2^1134+1)-1)/10) := ⟨join c888.bound
  [⟨3409438797,1119,5,5⟩,
   ⟨2148050193,1121,5,5⟩,
   ⟨2705741199,1122,5,5⟩,
   ⟨3409326195,1123,7,13⟩,
   ⟨2147591730,1125,7,13⟩,
   ⟨2706007875,1126,23,7⟩,
   ⟨3409367742,1127,5,5⟩,
   ⟨2147564700,1129,7,7⟩,
   ⟨2706982989,1130,5,5⟩,
   ⟨3408941925,1131,7,11⟩,
   ⟨2147602215,1133,7,17⟩,
   ⟨2705727684,1134,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c912 : Certified (27*(2*(2705812860*2^1150+1)-1)/10) := ⟨join c900.bound
  [⟨3408991002,1135,5,5⟩,
   ⟨2147529840,1137,13,7⟩,
   ⟨2705743854,1138,5,5⟩,
   ⟨3409041846,1139,11,5⟩,
   ⟨2147757123,1141,5,5⟩,
   ⟨2705713020,1142,7,19⟩,
   ⟨3408937071,1143,13,5⟩,
   ⟨2148682104,1145,31,5⟩,
   ⟨2705919930,1146,13,23⟩,
   ⟨3408975366,1147,7,5⟩,
   ⟨2148264549,1149,7,5⟩,
   ⟨2705812860,1150,7,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c924 : Certified (27*(2*(2706315294*2^1166+1)-1)/10) := ⟨join c912.bound
  [⟨3408985905,1151,7,17⟩,
   ⟨2147954964,1153,7,5⟩,
   ⟨2706500175,1154,7,11⟩,
   ⟨3409121907,1155,5,5⟩,
   ⟨2147488065,1157,11,7⟩,
   ⟨2706197487,1158,11,5⟩,
   ⟨3409173915,1159,13,13⟩,
   ⟨2147704020,1161,29,13⟩,
   ⟨2705991444,1162,5,5⟩,
   ⟨3409025211,1163,7,5⟩,
   ⟨2147900523,1165,5,5⟩,
   ⟨2706315294,1166,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c936 : Certified (27*(2*(2705698485*2^1182+1)-1)/10) := ⟨join c924.bound
  [⟨3409266456,1167,13,5⟩,
   ⟨2147525934,1169,7,5⟩,
   ⟨2705832852,1170,7,5⟩,
   ⟨3409302441,1171,7,5⟩,
   ⟨2147547858,1173,5,5⟩,
   ⟨2706100845,1174,11,23⟩,
   ⟨3409263411,1175,7,5⟩,
   ⟨2147485740,1177,7,7⟩,
   ⟨2706513975,1178,7,7⟩,
   ⟨3409040811,1179,13,5⟩,
   ⟨2147663379,1181,7,5⟩,
   ⟨2705698485,1182,13,23⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c948 : Certified (27*(2*(2705859249*2^1198+1)-1)/10) := ⟨join c936.bound
  [⟨3409287672,1183,5,5⟩,
   ⟨2147750403,1185,5,5⟩,
   ⟨2706052497,1186,7,5⟩,
   ⟨3409461906,1187,7,5⟩,
   ⟨2147817723,1189,5,5⟩,
   ⟨2705853129,1190,5,5⟩,
   ⟨3409076916,1191,11,5⟩,
   ⟨2147563539,1193,29,5⟩,
   ⟨2706062700,1194,7,13⟩,
   ⟨3409093701,1195,7,5⟩,
   ⟨2147784438,1197,5,5⟩,
   ⟨2705859249,1198,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c960 : Certified (27*(2*(2706042795*2^1214+1)-1)/10) := ⟨join c948.bound
  [⟨3409653522,1199,5,5⟩,
   ⟨2147556789,1201,19,5⟩,
   ⟨2705704557,1202,7,5⟩,
   ⟨3408943437,1203,5,5⟩,
   ⟨2147572683,1205,5,5⟩,
   ⟨2705722170,1206,7,11⟩,
   ⟨3409364736,1207,7,5⟩,
   ⟨2147494158,1209,5,5⟩,
   ⟨2705735517,1210,7,5⟩,
   ⟨3409008087,1211,5,5⟩,
   ⟨2148139365,1213,7,7⟩,
   ⟨2706042795,1214,7,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c972 : Certified (27*(2*(2705725017*2^1230+1)-1)/10) := ⟨join c960.bound
  [⟨3409035996,1215,7,5⟩,
   ⟨2148170829,1217,13,5⟩,
   ⟨2706100467,1218,11,5⟩,
   ⟨3409075356,1219,7,5⟩,
   ⟨2147502669,1221,7,5⟩,
   ⟨2706044112,1222,7,5⟩,
   ⟨3409032777,1223,5,5⟩,
   ⟨2148415185,1225,11,17⟩,
   ⟨2705843379,1226,5,5⟩,
   ⟨3409058595,1227,7,23⟩,
   ⟨2147534463,1229,5,5⟩,
   ⟨2705725017,1230,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c984 : Certified (27*(2*(2705780232*2^1246+1)-1)/10) := ⟨join c972.bound
  [⟨3408956937,1231,5,5⟩,
   ⟨2147952774,1233,7,5⟩,
   ⟨2705952165,1234,11,11⟩,
   ⟨3408985281,1235,17,5⟩,
   ⟨2147538549,1237,7,5⟩,
   ⟨2705906634,1238,5,5⟩,
   ⟨3409097472,1239,5,5⟩,
   ⟨2147579925,1241,7,11⟩,
   ⟨2705720295,1242,7,19⟩,
   ⟨3409064667,1243,5,5⟩,
   ⟨2147648634,1245,7,5⟩,
   ⟨2705780232,1246,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c996 : Certified (27*(2*(2705893932*2^1262+1)-1)/10) := ⟨join c984.bound
  [⟨3409123155,1247,7,7⟩,
   ⟨2148253683,1249,5,5⟩,
   ⟨2706111300,1250,7,7⟩,
   ⟨3408997845,1251,23,7⟩,
   ⟨2147521155,1253,7,11⟩,
   ⟨2705664054,1254,5,5⟩,
   ⟨3409950195,1255,7,7⟩,
   ⟨2147818635,1257,7,11⟩,
   ⟨2705668980,1258,11,11⟩,
   ⟨3409942641,1259,13,5⟩,
   ⟨2147862753,1261,5,5⟩,
   ⟨2705893932,1262,11,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1008 : Certified (27*(2*(2706645447*2^1278+1)-1)/10) := ⟨join c996.bound
  [⟨3410260197,1263,5,5⟩,
   ⟨2148025770,1265,17,7⟩,
   ⟨2705950674,1266,5,5⟩,
   ⟨3409139652,1267,5,5⟩,
   ⟨2148047004,1269,7,5⟩,
   ⟨2705839434,1270,5,5⟩,
   ⟨3408972282,1271,5,5⟩,
   ⟨2147541900,1273,11,11⟩,
   ⟨2706156174,1274,5,5⟩,
   ⟨3409003812,1275,5,5⟩,
   ⟨2147841573,1277,5,5⟩,
   ⟨2706645447,1278,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1020 : Certified (27*(2*(2706321984*2^1294+1)-1)/10) := ⟨join c1008.bound
  [⟨3408976881,1279,7,5⟩,
   ⟨2147798475,1281,7,13⟩,
   ⟨2705867595,1282,13,7⟩,
   ⟨3409111806,1283,19,5⟩,
   ⟨2147604600,1285,7,7⟩,
   ⟨2705803647,1286,7,5⟩,
   ⟨3409062465,1287,7,11⟩,
   ⟨2147683050,1289,11,7⟩,
   ⟨2706116970,1290,7,13⟩,
   ⟨3408983376,1291,7,5⟩,
   ⟨2147852343,1293,5,5⟩,
   ⟨2706321984,1294,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1032 : Certified (27*(2*(2706281697*2^1310+1)-1)/10) := ⟨join c1020.bound
  [⟨3409275396,1295,11,5⟩,
   ⟨2147660355,1297,7,7⟩,
   ⟨2706025605,1298,7,17⟩,
   ⟨3409213857,1299,5,5⟩,
   ⟨2147550450,1301,7,13⟩,
   ⟨2706208800,1302,13,7⟩,
   ⟨3409245156,1303,7,5⟩,
   ⟨2147614590,1305,7,7⟩,
   ⟨2705671737,1306,7,5⟩,
   ⟨3409082022,1307,5,5⟩,
   ⟨2147713674,1309,7,5⟩,
   ⟨2706281697,1310,11,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1044 : Certified (27*(2*(2705695797*2^1326+1)-1)/10) := ⟨join c1032.bound
  [⟨3409270680,1311,7,13⟩,
   ⟨2147820084,1313,7,5⟩,
   ⟨2706003780,1314,7,17⟩,
   ⟨3409003200,1315,7,7⟩,
   ⟨2147738544,1317,11,5⟩,
   ⟨2705733480,1318,7,11⟩,
   ⟨3409864305,1319,7,11⟩,
   ⟨2148228984,1321,7,5⟩,
   ⟨2705662257,1322,7,5⟩,
   ⟨3408943281,1323,7,5⟩,
   ⟨2147696769,1325,7,5⟩,
   ⟨2705695797,1326,11,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1056 : Certified (27*(2*(2705697162*2^1342+1)-1)/10) := ⟨join c1044.bound
  [⟨3409860966,1327,7,5⟩,
   ⟨2147755548,1329,5,5⟩,
   ⟨2705916957,1330,7,5⟩,
   ⟨3409295682,1331,5,5⟩,
   ⟨2147723445,1333,13,11⟩,
   ⟨2705718234,1334,5,5⟩,
   ⟨3408957636,1335,19,5⟩,
   ⟨2147838918,1337,5,5⟩,
   ⟨2706263802,1338,7,5⟩,
   ⟨3409161210,1339,17,17⟩,
   ⟨2147663343,1341,5,5⟩,
   ⟨2705697162,1342,11,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1068 : Certified (27*(2*(2705674155*2^1358+1)-1)/10) := ⟨join c1056.bound
  [⟨3409087500,1343,11,23⟩,
   ⟨2147641719,1345,7,5⟩,
   ⟨2705955612,1346,7,5⟩,
   ⟨3409409376,1347,7,5⟩,
   ⟨2147789310,1349,11,7⟩,
   ⟨2705789604,1350,5,5⟩,
   ⟨3409212750,1351,7,13⟩,
   ⟨2147804478,1353,5,5⟩,
   ⟨2706218640,1354,7,11⟩,
   ⟨3408985785,1355,13,7⟩,
   ⟨2147938410,1357,7,11⟩,
   ⟨2705674155,1358,19,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1080 : Certified (27*(2*(2706432705*2^1374+1)-1)/10) := ⟨join c1068.bound
  [⟨3409157472,1359,5,5⟩,
   ⟨2148176433,1361,5,5⟩,
   ⟨2705866902,1362,7,5⟩,
   ⟨3409112475,1363,7,11⟩,
   ⟨2147634339,1365,7,5⟩,
   ⟨2705728869,1366,5,5⟩,
   ⟨3408941817,1367,5,5⟩,
   ⟨2147511843,1369,5,5⟩,
   ⟨2705817012,1370,7,5⟩,
   ⟨3408923961,1371,7,5⟩,
   ⟨2147491080,1373,11,11⟩,
   ⟨2706432705,1374,7,19⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1092 : Certified (27*(2*(2705716677*2^1390+1)-1)/10) := ⟨join c1080.bound
  [⟨3408923592,1375,5,5⟩,
   ⟨2147517054,1377,7,5⟩,
   ⟨2706590172,1378,7,5⟩,
   ⟨3409497015,1379,7,11⟩,
   ⟨2147774985,1381,7,11⟩,
   ⟨2705713347,1382,7,5⟩,
   ⟨3409000485,1383,7,7⟩,
   ⟨2147684394,1385,13,5⟩,
   ⟨2706248385,1386,11,7⟩,
   ⟨3408934911,1387,11,5⟩,
   ⟨2147609574,1389,7,5⟩,
   ⟨2705716677,1390,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1104 : Certified (27*(2*(2706430182*2^1406+1)-1)/10) := ⟨join c1092.bound
  [⟨3410014947,1391,5,5⟩,
   ⟨2148263868,1393,5,5⟩,
   ⟨2707167429,1394,5,5⟩,
   ⟨3408985785,1395,7,7⟩,
   ⟨2147607504,1397,13,5⟩,
   ⟨2705799000,1398,7,7⟩,
   ⟨3409060095,1399,11,11⟩,
   ⟨2148528663,1401,5,5⟩,
   ⟨2706070269,1402,5,5⟩,
   ⟨3410418756,1403,7,5⟩,
   ⟨2147679669,1405,7,5⟩,
   ⟨2706430182,1406,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1116 : Certified (27*(2*(2705802339*2^1422+1)-1)/10) := ⟨join c1104.bound
  [⟨3409140957,1407,5,5⟩,
   ⟨2147541903,1409,5,5⟩,
   ⟨2706426312,1410,7,5⟩,
   ⟨3408924105,1411,7,11⟩,
   ⟨2147588268,1413,5,5⟩,
   ⟨2706147537,1414,7,5⟩,
   ⟨3409202052,1415,5,5⟩,
   ⟨2147566224,1417,7,5⟩,
   ⟨2706376095,1418,7,13⟩,
   ⟨3408970752,1419,5,5⟩,
   ⟨2147889075,1421,7,13⟩,
   ⟨2705802339,1422,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1128 : Certified (27*(2*(2706578295*2^1438+1)-1)/10) := ⟨join c1116.bound
  [⟨3409109592,1423,5,5⟩,
   ⟨2147669238,1425,5,5⟩,
   ⟨2705993844,1426,5,5⟩,
   ⟨3409427340,1427,7,7⟩,
   ⟨2147818350,1429,7,11⟩,
   ⟨2705982720,1430,11,13⟩,
   ⟨3409414152,1431,5,5⟩,
   ⟨2148235173,1433,5,5⟩,
   ⟨2705799399,1434,5,5⟩,
   ⟨3409078026,1435,11,5⟩,
   ⟨2147676708,1437,5,5⟩,
   ⟨2706578295,1438,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1140 : Certified (27*(2*(2706192045*2^1454+1)-1)/10) := ⟨join c1128.bound
  [⟨3408925095,1439,17,7⟩,
   ⟨2147762238,1441,5,5⟩,
   ⟨2706963750,1442,7,11⟩,
   ⟨3410283702,1443,5,5⟩,
   ⟨2147671275,1445,7,11⟩,
   ⟨2705743797,1446,13,5⟩,
   ⟨3409332315,1447,11,7⟩,
   ⟨2147826000,1449,7,11⟩,
   ⟨2705926665,1450,7,7⟩,
   ⟨3409878816,1451,7,5⟩,
   ⟨2148946830,1453,7,11⟩,
   ⟨2706192045,1454,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1152 : Certified (27*(2*(2705750709*2^1470+1)-1)/10) := ⟨join c1140.bound
  [⟨3409042371,1455,13,5⟩,
   ⟨2148816924,1457,11,5⟩,
   ⟨2705774304,1458,5,5⟩,
   ⟨3409143600,1459,7,11⟩,
   ⟨2147750574,1461,7,5⟩,
   ⟨2705686572,1462,7,5⟩,
   ⟨3408918417,1463,5,5⟩,
   ⟨2147498004,1465,7,5⟩,
   ⟨2706115920,1466,7,7⟩,
   ⟨3409178700,1467,7,11⟩,
   ⟨2147501325,1469,7,7⟩,
   ⟨2705750709,1470,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1164 : Certified (27*(2*(2706164307*2^1486+1)-1)/10) := ⟨join c1152.bound
  [⟨3409081587,1471,5,5⟩,
   ⟨2147809224,1473,13,5⟩,
   ⟨2705796540,1474,7,19⟩,
   ⟨3408969651,1475,7,5⟩,
   ⟨2148030315,1477,13,7⟩,
   ⟨2705703252,1478,13,5⟩,
   ⟨3409771416,1479,7,5⟩,
   ⟨2148094944,1481,11,5⟩,
   ⟨2706008484,1482,5,5⟩,
   ⟨3408947817,1483,5,5⟩,
   ⟨2147734944,1485,7,5⟩,
   ⟨2706164307,1486,13,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1176 : Certified (27*(2*(2706312834*2^1502+1)-1)/10) := ⟨join c1164.bound
  [⟨3409027965,1487,19,11⟩,
   ⟨2148092988,1489,5,5⟩,
   ⟨2705900484,1490,5,5⟩,
   ⟨3410553732,1491,5,5⟩,
   ⟨2147554833,1493,5,5⟩,
   ⟨2706142794,1494,5,5⟩,
   ⟨3409012317,1495,5,5⟩,
   ⟨2148209109,1497,7,5⟩,
   ⟨2705794434,1498,5,5⟩,
   ⟨3409075257,1499,5,5⟩,
   ⟨2148010239,1501,19,5⟩,
   ⟨2706312834,1502,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1188 : Certified (27*(2*(2706259344*2^1518+1)-1)/10) := ⟨join c1176.bound
  [⟨3410005221,1503,11,5⟩,
   ⟨2148503955,1505,7,17⟩,
   ⟨2705718519,1506,5,5⟩,
   ⟨3409519371,1507,7,5⟩,
   ⟨2147641689,1509,7,5⟩,
   ⟨2706519570,1510,7,13⟩,
   ⟨3409030725,1511,19,7⟩,
   ⟨2147801124,1513,11,5⟩,
   ⟨2705824557,1514,17,5⟩,
   ⟨3409001562,1515,5,5⟩,
   ⟨2147761515,1517,7,7⟩,
   ⟨2706259344,1518,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1200 : Certified (27*(2*(2706618525*2^1534+1)-1)/10) := ⟨join c1188.bound
  [⟨3409506996,1519,17,5⟩,
   ⟨2147505444,1521,13,5⟩,
   ⟨2705721405,1522,7,11⟩,
   ⟨3409102662,1523,5,5⟩,
   ⟨2148462843,1525,5,5⟩,
   ⟨2706398739,1526,5,5⟩,
   ⟨3410330910,1527,11,13⟩,
   ⟨2147630535,1529,7,11⟩,
   ⟨2705780190,1530,13,7⟩,
   ⟨3408994527,1531,5,5⟩,
   ⟨2147822334,1533,11,5⟩,
   ⟨2706618525,1534,7,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1212 : Certified (27*(2*(2705964957*2^1550+1)-1)/10) := ⟨join c1200.bound
  [⟨3409249701,1535,7,5⟩,
   ⟨2147660733,1537,5,5⟩,
   ⟨2706751665,1538,11,7⟩,
   ⟨3410181150,1539,7,13⟩,
   ⟨2147766993,1541,5,5⟩,
   ⟨2705761587,1542,7,5⟩,
   ⟨3409042755,1543,7,11⟩,
   ⟨2148351003,1545,5,5⟩,
   ⟨2706217332,1546,11,5⟩,
   ⟨3409100151,1547,11,5⟩,
   ⟨2148486738,1549,5,5⟩,
   ⟨2705964957,1550,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1224 : Certified (27*(2*(2705797395*2^1566+1)-1)/10) := ⟨join c1212.bound
  [⟨3409103880,1551,11,17⟩,
   ⟨2147497584,1553,7,5⟩,
   ⟨2706360672,1554,11,5⟩,
   ⟨3408933576,1555,7,5⟩,
   ⟨2147567454,1557,7,5⟩,
   ⟨2706160815,1558,7,7⟩,
   ⟨3410150571,1559,11,5⟩,
   ⟨2148056898,1561,5,5⟩,
   ⟨2706684537,1562,7,5⟩,
   ⟨3408920790,1563,7,7⟩,
   ⟨2148236535,1565,7,7⟩,
   ⟨2705797395,1566,29,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1236 : Certified (27*(2*(2706945147*2^1582+1)-1)/10) := ⟨join c1224.bound
  [⟨3409077837,1567,5,5⟩,
   ⟨2147500479,1569,7,5⟩,
   ⟨2706342240,1570,13,11⟩,
   ⟨3409732476,1571,7,5⟩,
   ⟨2148625935,1573,7,7⟩,
   ⟨2705838969,1574,5,5⟩,
   ⟨3408943020,1575,11,13⟩,
   ⟨2148010935,1577,11,11⟩,
   ⟨2705720040,1578,7,7⟩,
   ⟨3408993210,1579,11,11⟩,
   ⟨2147600124,1581,7,5⟩,
   ⟨2706945147,1582,11,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1248 : Certified (27*(2*(2706991512*2^1598+1)-1)/10) := ⟨join c1236.bound
  [⟨3409373352,1583,5,5⟩,
   ⟨2147674410,1585,11,11⟩,
   ⟨2705730885,1586,7,7⟩,
   ⟨3409240086,1587,13,5⟩,
   ⟨2147619999,1589,13,5⟩,
   ⟨2705925660,1590,7,11⟩,
   ⟨3409031430,1591,17,13⟩,
   ⟨2148526809,1593,7,5⟩,
   ⟨2705733489,1594,5,5⟩,
   ⟨3409024116,1595,7,5⟩,
   ⟨2148474300,1597,17,13⟩,
   ⟨2706991512,1598,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1260 : Certified (27*(2*(2705778657*2^1614+1)-1)/10) := ⟨join c1248.bound
  [⟨3410066385,1599,7,13⟩,
   ⟨2147822070,1601,11,7⟩,
   ⟨2706536862,1602,11,5⟩,
   ⟨3409371120,1603,7,7⟩,
   ⟨2148353085,1605,7,23⟩,
   ⟨2706339054,1606,5,5⟩,
   ⟨3409309296,1607,7,5⟩,
   ⟨2148015540,1609,7,13⟩,
   ⟨2706267774,1610,5,5⟩,
   ⟨3409480515,1611,13,13⟩,
   ⟨2147594523,1613,5,5⟩,
   ⟨2705778657,1614,11,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1272 : Certified (27*(2*(2706084492*2^1630+1)-1)/10) := ⟨join c1260.bound
  [⟨3409030872,1615,5,5⟩,
   ⟨2147569950,1617,13,7⟩,
   ⟨2705749662,1618,17,5⟩,
   ⟨3409885116,1619,7,5⟩,
   ⟨2147714724,1621,7,5⟩,
   ⟨2705910120,1622,7,7⟩,
   ⟨3409225485,1623,17,7⟩,
   ⟨2147497563,1625,5,5⟩,
   ⟨2705924802,1626,13,5⟩,
   ⟨3409219281,1627,7,5⟩,
   ⟨2147963955,1629,7,11⟩,
   ⟨2706084492,1630,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1284 : Certified (27*(2*(2706385830*2^1646+1)-1)/10) := ⟨join c1272.bound
  [⟨3409302750,1631,17,11⟩,
   ⟨2147837244,1633,13,5⟩,
   ⟨2705859339,1634,5,5⟩,
   ⟨3409424946,1635,7,5⟩,
   ⟨2147562153,1637,5,5⟩,
   ⟨2706027030,1638,11,11⟩,
   ⟨3409074342,1639,5,5⟩,
   ⟨2149573983,1641,5,5⟩,
   ⟨2705983755,1642,7,11⟩,
   ⟨3409622952,1643,5,5⟩,
   ⟨2147774640,1645,17,7⟩,
   ⟨2706385830,1646,7,13⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1296 : Certified (27*(2*(2705788629*2^1662+1)-1)/10) := ⟨join c1284.bound
  [⟨3409140792,1647,5,5⟩,
   ⟨2147780085,1649,7,13⟩,
   ⟨2706079905,1650,7,19⟩,
   ⟨3410075580,1651,7,11⟩,
   ⟨2148036888,1653,5,5⟩,
   ⟨2706063429,1654,5,5⟩,
   ⟨3408980292,1655,5,5⟩,
   ⟨2147788104,1657,13,5⟩,
   ⟨2705852769,1658,5,5⟩,
   ⟨3409849521,1659,11,5⟩,
   ⟨2147573358,1661,5,5⟩,
   ⟨2705788629,1662,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1308 : Certified (27*(2*(2706516324*2^1678+1)-1)/10) := ⟨join c1296.bound
  [⟨3408986496,1663,7,5⟩,
   ⟨2148398658,1665,5,5⟩,
   ⟨2705918634,1666,5,5⟩,
   ⟨3411287946,1667,7,5⟩,
   ⟨2148698274,1669,7,5⟩,
   ⟨2705911629,1670,5,5⟩,
   ⟨3408956661,1671,7,5⟩,
   ⟨2147887164,1673,7,5⟩,
   ⟨2707194105,1674,17,23⟩,
   ⟨3409496862,1675,5,5⟩,
   ⟨2148275283,1677,5,5⟩,
   ⟨2706516324,1678,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1320 : Certified (27*(2*(2706210144*2^1694+1)-1)/10) := ⟨join c1308.bound
  [⟨3409676910,1679,7,29⟩,
   ⟨2147716914,1681,13,5⟩,
   ⟨2706327690,1682,7,17⟩,
   ⟨3409246155,1683,11,17⟩,
   ⟨2148101070,1685,7,11⟩,
   ⟨2706512019,1686,5,5⟩,
   ⟨3409776381,1687,13,5⟩,
   ⟨2147778078,1689,5,5⟩,
   ⟨2705902185,1690,19,11⟩,
   ⟨3409235526,1691,7,5⟩,
   ⟨2148833904,1693,11,5⟩,
   ⟨2706210144,1694,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1332 : Certified (27*(2*(2706334260*2^1710+1)-1)/10) := ⟨join c1320.bound
  [⟨3409280022,1695,5,5⟩,
   ⟨2147629599,1697,7,5⟩,
   ⟨2705688504,1698,5,5⟩,
   ⟨3410307972,1699,5,5⟩,
   ⟨2148606453,1701,5,5⟩,
   ⟨2705705370,1702,11,7⟩,
   ⟨3410184960,1703,17,17⟩,
   ⟨2147544645,1705,7,7⟩,
   ⟨2707153149,1706,5,5⟩,
   ⟨3409077231,1707,17,5⟩,
   ⟨2147518353,1709,5,5⟩,
   ⟨2706334260,1710,13,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1344 : Certified (27*(2*(2705825229*2^1726+1)-1)/10) := ⟨join c1332.bound
  [⟨3409665777,1711,5,5⟩,
   ⟨2147579520,1713,7,7⟩,
   ⟨2707098492,1714,11,5⟩,
   ⟨3409202532,1715,5,5⟩,
   ⟨2148961473,1717,5,5⟩,
   ⟨2706818964,1718,5,5⟩,
   ⟨3409206486,1719,19,5⟩,
   ⟨2148056460,1721,7,7⟩,
   ⟨2705932857,1722,7,5⟩,
   ⟨3409135890,1723,7,13⟩,
   ⟨2147933484,1725,7,5⟩,
   ⟨2705825229,1726,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1356 : Certified (27*(2*(2706467907*2^1742+1)-1)/10) := ⟨join c1344.bound
  [⟨3409132482,1727,5,5⟩,
   ⟨2148186399,1729,7,5⟩,
   ⟨2706082992,1730,7,5⟩,
   ⟨3409233837,1731,5,5⟩,
   ⟨2148030333,1733,5,5⟩,
   ⟨2705689275,1734,7,7⟩,
   ⟨3410145087,1735,5,5⟩,
   ⟨2147721588,1737,5,5⟩,
   ⟨2706682740,1738,7,11⟩,
   ⟨3410339661,1739,7,5⟩,
   ⟨2148007875,1741,7,17⟩,
   ⟨2706467907,1742,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1368 : Certified (27*(2*(2705908539*2^1758+1)-1)/10) := ⟨join c1356.bound
  [⟨3410880726,1743,17,5⟩,
   ⟨2147681754,1745,7,5⟩,
   ⟨2705760969,1746,5,5⟩,
   ⟨3408964167,1747,5,5⟩,
   ⟨2147928735,1749,11,7⟩,
   ⟨2707461210,1750,7,11⟩,
   ⟨3408958662,1751,5,5⟩,
   ⟨2147629038,1753,5,5⟩,
   ⟨2707077390,1754,7,11⟩,
   ⟨3409024437,1755,5,5⟩,
   ⟨2147758425,1757,7,13⟩,
   ⟨2705908539,1758,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1380 : Certified (27*(2*(2705975685*2^1774+1)-1)/10) := ⟨join c1368.bound
  [⟨3409077090,1759,7,11⟩,
   ⟨2148167085,1761,11,7⟩,
   ⟨2706923625,1762,11,17⟩,
   ⟨3410331096,1763,7,5⟩,
   ⟨2147614704,1765,11,5⟩,
   ⟨2706285075,1766,7,7⟩,
   ⟨3409324452,1767,5,5⟩,
   ⟨2147658999,1769,7,5⟩,
   ⟨2706748794,1770,5,5⟩,
   ⟨3409521012,1771,5,5⟩,
   ⟨2147675790,1773,11,7⟩,
   ⟨2705975685,1774,23,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1392 : Certified (27*(2*(2706251754*2^1790+1)-1)/10) := ⟨join c1380.bound
  [⟨3409385232,1775,5,5⟩,
   ⟨2148491445,1777,7,13⟩,
   ⟨2705815842,1778,11,5⟩,
   ⟨3409242621,1779,13,5⟩,
   ⟨2148333183,1781,5,5⟩,
   ⟨2706382662,1782,7,5⟩,
   ⟨3409687815,1783,7,19⟩,
   ⟨2147871954,1785,7,5⟩,
   ⟨2706425199,1786,5,5⟩,
   ⟨3409389252,1787,5,5⟩,
   ⟨2147599953,1789,5,5⟩,
   ⟨2706251754,1790,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1404 : Certified (27*(2*(2707739850*2^1806+1)-1)/10) := ⟨join c1392.bound
  [⟨3409697652,1791,5,5⟩,
   ⟨2149425993,1793,5,5⟩,
   ⟨2705811774,1794,5,5⟩,
   ⟨3409855437,1795,5,5⟩,
   ⟨2148143205,1797,7,23⟩,
   ⟨2705874984,1798,5,5⟩,
   ⟨3409562676,1799,11,5⟩,
   ⟨2148039699,1801,7,5⟩,
   ⟨2705762664,1802,5,5⟩,
   ⟨3409196775,1803,7,13⟩,
   ⟨2147713680,1805,11,11⟩,
   ⟨2707739850,1806,7,13⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1416 : Certified (27*(2*(2705879310*2^1822+1)-1)/10) := ⟨join c1404.bound
  [⟨3410332461,1807,11,5⟩,
   ⟨2148126675,1809,7,7⟩,
   ⟨2705778180,1810,11,11⟩,
   ⟨3409834431,1811,7,5⟩,
   ⟨2147808723,1813,5,5⟩,
   ⟨2706973020,1814,7,11⟩,
   ⟨3409311045,1815,17,11⟩,
   ⟨2147660085,1817,7,7⟩,
   ⟨2705816940,1818,11,7⟩,
   ⟨3409914927,1819,5,5⟩,
   ⟨2148269523,1821,5,5⟩,
   ⟨2705879310,1822,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1428 : Certified (27*(2*(2705670717*2^1838+1)-1)/10) := ⟨join c1416.bound
  [⟨3409037835,1823,11,17⟩,
   ⟨2147577369,1825,13,5⟩,
   ⟨2706067767,1826,7,5⟩,
   ⟨3409797855,1827,7,7⟩,
   ⟨2147710743,1829,5,5⟩,
   ⟨2706185115,1830,7,13⟩,
   ⟨3409074342,1831,5,5⟩,
   ⟨2148393780,1833,11,7⟩,
   ⟨2706771699,1834,5,5⟩,
   ⟨3409444056,1835,7,5⟩,
   ⟨2149003725,1837,7,7⟩,
   ⟨2705670717,1838,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1440 : Certified (27*(2*(2705958879*2^1854+1)-1)/10) := ⟨join c1428.bound
  [⟨3408959085,1839,13,13⟩,
   ⟨2147597799,1841,7,5⟩,
   ⟨2706312075,1842,7,11⟩,
   ⟨3410239035,1843,11,13⟩,
   ⟨2149348035,1845,7,7⟩,
   ⟨2706457569,1846,5,5⟩,
   ⟨3409324065,1847,11,11⟩,
   ⟨2147720154,1849,7,5⟩,
   ⟨2706057855,1850,7,7⟩,
   ⟨3409015440,1851,7,13⟩,
   ⟨2147773404,1853,11,5⟩,
   ⟨2705958879,1854,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1452 : Certified (27*(2*(2707555032*2^1870+1)-1)/10) := ⟨join c1440.bound
  [⟨3409668276,1855,19,5⟩,
   ⟨2148152910,1857,17,7⟩,
   ⟨2705812662,1858,11,5⟩,
   ⟨3410538660,1859,7,7⟩,
   ⟨2147520969,1861,7,5⟩,
   ⟨2707124577,1862,7,5⟩,
   ⟨3409773522,1863,5,5⟩,
   ⟨2148341604,1865,7,5⟩,
   ⟨2706213567,1866,11,5⟩,
   ⟨3409119741,1867,7,5⟩,
   ⟨2147692488,1869,5,5⟩,
   ⟨2707555032,1870,11,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1464 : Certified (27*(2*(2707674207*2^1886+1)-1)/10) := ⟨join c1452.bound
  [⟨3408969480,1871,13,11⟩,
   ⟨2148134094,1873,7,5⟩,
   ⟨2705831892,1874,7,5⟩,
   ⟨3410315157,1875,5,5⟩,
   ⟨2147829915,1877,17,17⟩,
   ⟨2706108717,1878,7,5⟩,
   ⟨3409828386,1879,7,5⟩,
   ⟨2149005723,1881,5,5⟩,
   ⟨2707087440,1882,7,7⟩,
   ⟨3410273967,1883,5,5⟩,
   ⟨2147630724,1885,7,5⟩,
   ⟨2707674207,1886,17,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1476 : Certified (27*(2*(2705953560*2^1902+1)-1)/10) := ⟨join c1464.bound
  [⟨3409947297,1887,5,5⟩,
   ⟨2147692389,1889,7,5⟩,
   ⟨2705830860,1890,7,19⟩,
   ⟨3408934230,1891,7,53⟩,
   ⟨2147809428,1893,5,5⟩,
   ⟨2706530910,1894,7,11⟩,
   ⟨3410228595,1895,7,7⟩,
   ⟨2148053985,1897,17,19⟩,
   ⟨2705759862,1898,7,5⟩,
   ⟨3409443441,1899,7,5⟩,
   ⟨2149824183,1901,5,5⟩,
   ⟨2705953560,1902,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1488 : Certified (27*(2*(2706920274*2^1918+1)-1)/10) := ⟨join c1476.bound
  [⟨3410614311,1903,7,5⟩,
   ⟨2147547894,1905,7,5⟩,
   ⟨2707045704,1906,5,5⟩,
   ⟨3410437095,1907,17,7⟩,
   ⟨2147857035,1909,7,11⟩,
   ⟨2706005022,1910,11,5⟩,
   ⟨3410469750,1911,7,7⟩,
   ⟨2148799584,1913,7,5⟩,
   ⟨2706232440,1914,7,7⟩,
   ⟨3409029390,1915,19,7⟩,
   ⟨2147629149,1917,11,5⟩,
   ⟨2706920274,1918,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1500 : Certified (27*(2*(2705825469*2^1934+1)-1)/10) := ⟨join c1488.bound
  [⟨3409407801,1919,13,5⟩,
   ⟨2147492019,1921,7,5⟩,
   ⟨2705900019,1922,5,5⟩,
   ⟨3410406897,1923,5,5⟩,
   ⟨2147670555,1925,19,7⟩,
   ⟨2706396144,1926,5,5⟩,
   ⟨3409114302,1927,5,5⟩,
   ⟨2147718360,1929,7,11⟩,
   ⟨2705671914,1930,5,5⟩,
   ⟨3410377560,1931,17,7⟩,
   ⟨2149331013,1933,5,5⟩,
   ⟨2705825469,1934,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1512 : Certified (27*(2*(2706235950*2^1950+1)-1)/10) := ⟨join c1500.bound
  [⟨3408981237,1935,5,5⟩,
   ⟨2147583285,1937,7,13⟩,
   ⟨2705998635,1938,7,11⟩,
   ⟨3409111071,1939,7,5⟩,
   ⟨2147723988,1941,5,5⟩,
   ⟨2705840379,1942,5,5⟩,
   ⟨3409108005,1943,19,7⟩,
   ⟨2148049695,1945,7,7⟩,
   ⟨2705854620,1946,13,11⟩,
   ⟨3410727105,1947,7,7⟩,
   ⟨2147711394,1949,7,5⟩,
   ⟨2706235950,1950,7,19⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1524 : Certified (27*(2*(2706080187*2^1966+1)-1)/10) := ⟨join c1512.bound
  [⟨3408946272,1951,5,5⟩,
   ⟨2148578763,1953,5,5⟩,
   ⟨2706266670,1954,7,23⟩,
   ⟨3409961310,1955,13,11⟩,
   ⟨2147902833,1957,5,5⟩,
   ⟨2706305262,1958,7,5⟩,
   ⟨3409845321,1959,11,5⟩,
   ⟨2150394129,1961,17,5⟩,
   ⟨2705718660,1962,11,7⟩,
   ⟨3409113630,1963,7,11⟩,
   ⟨2147492580,1965,7,7⟩,
   ⟨2706080187,1966,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1536 : Certified (27*(2*(2705790417*2^1982+1)-1)/10) := ⟨join c1524.bound
  [⟨3408994026,1967,7,5⟩,
   ⟨2147951325,1969,7,17⟩,
   ⟨2706923754,1970,5,5⟩,
   ⟨3408978561,1971,7,5⟩,
   ⟨2148249903,1973,5,5⟩,
   ⟨2706127527,1974,7,5⟩,
   ⟨3409621110,1975,11,11⟩,
   ⟨2147514048,1977,5,5⟩,
   ⟨2706203445,1978,7,7⟩,
   ⟨3410241150,1979,7,13⟩,
   ⟨2147813028,1981,5,5⟩,
   ⟨2705790417,1982,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1548 : Certified (27*(2*(2705769915*2^1998+1)-1)/10) := ⟨join c1536.bound
  [⟨3409789086,1983,7,5⟩,
   ⟨2148168099,1985,13,5⟩,
   ⟨2705730024,1986,5,5⟩,
   ⟨3409908552,1987,5,5⟩,
   ⟨2151402408,1989,5,5⟩,
   ⟨2705845344,1990,5,5⟩,
   ⟨3409914825,1991,11,7⟩,
   ⟨2148386760,1993,7,31⟩,
   ⟨2707253805,1994,7,7⟩,
   ⟨3409012062,1995,5,5⟩,
   ⟨2148113613,1997,5,5⟩,
   ⟨2705769915,1998,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1560 : Certified (27*(2*(2707694340*2^2014+1)-1)/10) := ⟨join c1548.bound
  [⟨3409563966,1999,13,5⟩,
   ⟨2147712984,2001,7,5⟩,
   ⟨2706261039,2002,5,5⟩,
   ⟨3408932262,2003,5,5⟩,
   ⟨2148270453,2005,5,5⟩,
   ⟨2706382074,2006,5,5⟩,
   ⟨3409639326,2007,7,5⟩,
   ⟨2147502933,2009,5,5⟩,
   ⟨2706077844,2010,5,5⟩,
   ⟨3409290810,2011,7,13⟩,
   ⟨2148798780,2013,7,7⟩,
   ⟨2707694340,2014,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1572 : Certified (27*(2*(2705992230*2^2030+1)-1)/10) := ⟨join c1560.bound
  [⟨3410169576,2015,13,5⟩,
   ⟨2147590593,2017,5,5⟩,
   ⟨2706490902,2018,7,5⟩,
   ⟨3409023480,2019,7,7⟩,
   ⟨2147738484,2021,7,5⟩,
   ⟨2706462102,2022,11,5⟩,
   ⟨3409193046,2023,31,5⟩,
   ⟨2147762058,2025,5,5⟩,
   ⟨2706690900,2026,11,7⟩,
   ⟨3409364730,2027,17,7⟩,
   ⟨2147499498,2029,5,5⟩,
   ⟨2705992230,2030,7,7⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1584 : Certified (27*(2*(2706374337*2^2046+1)-1)/10) := ⟨join c1572.bound
  [⟨3409446171,2031,7,5⟩,
   ⟨2148294939,2033,13,5⟩,
   ⟨2706229755,2034,7,13⟩,
   ⟨3409182357,2035,5,5⟩,
   ⟨2148193089,2037,17,5⟩,
   ⟨2706127404,2038,5,5⟩,
   ⟨3409656462,2039,5,5⟩,
   ⟨2147503794,2041,7,5⟩,
   ⟨2706409905,2042,7,13⟩,
   ⟨3409533762,2043,5,5⟩,
   ⟨2147827335,2045,7,11⟩,
   ⟨2706374337,2046,7,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1596 : Certified (27*(2*(2706677469*2^2062+1)-1)/10) := ⟨join c1584.bound
  [⟨3409033737,2047,5,5⟩,
   ⟨2147503989,2049,17,5⟩,
   ⟨2705710275,2050,7,13⟩,
   ⟨3409760952,2051,5,5⟩,
   ⟨2148021969,2053,7,5⟩,
   ⟨2707214982,2054,7,5⟩,
   ⟨3410530251,2055,7,5⟩,
   ⟨2147961249,2057,13,5⟩,
   ⟨2707473582,2058,7,5⟩,
   ⟨3409399407,2059,5,5⟩,
   ⟨2147575404,2061,7,5⟩,
   ⟨2706677469,2062,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1608 : Certified (27*(2*(2705884062*2^2078+1)-1)/10) := ⟨join c1596.bound
  [⟨3413528097,2063,5,5⟩,
   ⟨2148038475,2065,7,13⟩,
   ⟨2706791250,2066,29,7⟩,
   ⟨3410307282,2067,5,5⟩,
   ⟨2148105633,2069,5,5⟩,
   ⟨2706128394,2070,5,5⟩,
   ⟨3409578066,2071,7,5⟩,
   ⟨2148649119,2073,13,5⟩,
   ⟨2706405639,2074,5,5⟩,
   ⟨3409562835,2075,17,11⟩,
   ⟨2148263733,2077,5,5⟩,
   ⟨2705884062,2078,11,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1620 : Certified (27*(2*(2707106010*2^2094+1)-1)/10) := ⟨join c1608.bound
  [⟨3409100730,2079,11,13⟩,
   ⟨2149013640,2081,7,7⟩,
   ⟨2708204325,2082,13,7⟩,
   ⟨3409534050,2083,7,11⟩,
   ⟨2148436788,2085,5,5⟩,
   ⟨2705706180,2086,7,11⟩,
   ⟨3409349325,2087,7,7⟩,
   ⟨2151193248,2089,5,5⟩,
   ⟨2706065364,2090,5,5⟩,
   ⟨3408957636,2091,17,5⟩,
   ⟨2147584593,2093,5,5⟩,
   ⟨2707106010,2094,11,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1632 : Certified (27*(2*(2707556550*2^2110+1)-1)/10) := ⟨join c1620.bound
  [⟨3410261931,2095,7,5⟩,
   ⟨2149296069,2097,7,5⟩,
   ⟨2706105837,2098,7,5⟩,
   ⟨3409665042,2099,5,5⟩,
   ⟨2148604899,2101,19,5⟩,
   ⟨2706447117,2102,7,5⟩,
   ⟨3412146936,2103,7,5⟩,
   ⟨2147879673,2105,5,5⟩,
   ⟨2705842245,2106,17,7⟩,
   ⟨3409735707,2107,5,5⟩,
   ⟨2147486364,2109,7,5⟩,
   ⟨2707556550,2110,7,11⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1644 : Certified (27*(2*(2707026639*2^2126+1)-1)/10) := ⟨join c1632.bound
  [⟨3409124841,2111,7,5⟩,
   ⟨2147729448,2113,5,5⟩,
   ⟨2705985585,2114,17,7⟩,
   ⟨3409299360,2115,7,11⟩,
   ⟨2148560724,2117,13,5⟩,
   ⟨2705727810,2118,7,7⟩,
   ⟨3409163550,2119,7,11⟩,
   ⟨2147869614,2121,7,5⟩,
   ⟨2706907050,2122,7,7⟩,
   ⟨3409170495,2123,7,17⟩,
   ⟨2147762625,2125,7,7⟩,
   ⟨2707026639,2126,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1656 : Certified (27*(2*(2705947854*2^2142+1)-1)/10) := ⟨join c1644.bound
  [⟨3410021361,2127,7,5⟩,
   ⟨2147634189,2129,7,5⟩,
   ⟨2706403425,2130,7,13⟩,
   ⟨3410099721,2131,11,5⟩,
   ⟨2149617435,2133,11,11⟩,
   ⟨2706761649,2134,5,5⟩,
   ⟨3409506390,2135,7,13⟩,
   ⟨2147578650,2137,11,13⟩,
   ⟨2706627765,2138,11,7⟩,
   ⟨3409293267,2139,5,5⟩,
   ⟨2148241830,2141,11,13⟩,
   ⟨2705947854,2142,5,5⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1668 : Certified (27*(2*(2706518430*2^2158+1)-1)/10) := ⟨join c1656.bound
  [⟨3410466717,2143,5,5⟩,
   ⟨2148253863,2145,5,5⟩,
   ⟨2705843127,2146,7,5⟩,
   ⟨3409916097,2147,5,5⟩,
   ⟨2150623134,2149,7,5⟩,
   ⟨2706329277,2150,7,5⟩,
   ⟨3409031952,2151,5,5⟩,
   ⟨2147747658,2153,5,5⟩,
   ⟨2705744364,2154,5,5⟩,
   ⟨3409013556,2155,71,5⟩,
   ⟨2147629374,2157,7,5⟩,
   ⟨2706518430,2158,17,17⟩] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def c1676 : Certified (2^2202-1) := ⟨join c1668.bound
  [⟨3409093080,2159,7,19⟩,
   ⟨2148071484,2161,7,5⟩,
   ⟨2706244482,2162,7,5⟩,
   ⟨3409692357,2163,5,5⟩,
   ⟨2148624108,2165,5,5⟩,
   ⟨2705774955,2166,7,7⟩,
   ⟨3408924402,2167,5,5⟩,
   ⟨2150042700,2169,11,7⟩] (by decide +kernel)⟩

theorem initialRange : Covered (2^2202-1) := c1676.bound

end Sloan287

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R1_H2_R3_H2_R1.H1 := Sloan287.initialRange
