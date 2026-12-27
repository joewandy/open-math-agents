import Exclusion
import MassWindow
import FormalConjectures.ErdosProblems.«287»
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith

/-!
An integer checker for successive excluded neighbors 2 p^t, 2 p^t + 1.
The small primes use Pratt certificates. For the large prime one order test
suffices because its candidate predecessor has just one odd prime factor.
-/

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

/-- For q = 2 p^t + 1, x = a² has exact order p^t once
    x^(p^(t−1)) is nontrivial and its p-th power is one. -/
def orderTest (q p t a : ℕ) : Bool :=
  let h := mp q (a^2) (p^(t-1))
  decide (h ≠ 1) && decide (mp q h p = 1)

/-- The order divides the totient, which is even. Hence q−1 divides
    the totient, forcing equality and primality. -/
theorem order_prime {p t a q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ht : 0 < t)
    (he : q = 2*p^t + 1) (h : orderTest q p t a = true) : q.Prime := by
  have hpt : 0 < p^t := pow_pos hp.pos _
  have hq : 1 < q := by omega
  let _ : NeZero q := ⟨by omega⟩
  let x : ZMod q := ((a^2 : ℕ) : ZMod q)
  have hpow : p^t = p^(t-1)*p := by rw [← pow_succ, Nat.sub_add_cancel ht]
  simp only [orderTest, Bool.and_eq_true, decide_eq_true_eq] at h
  have hx : x ^ (p^t) = 1 := by
    rw [hpow, pow_mul]
    exact (congrArg (· ^ p) (mp_cast hq _ _).symm).trans ((mp_one hq _ _).mp h.2)
  have ho : orderOf x = p^t := by
    apply orderOf_eq_of_pow_and_pow_div_prime hpt hx
    intro r hr hd
    rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd),
      hpow, Nat.mul_div_cancel _ hp.pos]
    exact fun h' => h.1 ((mp_one hq _ _).mpr h')
  let u : (ZMod q)ˣ := Units.mkOfMulEqOne x (x^(p^t-1))
    (by rw [← pow_succ', Nat.sub_add_cancel hpt, hx])
  have hd : p^t ∣ q.totient := by
    rw [← ho, show orderOf x = orderOf u from
      orderOf_injective (Units.coeHom _) Units.val_injective u, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have hc : Nat.Coprime 2 (p^t) := by
    apply Nat.Coprime.pow_right
    exact (hp.coprime_iff_not_dvd.mpr (fun h' =>
      hp2.not_ge (Nat.le_of_dvd (by decide : 0 < 2) h'))).symm
  have hdiv := hc.mul_dvd_of_dvd_of_dvd (Nat.totient_even (by omega : 2 < q)).two_dvd hd
  have hlo := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < q)) hdiv
  exact (Nat.totient_eq_iff_prime (by omega : 0 < q)).mp
    (by have := Nat.totient_lt q hq; omega)

#print axioms proves_prime
#print axioms order_prime

/-- A single interval. The Pratt rows justify p in order from the seed 2. -/
structure Witness where
  p : ℕ
  t : ℕ
  a : ℕ
  rows : List Pratt

def Witness.z (w : Witness) : ℕ := 2*w.p^w.t
def Witness.top (w : Witness) : ℕ := 27*w.z/10

def Witness.valid (w : Witness) : Bool :=
  decide (600 < w.p) && decide (0 < w.t) && proves w.p [2] w.rows &&
  orderTest (w.z+1) w.p w.t w.a

theorem Witness.primes {w : Witness} (h : w.valid = true) :
    600 < w.p ∧ 0 < w.t ∧ w.p.Prime ∧ (w.z+1).Prime := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,ht⟩,hc⟩,ho⟩ := h
  have hp' := proves_prime hc
  exact ⟨hp,ht,hp',order_prime hp' (by omega) ht rfl ho⟩

/-- Check a closed integer interval. After each witness the next uncovered
    integer is its upper endpoint plus one. -/
def check (hi : ℕ) : ℕ → List Witness → Bool
  | lo, [] => decide (hi < lo)
  | lo, w::ws => decide (w.z+2 ≤ lo) && w.valid && check hi (w.top+1) ws

theorem covered {lo hi M : ℕ} {ws : List Witness} (h : check hi lo ws = true)
    (hl : lo ≤ M) (hu : M ≤ hi) :
    ∃ w : Witness, w.valid = true ∧ w.z+2 ≤ M ∧ M ≤ w.top := by
  induction ws generalizing lo with
  | nil =>
    have : hi < lo := of_decide_eq_true h
    omega
  | cons w ws ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hm : M ≤ w.top
    · exact ⟨w,h.1.2,h.1.1.trans hl,hm⟩
    · exact ih h.2 (by omega)

open Finset Real

/-- Same predicate as Gap287.Safe, written out to keep the checker
    independent of the earlier square certificates. -/
def SafeAt (M : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0,by omega⟩ → ∑ i, 1/(s i:ℝ) = 1 →
    s ⟨k-1,by omega⟩ = M → 3 ≤ Erdos287.max_gap k s

def Range (lo hi : ℕ) : Prop := ∀ M, lo ≤ M → M ≤ hi → SafeAt M

theorem Range.join {a b c d : ℕ} (left : Range a b) (right : Range c d)
    (link : c ≤ b+1) : Range a d := by
  intro M hM hm
  by_cases h : M ≤ b
  · exact left M hM h
  · exact right M (by omega) hm

private theorem above {r z : ℕ} (s : Fin (r+1) → ℕ)
    (hg : Erdos287.max_gap (r+1) s < 3)
    (hlast : z+2 ≤ s (Fin.last r))
    (holes : ∀ i, s i ≠ z ∧ s i ≠ z+1) (i : Fin (r+1)) :
    z+2 ≤ s i := by
  induction i using Fin.reverseInduction with
  | last => exact hlast
  | cast i ih =>
    have hstep : s i.succ - s i.castSucc ≤ Erdos287.max_gap (r+1) s :=
      Finset.le_sup (f := fun j : Fin (r+1-1) =>
        s ⟨j.val+1,by omega⟩ - s ⟨j.val,by omega⟩) (mem_univ i)
    have := holes i.castSucc
    omega

private theorem short_window {z M : ℕ} (hz : 0 < z) (hl : z ≤ M) (hu : M ≤ 27*z/10) :
    ∑ n ∈ Ioc z M, 1/(n:ℝ) < 1 := by
  apply (window hz hl).trans_lt
  have hz' : (0:ℝ) < z := by exact_mod_cast hz
  have hm : (0:ℝ) < M := by exact_mod_cast hz.trans_le hl
  have hu' : 10*(M:ℝ) ≤ 27*z := by exact_mod_cast (show 10*M ≤ 27*z by omega)
  rw [← log_div hm.ne' hz'.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hz']
  linarith [mul_lt_mul_of_pos_right exp_one_gt_d9 hz']

/-- Two forced omissions and the harmonic bound. The factorial costs for
    the two rows are respectively 5·5! = 600 and 2·2! = 4. -/
theorem interval {p t z : ℕ} (hp : p.Prime) (hb : 600 < p)
    (ht : 0 < t) (he : z = 2*p^t) (hq : (z+1).Prime) :
    Range (z+2) (27*z/10) := by
  intro M hl hu k hk s hm hfirst hs hlast
  cases k with
  | zero => omega
  | succ r =>
    change s (Fin.last r) = M at hlast
    change 1 < s 0 at hfirst
    by_contra! hg
    let A := univ.image s
    have hA : mass A = 1 := by
      unfold mass A
      rw [sum_image hm.injective.injOn, hs]
    have hmem (i) : s i ∈ A := mem_image_of_mem _ (mem_univ i)
    have hpos : ∀ n ∈ A, 0 < n := by
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact (Nat.zero_lt_one.trans hfirst).trans_le (hm.monotone (Fin.zero_le i))
    have hmax : ∀ n ∈ A, n ≤ M := by
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact (hm.monotone (Fin.le_last i)).trans hlast.le
    have hz0 : 0 < z := by rw [he]; exact Nat.mul_pos (by decide) (pow_pos hp.pos _)
    have h1 : ∀ n ∈ A, n < p^t * (5+1) := by
      intro n hn
      have := hmax n hn
      omega
    have h2 : ∀ n ∈ A, n < (z+1)^1 * (2+1) := by
      intro n hn
      rw [pow_one]
      have := hmax n hn
      omega
    have hsmall : 2 * Nat.factorial 2 < z+1 := by
      have : p ≤ p^t := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p ht.ne')
      rw [show 2 * Nat.factorial 2 = 4 by decide]
      omega
    have holes (i) : s i ≠ z ∧ s i ≠ z+1 := by
      constructor
      · intro hi
        exact absent hA hpos hp ht h1 hb _ (hmem i)
          (by rw [hi, he]; exact dvd_mul_left ..)
      · intro hi
        exact absent hA hpos hq (by decide : 0 < 1) h2 hsmall _ (hmem i)
          (by rw [hi, pow_one])
    have hsub : A ⊆ Ioc z M := by
      intro n hn
      refine mem_Ioc.mpr ⟨?_,hmax n hn⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      have := above s hg (hl.trans hlast.ge) holes i
      omega
    have hlt : mass A < 1 :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans_lt
        (short_window hz0 (by omega) hu)
    exact hlt.ne hA

theorem check_sound {lo hi : ℕ} (ws : List Witness) (h : check hi lo ws = true) :
    Range lo hi := by
  intro M hl hu
  obtain ⟨w,hw,hlo,hhi⟩ := covered h hl hu
  obtain ⟨hb,ht,hp,hq⟩ := Witness.primes hw
  exact interval hp hb ht rfl hq M hlo hhi

#print axioms interval
#print axioms Range.join
#print axioms check_sound

end Gap287.Jump
