import G41Return
import Circle
import G41RowMass
import Mathlib.Data.Nat.Log

/- Conditional transfer on exactly the G41 progression. The geometry proof
   is adapted from G41Raw.witness and the H2 block and grid arguments from
   G41Block and G41H2Grid. No signed pair estimate is used. The new hypothesis is a set of explicit score and transfer bounds. -/
noncomputable section
namespace Gap287.G41
open Finset Real
open scoped Classical
set_option maxHeartbeats 3000000
namespace Grouped

open Real
open Moment
/-- Linear transition between the two chosen exponents. -/
def g (v : ℝ) (p : ℕ) : ℝ :=
  max 0 (min 1 ((log (p:ℝ)/v - 0.012)/0.450))

def rough (v : ℝ) (t : ℕ) : Prop :=
  Squarefree t ∧ ∀ p ∈ t.primeFactors, 0.00000001*v < log (p:ℝ)

def score (v : ℝ) (t : ℕ) : ℝ :=
  if t.Prime then 1 else
  if rough v t ∧ (t.primeFactors.card = 2 ∨
    (t.primeFactors.card = 3 ∧ ∀ p ∈ t.primeFactors, 0.474*v < log ((t/p:ℕ):ℝ))) then
    max 0 (1 - ∑ p ∈ t.primeFactors, (1-g v p)) else 0

theorem score_nn (v : ℝ) (t : ℕ) : 0 ≤ score v t := by
  unfold score
  split
  · norm_num
  split
  · exact le_max_left _ _
  · exact le_rfl

def proxy (v : ℝ) (t : ℕ) : ℝ :=
  ∑ d ∈ t.divisors, if log (d:ℝ) ≤ 0.474*v then
    (-1 : ℝ)^d.primeFactors.card * (1 - ∑ p ∈ d.primeFactors, g v p)
    else 0

def remainder (v : ℝ) (t : ℕ) : ℝ :=
  if rough v t ∧ 4 ≤ t.primeFactors.card ∧
    (∀ p ∈ t.primeFactors, log (p:ℝ) ≤ 0.526001*v) then -proxy v t else 0

def totalScore (a : Main.Data) (u : ℝ → ℕ → ℝ) (n i : ℕ) :=
  u a.v (a.b.T i n)
def groups (a : Main.Data) (u : ℝ → ℕ → ℝ) (n : ℕ) :=
  Arc.buckets a.test (fun i m => totalScore a u m i) n
def meanCost (a : Main.Data) : ℝ :=
  ∑ n ∈ a.test.nodes, short a.test n * ∑ j ∈ range 11, groups a score n j
def diagonal (a : Main.Data) (u : ℝ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ a.test.nodes, short a.test n * ∑ i ∈ a.test.labels, (totalScore a u n i)^2
def off (a : Main.Data) (u : ℝ → ℕ → ℝ) : ℝ :=
  (∑ n ∈ a.test.nodes, short a.test n * Arc.energy (groups a u n)) - diagonal a u

/-- Paper estimates, kept visible in the formal statement. -/
structure Transfer (a : Main.Data) : Prop where
  mean : meanCost a ≤ 2.491 * Moment.rate a.test a.d
  second : diagonal a score ≤ 1.875 * Moment.rate a.test a.d
  mixed : off a score - off a remainder ≤ 0.0001 * Moment.rate a.test a.d

/-- The open estimate on pairs with at least four factors. -/
def Joint (a : Main.Data) : Prop :=
  off a remainder ≤ 0.680 * Moment.rate a.test a.d

def Works (a : Main.Data) : Prop := Transfer a ∧ Joint a

theorem budget (a : Main.Data) (p : Works a) (low : 35 ≤ Moment.rate a.test a.d) :
    Arc.small a.test a.d (fun i n => totalScore a score n i) := by
  have h : (∑ n ∈ a.test.nodes, short a.test n * Arc.cost (groups a score n)) =
      3/11 * meanCost a + (off a score + diagonal a score)/16 := by
    unfold meanCost off
    rw [sub_add_cancel, mul_sum, div_eq_mul_inv _ (16:ℝ), Finset.sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    unfold Arc.cost
    ring
  apply h.trans_le
  have j : off a remainder ≤ 0.680 * Moment.rate a.test a.d := p.2
  linarith only [low,p.1.mean,p.1.second,p.1.mixed,j]

#print axioms budget
variable {b : Forms} {M : ℕ}
/-- Keep the sharp location and the supporting labels. -/
theorem extractPair (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (m : ∃ n ∈ b.sample M, ∃ i ∈ range 11, b.count n i ≠ 0 ∧
      ∃ j ∈ range 11, b.count n j ≠ 0 ∧ i+3 ≤ j ∧ j ≤ i+8) :
    ∃ n ∈ b.sample M, ∃ i ∈ range b.k, ∃ j ∈ range b.k,
      (b.T i n).Prime ∧ (b.T j n).Prime ∧
      ∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ b.T i n ∣ z ∧ b.T j n ∣ z+1 := by
  obtain ⟨n,hn,i,hi,fi,j,hj,fj,lo,up⟩ := m
  obtain ⟨ix,_,pi⟩ := b.selected fi
  obtain ⟨jx,_,pj⟩ := b.selected fj
  have g := b.geometry big
  let d := b.a n j - b.a n i
  obtain ⟨dl,du⟩ := distance g hn hi fi hj fj lo up
  change 29999*b.S ≤ 10000*d at dl
  change 10000*d ≤ 80001*b.S at du
  have dp : 0 < d := by have := b.sp; omega
  obtain ⟨⟨v,hv⟩,⟨s,hs⟩⟩ := g.divides n hn i hi fi j hj fj lo up
  let p := b.T (b.representative n i) n
  let q := b.T (b.representative n j) n
  have ep : b.D*n + (b.u+b.a n i) = b.factor n i * p := (b.eqn _ ix n).symm
  have eq : b.D*n + (b.u+b.a n j) = b.factor n j * q := (b.eqn _ jx n).symm
  let z := v*p
  have zeq : d*z = b.D*n + (b.u+b.a n i) := by rw [ep,hv,Nat.mul_assoc]
  have next : z+1 = s*q := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [Nat.mul_add,zeq,Nat.mul_one,← Nat.mul_assoc,← hs,← eq]
    omega
  obtain ⟨low,high⟩ := g.interval n hn
  refine ⟨n,hn,_,ix,_,jx,pi,pj,z,?_,?_,dvd_mul_left p v, next.symm ▸ dvd_mul_left q s⟩
  · have cap := Nat.mul_le_mul_right z du
    rw [Nat.mul_assoc,Nat.mul_assoc,zeq] at cap
    by_contra! bad
    have conflict := Nat.mul_le_mul_left b.S bad
    rw [Nat.mul_left_comm b.S 29970 M, Nat.mul_left_comm b.S 80001 z] at conflict
    omega
  · have floor := Nat.mul_le_mul_right M dl
    rw [Nat.mul_assoc,Nat.mul_assoc] at floor
    have small := (g.shift n hn j hj fj).2.2
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [next,← Nat.mul_assoc,← hs,← eq]
    omega


variable {a : Main.Data}

theorem actual (big : Receipt.cut ≤ a.M) (h : Main.H a) (s : Main.Single a)
    (p : Works a) :
    ∃ n ∈ a.b.sample a.M, ∃ i ∈ range a.b.k, ∃ j ∈ range a.b.k,
      (a.b.T i n).Prime ∧ (a.b.T j n).Prime ∧
      ∃ z, 29970*a.M < 80001*z ∧ z+1 ≤ a.M ∧ a.b.T i n ∣ z ∧ a.b.T j n ∣ z+1 := by
  have l : Moment.Local a.test a.d :=
    ⟨s.mass,a.primeWeight, Main.logBound big,s.single,s.cross,s.extra,s.mixed⟩
  have hr : 35 < Moment.rate a.test a.d ∧ Moment.rate a.test a.d < 36 := by
    have eq : a.test.labels.card = a.b.k := card_range _
    rw [Moment.rate,eq]
    exact Rate.fromHarmonics a.b.size h
  apply extractPair big
  have hit (i) (_hi : i ∈ a.test.labels) (n) (_hn : n ∈ a.test.nodes) (hp : (a.test.T i n).Prime) :
      totalScore a score n i = 1 := by
    change (a.b.T i n).Prime at hp
    simp only [totalScore,score,if_pos hp]
  have sep := Moment.Arc.separated l hr.1.le (fun i n => score_nn a.v (a.b.T i n))
    hit (budget a p hr.1.le)
  have ex (n j : ℕ) : Moment.count a.test n j = a.b.count n j :=
    Moment.countCard a.test n j
  simp only [ex] at sep
  exact sep

theorem gap (big : Receipt.cut ≤ a.M) (h : Main.H a) (s : Main.Single a)
    (p : Works a) :
    (∃ z, 29970*a.M < 80001*z ∧ z+1 ≤ a.M ∧ G33.Omitted a.M z) ∧ G33.Safe a.M := by
  obtain ⟨n,hn,_,hi,_,hj,pi,pj,z,lo,top,left,right⟩ := actual big h s p
  have missing : G33.Omitted a.M z := fun _ sub one =>
    ⟨G32.excluded (a.b.hit big hi hn pi).1 sub one left,
     G32.excluded (a.b.hit big hj hn pj).1 sub one right⟩
  exact ⟨⟨z,lo,top,missing⟩,G33.saved missing (by omega : z ≤ a.M) le_rfl (by omega)⟩


theorem assigned (ha : a.M = Family.maximum 8200) (h : Main.H a) (s : Main.Single a)
    (p : Works a) : G33.Safe (Family.maximum 8200) := by
  have big : Receipt.cut ≤ a.M := by
    rw [ha]
    exact (Family.current 8200).mpr (by decide)
  exact ha ▸ (gap big h s p).2

open Receipt
variable {B : ℕ}

private lemma guard {c p : ℕ} (hp : p.Prime) (cp : 0 < c)
    (mpos : 0 < M) (mul : M < c*p) (small : 3*(c:ℝ)^2 < log (M:ℝ)) :
    G32.GoodPrime M p := by
  have pc : (0:ℝ) < c := by exact_mod_cast cp
  have pm : (0:ℝ) < M := by exact_mod_cast mpos
  have cc : c*c < M := by
    have v : (c:ℝ)*c < M := by
      linarith only [small, log_le_self pm.le, sq_nonneg (c:ℝ)]
    exact_mod_cast v
  have less : c < p := Nat.lt_of_mul_lt_mul_left (cc.trans mul)
  have mlt : M/p < c := (Nat.div_lt_iff_lt_mul hp.pos).mpr mul
  have hpow : c^(c+2) < M := by
    have v : (c:ℝ)^(c+2) < M := by
      rw [← log_lt_log_iff (by positivity) pm, log_pow]
      push_cast
      have e : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c from cp)
      nlinarith only [small,e,mul_le_mul_of_nonneg_left (log_le_self pc.le)
        (show (0:ℝ) ≤ (c:ℝ)+2 by positivity)]
    exact_mod_cast v
  have fac : (M/p).factorial ≤ c^c :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left mlt.le _).trans
      (Nat.pow_le_pow_right cp mlt.le))
  have f : (M/p).factorial * (M/p) < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    refine lt_of_le_of_lt ?_ (hpow.trans mul)
    rw [pow_succ, pow_succ, Nat.mul_comm c]
    exact Nat.mul_le_mul_right c (Nat.mul_le_mul fac mlt.le)
  exact ⟨hp, mul.trans (Nat.mul_lt_mul_of_pos_right less hp.pos), f⟩

theorem durable (b : Forms) {n i : ℕ} (big : cut ≤ M)
    (hi : i ∈ range b.k) (hn : n ∈ b.sample M)
    (prime : (b.T i n).Prime) (l : M ≤ B) (u : B ≤ 2*M) :
    G32.GoodPrime B (b.T i n) := by
  have top : Family.threshold (Family.exponent 4083 4079) ≤ B := big.trans l
  apply guard prime (b.cp i hi) (lt_trans (by decide) (Forms.large top)) _
    (b.tiny top hi).2
  rw [b.eqn i hi]
  have lo := (b.interval hn).1
  have cap : M ≤ b.S*M := by simpa using Nat.mul_le_mul_right M b.sp
  omega

def Block (M : ℕ) :=
  ∃ z p q : ℕ, 29970*M < 80001*z ∧ z+1 ≤ M ∧ p ∣ z ∧ q ∣ z+1 ∧
    ∀ B : ℕ, M ≤ B → B ≤ 2*M → G32.GoodPrime B p ∧ G32.GoodPrime B q


theorem sustainable (big : cut ≤ a.M) (h : Main.H a) (s : Main.Single a)
    (p : Works a) : Block a.M := by
  obtain ⟨n,hn,_,hi,_,hj,pi,pj,z,lo,up,d,e⟩ := actual big h s p
  exact ⟨z,_,_,lo,up,d,e,fun _ l u =>
    ⟨durable _ big hi hn pi l u, durable _ big hj hn pj l u⟩⟩

variable {A B : ℕ}

theorem blockExcludes (pair : Block M) (l : M ≤ B) (u : 64*B ≤ 65*M)
    (a : 2 ≤ A) (mass : Mass A B) : ¬ Candidate A B := by
  obtain ⟨z,p,q,lo,up,d,e,good⟩ := pair
  obtain ⟨hp,hq⟩ := good B l (by omega)
  exact obstruction a mass (by omega : 1000*B ≤ 2718*z) (up.trans l) hp hq d e

def Grid (M : ℕ) := ∃ h d : ℕ, 64 ≤ d ∧ d < 128 ∧ M = d*2^h

private lemma align (n B : ℕ) (l : 6 ≤ n) (lo : 2^n ≤ B) (hi : B < 2^(n+1)) :
    ∃ M, Grid M ∧ 2^n ≤ M ∧ M ≤ B ∧ 64*B ≤ 65*M := by
  let q := 2^(n-6)
  let d := B/q
  have hq : 0 < q := pow_pos (by decide) _
  have eq : 2^n = 64*q := by
    calc
      _ = 2^(6+(n-6)) := congrArg (fun x : ℕ => (2:ℕ)^x) (by omega)
      _ = _ := by rw [pow_add]; rfl
  rw [pow_succ, eq] at hi
  rw [eq]
  rw [eq] at lo
  have dl : 64 ≤ d := (Nat.le_div_iff_mul_le hq).2 lo
  have du : d < 128 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
  have a : 64*q ≤ d*q := Nat.mul_le_mul_right q dl
  have b : d*q ≤ B := Nat.div_mul_le_self _ _
  have c : B < (d+1)*q := (Nat.div_lt_iff_lt_mul hq).1 (Nat.lt_succ_self d)
  rw [Nat.add_mul,Nat.one_mul] at c
  exact ⟨d*q,⟨n-6,d,dl,du,rfl⟩,a,b,by omega⟩

private lemma roundDown {r : ℕ} (hr : 6 ≤ r) (h : 2^r ≤ B) :
    ∃ M, Grid M ∧ 2^r ≤ M ∧ M ≤ B ∧ 64*B ≤ 65*M := by
  have hB : B ≠ 0 := (lt_of_lt_of_le (pow_pos (by decide) r) h).ne'
  have l := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  obtain ⟨M,g,lo,hi,cap⟩ :=
    align _ _ (hr.trans l) (Nat.pow_log_le_self 2 hB)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B)
  exact ⟨M,g,(Nat.pow_le_pow_right (by decide) l).trans lo,hi,cap⟩

private lemma roundTower (r : ℕ) (hr : 3 ≤ r) (big : Family.threshold r ≤ B) :
    ∃ M, Grid M ∧ Family.threshold r ≤ M ∧ M ≤ B ∧ 64*B ≤ 65*M :=
  roundDown (r := 2^r)
    ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) hr)) big

theorem grid (big : cut ≤ B) :
    ∃ M, Grid M ∧ cut ≤ M ∧ M ≤ B ∧ 64*B ≤ 65*M :=
  roundTower (Family.exponent 4083 4079) (by decide +kernel) big

def Sampled (P : ℕ → Prop) := ∀ M, Grid M → cut ≤ M → M < originalTop → P M

theorem extendGrid (blocks : Sampled Block) (big : cut ≤ B) (hi : B < originalTop)
    (a : 2 ≤ A) (mass : Mass A B) : ¬ Candidate A B := by
  obtain ⟨M,g,l,u,c⟩ := grid big
  exact blockExcludes (blocks M g l (u.trans_lt hi)) u c a mass

theorem reduce (blocks : Sampled Block) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Below cut := by
  rw [exactTarget]
  constructor
  · exact fun h A B a ab l u => h A B a ab l (u.trans belowTop)
  intro h A B a ab l u mass
  rcases lt_or_ge B cut with small | big
  · exact h A B a ab l small mass
  exact extendGrid blocks big u a mass


def Ticket (m : ℕ) : Prop := ∃ a : Main.Data, a.M = m ∧ Main.H a ∧ Main.Single a ∧
  Works a

theorem h2 (r : Sampled Ticket) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Below cut := by
  apply reduce
  intro m hm big upper
  obtain ⟨a, eq, h, s, p⟩ := r m hm big upper
  subst m
  exact sustainable big h s p

#print axioms actual
#print axioms gap
#print axioms assigned
#print axioms sustainable
#print axioms h2
end Grouped
end Gap287.G41

