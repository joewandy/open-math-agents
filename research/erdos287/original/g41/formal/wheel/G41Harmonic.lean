import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Elementary control of the wheel. Bound the positive inclusion-exclusion
mass by discarding its logarithmic tail before counting the actual integers. -/
noncomputable section
namespace Gap287.G41.Wheel
open Finset Real
set_option maxHeartbeats 2000000

def modulus (P : Finset ℕ) := ∏ p ∈ P, p
def density (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-1/(p:ℝ))
def absMass (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1+1/(p:ℝ))
def logMass (P : Finset ℕ) : ℝ := ∑ p ∈ P, log (p:ℝ)/p
def cost (P : Finset ℕ) := absMass P * (1+logMass P)
def valid (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p

variable {P : Finset ℕ} {p : ℕ}
theorem prodPos (hp : valid P) : 0 < modulus P := prod_pos fun q h => (hp q h).pos

theorem one (P : Finset ℕ) : 1 ≤ absMass P :=
  Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))

theorem atom (hp : valid P) (a : p ∈ P) : 0 < 1 - 1/(p:ℝ) ∧ 1 - 1/(p:ℝ) ≤ 1 := by
  have g : (1:ℝ) < p := by exact_mod_cast (hp p a).one_lt
  exact ⟨sub_pos.mpr ((div_lt_one (by linarith)).mpr g),sub_le_self _ (by positivity)⟩

theorem between (hp : valid P) : 0 < density P ∧ density P ≤ 1 :=
  ⟨prod_pos (fun _ h => (atom hp h).1),
   prod_le_one (fun _ h => (atom hp h).1.le) (fun _ h => (atom hp h).2)⟩

theorem nonneg (hp : valid P) : 0 ≤ logMass P := by
  unfold logMass
  exact sum_nonneg fun p h => div_nonneg (log_nonneg (by exact_mod_cast (hp p h).pos)) (by positivity)

theorem expansion (P : Finset ℕ) :
    absMass P = ∑ T ∈ P.powerset, 1/(modulus T:ℝ) := by
  unfold absMass modulus
  rw [prod_one_add]
  simp only [one_div,prod_inv_distrib,Nat.cast_prod]

def mean (P : Finset ℕ) := ∑ T ∈ P.powerset, log (modulus T:ℝ)/(modulus T:ℝ)

theorem firstMoment (hp : valid P) : mean P ≤ logMass P * absMass P := by
  induction P using Finset.induction_on with
  | empty => simp [mean,modulus,logMass]
  | @insert p P fresh ih =>
    have hq : valid P := fun i hi => hp i (mem_insert_of_mem hi)
    have pp : 0 < (p:ℝ) := by exact_mod_cast (hp p (mem_insert_self ..)).pos
    have lp := (log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hp p (mem_insert_self ..)).pos))
    have eq : mean (insert p P) =
        mean P + (log (p:ℝ)/p) * absMass P + (1/(p:ℝ))*mean P := by
      rw [mean,sum_powerset_insert fresh,expansion,add_assoc,mean,mul_sum,mul_sum]
      apply congrArg (fun r => mean P + r)
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro T ht
      have sub := mem_powerset.mp ht
      have ne : p ∉ T := fun h => fresh (sub h)
      have pt : 0 < (modulus T:ℝ) := by
        exact_mod_cast prodPos (P := T) (fun i hi => hq i (sub hi))
      rw [show modulus (insert p T) = p*modulus T from prod_insert ne,Nat.cast_mul,
        log_mul pp.ne' pt.ne']
      field_simp
    have mi := ih hq
    have pos := one P
    have logAdd : logMass (insert p P) = log p/p + logMass P := sum_insert fresh
    have prodAdd : absMass (insert p P) = (1+1/(p:ℝ))*absMass P := prod_insert fresh
    rw [eq,logAdd,prodAdd]
    have extra : 0 ≤ log (p:ℝ)/p*(1/p:ℝ)*absMass P :=
      mul_nonneg (by positivity) (by linarith)
    linear_combination mi + mul_le_mul_of_nonneg_left mi (show 0 ≤ 1/(p:ℝ) by positivity) + extra

theorem trunc (hp : valid P) {L : ℝ} (lp : 0 < L) (budget : logMass P ≤ L) :
    absMass P ≤ 2*(1+2*L) := by
  let A := P.powerset
  let S := fun T => log (modulus T:ℝ) ≤ 2*L
  let B := A.filter S
  let C := A.filter (fun t => ¬S t)
  let f := fun T => 1/(modulus T:ℝ)
  have v (T) (ht : T ∈ A) : valid T := fun i hi => hp i (mem_powerset.mp ht hi)
  have inj : Set.InjOn modulus B := by
    intro s hs t ht eq
    have a : (modulus s).primeFactors = s := Nat.primeFactors_prod (v s (mem_filter.mp hs).1)
    have b : (modulus t).primeFactors = t := Nat.primeFactors_prod (v t (mem_filter.mp ht).1)
    rw [← a,← b,eq]
  have sub : B.image modulus ⊆ Icc 1 ⌊exp (2*L)⌋₊ := by
    intro m hm
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hm
    obtain ⟨a,b⟩ := mem_filter.mp hT
    have pos := prodPos (v T a)
    exact mem_Icc.mpr ⟨pos,Nat.le_floor ((log_le_iff_le_exp (by positivity)).mp b)⟩
  have lows : ∑ T ∈ B, f T ≤ 1 + 2*L := by
    have rhs := harmonic_floor_le_one_add_log (exp (2*L)) (one_le_exp_iff.mpr (by positivity))
    rw [log_exp,harmonic_eq_sum_Icc] at rhs
    simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at rhs
    have step := sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (m:ℝ)⁻¹) sub
      (fun i _ _ => by positivity)
    rw [sum_image inj] at step
    simpa only [f,one_div] using step.trans rhs
  have highs : 2*L * ∑ T ∈ C, f T ≤ mean P := by
    rw [mul_sum]
    refine le_trans (b := ∑ T ∈ C, log (modulus T:ℝ)/(modulus T:ℝ)) ?_ ?_
    · apply sum_le_sum
      intro T hT
      rw [show f T = 1/(modulus T:ℝ) from rfl,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (le_of_not_ge (mem_filter.mp hT).2) (by positivity)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun T ht _ => div_nonneg (log_nonneg (by exact_mod_cast prodPos (v T ht))) (by positivity))
  have mass : (∑ T ∈ B, f T) + ∑ T ∈ C, f T = absMass P := by
    rw [expansion]
    exact sum_filter_add_sum_filter_not A S f
  have oneP := one P
  have bound := (firstMoment hp).trans (mul_le_mul_of_nonneg_right budget (by linarith))
  apply le_of_mul_le_mul_left _ lp
  linarith only [bound,highs,mul_le_mul_of_nonneg_left lows lp.le,congrArg (fun t => L*t) mass]

theorem prodIdentity (n : ℕ) (hn : 1 ≤ n) :
    (∏ i ∈ Icc 2 n, (1 - 1/(i:ℝ)^2)) = ((n:ℝ)+1)/(2*n) := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    rw [prod_Icc_succ_top (by omega),ih]
    push_cast
    have k : (0:ℝ) < i := by exact_mod_cast hi
    field_simp
    ring

theorem densityMass (hp : valid P) : 1/2 ≤ density P * absMass P := by
  let n := P.sup id + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have a : (0:ℝ) < n := by exact_mod_cast hn
  have sub : P ⊆ Icc 2 n := by
    intro p h
    exact mem_Icc.mpr ⟨(hp p h).two_le,Nat.le_succ_of_le (le_sup (f := id) h)⟩
  have b : ∀ i ∈ Icc 2 n, 0 ≤ 1 - 1/(i:ℝ)^2 := by
    intro i h
    have g : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by have := (mem_Icc.mp h).1; omega)
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ g))
  have l := prod_le_prod_of_subset_of_le_one sub b (fun i _ _ => sub_le_self _ (by positivity))
  rw [prodIdentity n hn] at l
  apply le_trans _ (le_trans l (le_of_eq ?_))
  · rw [le_div_iff₀ (by positivity)]
    linarith
  unfold density absMass
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have v : (0:ℝ) < i := by exact_mod_cast (hp i hi).pos
  field_simp
  ring

def base (P : Finset ℕ) (N : ℕ) := (Icc 1 N).filter fun m => m.Coprime (modulus P)
def segment (P : Finset ℕ) (t : ℝ) := base P ⌊exp t⌋₊
def H (P : Finset ℕ) (t : ℝ) := ∑ m ∈ segment P t, 1/(m:ℝ)

theorem member {m : ℕ} {t : ℝ} : m ∈ segment P t ↔
    0 < m ∧ (m:ℝ) ≤ exp t ∧ m.Coprime (modulus P) := by
  rw [segment,base,mem_filter,mem_Icc,Nat.le_floor_iff (exp_pos _).le,and_assoc]
  rfl

theorem empty (P : Finset ℕ) {t : ℝ} (ht : t < 0) : H P t = 0 := by
  have z : segment P t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro m hm
    obtain ⟨a,b,_⟩ := member.mp hm
    exact (exp_lt_one_iff.mpr ht).not_ge ((show (1:ℝ) ≤ m by exact_mod_cast a).trans b)
  simp [H,z]

theorem recurrence (hp : valid P) (pp : p.Prime) (fresh : p ∉ P) (t : ℝ) :
    H (insert p P) t = H P t - 1/(p:ℝ)*H P (t-log p) := by
  have pos : (0:ℝ) < p := by exact_mod_cast pp.pos
  have cop : p.Coprime (modulus P) :=
    Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes pp (hp q hq)).mpr (fun e => fresh (e.symm ▸ hq))
  have pass : segment (insert p P) t = (segment P t).filter (fun m => ¬p ∣ m) := by
    ext m
    simp only [mem_filter,member,show modulus (insert p P) = p*modulus P from prod_insert fresh,
      Nat.coprime_mul_iff_right,pp.coprime_iff_not_dvd.symm]
    rw [Nat.coprime_comm (n := p) (m := m)]
    tauto
  have fail : (segment (P := P) t).filter (fun m => ¬¬p ∣ m) =
      (segment P (t-log p)).image (fun m => p*m) := by
    ext m
    simp only [mem_filter,not_not,member,mem_image,exp_sub,exp_log pos]
    constructor
    · rintro ⟨⟨a,b,c⟩,s,rfl⟩
      rw [Nat.cast_mul,mul_comm] at b
      exact ⟨s,⟨Nat.pos_of_mul_pos_left a,(le_div_iff₀ pos).mpr b,
        (Nat.coprime_mul_iff_left.mp c).2⟩,rfl⟩
    · rintro ⟨s,⟨a,b,c⟩,rfl⟩
      exact ⟨⟨mul_pos pp.pos a,by rw [Nat.cast_mul,mul_comm]; exact (le_div_iff₀ pos).mp b,
        Nat.coprime_mul_iff_left.mpr ⟨cop,c⟩⟩,dvd_mul_right ..⟩
  unfold H
  rw [pass,eq_sub_iff_add_eq,mul_sum]
  have h := sum_filter_add_sum_filter_not (segment P t) (fun m => ¬p ∣ m) (fun m => 1/(m:ℝ))
  rw [fail,sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left pp.pos h)] at h
  simpa only [Nat.cast_mul,one_div,mul_inv] using h

theorem costBound (hp : valid P) : 1 ≤ cost P := by
  unfold cost
  exact one_le_mul_of_one_le_of_one_le (one P) (le_add_of_nonneg_right (nonneg hp))

theorem discrepancy (hp : valid P) {t : ℝ} (ht : 0 ≤ t) :
    |H P t - density P*t| ≤ cost P := by
  induction P using Finset.induction_on generalizing t with
  | empty =>
    have s : H ∅ t = (harmonic ⌊exp t⌋₊:ℝ) := by
      simp [H,segment,base,modulus,harmonic_eq_sum_Icc]
    have l := log_le_harmonic_floor (exp t) (exp_pos _).le
    have u := harmonic_floor_le_one_add_log (exp t) (one_le_exp_iff.mpr ht)
    rw [log_exp] at l u
    rw [s,show density ∅ = 1 by simp [density],one_mul,abs_le]
    constructor <;> linarith only [l,u,costBound hp]
  | @insert p P fresh ih =>
    have hq : valid P := fun _ hi => hp _ (mem_insert_of_mem hi)
    have pr := hp p (mem_insert_self ..)
    have c := costBound hq
    obtain ⟨dp,du⟩ := between hq
    obtain ⟨l,u⟩ := abs_le.mp (ih hq ht)
    have lp := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pr.pos)
    have h : |H P (t-log p) - density P*t| ≤ cost P + log p := by
      rw [abs_le]
      rcases le_or_gt 0 (t-log p) with hi|hi
      · obtain ⟨sl,su⟩ := abs_le.mp (ih hq hi)
        constructor <;> nlinarith only [sl,su,dp,du,lp]
      · rw [empty P hi]
        constructor <;> nlinarith only [dp,du,c,ht,hi]
    have m : 0 ≤ 1/(p:ℝ) := by positivity
    have co : cost P + 1/(p:ℝ)*(cost P + log p) ≤ cost (insert p P) := by
      have z : 1 ≤ (1+1/(p:ℝ))*absMass P :=
        one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right m) (one P)
      have g := mul_le_mul_of_nonneg_left z (mul_nonneg m lp)
      unfold cost
      rw [show absMass (insert p P) = (1+1/(p:ℝ))*absMass P from prod_insert fresh,
        show logMass (insert p P) = log p/p+logMass P from sum_insert fresh]
      linear_combination g
    apply le_trans _ co
    rw [recurrence hq pr fresh,show density (insert p P) = (1-1/(p:ℝ))*density P
      from prod_insert fresh,abs_le]
    constructor
    · linear_combination l + mul_le_mul_of_nonneg_left (abs_le.mp h).2 m
    · linear_combination u + mul_le_mul_of_nonneg_left (abs_le.mp h).1 m

#print axioms prodPos
#print axioms one
#print axioms atom
#print axioms between
#print axioms nonneg
#print axioms expansion
#print axioms firstMoment
#print axioms trunc
#print axioms prodIdentity
#print axioms densityMass
#print axioms member
#print axioms empty
#print axioms recurrence
#print axioms costBound
#print axioms discrepancy
end Gap287.G41.Wheel
