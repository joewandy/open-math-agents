import RenewGap

/-!
Consecutive multiples with either sign, including separate prime
powers, cofactor caps and denominators on the two sides.
-/

section
namespace Gap287.G23.RenewRow

open Finset
set_option exponentiation.threshold 10000

variable {K D L E p q g f a b z M : ℕ}

theorem interval_powers (cp : Cap K D) (cq : Cap L E)
    (hp : p.Prime) (hq : q.Prime) (hg : 0 < g) (hf : 0 < f)
    (lp : K*D < p) (lq : L*E < q)
    (pair : (a*p^g = z ∧ b*q^f = z+1) ∨ (a*p^g = z+1 ∧ b*q^f = z))
    (hi : M ≤ 2718*(z+1)/1000) (capP : M < (K+1)*p^g) (capQ : M < (L+1)*q^f) :
    Jump.Range z M := by
  have left : Omitted M (a*p^g) := omitted_pow cp hp hg lp capP (dvd_mul_left ..)
  have right : Omitted M (b*q^f) := omitted_pow cq hq hf lq capQ (dvd_mul_left ..)
  obtain ⟨h₁,h₂⟩ := omitted_pair left right pair
  exact omitted_range hi h₁ h₂

theorem interval_common (c : Cap K D) (hp : p.Prime) (hq : q.Prime) (hg : 0 < g)
    (lp : K*D < p) (lq : K*D < q)
    (pair : (a*p^g = z ∧ b*q = z+1) ∨ (a*p^g = z+1 ∧ b*q = z))
    (hi : M ≤ 2718*(z+1)/1000) (capP : M < (K+1)*p^g) (capQ : M < (K+1)*q) :
    Jump.Range z M :=
  interval_powers (a := a) (b := b) c c hp hq hg (Nat.zero_lt_one) lp lq
    (by simpa only [pow_one] using pair) hi capP (by simpa only [pow_one] using capQ)

theorem crossing_common (c : Cap K D) (hp : p.Prime) (hq : q.Prime) (hg : 0 < g)
    (lp : K*D < p) (lq : K*D < q)
    (pair : (a*p^g = z ∧ b*q = z+1) ∨ (a*p^g = z+1 ∧ b*q = z))
    (lo : z ≤ M) (hi : M ≤ 2718*z/1000)
    (capP : M < (K+1)*p^g) (capQ : M < (K+1)*q) : Jump.SafeAt M :=
  interval_common c hp hq hg lp lq pair (by omega) capP capQ M lo le_rfl

theorem interval_6644 (hp : p.Prime) (hq : q.Prime) (hg : 0 < g)
    (lp : 2^6644 < p) (lq : 2^6644 < q)
    (pair : (a*p^g = z ∧ b*q = z+1) ∨ (a*p^g = z+1 ∧ b*q = z))
    (hi : M ≤ 2718*(z+1)/1000) (capP : M < 4601*p^g) (capQ : M < 4601*q) :
    Jump.Range z M :=
  interval_common cap hp hq hg (small.trans lp) (small.trans lq) pair hi capP capQ

theorem interval (hp : p.Prime) (hq : q.Prime) (hg : 0 < g)
    (lp : 2^6710 < p) (lq : 2^6710 < q)
    (pair : (a*p^g = z ∧ b*q = z+1) ∨ (a*p^g = z+1 ∧ b*q = z))
    (hi : M ≤ 2718*z/1000) (capP : M < 4601*p^g) (capQ : M < 4601*q) :
    Jump.Range z M :=
  interval_common cap hp hq hg (threshold.trans lp) (threshold.trans lq)
    pair (by omega) capP capQ

theorem crossing (hp : p.Prime) (hq : q.Prime) (hg : 0 < g)
    (lp : 2^6710 < p) (lq : 2^6710 < q)
    (pair : (a*p^g = z ∧ b*q = z+1) ∨ (a*p^g = z+1 ∧ b*q = z))
    (lo : z ≤ M) (hi : M ≤ 2718*z/1000)
    (capP : M < 4601*p^g) (capQ : M < 4601*q) : Jump.SafeAt M :=
  interval hp hq hg lp lq pair hi capP capQ M lo le_rfl

#print axioms interval_powers
#print axioms interval_common
#print axioms crossing_common
#print axioms interval_6644
#print axioms interval
#print axioms crossing
end Gap287.G23.RenewRow
end
