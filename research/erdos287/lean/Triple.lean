import Edges
import FinitePower

/-!
An explicit configuration of short rows strictly past the continuous bound.
All constants and divisibility calculations are checked by the kernel.
-/
namespace Gap287.G24.Contact
open G23

set_option exponentiation.threshold 80000
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def stride : ℕ :=
  228443202688037824213343920989872020127050251200801625179898043606653898661589549791703687084071690787638670733424863651827077708479606178400000 * 2^17000
def v₁ := 1 + stride/6171*6170
def v₂ := 1 + stride
def v₃ := 1 + stride/10620*10621

def lower := 12196*v₂
def upper := 12220*v₂

theorem prime₁ : v₁.Prime := FinitePower.prime (e := 17000) (a := 331) (by decide +kernel)
theorem prime₂ : v₂.Prime := FinitePower.prime (e := 17000) (a := 347) (by decide +kernel)
theorem prime₃ : v₃.Prime := FinitePower.prime (e := 17000) (a := 59) (by decide +kernel)

variable {M : ℕ}

theorem sizes (lo : lower ≤ M) (hi : M ≤ upper) :
    2^17000 ≤ M ∧ M ≤ 2^34000 ∧ length 1 M = 12243 := by
  have l : 2^17489 ≤ M := le_trans (by decide +kernel : 2^17489 ≤ lower) lo
  have h : M < 2^17490 := hi.trans_lt (by decide +kernel)
  have pos : M ≠ 0 := (lt_of_lt_of_le (by decide +kernel : 0 < 2^17489) l).ne'
  have low : 17489 ≤ M.log2 := le_of_not_gt fun a => ((Nat.log2_lt pos).mp a).not_ge l
  have top := (Nat.log2_lt pos).mpr h
  refine ⟨le_trans (by decide +kernel : 2^17000 ≤ lower) lo, hi.trans (by decide +kernel), ?_⟩
  unfold length limit
  omega

theorem fits {p : ℕ} (lo : lower ≤ M) (hi : M ≤ upper) (ok : upper < 12244*p) :
    Short 1 M p := by
  unfold Short
  rw [(sizes lo hi).2.2, pow_one]
  exact hi.trans_lt ok

theorem inStrip {p q a b : ℕ} (lo : lower ≤ M) (hi : M ≤ upper)
    (ok : 2 ≤ p*a ∧ 2 ≤ q*b ∧ p*a ≤ lower ∧ q*b ≤ lower ∧
      ((p*a+1=q*b ∧ upper ≤ 2718*(p*a)/1000) ∨
       (q*b+1=p*a ∧ upper ≤ 2718*(q*b)/1000))) : Edge 1 M p q := by
  obtain ⟨u,v,w,x,y⟩ := ok
  refine ⟨p*a,q*b,by rw [pow_one]; exact Nat.dvd_mul_right _ _,
    by rw [pow_one]; exact Nat.dvd_mul_right _ _,u,v,w.trans lo,x.trans lo,?_⟩
  exact y.imp (fun z => ⟨z.1,hi.trans z.2⟩) (fun z => ⟨z.1,hi.trans z.2⟩)

theorem centre_live (lo : lower ≤ M) (hi : M ≤ upper) (nf : ¬LocalRange.Fixed M) :
    Active 1 M v₂ := by
  obtain ⟨a,b,_⟩ := sizes lo hi
  exact centre (uniform a b (.inl rfl)) (by decide) (wide a b (.inl rfl))
    prime₁ prime₂ prime₃ (by decide +kernel)
    (fits lo hi (by decide +kernel)) (fits lo hi (by decide +kernel))
    (fits lo hi (by decide +kernel))
    (inStrip (a := 6171) (b := 6170) lo hi (by decide +kernel))
    (inStrip (a := 10621) (b := 10620) lo hi (by decide +kernel)) nf

#print axioms prime₁
#print axioms prime₂
#print axioms prime₃
#print axioms sizes
#print axioms fits
#print axioms inStrip
#print axioms centre_live
end Gap287.G24.Contact
