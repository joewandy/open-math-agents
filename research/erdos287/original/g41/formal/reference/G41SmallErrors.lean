import G41SlotBounds

/-! Price of all nonempty subsets of the prime pool. No asymptotic
estimate or infinite product is used. -/
noncomputable section
namespace Gap287.G41.SmallErrors
open Finset Real
open scoped Classical
set_option maxHeartbeats 2200000

variable {k Z : ℕ} {P : Finset ℕ}

theorem reciprocal (zp : 0 < Z) (rough : ∀ p ∈ P, Z < p) :
    ∑ p ∈ P, 1/(p:ℝ)^2 ≤ 1/(Z:ℝ) := by
  let f := fun n => Z+n+1
  let s := range (∑ p ∈ P,p)
  have sub : P ⊆ s.image f := by
    intro p hp
    have g := rough p hp
    have r := single_le_sum (f := fun n => n) (fun _ _ => Nat.zero_le _) hp
    exact mem_image.mpr ⟨p-Z-1,mem_range.mpr (by omega),by unfold f;omega⟩
  have inj : Function.Injective f := by intro n m;unfold f;omega
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by positivity))
  rw [sum_image inj.injOn]
  exact Truncation.tail zp _

theorem line {f : ℕ → ℝ} (h : ∀ p, 0 ≤ f p) (s : ∑ p ∈ P, f p ≤ 1/2) :
    ∏ p ∈ P, (1+f p) ≤ 1 + 2*∑ p ∈ P, f p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hn ih =>
    rw [sum_insert hn] at s
    rw [prod_insert hn,sum_insert hn]
    have p := h i
    have t : ∑ p ∈ P, f p ≤ 1/2 := by linarith
    refine (mul_le_mul_of_nonneg_left (ih t) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left t p]

theorem reserve (sz : k = 11*2^4079) :
    4 ≤ Setup.Z k ∧ (2*(k:ℝ))^2 / Setup.Z k ≤ 1/10^10 ∧
      (((k:ℝ)+1)^2*10) / Setup.Z k ≤ 1/10^10 := by
  have low := (Setup.sizeFacts sz).2.2.1
  have kp : 1 ≤ k := by omega
  have n : k^3 ≤ Setup.Z k :=
    (Nat.pow_le_pow_right kp (show 3 ≤ 902*k by omega)).trans (Setup.belowZ sz)
  have z : 4 ≤ Setup.Z k := le_trans (show 4 ≤ k by omega)
    ((by simpa using Nat.pow_le_pow_right kp (show 1 ≤ (3:ℕ) by decide) : k ≤ k^3).trans n)
  have p : (0:ℝ) < Setup.Z k := by exact_mod_cast (show 0 < Setup.Z k by omega)
  have t : (k:ℝ)^3 ≤ Setup.Z k := by exact_mod_cast n
  have q : (10:ℝ)^60 ≤ k := by exact_mod_cast low
  have h := mul_le_mul_of_nonneg_right q (sq_nonneg (k:ℝ))
  clear sz
  have r : ((k:ℝ)+1)^2 ≤ (2*(k:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine ⟨z,(div_le_iff₀ p).mpr ?_,(div_le_iff₀ p).mpr ?_⟩ <;>
    linarith only [t,h,r,sq_nonneg (k:ℝ)]

def price (k p : ℕ) := ((k:ℝ)+1)^2 * (10/(p:ℝ)^2)

theorem total (sz : k = 11*2^4079) (rough : ∀ p ∈ P, Setup.Z k < p) :
    (∑ T ∈ P.powerset.erase ∅, ∏ p ∈ T, price k p) ≤ 2/10^10 := by
  have zp := (Progression.below sz).1
  have re := (reserve sz).2.2
  clear sz
  have bd : ∑ p ∈ P, price k p ≤ 1/10^10 := by
    refine le_trans ?_ re
    have e (p) : price k p = (((k:ℝ)+1)^2*10) * (1/(p:ℝ)^2) := by unfold price;ring
    simp only [e,← mul_sum]
    rw [← mul_one_div ((((k:ℝ)+1)^2)*10)]
    exact mul_le_mul_of_nonneg_left (reciprocal zp rough) (by positivity)
  have c := line (P := P) (f := price k) (by intro p;unfold price;positivity) (by linarith)
  rw [prod_one_add,← add_sum_erase _ _ (show ∅ ∈ P.powerset by simp),prod_empty] at c
  linarith only [bd,c]

#print axioms reciprocal
#print axioms line
#print axioms reserve
#print axioms total
end Gap287.G41.SmallErrors
