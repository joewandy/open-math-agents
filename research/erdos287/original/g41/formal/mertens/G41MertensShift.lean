import G41MertensInput
import G41Odds
import G41Repeats

/-! Either partner law differs from 1/p by a summable shift. Work with
the product itself so no logarithmic remainder estimate is needed. -/
noncomputable section
namespace Gap287.G41.Mertens
open Finset Wheel Rosser Setup
set_option maxHeartbeats 2600000

def Partner (k : ℕ) (g : ℕ → ℝ) : Prop := g = Odds.prior ∨ g = Odds.after k
private def fee (k p : ℕ) := 4*(k:ℝ)*(1/(p:ℝ)^2)

variable {k p : ℕ} {P : Finset ℕ} {g : ℕ → ℝ}

theorem partnerRange (sz : k = 11*2^4079) (h : Partner k g) (lp : Z k < p) :
    0 ≤ g p ∧ g p < 1 := by
  have a := (sizeFacts sz).1
  have b := (cutoffHuge sz).1.trans_lt lp
  have u := Odds.compare (show 2 ≤ k by omega) (show k < p by omega)
  rcases h with rfl|rfl
  · exact ⟨u.1,u.2.1⟩
  · exact ⟨u.2.2.1,u.2.2.2.1⟩

private lemma shiftedFactor (sz : k = 11*2^4079) (h : Partner k g) (lp : Z k < p) :
    (0 ≤ fee k p ∧ fee k p ≤ 1) ∧
    (1-fee k p)*(1-1/(p:ℝ)) ≤ 1-g p ∧ 1-g p ≤ 1-1/(p:ℝ) := by
  have a : (10:ℝ)^60 ≤ k := (Rate.logs sz).2.2
  have b : 2*(k:ℝ) < p := by exact_mod_cast (cutoffHuge sz).1.trans_lt lp
  clear sz
  have f : (2:ℝ) ≤ p := by linarith only [a,b]
  have pp : (0:ℝ) < p := by linarith only [f]
  have kp : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have e : ∃ d : ℝ, (p:ℝ)/2 ≤ d ∧ d ≤ p ∧ (p:ℝ)-d ≤ k ∧ g p = 1/d := by
    rcases h with rfl|rfl
    · exact ⟨(p:ℝ)-1,by linarith,by linarith,by linarith,rfl⟩
    · exact ⟨(p:ℝ)-k+1,by linarith,by linarith,by linarith,rfl⟩
  obtain ⟨d,dl,du,dist,eq⟩ := e
  have dp : 0 < d := by linarith only [dl,pp]
  have q : 1/d - 1/(p:ℝ) ≤ 2*k/(p:ℝ)^2 := by
    rw [show 1/d - 1/(p:ℝ) = ((p:ℝ)-d)/(d*p) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right dist (sq_nonneg (p:ℝ)),
      mul_le_mul_of_nonneg_right dl (mul_nonneg kp pp.le)]
  have j : 1/2 ≤ 1-1/(p:ℝ) := by
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) f]
  rw [eq,fee,mul_one_div]
  refine ⟨⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩,?_,
    sub_le_sub_left (one_div_le_one_div_of_le dp du) _⟩
  · linarith only [b,mul_le_mul_of_nonneg_right f pp.le]
  · have feePos : (0:ℝ) ≤ 4*k/(p:ℝ)^2 := by positivity
    have half := mul_le_mul_of_nonneg_left j feePos
    rw [show 4*(k:ℝ)/(p:ℝ)^2 * (1/2) = 2*(k:ℝ)/(p:ℝ)^2 by ring] at half
    linarith only [q,half]

private lemma retain {f : ℕ → ℝ} (h : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1) :
    1 - (∑ p ∈ P, f p) ≤ ∏ p ∈ P, (1-f p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    obtain ⟨l,r⟩ := h p (mem_insert_self ..)
    have a : ∀ i ∈ P, 0 ≤ f i ∧ f i ≤ 1 := fun i m => h i (mem_insert_of_mem m)
    rw [sum_insert hp,prod_insert hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih a) (sub_nonneg.mpr r))
    linarith only [mul_nonneg l (sum_nonneg (fun i m => (a i m).1))]

private lemma tail (sz : k = 11*2^4079) (cut : ∀ p ∈ P, Z k < p) :
    (∑ p ∈ P, fee k p) ≤ η := by
  let z := Z k
  let n := ∑ p ∈ P, p
  let f := fun p : ℕ => p-z-1
  have pos : 0 < z := (Progression.below sz).1
  have a (p) (m : p ∈ P) : z < p ∧ p ≤ n :=
    ⟨cut p m,single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) m⟩
  have inj : Set.InjOn f (P : Set ℕ) := by
    intro p hp q hq e
    have x := a p hp
    have y := a q hq
    unfold f at e
    omega
  have sub : P.image f ⊆ range n := by
    intro i m
    obtain ⟨p,h,rfl⟩ := mem_image.mp m
    have b := a p h
    apply mem_range.mpr
    unfold f
    omega
  unfold fee
  rw [← mul_sum]
  apply le_trans _ (correctionBudget sz)
  clear sz
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  apply le_trans _ (Truncation.tail pos n)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => div_nonneg zero_le_one (sq_nonneg _)))
  rw [sum_image inj]
  apply sum_le_sum
  intro p hp
  have u : z+f p+1 = p := by have := a p hp; unfold f; omega
  rw [u]

theorem shiftedProduct (sz : k = 11*2^4079) (h : Partner k g) (pr : valid P)
    (cut : ∀ p ∈ P, Z k < p) :
    (1-η)*density P ≤ survival P g ∧ survival P g ≤ density P := by
  have a (p) (m : p ∈ P) := shiftedFactor sz h (cut p m)
  have r := retain (fun p m => (a p m).1)
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right
      ((sub_le_sub_left (tail sz cut) 1).trans r) (between pr).1.le)
    rw [density,← prod_mul_distrib]
    exact prod_le_prod (fun p m => mul_nonneg (sub_nonneg.mpr (a p m).1.2)
      (atom pr m).1.le) (fun p m => (a p m).2.1)
  · exact prod_le_prod (fun p m => (sub_pos.mpr (partnerRange sz h (cut p m)).2).le)
      (fun p m => (a p m).2.2)

#print axioms partnerRange
#print axioms shiftedProduct
end Gap287.G41.Mertens
