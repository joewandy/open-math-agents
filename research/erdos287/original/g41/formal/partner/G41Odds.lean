import G41RosserTree
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The finite probability space of partner roots. No hypothesis of
independence is made about the arithmetic progression. -/
noncomputable section
namespace Gap287.G41.Odds
open Finset Rosser
open scoped Classical
set_option maxHeartbeats 2800000

def prob (P : Finset ℕ) (g : ℕ → ℝ) (H : Finset ℕ) :=
  (∏ p ∈ H, g p) * ∏ p ∈ P \ H, (1-g p)
def flag (H : Finset ℕ) (p : ℕ) : ℝ := if p ∈ H then 1 else 0
def odds (g : ℕ → ℝ) (H : Finset ℕ) := ∏ p ∈ H, (g p/(1-g p))

variable {T P H : Finset ℕ} {g : ℕ → ℝ}

theorem joint (g : ℕ → ℝ) (sub : T ⊆ P) :
    ∑ H ∈ P.powerset, prob P g H * (∏ p ∈ T, flag H p) = ∏ p ∈ T, g p := by
  let b (i) := if i ∈ T then (0:ℝ) else 1-g i
  have a : ∏ p ∈ P, (g p+b p) = ∏ p ∈ T, g p := by
    rw [← prod_sdiff sub]
    have e : ∏ p ∈ P \ T, (g p + b p) = 1 :=
      prod_eq_one fun p hp => by simp [b,(mem_sdiff.mp hp).2]
    rw [e,one_mul]
    exact prod_congr rfl fun i hi => by simp [b,hi]
  rw [← a,prod_add]
  apply sum_congr rfl
  intro H _
  by_cases h : T ⊆ H
  · have e : (∏ p ∈ T, flag H p) = 1 := prod_eq_one fun p hp => by simp [flag,h hp]
    rw [e,mul_one,prob]
    apply congrArg ((∏ p ∈ H,g p) * ·)
    exact prod_congr rfl fun i hi => by symm; exact if_neg (fun u => (mem_sdiff.mp hi).2 (h u))
  obtain ⟨i,hi,ne⟩ := not_subset.mp h
  have e : ∏ p ∈ T, flag H p = 0 := prod_eq_zero hi (if_neg ne)
  have z : ∏ p ∈ P \ H, b p = 0 :=
    prod_eq_zero (mem_sdiff.mpr ⟨sub hi,ne⟩) (if_pos hi)
  rw [z,e,mul_zero,mul_zero]

theorem mean (P : Finset ℕ) (g : ℕ → ℝ) (up : Bool) (D : ℝ) :
    (∑ H ∈ P.powerset, prob P g H * weight P up D (flag H)) = weight P up D g := by
  simp only [weight,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  obtain ⟨subset,dec,_⟩ := ruleSpec.mp hl
  have unique : l.Nodup := dec.imp (fun h => ne_of_gt h)
  have inP : l.toFinset ⊆ P := fun _ h => subset _ (List.mem_toFinset.mp h)
  simp only [word,← List.prod_toFinset _ unique,mul_left_comm (prob P g _) ((-1:ℝ)^l.length),
    ← mul_sum,joint g inP]

theorem ratio (h : H ⊆ P) (pos : ∀ p ∈ P, g p < 1) :
    survival P g * odds g H = prob P g H := by
  unfold survival prob odds
  rw [← prod_sdiff h,mul_comm (∏ p ∈ P \ H, (1-g p)),mul_right_comm,
    ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun p hp => mul_div_cancel₀ _ (sub_pos.mpr (pos _ (h hp))).ne'

theorem normalized (P : Finset ℕ) (g : ℕ → ℝ) (up : Bool) (D : ℝ)
    (pos : ∀ p ∈ P, g p < 1) :
    survival P g * (∑ H ∈ P.powerset, odds g H * weight P up D (flag H)) =
      weight P up D g := by
  rw [mul_sum,← mean P g]
  exact sum_congr rfl fun _ h => by rw [← mul_assoc,ratio (mem_powerset.mp h) pos]

def prior (p : ℕ) := 1 / ((p:ℝ)-1)
def after (k p : ℕ) := 1 / ((p:ℝ)-k+1)
def factor (k : ℕ) (H : Finset ℕ) :=
  ∏ p ∈ H, (((p:ℝ)-2)/((p:ℝ)-k))

structure Control (P : Finset ℕ) (k : ℕ) (W : Finset ℕ → ℝ) : Prop where
  large : ∀ p ∈ P, k < p
  count : 2 ≤ k
  nonneg : ∀ H ⊆ P, 0 ≤ W H
  bound : ∀ H ⊆ P, W H ≤ factor k H * W ∅

variable {W : Finset ℕ → ℝ} {k p : ℕ}

theorem compare (kp : 2 ≤ k) (pbig : k < p) :
    0 ≤ prior p ∧ prior p < 1 ∧ 0 ≤ after k p ∧ after k p < 1 ∧
      (prior p/(1-prior p)) * (((p:ℝ)-2)/((p:ℝ)-k)) = after k p/(1-after k p) := by
  have K : (2:ℝ) ≤ k := by exact_mod_cast kp
  have b : (k:ℝ) < p := by exact_mod_cast pbig
  have f : 1 < (p:ℝ)-1 := by linarith
  have l : 1 < (p:ℝ)-k+1 := by linarith
  have a := zero_lt_one.trans f
  have c := zero_lt_one.trans l
  have u := (div_lt_one a).mpr f
  have v := (div_lt_one c).mpr l
  unfold prior after
  refine ⟨by positivity,u,by positivity,v,?_⟩
  have e : (1:ℝ)-1/((p:ℝ)-1) = ((p:ℝ)-2)/((p:ℝ)-1) := by field_simp; ring
  have d : (1:ℝ)-1/((p:ℝ)-k+1) = ((p:ℝ)-k)/((p:ℝ)-k+1) := by field_simp; ring
  rw [e,d]
  have m : (0:ℝ) < p-2 := by linarith
  have n : (0:ℝ) < p-(k:ℝ) := by linarith
  field_simp

variable (c : Control P k W)
include c

theorem firstPos (sub : H ⊆ P) : 0 ≤ odds prior H := by
  apply prod_nonneg
  intro p hp
  have u := compare c.count (c.large _ (sub hp))
  exact div_nonneg u.1 (sub_nonneg.mpr u.2.1.le)

theorem shifted (sub : H ⊆ P) :
    odds prior H * W H ≤ odds (after k) H * W ∅ := by
  have mul : odds prior H * factor k H = odds (after k) H := by
    rw [odds,factor,odds,← prod_mul_distrib]
    exact prod_congr rfl fun p hp => (compare c.count (c.large _ (sub hp))).2.2.2.2
  rw [← mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (c.bound _ sub) (firstPos c sub)

def cost (P : Finset ℕ) (W : Finset ℕ → ℝ) (f : Finset ℕ → ℝ) :=
  ∑ H ∈ P.powerset, odds prior H * W H * f H

theorem squeeze {f : Finset ℕ → ℝ} (pos : ∀ H, 0 ≤ f H) :
    W ∅ * f ∅ ≤ cost P W f ∧
      cost P W f ≤ W ∅ * ∑ H ∈ P.powerset, odds (after k) H * f H := by
  constructor
  · have h (H) (m : H ∈ P.powerset) : 0 ≤ odds prior H * W H * f H :=
      mul_nonneg (mul_nonneg (firstPos c (mem_powerset.mp m))
        (c.nonneg _ (mem_powerset.mp m))) (pos H)
    have e := single_le_sum h (mem_powerset.mpr (empty_subset P))
    simpa only [cost,odds,prod_empty,one_mul] using e
  rw [mul_sum]
  apply sum_le_sum
  intro H m
  rw [← mul_assoc (W ∅),mul_comm (W ∅)]
  exact mul_le_mul_of_nonneg_right (shifted c (mem_powerset.mp m)) (pos _)

def U (P : Finset ℕ) (D : ℝ) (H : Finset ℕ) := weight P true D (flag H)
def Δ (P : Finset ℕ) (D : ℝ) (H : Finset ℕ) :=
  weight P true D (flag H) - weight P false D (flag H)

theorem transfer (pr : Primes P) (D : ℝ) {e : ℝ}
    (cap : weight P true D (after k) - weight P false D (after k) ≤
      e * survival P (after k)) :
    W ∅ ≤ cost P W (U P D) ∧ cost P W (U P D) ≤ (1+e)*W ∅ ∧
      0 ≤ cost P W (Δ P D) ∧ cost P W (Δ P D) ≤ e*W ∅ := by
  have unit (H : Finset ℕ) : UnitWeights P (flag H) :=
    fun _ _ => by unfold flag;split <;> norm_num
  have sand (H) := sandwich pr (unit H) D
  have pos (H) : 0 ≤ U P D H := (survivalNonneg (unit H)).trans (sand H).2
  have dp (H) : 0 ≤ Δ P D H := sub_nonneg.mpr ((sand H).1.trans (sand H).2)
  have low : 1 ≤ U P D ∅ := by
    have v := (sand ∅).2
    simpa only [U,survival,flag,notMem_empty,if_false,sub_zero,prod_const_one] using v
  have p : ∀ i ∈ P, after k i < 1 :=
    fun i hi => (compare c.count (c.large i hi)).2.2.2.1
  have s : 0 < survival P (after k) := prod_pos fun i hi => sub_pos.mpr (p i hi)
  have fol : weight P false D (after k) ≤ survival P (after k) :=
    (sandwich pr (fun i hi => ⟨(compare c.count (c.large i hi)).2.2.1,(p _ hi).le⟩) D).1
  have up : (∑ H ∈ P.powerset, odds (after k) H * U P D H) ≤ 1+e := by
    apply le_of_mul_le_mul_left _ s
    unfold U
    rw [normalized _ _ _ _ p]
    linarith only [cap,fol]
  have extra : (∑ H ∈ P.powerset, odds (after k) H * Δ P D H) ≤ e := by
    apply le_of_mul_le_mul_left _ s
    simp only [Δ,mul_sub,sum_sub_distrib]
    rw [normalized _ _ _ _ p,normalized _ _ _ _ p,mul_comm _ e]
    exact cap
  have wp := c.nonneg ∅ (empty_subset P)
  obtain ⟨l,u⟩ := squeeze c pos
  obtain ⟨x,y⟩ := squeeze c dp
  rw [mul_comm (1+e),mul_comm e]
  exact ⟨(le_mul_of_one_le_right wp low).trans l,u.trans (mul_le_mul_of_nonneg_left up wp),
    (mul_nonneg wp (dp _)).trans x,y.trans (mul_le_mul_of_nonneg_left extra wp)⟩

#print axioms joint
#print axioms mean
#print axioms ratio
#print axioms normalized
#print axioms compare
#print axioms firstPos
#print axioms shifted
#print axioms squeeze
#print axioms transfer
end Gap287.G41.Odds
