import ReserveChoice
import PairSplit
import ReserveLoss

/-! The transfer and signed target now use the same reservation as the
single-prime estimate. Keep the arithmetic input at the actual two endpoints. -/
noncomputable section
namespace Gap287.G41.Reservation
open Finset Setup Length Grouped
open scoped Classical
set_option maxHeartbeats 2800000

variable {b : Forms} {i j n v m : ℕ}

theorem separate (s : Genuine b v) (p : v.Prime)
    (hi : i ∈ range b.k) (hj : j ∈ range b.k)
    (di : v ∣ b.T i n) (dj : v ∣ b.T j n) : i = j := by
  have free : ¬v ∣ b.D := by
    intro d
    have w := (s.fixed p d).1
    rw [s.wheel,onWheel p] at w
    exact (wheelSpec.mp w).2.2 rfl
  rw [s.forms] at di dj
  rw [s.modulus] at free
  obtain ⟨hk,div,_⟩ := sizeFacts b.size
  exact Setup.separate hk div s.shifts s.initial free
    (mem_range.mp hi) (mem_range.mp hj) di dj

/-- Only one summand can survive at any node, even below the wheel cutoff. -/
theorem node (s : Genuine b v) (p : v.Prime) (f : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range b.k, if v ∣ b.T i n then |f i n| else 0)^2 =
      ∑ i ∈ range b.k, if v ∣ b.T i n then (f i n)^2 else 0 := by
  rw [sq,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  by_cases di : v ∣ b.T i n
  · rw [sum_eq_single_of_mem i hi (fun j hj ne => ?_)]
    · simp [di,← sq]
    · have e : ¬v ∣ b.T j n := fun dj => ne (separate s p hj hi dj di)
      simp [e]
  · simp [di]

/-- The error in equation (8) of Removal is paid once across the labels.
This identity uses the actual G41 weights on the actual sample. -/
theorem correction (s : Genuine b v) (p : v.Prime) (f : ℕ → ℕ → ℝ)
    (m : ℕ) (C : ℝ)
    (bound : ∀ i ∈ range b.k, ∑ n ∈ b.sample m,
        Moment.short (Progression.data m s).test n *
          (if v ∣ b.T i n then (f i n)^2 else 0) ≤ C) :
    (∑ n ∈ b.sample m, Moment.short (Progression.data m s).test n *
      (∑ i ∈ range b.k, if v ∣ b.T i n then |f i n| else 0)^2) ≤ b.k*C := by
  simp_rw [node s p f,mul_sum]
  rw [sum_comm]
  apply (sum_le_sum bound).trans
  rw [sum_const,nsmul_eq_mul,card_range]

def masked (b : Forms) (v : ℕ) (f : ℕ → ℕ → ℝ) (i n : ℕ) : ℝ :=
  if v ∣ b.T i n then f i n else 0

theorem exceptionalCost (s : Genuine b v) (p : v.Prime) (f u : ℕ → ℕ → ℝ)
    (m : ℕ) (C : ℝ)
    (bound : ∀ i ∈ range b.k, ∑ n ∈ b.sample m,
        Moment.short (Progression.data m s).test n *
          (if v ∣ b.T i n then (f i n)^2 else 0) ≤ C) :
    let a := (Progression.data m s).test
    let t := fun i n => u i n + masked b v f i n
    |mixed a t t - mixed a u u| ≤
      2 * Real.sqrt (normSq a u * (b.k*C)) + b.k*C := by
  apply perturb (Progression.data m s).test u (masked b v f)
  have value (i n : ℕ) : |masked b v f i n| =
      if v ∣ b.T i n then |f i n| else 0 := by
    unfold masked
    split <;> simp
  unfold normSq
  simp_rw [value]
  exact correction s p f m C bound

theorem scoreIdentity (a : Main.Data) (u : ℝ → ℕ → ℝ) :
    off a u = mixed a.test (fun i n => totalScore a u n i) (fun i n => totalScore a u n i) := by
  unfold off diagonal mixed
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_sub, Grouped.groups, Pairs.distinct]
  rfl

def sample (m v : ℕ) (h : Allowed v) : Main.Data :=
  Progression.data m (chosenSpec v (allowed h))

/-- Exactly two endpoint estimates per label. All labels share v. -/
def Means (m v : ℕ) (h : Allowed v) : Prop :=
  let b := chosen v (allowed h)
  (∀ i ∈ range b.k, mean v (x b m i 2.997)) ∧
  (∀ i ∈ range b.k, mean v (x b m i 2.999))

def Estimate (m : ℕ) : Prop :=
  ∃ v : ℕ, ∃ h : Allowed v, Means m v h ∧ Works (sample m v h)

def Conditions (m : ℕ) : Prop :=
  ∃ r : ℕ, Conductor m r ∧ Distribution m r ∧
    ∀ v (h : Allowed v), Matches r v → (v:ℝ) ≤ Real.exp ((Real.log m)^(0.4:ℝ)) →
      Pairs.Arithmetic (sample m v h) ∧ Pairs.Target (sample m v h)

theorem construct (big : Receipt.cut ≤ m) (hyp : Conditions m) : Estimate m := by
  obtain ⟨r,hr,src,target⟩ := hyp
  obtain ⟨v,h,link,upper⟩ := choosePrime big (candidate hr)
  obtain ⟨arith,signed⟩ := target v h link upper
  refine ⟨v,h,?_,Pairs.combine _ arith signed⟩
  exact ⟨fun _ hi => toEndpoint big link src hi (by norm_num) (by norm_num),
    fun _ hi => toEndpoint big link src hi (by norm_num) (by norm_num)⟩

theorem ticket (big : Receipt.cut ≤ m) (h : Estimate m) : Ticket m := by
  obtain ⟨v,h,⟨left,right⟩,w⟩ := h
  let s := chosenSpec v (allowed h)
  exact ⟨sample m v h,rfl,Progression.harmonics s big,single s big left right,w⟩

theorem gapFromGroups (big : Receipt.cut ≤ m) (h : Estimate m) :
    (∃ z, 29970*m < 80001*z ∧ z+1 ≤ m ∧ G33.Omitted m z) ∧ G33.Safe m := by
  obtain ⟨a,e,ha,hs,hw⟩ := ticket big h
  subst m
  exact Grouped.gap big ha hs hw

theorem h2FromGroups (h : Sampled Estimate) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Receipt.Below Receipt.cut :=
  Grouped.h2 fun m gridM l u => ticket l (h m gridM l u)

theorem conditionalGap (big : Receipt.cut ≤ m) (h : Conditions m) :
    (∃ z, 29970*m < 80001*z ∧ z+1 ≤ m ∧ G33.Omitted m z) ∧ G33.Safe m :=
  gapFromGroups big (construct big h)

theorem conditionalH2 (h : Sampled Conditions) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Receipt.Below Receipt.cut :=
  h2FromGroups fun m gridM l u => construct l (h m gridM l u)

#print axioms conditionalGap
#print axioms conditionalH2
#print axioms correction
#print axioms exceptionalCost
#print axioms scoreIdentity
#print axioms construct
#print axioms ticket
#print axioms gapFromGroups
#print axioms h2FromGroups
end Gap287.G41.Reservation
