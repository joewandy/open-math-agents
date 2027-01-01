import G41HBWindowI
import G41Boxes

/-! Partition the nonsmooth factor of a Type I window into four consecutive
intervals of ratio four. There is no loss at a shared endpoint. -/
noncomputable section
namespace Gap287.G41.HB.Windows
open Finset Real
open scoped Classical
set_option maxHeartbeats 1500000

variable {x t : ℝ} {N i j k : ℕ} {b : Box x j} {K : ℕ → ℝ}

def Smooth (x : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ b ∈ active x (Thin.Y x) j, TypeI x j b →
    ∀ f, WindowI.Smooth f → ∀ t ∈ Overlap.cuts x (Thin.Y x) (Thin.delta x) j b,
    |∑ n ∈ Icc (WindowI.loV x j b (Thin.Y x) (Thin.delta x) t) (WindowI.hiV x j b t),
      WindowI.coeff x j b n *
      ∑ m ∈ Icc (WindowI.loU x j b (Thin.delta x) t) (WindowI.hiU x j b t),
        f m * K (m*n)| ≤ Thin.Y x

def base (N i : ℕ) := 4^i*N

def strip (S : Finset ℕ) (N i : ℕ) := S ∩ Ico (base N i) (base N (i+1))

theorem base_step (N i : ℕ) : base N (i+1) = 4*base N i := by
  rw [base,base,pow_succ]
  ac_rfl

theorem base_bounds (N : ℕ) (hi : i ∈ range 4) : N ≤ base N i ∧ base N i ≤ 64*N := by
  have h : i ≤ 3 := by have := mem_range.mp hi; omega
  exact ⟨Nat.le_mul_of_pos_left N (by positivity : 0 < (4:ℕ)^i),
    Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) h)⟩

theorem strip_range (S : Finset ℕ) (N i : ℕ) :
    strip S N i ⊆ Icc (base N i) (4*base N i) := by
  intro n hn
  obtain ⟨a,c⟩ := mem_Ico.mp (mem_inter.mp hn).2
  rw [base_step] at c
  exact mem_Icc.mpr ⟨a,c.le⟩

theorem strips (S : Finset ℕ) (N k : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range k, ∑ n ∈ strip S N i, f n) =
      ∑ n ∈ S ∩ Ico N (base N k), f n := by
  induction k with
  | zero => simp [base]
  | succ k ih =>
    have lo : N ≤ base N k := Nat.le_mul_of_pos_left N (by positivity : 0 < (4:ℕ)^k)
    have hu : base N k ≤ base N (k+1) := by rw [base_step]; omega
    have d : Disjoint (S ∩ Ico N (base N k)) (strip S N k) := by
      rw [disjoint_left]
      intro n hn hm
      exact not_lt_of_ge (mem_Ico.mp (mem_inter.mp hm).2).1 (mem_Ico.mp (mem_inter.mp hn).2).2
    rw [sum_range_succ,ih,← sum_union d]
    congr 1
    ext n
    by_cases h : n ∈ S
    · simp only [strip,mem_union,mem_inter,mem_Ico,h,true_and]
      omega
    simp [strip,h]

theorem splitFour {S : Finset ℕ} (hp : 0 < N) (h : S ⊆ Icc N (128*N)) (f : ℕ → ℝ) :
    (∑ n ∈ S, f n) = ∑ i ∈ range 4, ∑ n ∈ strip S N i, f n := by
  rw [strips]
  refine congrArg (fun T => ∑ n ∈ T, f n) (inter_eq_left.mpr ?_).symm
  intro n hn
  obtain ⟨a,c⟩ := mem_Icc.mp (h hn)
  exact mem_Ico.mpr ⟨a,by unfold base; omega⟩

def testSet (x : ℝ) (j : ℕ) (b : Box x j) (t : ℝ) :=
  Icc (WindowI.loV x j b (Thin.Y x) (Thin.delta x) t) (WindowI.hiV x j b t)

def Four (x : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ b ∈ active x (Thin.Y x) j, TypeI x j b →
    ∀ f, WindowI.Smooth f → ∀ t ∈ Overlap.cuts x (Thin.Y x) (Thin.delta x) j b,
    ∀ i ∈ range 4,
    |∑ n ∈ strip (testSet x j b t) (WindowI.N x j b) i, WindowI.coeff x j b n *
      ∑ m ∈ Icc (WindowI.loU x j b (Thin.delta x) t) (WindowI.hiU x j b t),
        f m * K (m*n)| ≤ Thin.Y x/4

theorem Four.smooth (h : Four x K) : Smooth x K := by
  intro j hj hj4 b hb hi f hf t ht
  have e := (WindowI.ranges hj hj4 hi (Thin.Y x) (Thin.delta x) t).2.2
  rw [splitFour (WindowI.positiveN x j b) (Icc_subset_Icc e.1 e.2)]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (h j hj hj4 b hb hi f hf t ht)).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

#print axioms base_bounds
#print axioms strip_range
#print axioms strips
#print axioms splitFour
#print axioms Four.smooth
end Gap287.G41.HB.Windows
end
