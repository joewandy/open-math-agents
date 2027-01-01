import G41LogLayer

/-! The number of integer levels reached by a nonnegative test differs
from the test by less than one. Scaling this observation proves a uniform
comparison for every continuous monotone test, with either sign. -/
noncomputable section
namespace Gap287.G41.LogSwap
open Finset Real MeasureTheory
set_option maxHeartbeats 3000000

variable {V ε : ℝ} {i : ℕ} {N : ℕ} {f g : ℝ → ℝ}

private def staircase (N : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ j ∈ Icc 1 N, layer f j x

private lemma close {x : ℝ} (p : 0 ≤ f x) (h : f x ≤ N) :
    |f x - staircase N f x| ≤ 1 := by
  have l := Nat.floor_le p
  have le : ⌊f x⌋₊ ≤ N := by exact_mod_cast l.trans h
  have e : ((Icc 1 N).filter fun j : ℕ => (j:ℝ) ≤ f x) = Icc 1 ⌊f x⌋₊ := by
    ext j
    rw [mem_filter,mem_Icc,mem_Icc,← Nat.le_floor_iff p]
    omega
  unfold staircase layer
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel,
    abs_of_nonneg (sub_nonneg.mpr l)]
  linarith only [Nat.lt_floor_add_one (f x)]

theorem sampleError (vp : 0 < V) (src : Input V ε) (small : ε ≤ 1/100)
    (lo : 80 ≤ i) (hi : i < 340) {C : ℝ} (cp : 0 ≤ C)
    (near : ∀ t ∈ Set.Icc (i:ℝ) (i+1), |f t - g t| ≤ C) :
    |sample V i f - sample V i g| ≤ C := by
  rw [sample,sample,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b := sample V i (fun _ => 1)*C)
  · rw [sample,sum_mul]
    apply sum_le_sum
    intro p hp
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(p:ℝ)),mul_one]
    exact mul_le_mul_of_nonneg_left (near _ (within vp hp)) (by positivity)
  exact mul_le_of_le_one_left cp (sampleMass vp src small lo hi)

private lemma areaError (lo : 80 ≤ i) (ff : Fits i f) (gf : Fits i g)
    (near : ∀ t ∈ Set.Icc (i:ℝ) (i+1), |f t - g t| ≤ 1) :
    |area i f - area i g| ≤ 1 := by
  have ip : (80:ℝ) ≤ i := by exact_mod_cast lo
  rw [area,area,← intervalIntegral.integral_sub ff gf,← Real.norm_eq_abs]
  apply le_trans (b := (1:ℝ) * |(i:ℝ)+1-i|) _ (by simp)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Set.uIoc_of_le (by linarith : (i:ℝ) ≤ i+1)] at ht
  have tp : 1 ≤ t := by linarith only [ip,ht.1]
  rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le tp)]
  exact div_le_self (abs_nonneg _) tp |>.trans (near _ ⟨ht.1.le,ht.2⟩)

/-- Sum the CDF bounds for the first N positive levels. -/
private lemma steps (vp : 0 < V) (src : Input V ε) (ep : 0 ≤ ε) (lo : 80 ≤ i)
    (hi : i < 340) (fc : Continuous f) (fm : MonotoneOn f (Set.Icc (i:ℝ) (i+1)))
    (N : ℕ) :
    Fits i (staircase N f) ∧
    |sample V i (staircase N f) - area i (staircase N f)| ≤ (N:ℝ)*ε := by
  let F := fun (j : ℕ) (t : ℝ) => layer f j t/t
  have fit (j : ℕ) : IntervalIntegrable (F j) volume (i:ℝ) ((i:ℝ)+1) :=
    (layerDiff vp src ep lo hi fc fm j).1
  have e : (fun t => staircase N f t/t) = ∑ j ∈ Icc 1 N, F j := by
    funext t
    simp only [staircase,sum_div,Finset.sum_apply,F]
  constructor
  · unfold Fits
    rw [e]
    exact IntervalIntegrable.sum _ (fun j _ => fit j)
  have s : sample V i (staircase N f) = ∑ j ∈ Icc 1 N, sample V i (layer f j) := by
    simp only [sample,staircase,mul_sum]
    rw [sum_comm]
  have r : area i (staircase N f) = ∑ j ∈ Icc 1 N, area i (layer f j) := by
    simp only [area,staircase,sum_div]
    exact intervalIntegral.integral_finsetSum (f := F) (fun j _ => fit j)
  rw [s,r,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b := ∑ _j ∈ Icc 1 N, ε)
  · exact sum_le_sum fun j _ => (layerDiff vp src ep lo hi fc fm j).2
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

private lemma nonnegative (vp : 0 < V) (src : Input V ε) (ep : 0 ≤ ε) (small : ε ≤ 1/100)
    (lo : 80 ≤ i) (hi : i < 340) (fc : Continuous f)
    (fm : MonotoneOn f (Set.Icc (i:ℝ) (i+1)))
    (u : ∀ t ∈ Set.Icc (i:ℝ) (i+1), 0 ≤ f t ∧ f t ≤ N) :
    |sample V i f - area i f| ≤ (N:ℝ)*ε+2 := by
  have near (t) (ht : t ∈ Set.Icc (i:ℝ) (i+1)) :
      |f t - staircase N f t| ≤ 1 := close (u _ ht).1 (u _ ht).2
  obtain ⟨fit,r⟩ := steps vp src ep lo hi fc fm N
  have ip : (80:ℝ) ≤ i := by exact_mod_cast lo
  obtain ⟨sl,su⟩ := abs_le.mp (sampleError vp src small lo hi zero_le_one near)
  obtain ⟨tl,tu⟩ := abs_le.mp (areaError lo (fitsOf (by linarith) fc) fit near)
  obtain ⟨rl,ru⟩ := abs_le.mp r
  rw [abs_le]
  constructor <;> linarith only [sl,su,tl,tu,rl,ru]

private lemma scaleSample (V : ℝ) (i : ℕ) (n : ℝ) (f : ℝ → ℝ) :
    sample V i (fun x => n*(f x+2)) =
      n * (sample V i f + 2 * sample V i (fun _ => 1)) := by
  simp only [sample,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring

private lemma scaleArea (ip : 0 < (i:ℝ)) (n : ℝ) (fc : Continuous f) :
    area i (fun x => n*(f x+2)) = n * (area i f + 2 * area i (fun _ => 1)) := by
  have e (x : ℝ) : n*(f x+2)/x = n*(f x/x+2*(1/x)) := by ring
  simp only [area,e]
  have u := fitsOf ip (continuous_const (y := (1:ℝ)))
  unfold Fits at u
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (fitsOf ip fc) (u.const_mul 2),intervalIntegral.integral_const_mul]

theorem monotoneTest (vp : 0 < V) (src : Input V ε) (ep : 0 ≤ ε) (small : ε ≤ 1/100)
    (lo : 80 ≤ i) (hi : i < 340) (fc : Continuous f)
    (fm : MonotoneOn f (Set.Icc (i:ℝ) (i+1)))
    (u : ∀ t ∈ Set.Icc (i:ℝ) (i+1), |f t| ≤ 2) :
    |sample V i f - area i f| ≤ 6*ε := by
  have ip : (80:ℝ) ≤ i := by exact_mod_cast lo
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (|sample V i f - area i f| - 6*ε))
  have big := (div_lt_iff₀ (sub_pos.mpr bad)).mp hn
  let F := fun t => (n:ℝ)*(f t+2)
  have cont : Continuous F := continuous_const.mul (fc.add continuous_const)
  have mono : MonotoneOn F (Set.Icc (i:ℝ) (i+1)) := by
    intro s hs t ht le
    exact mul_le_mul_of_nonneg_left (add_le_add (fm hs ht le) le_rfl) (Nat.cast_nonneg n)
  have cap (t) (ht : t ∈ Set.Icc (i:ℝ) (i+1)) :
      0 ≤ F t ∧ F t ≤ ((4*n:ℕ):ℝ) := by
    obtain ⟨a,b⟩ := abs_le.mp (u t ht)
    unfold F
    push_cast
    rw [mul_comm 4]
    exact ⟨mul_nonneg (by positivity) (by linarith),
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩
  have h := nonnegative vp src ep small lo hi cont mono cap
  unfold F at h
  rw [scaleSample,scaleArea (i := i) (by linarith) _ fc] at h
  push_cast at h
  obtain ⟨l,r⟩ := abs_le.mp h
  obtain ⟨a,b⟩ := abs_le.mp (massDiff vp src lo hi)
  have al := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) n)
  have bl := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) n)
  rcases le_total 0 (sample V i f - area i f) with p|p
  · rw [abs_of_nonneg p] at big
    linarith only [big,r,al]
  rw [abs_of_nonpos p] at big
  linarith only [big,l,bl]

#print axioms sampleError
#print axioms monotoneTest
end Gap287.G41.LogSwap
