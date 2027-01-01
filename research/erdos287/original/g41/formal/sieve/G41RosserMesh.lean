import G41RosserScale

/-! Mesh comparison for the sum of the two price curves. The lower
recurrence uses a lag of n+1 on a mesh of width 1/n. The upper one
uses lag n and the mesh value one place ahead. -/
noncomputable section
namespace Gap287.G41.Rosser
open Real Set Price MeasureTheory
set_option maxHeartbeats 2400000

def mean (C : Curves) (x : ℝ) := (C.U x + C.L x)/2
def both (C : Curves) (x : ℝ) := x * mean C x
def mesh (C : Curves) (n m : ℕ) := both C ((m:ℝ)/n+1)

variable {C : Curves} {x y : ℝ} {m n : ℕ}

theorem GlobalLaw.avgCont (e : GlobalLaw C) : Continuous (mean C) :=
  (e.chart.uc.add e.chart.lc).div_const _

theorem GlobalLaw.avgPos (e : GlobalLaw C) (l : 1 ≤ x) : 0 ≤ mean C x := by
  have h : -C.L x ≤ -C.L 1 := e.anti false le_rfl l
  rw [e.chart.lower 1 (by norm_num) (by norm_num)] at h
  unfold mean
  linarith only [h,e.positive l]

theorem GlobalLaw.initial (e : GlobalLaw C) (l : 1 ≤ x) (u : x ≤ 2) : both C x = 1 := by
  rw [both,mean,e.chart.lower _ (by linarith) u,add_zero,← mul_div_assoc,e.chart.upper x l u]
  norm_num

theorem GlobalLaw.avgStep (e : GlobalLaw C) (l : 1 ≤ x) (le : x ≤ y) :
    both C (y+1)-both C (x+1) = ∫ t in x..y, mean C t := by
  have a := e.upper (x+1) (y+1) (by linarith) (by linarith)
  have b := e.lower (x+1) (y+1) (by linarith) (by linarith)
  rw [add_sub_cancel_right,add_sub_cancel_right] at a b
  unfold both mean
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    (e.chart.uc.intervalIntegrable _ _) (e.chart.lc.intervalIntegrable _ _)]
  linarith only [a,b]

theorem GlobalLaw.bothMono (e : GlobalLaw C) (l : 1 ≤ x) (le : x ≤ y) :
    both C x ≤ both C y := by
  have step (u v : ℝ) (u2 : 2 ≤ u) (uv : u ≤ v) : both C u ≤ both C v := by
    have q := e.avgStep (show 1 ≤ u-1 by linarith) (show u-1 ≤ v-1 by linarith)
    rw [sub_add_cancel,sub_add_cancel] at q
    rw [← sub_nonneg,q]
    exact intervalIntegral.integral_nonneg (by linarith) fun t ht => e.avgPos (by linarith [ht.1])
  rcases le_total 2 x with hx|hx
  · exact step _ _ hx le
  rw [e.initial l hx]
  rcases le_total 2 y with hy|hy
  · apply le_trans _ (step 2 y le_rfl hy)
    rw [e.initial (by norm_num) le_rfl]
  rw [e.initial (l.trans le) hy]

theorem GlobalLaw.avgBounds (e : GlobalLaw C) (l : 1 ≤ x) (le : x ≤ y) :
    (y-x)*both C x ≤ y*(both C (y+1)-both C (x+1)) ∧
    x*(both C (y+1)-both C (x+1)) ≤ (y-x)*both C y := by
  have lo : (∫ _ in x..y, both C x) ≤ ∫ t in x..y, y * mean C t := by
    apply intervalIntegral.integral_mono_on le intervalIntegrable_const
      ((e.avgCont.intervalIntegrable _ _).const_mul _)
    intro t ht
    apply (e.bothMono l ht.1).trans
    exact mul_le_mul_of_nonneg_right ht.2 (e.avgPos (l.trans ht.1))
  have hi : (∫ t in x..y, x * mean C t) ≤ ∫ _ in x..y, both C y := by
    apply intervalIntegral.integral_mono_on le ((e.avgCont.intervalIntegrable _ _).const_mul _)
      intervalIntegrable_const
    intro t ht
    apply le_trans _ (e.bothMono (l.trans ht.1) ht.2)
    exact mul_le_mul_of_nonneg_right ht.1 (e.avgPos (l.trans ht.1))
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at lo hi
  rw [e.avgStep l le]
  exact ⟨lo,hi⟩

theorem meshIndex (np : 0 < n) (h : n ≤ m) : mesh C n (m-n) = both C ((m:ℝ)/n) := by
  rw [mesh,Nat.cast_sub h,sub_div,div_self (by positivity),sub_add_cancel]

theorem GlobalLaw.meshStart (e : GlobalLaw C) (np : 0 < n) (h : m ≤ n) :
    mesh C n m = 1 := by
  apply e.initial
  · exact le_add_of_nonneg_left (by positivity)
  have l : (m:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h)
  linarith only [l]

theorem GlobalLaw.meshStep (e : GlobalLaw C) (np : 0 < n) (h : n ≤ m) :
    mesh C n (m-n) ≤ ((m:ℝ)+1)*(mesh C n (m+1)-mesh C n m) ∧
      (m:ℝ)*(mesh C n (m+1)-mesh C n m) ≤ mesh C n (m+1-n) := by
  let x := (m:ℝ)/n
  let y := ((m+1:ℕ):ℝ)/n
  have p : 0 < (n:ℝ) := by exact_mod_cast np
  have l : 1 ≤ x := (one_le_div p).mpr (by exact_mod_cast h)
  have le : x ≤ y := div_le_div_of_nonneg_right (by push_cast;linarith) p.le
  obtain ⟨a,b⟩ := e.avgBounds l le
  have nx : (n:ℝ)*x = m := mul_div_cancel₀ _ p.ne'
  have ny : (n:ℝ)*y = (m:ℝ)+1 := by
    unfold y
    rw [mul_div_cancel₀ _ p.ne',Nat.cast_succ]
  have d : (n:ℝ)*(y-x) = 1 := by rw [mul_sub,nx,ny];ring
  have lo := mul_le_mul_of_nonneg_left a p.le
  have hi := mul_le_mul_of_nonneg_left b p.le
  rw [← mul_assoc,d,one_mul,← mul_assoc,ny] at lo
  rw [← mul_assoc,nx,← mul_assoc,d,one_mul] at hi
  rw [meshIndex np h,meshIndex np (Nat.le_succ_of_le h)]
  exact ⟨lo,hi⟩

#print axioms GlobalLaw.avgCont
#print axioms GlobalLaw.avgPos
#print axioms GlobalLaw.initial
#print axioms GlobalLaw.avgStep
#print axioms GlobalLaw.bothMono
#print axioms GlobalLaw.avgBounds
#print axioms meshIndex
#print axioms GlobalLaw.meshStart
#print axioms GlobalLaw.meshStep
end Gap287.G41.Rosser
