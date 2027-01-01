import G41CenterList
import G41CenterEdge
import G41HBOverlap

/-! Only rectangular sums remain. The bound for each window is Y,
which is smaller than the original tolerance. The short prime, the other
ordered slots, the linear logarithm and all signed assignments remain
in the corresponding sums. -/
noncomputable section
namespace Gap287.G41.Boxes
open Finset Real Center Thin HB HB.Overlap
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2900000

def prime (x : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ b ∈ active x (Y x) j, (TypeI x j b ∨ TypeII x j b) →
    ∀ t ∈ cuts x (Y x) (delta x) j b, |rectangle x (Y x) (delta x) j b K t| ≤ Y x

def ordered (V x : ℝ) (y : List ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ j z, y = j::z → 4 ≤ j → j ≤ 14 →
    ∀ t ∈ nodes (Icc 1 ⌊x⌋₊) (Substitution.bin V j) x (Y x) (delta x),
      |piece (Icc 1 ⌊x⌋₊) (Substitution.bin V j) x (Y x) (delta x) t
        (fun m p => Term.count V z m * K (m*p))| ≤ Y x

variable {a : Main.Data} {x V : ℝ} {k j : ℕ} {y : List ℕ} {K : ℕ → ℝ}

theorem outer (v : 1 ≤ a.v) (h : Marked.Height k (log x)) (xp : 0 < x)
    (pay : Cheap a x K) :
    log x * ((∑ n ∈ Icc 1 ⌊256*Y x⌋₊, |K n|) +
      ∑ n ∈ band x (Y x) (delta x), |K n|) + Error.loss x ≤ Term.allowance a x/8 :=
  costed v h xp K pay (fun _ u => (mem_filter.mp (mem_filter.mp u).1).1)
    (fun _ u => (mem_filter.mp u).2)

theorem primeBound (v : 1 ≤ a.v) (h : Marked.Height k (log x)) (xp : 0 < x)
    (pay : Cheap a x K) (p : prime x K) :
    |run (fun n => Λ n) x K| ≤ Term.allowance a x/8 := by
  have l : 1000 ≤ log x := by linarith only [huge h]
  have hx : 1 < x := by
    by_contra! e
    linarith only [l,log_nonpos xp.le e]
  have yp : 0 < Y x := div_pos xp (exp_pos _)
  apply (Overlap.reduction hx l (Thin.scale h xp).1 (delta_le h).1 K yp.le p).trans
  apply le_trans _ (outer v h xp pay)
  refine add_le_add le_rfl (payWindows h xp ?_ ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (HB.count_le hx.le) (by norm_num)
  · unfold scaleCount
    positivity
  linarith only [l,log_two_lt_d9]

def shrink (x : ℝ) (K : ℕ → ℝ) (n : ℕ) := weight x (Y x) (delta x) n * K n

theorem shrinkCost (xp : 0 < x) (h : Marked.Height k (log x))
    (w : ℕ → ℝ) (wt : ∀ n, w n ∈ Set.Icc (0:ℝ) (log x)) (K : ℕ → ℝ) :
    |run w x K - run w x (shrink x K)| ≤ log x *
      ((∑ n ∈ Icc 1 ⌊256*Y x⌋₊, |K n|) + ∑ n ∈ band x (Y x) (delta x), |K n|) := by
  let D := Icc 1 ⌊256*Y x⌋₊
  let B := band x (Y x) (delta x)
  let U := Icc 1 ⌊x⌋₊
  have q := zero_le_one.trans h.vp
  have yp : 0 < Y x := div_pos xp (exp_pos _)
  have dp := (delta_le h).1
  unfold run
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ = ∑ n ∈ U ∩ (D ∪ B), |w n * K n - w n * shrink x K n| := by
      symm
      apply sum_subset inter_subset_left
      intro n hn hu
      have no : n ∉ D ∪ B := fun m => hu (mem_inter.mpr ⟨hn,m⟩)
      have large : 256*Y x < (n:ℝ) := lt_of_not_ge fun e =>
        no (mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,Nat.le_floor e⟩))
      have id := oneWeight xp yp dp (mem_filter.mpr ⟨hn,large⟩)
        (fun u => no (mem_union_right _ u))
      simp [shrink,id]
    _ ≤ ∑ n ∈ U ∩ (D ∪ B), log x * |K n| := by
      apply sum_le_sum
      intro n _
      obtain ⟨a,b⟩ := unitWeight x (Y x) dp n
      obtain ⟨r,s⟩ := wt n
      rw [show w n*K n-w n*shrink x K n = w n * (1-weight x (Y x) (delta x) n)*K n by
        unfold shrink;ring,abs_mul,abs_of_nonneg (mul_nonneg r (sub_nonneg.mpr b))]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right r (sub_le_self _ a)).trans s) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ q
      apply (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => abs_nonneg _)).trans
      have u : (∑ n ∈ D ∪ B, |K n|) + ∑ n ∈ D ∩ B, |K n| =
          (∑ n ∈ D, |K n|) + ∑ n ∈ B, |K n| := sum_union_inter
      change _ ≤ (∑ n ∈ D, |K n|) + ∑ n ∈ B, |K n|
      rw [← u]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem smoothPair (vp : 0 < V) (xp : 0 < x) (j : ℕ) (z : List ℕ) (K : ℕ → ℝ) :
    run (Term.count V (j::z)) x (shrink x K) =
      ∑ m ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ Substitution.bin V j,
        weight x (Y x) (delta x) (m*p) * (Term.count V z m*K (m*p)) := by
  have c : ∀ n, ⌊x⌋₊ < n → shrink x K n = 0 := by
    intro n hn
    have h : n ∉ span x (Y x) := fun b => hn.not_ge (mem_Icc.mp (mem_filter.mp b).1).2
    rw [shrink,zeroWeight xp (Nat.zero_le _ |>.trans_lt hn) h,zero_mul]
  rw [run,Ordered.pair vp j z _ c]
  refine sum_congr rfl fun m _ => sum_congr rfl fun p _ => ?_
  unfold shrink
  ring

theorem orderedCore (vp : 0 < V) (h : Marked.Height k (log x)) (xp : 0 < x)
    (m : y ∈ Switched.negativeSet) (p : ordered V x y K) :
    |run (Term.count V y) x (shrink x K)| ≤ Error.loss x := by
  obtain ⟨j,z,rfl,l,u⟩ := Ordered.head m
  have yp : 0 < Y x := div_pos xp (exp_pos _)
  have q := zero_le_one.trans h.vp
  have hs (n : ℕ) (e : n ∈ Icc 1 ⌊x⌋₊) : (0:ℝ) ≤ log n ∧ log n ≤ 0+log x := by
    obtain ⟨a,b⟩ := mem_Icc.mp e
    rw [zero_add]
    exact ⟨log_nonneg (by exact_mod_cast a), log_le_log (Nat.cast_pos.mpr a)
      ((Nat.cast_le.mpr b).trans (Nat.floor_le xp.le))⟩
  obtain ⟨w,jp,jc,eq⟩ := mixture (Q:=Substitution.bin V j)
    (fun _ e => (mem_Icc.mp e).1) (fun _ e => ((Substitution.memBin vp).mp e).1.pos)
    x (Y x) (delta_le h).1 q hs
  rw [smoothPair vp xp,eq]
  apply (abs_sum_le_sum_abs ..).trans
  have e := payWindows h xp (d:=1) (b:=log x) (by
    have t : 1 ≤ (1+2*log x)^8 := one_le_pow₀ (by linarith only [q])
    linarith only [t]) zero_le_one le_rfl
  rw [one_mul] at e
  apply le_trans _ ((mul_le_mul_of_nonneg_right jc yp.le).trans e)
  rw [sum_mul]
  refine sum_le_sum fun t ht => ?_
  rw [abs_mul,abs_of_nonneg (jp _ ht)]
  exact mul_le_mul_of_nonneg_left (p j z rfl l u t ht) (jp _ ht)

theorem orderedBound (v : 1 ≤ a.v) (h : Marked.Height k (log x)) (xp : 0 < x)
    (pay : Cheap a x K) (m : y ∈ Switched.negativeSet) (p : ordered a.v x y K) :
    |run (Term.count a.v y) x K| ≤ Term.allowance a x/8 := by
  have vp := zero_lt_one.trans_le v
  have u (n) : Term.count a.v y n ∈ Set.Icc (0:ℝ) (log x) := by
    obtain ⟨l,r⟩ := Ordered.rates vp m n
    exact ⟨l,r.trans (huge h)⟩
  have e := abs_sub_le (run (Term.count a.v y) x K) (run (Term.count a.v y) x (shrink x K)) 0
  rw [sub_zero,sub_zero] at e
  exact e.trans ((add_le_add (shrinkCost xp h _ u K) (orderedCore vp h xp m p)).trans
    (outer v h xp pay))

#print axioms outer
#print axioms primeBound
#print axioms shrinkCost
#print axioms smoothPair
#print axioms orderedCore
#print axioms orderedBound
end Gap287.G41.Boxes
