import G41Divide
import G41SBVAverage

/-! Charge the new subranges against the original half-allowances.
The main sums still use signed combinations of actual words. -/
noncomputable section
namespace Gap287.G41.Large
open Real Finset Term Rosser
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 3100000

variable {a : Main.Data} {v i j : ℕ} {F : Finset Roots.Assignment}
variable {c : Roots.Assignment → ℝ} {r : Cells.Row} {y : List ℕ}
variable {x : ℝ} {D : Finset ℕ}

private lemma total (f : List ℕ → Request → ℝ) {P : ℝ}
    (pp : 0 ≤ P)
    (h : ∀ req : List ℕ → Request, (∀ t, (req t).z ≤ directEnd) →
      (∑ t ∈ (LogSwap.lists a.v y).filter List.Nodup, |f t (req t)|) ≤ P) :
    |Short.collect a r y f| ≤ 3*P := by
  unfold Short.collect
  apply le_trans (abs_sum_le_sum_abs ..)
  let d := DirectTerms.level a.v r y
  by_cases hp : Price.plus r = true
  · simp only [mix,hp,ite_true]
    exact (h (fun t => up (min directEnd (d t/2)) (d t)) (fun _ => min_le_left ..)).trans
      (by linarith only [pp])
  let u : List ℕ → Request := fun t => ⟨directEnd,d t,true,false⟩
  let w : List ℕ → Request := fun t => up directEnd (d t)
  let z : List ℕ → Request := fun t => ⟨directEnd,d t,false,true⟩
  calc
    _ ≤ ∑ t ∈ (LogSwap.lists a.v y).filter List.Nodup,
         (|f t (u t)| + (|f t (w t)| + |f t (z t)|)) := by
       apply sum_le_sum
       intro t _
       rw [mix,ite_eq_right hp]
       split
       · rw [abs_neg]
         exact (abs_sub ..).trans (add_le_add le_rfl (abs_sub ..))
       rw [abs_zero]
       positivity
    _ ≤ _ := by
       rw [sum_add_distrib,sum_add_distrib]
       linarith only [h u (fun _ => le_rfl),h w (fun _ => le_rfl),h z (fun _ => le_rfl)]

theorem charged (vp : 1 ≤ a.v) (xp : 0 < x) :
    3*(Error.loss x * (1+a.v)^(2*a.b.k)) ≤ allowance a x / 8 := by
  have v := zero_lt_one.trans_le vp
  have ep := show 0 < Error.loss x from mul_pos xp (exp_pos _)
  rw [Term.allowance,Error.exterior]
  have mul : 3*Error.loss x ≤ 10^16*(2*a.v)*Error.loss x/8 := by
    linarith only [mul_le_mul_of_nonneg_right vp ep.le,ep]
  rw [← mul_assoc 3]
  apply (mul_le_mul_of_nonneg_right mul (show 0 ≤ (1+a.v)^(2*a.b.k) by positivity)).trans
  exact le_of_eq (by ring)

variable (g : Setup.Genuine a.b v)
variable (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
variable (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j)
variable (e : Roots.Expansion a v i j F c)
include g big hi hj ne e

theorem costDirect (xp : 0 < x) (dp : ∀ q ∈ D, 0 < q)
    (avg : Short.Average a.b.k D (fun n => Λ n) x x (Error.loss x))
    (sv : ReservedSmall a v) (hr : r ∈ Cells.signedRows) (hy : y ∈ Price.pieces r.bins) :
    |directSum D a v i j F c r y x| ≤ allowance a x / 8 := by
  have vp : 1 ≤ a.v := (Marked.baseHeight a.b big).vp
  refine le_trans (total _ ?_ ?_) (charged vp xp)
  · have := zero_lt_one.trans_le vp
    unfold Error.loss
    positivity
  intro req z
  apply Short.aggregate g hi hj ne e dp avg (LogSwap.cellRange hr hy).2.1
  · intro t h
    have m := (DirectTerms.slots (zero_lt_one.trans_le vp) (mem_filter.mp h).1 hy).2.1
    simpa only [List.length_map] using congrArg List.length m
  intro t h
  exact allowed big sv hr hy (mem_filter.mp h).1 (z t)

theorem costList (xp : 0 < x) (dp : ∀ q ∈ D, 0 < q)
    (avg : Short.Average a.b.k D (Term.count a.v y) x (Term.mass a.v y x) (Error.loss x)) :
    |listSum D a v i j F c y x| ≤ allowance a x / 8 := by
  have vp : 1 ≤ a.v := (Marked.baseHeight a.b big).vp
  have le := Short.aggregate g hi hj ne e (T := {[]}) (req := fun _ => Term.switched)
    dp avg (by decide : 0 ≤ 5) (by simp) (by
      intro t ht
      simp only [mem_singleton] at ht
      subst t
      exact Allowed.empty ..)
  rw [sum_singleton,List.toFinset_nil] at le
  change |listSum D a v i j F c y x| ≤ _ at le
  apply le_trans _ (charged vp xp)
  linarith only [le,abs_nonneg (listSum D a v i j F c y x)]


omit g big hi hj ne e in
private lemma add {A B C U : ℝ} (p : |A| ≤ U / 8) (q : |B| ≤ U / 8) (m : |C| ≤ U/4) :
    |A+B+C| ≤ U/2 := by
  apply (abs_add_le ..).trans
  linarith only [p,q,m,abs_add_le A B]

theorem finishPrime (bv : BV.Input) (xp : 0 < x) (lx : a.v ≤ log x)
    (h : Marked.Height a.b.k (log x))
    (sv : ReservedSmall a v) (hr : r ∈ Cells.signedRows) (hy : y ∈ Price.pieces r.bins)
    (res : |directSum (mainRange x) a v i j F c r y x| ≤ allowance a x / 4) :
    |Short.right a v i j F c r y x| ≤ allowance a x / 2 := by
  rw [divideDirect g big hi e xp lx h sv hr hy]
  refine add ?_ ?_ res
  · apply costDirect g big hi hj ne e xp _ (restrict sdiff_subset (primeEdge bv h xp)) sv hr hy
    exact fun _ hq => (mem_Icc.mp (mem_sdiff.mp hq).1).1
  · apply costDirect g big hi hj ne e xp _
      (removedAvg h xp (lambdaLight xp h.vp)) sv hr hy
    exact fun _ hq => (mem_Icc.mp (mem_sdiff.mp (mem_filter.mp hq).1).1).1

theorem finishList (bv : BV.Input) (xp : 0 < x) (lx : a.v ≤ log x)
    (ux : log x ≤ 2*a.v) (h : Marked.Height a.b.k (log x)) (hy : y ∈ Switched.negativeSet)
    (res : |listSum (mainRange x) a v i j F c y x| ≤ allowance a x / 4) :
    |Short.tail a v i j F c y x| ≤ allowance a x / 2 := by
  have hp : Marked.Height a.b.k a.v := Marked.baseHeight a.b big
  rw [divideProduct g big hi e xp lx h]
  refine add ?_ ?_ res
  · have avg := SBV.average hp xp lx ux (Short.first a.b big bv) hy
    apply costList g big hi hj ne e xp _ (restrict sdiff_subset avg)
    exact fun _ hq => (mem_Icc.mp (mem_sdiff.mp hq).1).1
  · have u := SBV.arrays (zero_lt_one.trans_le hp.vp)
      (edgeData hp xp lx ux).2.2.2.2.1 ⌊x⌋₊ hy
    have l : Light (Term.count a.v y) x (Term.mass a.v y x) :=
      countLight h xp u.positive u.bounded
    apply costList g big hi hj ne e xp _ (removedAvg h xp l)
    exact fun _ hq => (mem_Icc.mp (mem_sdiff.mp (mem_filter.mp hq).1).1).1


#print axioms charged
#print axioms costDirect
#print axioms costList
#print axioms finishPrime
#print axioms finishList
end Gap287.G41.Large
