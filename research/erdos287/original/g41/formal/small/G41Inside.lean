import G41Range
import G41SmallBudget

/-! The direct sieve uses one or three signed terms at a level that
depends on the actual ordered marks. The reversed sieve uses just one.
Here each term is restricted to the complete moduli that have already
been paid for. -/
noncomputable section
namespace Gap287.G41.Short
open Finset Term Rosser
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 3400000

variable {a : Main.Data} {v i j : ℕ}
variable {F : Finset Roots.Assignment} {c : Roots.Assignment → ℝ}
variable {r : Cells.Row} {y : List ℕ} {x : ℝ}

def collect (a : Main.Data) (r : Cells.Row) (y : List ℕ) (f : List ℕ → Request → ℝ) :=
  ∑ t ∈ (LogSwap.lists a.v y).filter List.Nodup,
    mix (Price.plus r) (DirectTerms.level a.v r y t) (f t)

def left (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (r : Cells.Row) (y : List ℕ) (x : ℝ) :=
  collect a r y fun t => within (Marked.moduli 1 x) a v i j F c t.toFinset
    (fun n => Λ n) x x

def right (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (r : Cells.Row) (y : List ℕ) (x : ℝ) :=
  collect a r y fun t => beyond (Marked.moduli 1 x) a v i j F c t.toFinset
    (fun n => Λ n) x x

def initial (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (t : List ℕ) (x : ℝ) :=
  within (small a.v) a v i j F c ∅ (Term.count a.v t) x (Term.mass a.v t x) Term.switched

def tail (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (t : List ℕ) (x : ℝ) :=
  beyond (small a.v) a v i j F c ∅ (Term.count a.v t) x (Term.mass a.v t x) Term.switched

theorem separate :
    prime a v i j F c r y x = left a v i j F c r y x + right a v i j F c r y x := by
  unfold prime atPrime left right collect
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold mix
  split
  · exact Short.split ..
  split
  · simp only [Short.split (Marked.moduli 1 x),id_eq]
    ring
  simp

theorem separateProduct (t : List ℕ) :
    atProduct a v i j F c t x = initial a v i j F c t x + tail a v i j F c t x :=
  Short.split ..

private lemma three (f : List ℕ → Request → ℝ) {P : ℝ}
    (pp : 0 ≤ P)
    (h : ∀ req : List ℕ → Request, (∀ t, (req t).z ≤ directEnd) →
      (∑ t ∈ (LogSwap.lists a.v y).filter List.Nodup, |f t (req t)|) ≤ P) :
    |collect a r y f| ≤ 3*P := by
  unfold collect
  apply le_trans (abs_sum_le_sum_abs ..)
  let d := DirectTerms.level a.v r y
  by_cases hp : Price.plus r = true
  · simp only [mix,hp,if_true]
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
       rw [mix,if_neg hp]
       split
       · rw [abs_neg]
         exact (abs_sub ..).trans (add_le_add le_rfl (abs_sub ..))
       rw [abs_zero]
       positivity
    _ ≤ _ := by
       rw [sum_add_distrib,sum_add_distrib]
       linarith only [h u (fun _ => le_rfl),h w (fun _ => le_rfl),h z (fun _ => le_rfl)]

variable (g : Setup.Genuine a.b v)
variable (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
variable (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j)
variable (e : Roots.Expansion a v i j F c)
include g big hi hj ne e

theorem paidPrime (bv : BV.Input) (xp : 0 < x) (ht : Marked.Height a.b.k (Real.log x))
    (sv : ReservedSmall a v) (hr : r ∈ Cells.signedRows) (hy : y ∈ Price.pieces r.bins) :
    |left a v i j F c r y x| ≤ allowance a x / 2 := by
  have vp : 1 ≤ a.v := (Marked.baseHeight a.b big).vp
  refine le_trans (three _ ?_ ?_) (fit vp xp (primeFits ht xp))
  · have := zero_lt_one.trans_le vp
    unfold Marked.allowance
    positivity
  intro req z
  apply aggregate g hi hj ne e (fun q hq => (Marked.memModuli.mp hq).1.1)
    (primeAverage bv ht xp) (LogSwap.cellRange hr hy).2.1
  · intro t h
    have m := (DirectTerms.slots (zero_lt_one.trans_le vp) (mem_filter.mp h).1 hy).2.1
    simpa only [List.length_map] using congrArg List.length m
  intro t h
  exact allowed big sv hr hy (mem_filter.mp h).1 (z t)

theorem paidProduct (t : List ℕ) (xp : 0 < x)
    (l : 1 ≤ Real.log x) (u : Real.log x ≤ 2*a.v) (h : Short.switched a.b.k a.v t x) :
    |initial a v i j F c t x| ≤ allowance a x / 2 := by
  have b : Marked.Height a.b.k a.v := Marked.baseHeight a.b big
  have d : ∀ q ∈ small a.v, 0 < q := fun _ hq => (mem_Icc.mp hq).1
  have le := aggregate g hi hj ne e (T := {[]}) (req := fun _ => Term.switched)
    d h (by decide : 0 ≤ 5) (by simp) (by
      intro t ht
      simp only [mem_singleton] at ht
      subst t
      exact Allowed.empty ..)
  rw [sum_singleton,List.toFinset_nil] at le
  change |initial a v i j F c t x| ≤ _ at le
  apply le_trans _ (fit b.vp xp (slotFits b xp l u))
  linarith only [le,abs_nonneg (initial a v i j F c t x)]

#print axioms separate
#print axioms separateProduct
#print axioms paidPrime
#print axioms paidProduct
end Gap287.G41.Short
