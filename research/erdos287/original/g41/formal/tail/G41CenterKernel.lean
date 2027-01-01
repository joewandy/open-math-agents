import G41CenterCost
import G41TailCharge

/-! Signed coefficients on the original root assignments. The outer
linear functional is common to the two weights. -/
noncomputable section
namespace Gap287.G41.Center
open Finset Large Term Rosser
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2800000

def correction (a : Main.Data) (i : ℕ) (wt : ℕ → ℝ) (x m : ℝ) (q : ℕ) :=
  (adjusted x wt (Setup.F a.b i) (a.b.T i a.b.r) q - m)/(q.totient:ℝ)

def charge (a : Main.Data) (v i : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (J : Finset ℕ)
    (wt : ℕ → ℝ) (x m : ℝ) (r : Request) :=
  ∑ A ∈ F, c A * ∑ w ∈ words a v r A,
    if CRT.modulus a.b i A (primes w J) ∈ mainRange x then
      Word.sign w.1 w.2 * correction a i wt x m (CRT.modulus a.b i A (primes w J))
    else 0

/-- This coefficient does not depend on the input arithmetic function. -/
def test (a : Main.Data) (i j : ℕ) (A : Roots.Assignment) (Y : Finset ℕ) (n : ℕ) :=
  (if CRT.Gate a.b i j A Y n then (1:ℝ) else 0) -
    (if n ≡ a.b.T i a.b.r [MOD Setup.F a.b i] ∧ n.Coprime (CRT.modulus a.b i A Y) then
       ((Setup.F a.b i).totient:ℝ)/((CRT.modulus a.b i A Y).totient:ℝ) else 0)

def kernel (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (J : Finset ℕ) (x : ℝ) (r : Request) (n : ℕ) :=
  ∑ A ∈ F, c A * ∑ w ∈ words a v r A,
    if CRT.modulus a.b i A (primes w J) ∈ mainRange x then
      Word.sign w.1 w.2 * test a i j A (primes w J) n
    else 0

def run (wt : ℕ → ℝ) (x : ℝ) (K : ℕ → ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, wt n * K n

variable {a : Main.Data} {v i j L : ℕ} {F : Finset Roots.Assignment}
variable {c : Roots.Assignment → ℝ} {J : Finset ℕ} {A : Roots.Assignment}
variable {wt : ℕ → ℝ} {x m : ℝ} {r : Request} {w : Term.Pair} {y : List ℕ}

theorem entry :
    run wt x (test a i j A J) =
      (∑ n ∈ CRT.zone a.b i j A J x, wt n) -
        adjusted x wt (Setup.F a.b i) (a.b.T i a.b.r) (CRT.modulus a.b i A J) /
          ((CRT.modulus a.b i A J).totient:ℝ) := by
  unfold run test CRT.zone adjusted Marked.classSet
  rw [filter_filter]
  simp only [mul_sub,sum_sub_distrib,sum_filter,mul_sum,sum_div]
  congr 1
  · refine sum_congr rfl fun n _ => ?_
    split <;> simp
  refine sum_congr rfl fun n _ => ?_
  split <;> ring

theorem expand :
    Short.within (mainRange x) a v i j F c J wt x m r =
      run wt x (kernel a v i j F c J x r) + charge a v i F c J wt x m r := by
  unfold Short.within Short.portion run kernel charge
  simp only [mul_sum]
  conv_rhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  conv_rhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases e : CRT.modulus a.b i A (primes w J) ∈ mainRange x
  · simp only [ite_eq_left e,item,correction]
    have u : (∑ n ∈ Icc 1 ⌊x⌋₊, wt n *
        (c A * (Word.sign w.1 w.2 * test a i j A (primes w J) n))) =
        c A * Word.sign w.1 w.2 * run wt x (test a i j A (primes w J)) := by
      rw [run,mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      ring
    rw [u,entry]
    ring
  simp [e]

variable {D : Finset ℕ} {r' : Cells.Row}
private lemma rotate {T : Finset (List ℕ)} (req : List ℕ → Request)
    (E : ℕ → ℝ) :
    (∑ t ∈ T, ∑ A ∈ F, |c A| * ∑ w ∈ words a v (req t) A, ∑ d ∈ D,
       if CRT.modulus a.b i A (primes w t.toFinset) = d then E d else 0) =
    ∑ d ∈ D, (∑ t ∈ T, ∑ A ∈ F, ∑ w ∈ words a v (req t) A,
       if CRT.modulus a.b i A (primes w t.toFinset) = d then |c A| else 0) * E d := by
  conv_rhs =>
    enter [2,d]
    rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs =>
    enter [2,d]
    rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  conv_rhs =>
    enter [2,d]
    rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun d _ => by split <;> simp


theorem total (f : List ℕ → Request → ℝ) {P : ℝ}
    (pp : 0 ≤ P)
    (h : ∀ req : List ℕ → Request, (∀ t, (req t).z ≤ directEnd) →
      (∑ t ∈ (LogSwap.lists a.v y).filter List.Nodup, |f t (req t)|) ≤ P) :
    |Short.collect a r' y f| ≤ 3*P := by
  unfold Short.collect
  apply le_trans (abs_sum_le_sum_abs ..)
  let d := DirectTerms.level a.v r' y
  by_cases hp : Price.plus r' = true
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


abbrev Context (a : Main.Data) (i : ℕ) (x : ℝ) :=
  Scale a.b.k a.v x (Setup.F a.b i) (a.b.T i a.b.r)

variable (s : Context a i x)

def Part (a : Main.Data) (i : ℕ) (wt : ℕ → ℝ) (x m : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ x → |correction a i wt x m q| ≤ cost x q

variable (hi : i ∈ a.test.labels) (e : Roots.Expansion a v i j F c)
include s hi e

theorem aggregate {T : Finset (List ℕ)} {req : List ℕ → Request}
    (h : Part a i wt x m)
    (len : L ≤ 5) (tlen : ∀ t ∈ T, t.length = L)
    (ok : ∀ t ∈ T, Allowed a v (req t) t.toFinset) :
    (∑ t ∈ T, |charge a v i F c t.toFinset wt x m (req t)|) ≤
      Error.loss x * (1+a.v)^(2*a.b.k) := by
  have u := range_bound s.pos s.last.vp
  have v0 := zero_lt_one.trans_le s.last.vp
  have xp := s.pos
  have cp (d) : 0 ≤ cost x d := by unfold cost cutoff; positivity
  calc
    _ ≤ ∑ t ∈ T, ∑ A ∈ F, |c A| * ∑ w ∈ words a v (req t) A, ∑ d ∈ mainRange x,
       if CRT.modulus a.b i A (primes w t.toFinset) = d then cost x d else 0 := by
        apply sum_le_sum
        intro t _
        unfold charge
        apply le_trans (abs_sum_le_sum_abs ..)
        apply sum_le_sum
        intro A _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply (abs_sum_le_sum_abs ..).trans
        refine sum_le_sum fun w _ => ?_
        rw [sum_ite_eq]
        split
        · rename_i f
          rw [abs_mul,Word.sign,abs_pow,abs_neg,abs_one,one_pow,one_mul]
          obtain ⟨p,d⟩ := mem_Icc.mp (u f)
          exact h _ p ((Nat.cast_le.mpr d).trans (Nat.floor_le xp.le))
        simp
    _ = ∑ d ∈ mainRange x, (∑ t ∈ T, ∑ A ∈ F, ∑ w ∈ words a v (req t) A,
       if CRT.modulus a.b i A (primes w t.toFinset) = d then |c A| else 0) * cost x d :=
      rotate req (cost x)
    _ ≤ ∑ d ∈ mainRange x, Marked.loss a.b.k d * cost x d * (1+a.v)^(2*a.b.k) := by
        apply sum_le_sum
        intro d hd
        rw [mul_right_comm (Marked.loss ..)]
        exact mul_le_mul_of_nonneg_right
          (Short.mult hi e (mem_Icc.mp (u hd)).1 len tlen ok) (cp _)
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (complete s.last xp u)
          (by rw [two_mul,pow_add];exact mul_self_nonneg _)

omit s hi e in
theorem collect {K : List ℕ → Request → ℕ → ℝ} :
    Short.collect a r' y (fun t u => run wt x (K t u) + charge a v i F c t.toFinset wt x m u) =
      run wt x (fun n => Short.collect a r' y (fun t u => K t u n)) +
        Short.collect a r' y (fun t => charge a v i F c t.toFinset wt x m) := by
  unfold Short.collect run
  conv_rhs => lhs; simp only [mul_sum]; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold mix
  split
  · rfl
  split
  · simp only [mul_neg,mul_sub,sum_neg_distrib,sum_sub_distrib]
    ring
  simp


def directKernel (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (r : Cells.Row) (y : List ℕ) (x : ℝ) (n : ℕ) :=
  Short.collect a r y fun t u => kernel a v i j F c t.toFinset x u n

def listKernel (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (x : ℝ) :=
  kernel a v i j F c ∅ x Term.switched

theorem direct (bv : BV.Input)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (sv : ReservedSmall a v) (hr : r' ∈ Cells.signedRows) (hy : y ∈ Price.pieces r'.bins) :
    |directSum (mainRange x) a v i j F c r' y x -
      run (fun n => Λ n) x (directKernel a v i j F c r' y x)| ≤ allowance a x/8 := by
  have vp := s.height.vp
  have xp := s.pos
  have hp : Part a i (fun n => Λ n) x x := fun _ => prime s bv
  change |(Short.collect a r' y fun t u => Short.within (mainRange x) a v i j F c
    t.toFinset (fun n => Λ n) x x u) - _| ≤ _
  unfold directKernel
  simp only [expand]
  rw [collect,add_sub_cancel_left]
  refine le_trans (total _ ?_ ?_) (charged vp xp)
  · have := zero_lt_one.trans_le vp
    unfold Error.loss
    positivity
  intro req z
  apply aggregate s hi e hp (LogSwap.cellRange hr hy).2.1
  · intro t h
    have u := (DirectTerms.slots (zero_lt_one.trans_le vp) (mem_filter.mp h).1 hy).2.1
    simpa only [List.length_map] using congrArg List.length u
  intro t h
  exact allowed big sv hr hy (mem_filter.mp h).1 (z t)

theorem list (h : Short.First a.b.k a.v) (hy : y ∈ Switched.negativeSet) :
    |listSum (mainRange x) a v i j F c y x -
      run (Term.count a.v y) x (listKernel a v i j F c x)| ≤ allowance a x/8 := by
  have hp : Part a i (Term.count a.v y) x (Term.mass a.v y x) := fun _ => product s h hy
  rw [listSum,listKernel,expand,add_sub_cancel_left]
  have le := aggregate s hi e (T := {[]}) (req := fun _ => Term.switched)
    hp (by decide : 0 ≤ 5) (by simp) (by
      intro t ht
      simp only [mem_singleton] at ht
      subst t
      exact Allowed.empty ..)
  rw [sum_singleton,List.toFinset_nil] at le
  apply le_trans _ (charged s.height.vp s.pos)
  exact le.trans (le_mul_of_one_le_left ((abs_nonneg _).trans le) (by norm_num))


#print axioms entry
#print axioms expand
#print axioms total
#print axioms aggregate
#print axioms collect
#print axioms direct
#print axioms list
end Gap287.G41.Center
