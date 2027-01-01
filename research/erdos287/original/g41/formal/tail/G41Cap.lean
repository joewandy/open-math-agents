import G41Remainder

/-! Complete modulus and endpoint ranges. Every bound below holds
on the original labelled support before estimating discrepancies. -/
noncomputable section
namespace Gap287.G41.Large
open Finset Real Term Rosser Setup Length
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 3200000

variable {a : Main.Data} {v i j : ℕ} {A : Roots.Assignment}
variable {r : Cells.Row} {t y : List ℕ} {x : ℝ} {w : Term.Pair} {q : Request}

theorem fixedBound (g : Genuine a.b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) :
    0 < F a.b i ∧ (F a.b i:ℝ) ≤ exp (a.v^(0.005:ℝ)) := by
  have fp : 0 < F a.b i := Nat.mul_pos (slopeRange a.b hi).1
    ((Nat.zero_le _).trans_lt g.interval.2)
  refine ⟨fp,(log_le_iff_le_exp (Nat.cast_pos.mpr fp)).mp ?_⟩
  exact ((g.fixedBudget hi).trans (absorbsF a.b big)).le

theorem marksProduct {V : ℝ} (vp : 0 < V) (pos : ∀ p ∈ t, 0 < p) :
    (t.prod:ℝ) = exp ((Draws.logs V t).sum * V) := by
  induction t with
  | nil => simp [Draws.logs]
  | cons p t ih =>
    have hp : 0 < p := pos _ List.mem_cons_self
    have u := ih (fun r h => pos _ (List.mem_cons_of_mem _ h))
    rw [List.prod_cons, Nat.cast_mul, u, show Draws.logs V (p::t) =
      log (p:ℝ)/V :: Draws.logs V t by rfl, List.sum_cons, add_mul, div_mul_cancel₀ _ vp.ne',
      exp_add, exp_log (Nat.cast_pos.mpr hp)]

theorem height {s : ℝ} (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) (l : 1 ≤ s) (u : s ≤ 3) :
    0 < Setup.x a.b a.M i s ∧ a.v ≤ log (Setup.x a.b a.M i s) ∧
    log (Setup.x a.b a.M i s) ≤ 2*a.v := by
  obtain ⟨pos,_,up⟩ := Short.sizes a.b big hi l u
  have bp := endpoint a.b (show 0 < a.M by have := Forms.large big;omega)
  exact ⟨pos,log_le_log bp (endpointBounds a.b big hi l u).1,up⟩


theorem tiny {k : ℕ} {V : ℝ} (h : Marked.Height k V) :
    V^(0.005:ℝ) ≤ 0.000000001*V := by
  nlinarith only [h.large,h.pay,h.small]

structure Bounded (a : Main.Data) (v : ℕ) (t : List ℕ) (q : Request) (b : ℝ) : Prop where
  marks : Allowed a v q t.toFinset
  unique : t.Nodup
  pos : 0 < q.d
  first : q.late = false → 2*q.z ≤ q.d
  total : q.d+(Draws.logs a.v t).sum ≤ b

theorem direct (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (sv : ReservedSmall a v) (hr : r ∈ Cells.signedRows) (hy : y ∈ Price.pieces r.bins)
    (ht : t ∈ (LogSwap.lists a.v y).filter List.Nodup) (z : q.z ≤ directEnd)
    (level : q.d = DirectTerms.level a.v r y t)
    (first : q.late = false → 2*q.z ≤ q.d) :
    Bounded a v t q 0.57158 := by
  obtain ⟨m,n⟩ := mem_filter.mp ht
  obtain ⟨c,l,_⟩ := DirectTerms.certified (V := a.v) (Length.logPower a.b big) hr hy m
  refine ⟨allowed big sv hr hy m z,n,by linarith only [level,l],first,?_⟩
  rw [level,DirectTerms.level,sub_add_cancel]
  exact c.budget.2

theorem reversed (a : Main.Data) (v : ℕ) : Bounded a v [] switched 0.56986 := by
  refine ⟨Allowed.empty a v _,List.nodup_nil,?_,?_,?_⟩ <;>
    norm_num [switched,up,reverseLevel,Draws.logs]

theorem cap {b : ℝ} (g : Genuine a.b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) (ok : Roots.Valid a v i j A)
    (c : Bounded a v t q b) (m : w ∈ words a v q A) :
    let Q := CRT.modulus a.b i A (primes w t.toFinset)
    0 < Q ∧ (Q:ℝ) ≤ exp ((b + 0.025004001)*a.v) := by
  have h : Marked.Height a.b.k a.v := Marked.baseHeight a.b big
  have vp := zero_lt_one.trans_le h.vp
  refine ⟨CRT.positive g hi (supported c.marks ok m),?_⟩
  obtain ⟨hs,hl⟩ := mem_product.mp m
  have z := Word.directSize vp c.pos c.first ok (mem_filter.mp hs).1 hl t.toFinset
  have e : (∏ p ∈ t.toFinset, p) = t.prod := by
    simpa using List.prod_toFinset (fun p => p) c.unique
  rw [Short.wordModulus c.marks ok m,Nat.cast_mul]
  refine (mul_le_mul (fixedBound g big hi).2 z (by positivity) (exp_pos _).le).trans ?_
  rw [e, marksProduct vp (fun p hp => (c.marks.marks _ (List.mem_toFinset.mpr hp)).1.pos),
    ← exp_add,← exp_add]
  exact exp_le_exp.mpr (by linarith only [tiny h,mul_le_mul_of_nonneg_right c.total vp.le])

theorem within {b : ℝ} (g : Genuine a.b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) (ok : Roots.Valid a v i j A)
    (c : Bounded a v t q b) (ub : b ≤ 0.57158) (m : w ∈ words a v q A)
    (xp : 0 < x) (lx : a.v ≤ log x) :
    CRT.modulus a.b i A (primes w t.toFinset) ∈ Icc 1 ⌊x^(0.596585:ℝ)⌋₊ := by
  obtain ⟨p,l⟩ := cap g big hi ok c m
  have vp : 0 < a.v := Length.logPower a.b big
  refine mem_Icc.mpr ⟨p,Nat.le_floor (l.trans ?_)⟩
  rw [rpow_def_of_pos xp,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ub vp.le,lx,vp]


#print axioms fixedBound
#print axioms marksProduct
#print axioms height
#print axioms tiny
#print axioms direct
#print axioms reversed
#print axioms cap
#print axioms within
end Gap287.G41.Large
