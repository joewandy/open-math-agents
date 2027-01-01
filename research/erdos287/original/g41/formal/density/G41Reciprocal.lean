import G41Abel
import G41LogAtoms

/-! Prime reciprocal masses on the cumulative intervals of a fine cell.
Both possible prime endpoints are paid separately. -/
noncomputable section
namespace Gap287.G41.PrimeMass
open Real Finset MeasureTheory LogSwap intervalIntegral
open scoped Classical
set_option maxHeartbeats 2600000

variable {l r V : ℝ}
def f1 (t : ℝ) := (t*log t)⁻¹

theorem integrand1 (hp : 0 < l) (cut : 1 ≤ log l) :
    (∀ t ∈ Set.Icc l r, DifferentiableAt ℝ f1 t) ∧
    ContinuousOn (deriv f1) (Set.Icc l r) ∧
    (∀ t ∈ Set.Icc l r, 0 ≤ f1 t) ∧ (∀ t ∈ Set.Icc l r, deriv f1 t ≤ 0) ∧
    (∀ t ∈ Set.Icc l r, HasDerivAt (fun u => log (log u)) (f1 t) t) := by
  have high (t) (h : t ∈ Set.Icc l r) : 0 < t ∧ 0 < log t :=
    ⟨hp.trans_le h.1,zero_lt_one.trans_le (cut.trans (log_le_log hp h.1))⟩
  have diff (t) (h : t ∈ Set.Icc l r) :
      HasDerivAt f1 (-(1*log t+t*t⁻¹)/(t*log t)^2) t := by
    obtain ⟨p,q⟩ := high t h
    exact ((hasDerivAt_id' t).mul (hasDerivAt_log p.ne')).inv (mul_pos p q).ne'
  refine ⟨fun t h => (diff _ h).differentiableAt,?_,?_,?_,?_⟩
  · apply ContinuousOn.congr (f := fun t : ℝ => -(1*log t+t*t⁻¹)/(t*log t)^2) _
      (fun t h => (diff _ h).deriv)
    intro t ht
    obtain ⟨p,q⟩ := high t ht
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  · intro t h
    obtain ⟨p,q⟩ := high t h
    exact inv_nonneg.mpr (mul_pos p q).le
  · intro t h
    rw [(diff _ h).deriv]
    obtain ⟨p,q⟩ := high t h
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  · intro t h
    obtain ⟨p,q⟩ := high t h
    simpa only [Function.comp_def,f1,mul_inv_rev] using
      (hasDerivAt_log q.ne').comp t (hasDerivAt_log p.ne')

theorem reciprocal (bv : BV.Input) (v : High V) (lp : 0 < l) (lr : l ≤ r)
    (cut : V/32 ≤ log l) (ratio : log r ≤ 2*log l) :
    |(∑ p ∈ between l r, 1/(p:ℝ)) - (log (log r)-log (log l))| ≤ 4*δ V := by
  have high := (uniform v cut).1.vp
  obtain ⟨d,i,p,n,g⟩ := integrand1 (r := r) lp high
  have int : IntervalIntegrable f1 volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le lr]
    exact fun t h => (d t h).continuousAt.continuousWithinAt
  have val : (∫ t in l..r, f1 t) = log (log r)-log (log l) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [Set.uIcc_of_le lr];exact g) int
  have mul : tested f1 l r = ∑ p ∈ between l r, 1/(p:ℝ) := by
    rw [tested,between,sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases e : k.Prime
    · have ln := log_pos (show (1:ℝ) < k by exact_mod_cast e.one_lt)
      simp only [f1,Marked.theta,if_pos e]
      rw [mul_inv, mul_assoc,inv_mul_cancel₀ ln.ne',mul_one,one_div]
    · simp [Marked.theta,e]
  have low := zero_lt_one.trans_le high
  have b := log_le_log (low.trans_le (log_le_log lp lr)) ratio
  rw [log_mul (by norm_num) low.ne'] at b
  have c : f1 l * l ≤ 1 := by
    rw [f1,mul_inv,mul_right_comm,inv_mul_cancel₀ lp.ne',one_mul]
    exact inv_le_one_of_one_le₀ high
  have a := abel bv v lp lr cut d i p n
  rw [val,mul] at a
  apply a.trans
  rw [mul_comm 4]
  apply mul_le_mul_of_nonneg_left _ (by unfold δ;positivity)
  linarith only [b,c,log_two_lt_d9]

def halfOpen (l r : ℝ) :=
  ((Icc 1 ⌊r⌋₊).filter fun p : ℕ => p.Prime ∧ l ≤ (p:ℝ) ∧ (p:ℝ) < r)

theorem memHalf {p : ℕ} : p ∈ halfOpen l r ↔ p.Prime ∧ l ≤ (p:ℝ) ∧ (p:ℝ) < r := by
  rw [halfOpen,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_Icc.mpr ⟨h.1.pos,Nat.le_floor h.2.2.le⟩,h⟩⟩

theorem memBetween (lp : 0 < l) (rp : 0 < r) {p : ℕ} :
    p ∈ between l r ↔ p.Prime ∧ l < (p:ℝ) ∧ (p:ℝ) ≤ r := by
  simp only [between,mem_filter,mem_Ioc,Nat.floor_lt lp.le,Nat.le_floor_iff rp.le]
  tauto

theorem edge {s t : Finset ℕ} {x : ℝ} (xp : 0 < x)
    (h : ∀ p ∈ s, p ∉ t → (p:ℝ) = x) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (∑ p ∈ t, 1/(p:ℝ)) + 1/x := by
  by_cases sub : s ⊆ t
  · exact (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨p,hp,out⟩ := not_subset.mp sub
  have e := h p hp out
  have sub' : s ⊆ insert p t := by
    intro i hi
    by_cases y : i ∈ t
    · exact mem_insert_of_mem y
    exact mem_insert.mpr (Or.inl (by exact_mod_cast (h i hi y).trans e.symm))
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub' (fun i _ _ => by positivity))
  rw [sum_insert out,e,add_comm]

theorem half (bv : BV.Input) (v : High V) (lp : 0 < l) (lr : l ≤ r)
    (cut : V/32 ≤ log l) (ratio : log r ≤ 2*log l) :
    |(∑ p ∈ halfOpen l r, 1/(p:ℝ)) - (log (log r)-log (log l))| ≤ 5*δ V := by
  have rp := lp.trans_le lr
  have a := edge (s := halfOpen l r) (t := between l r) lp (by
    intro p hp hout
    rw [memHalf] at hp
    rw [memBetween lp rp] at hout
    exact le_antisymm (le_of_not_gt (fun e => hout ⟨hp.1,e,hp.2.2.le⟩)) hp.2.1)
  have b := edge (s := between l r) (t := halfOpen l r) rp (by
    intro p hp hout
    rw [memBetween lp rp] at hp
    rw [memHalf] at hout
    exact le_antisymm hp.2.2 (le_of_not_gt (fun e => hout ⟨hp.1,hp.2.1.le,e⟩)))
  have d : 1/l ≤ δ V := by
    rw [div_le_iff₀ lp,δ,one_div,inv_mul_eq_div]
    exact ample v lp cut
  obtain ⟨x,y⟩ := abs_le.mp (reciprocal bv v lp lr cut ratio)
  rw [abs_le]
  constructor <;> linarith only [a,b,d,one_div_le_one_div_of_le lp lr,x,y]

theorem cumulative (bv : BV.Input) (v : High V) :
    LogSwap.Input V (5*δ V) := by
  intro i lo _ t il it
  let b := (i:ℝ)+1
  let x (y : ℝ) := exp (V*y/1360)
  have vp := zero_lt_one.trans_le v.vp
  have i0 : (80:ℝ) ≤ i := by exact_mod_cast lo
  have tp : 0 < t := by linarith
  have bp : 0 < b := tp.trans_le it
  have xp (y) : 0 < x y := exp_pos _
  have l (y) : log (x y) = V*y/1360 := log_exp _
  have e : (atom V i).filter (fun p => t ≤ point V p) = halfOpen (x t) (x b) := by
    ext p
    rw [mem_filter,memAtom vp,memHalf]
    by_cases h : p.Prime
    · have pp : 0 < (p:ℝ) := by exact_mod_cast h.pos
      rw [← log_le_log_iff (xp _) pp,← log_lt_log_iff pp (xp _),l,l]
      have el : t ≤ point V p ↔ V*t/1360 ≤ log (p:ℝ) := by
        rw [point,le_div_iff₀ vp,div_le_iff₀ (by norm_num)]
        constructor <;> intro a <;> linarith
      have er : point V p < (i:ℝ)+1 ↔ log (p:ℝ) < V*b/1360 := by
        rw [point,div_lt_iff₀ vp,lt_div_iff₀ (by norm_num)]
        unfold b
        constructor <;> intro a <;> linarith
      rw [← el,← er]
      exact ⟨fun z => ⟨z.1.1,z.2,z.1.2.2⟩,fun z => ⟨⟨z.1,il.trans z.2.1,z.2.2⟩,z.2.1⟩⟩
    · simp [h]
  have lr : x t ≤ x b := by
    rw [← log_le_log_iff (xp _) (xp _),l,l]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left it vp.le) (by norm_num)
  have cut : V/32 ≤ log (x t) := by
    rw [l];nlinarith only [vp,i0.trans il]
  have ratio : log (x b) ≤ 2*log (x t) := by
    rw [l,l]
    have g : b ≤ 2*t := by unfold b;linarith
    linarith only [mul_le_mul_of_nonneg_left g vp.le]
  have eq : (∫ x in t..b, 1/x) = log (log (x b)) - log (log (x t)) := by
    rw [integral_one_div_of_pos tp bp,l,l,log_div bp.ne' tp.ne',
      log_div (by positivity) (by norm_num),log_div (by positivity) (by norm_num),
      log_mul vp.ne' bp.ne',log_mul vp.ne' tp.ne']
    ring
  rw [e,eq]
  exact half bv v (xp _) lr cut ratio

#print axioms integrand1
#print axioms reciprocal
#print axioms memHalf
#print axioms memBetween
#print axioms edge
#print axioms half
#print axioms cumulative
end Gap287.G41.PrimeMass
