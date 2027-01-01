import G41Boxes

/-! The actual ordered prime head is a set of consecutive primes on each
overlap window. The complementary weight retains every labelled tuple,
including repeated primes and repeated labels. -/
noncomputable section
namespace Gap287.G41.HB.OrderBox
open Finset Real Overlap Substitution
open scoped Classical
set_option maxHeartbeats 2600000

variable {k j M U L N m p : ℕ} {x V t : ℝ} {z : List ℕ}

def longSet (x t : ℝ) := long (Icc 1 ⌊x⌋₊) (Thin.delta x) t
def shortSet (V x : ℝ) (j : ℕ) (t : ℝ) :=
  short (bin V j) x (Thin.Y x) (Thin.delta x) t

def sample (M U L N : ℕ) (a K : ℕ → ℝ) :=
  ∑ m ∈ Icc M U, a m * ∑ p ∈ (Icc L N).filter Nat.Prime, K (m*p)

structure Frame (x : ℝ) (M U L N : ℕ) : Prop where
  mp : 1 ≤ M
  mu : M ≤ U
  thin : (U:ℝ) < exp (Thin.delta x)*M
  four : U ≤ 4*M
  lp : L.Prime
  np : N.Prime
  ln : L ≤ N
  lo : 0.0588*log x < log L
  hi : log N < 0.221*log x
  spread : (N:ℝ)/exp ((log x)^(0.05:ℝ)) ≤ L
  low : 256*Thin.Y x < (M:ℝ)*L
  top : (U:ℝ)*N < x

theorem large (h : Marked.Height k (log x)) : (10:ℝ)^24 ≤ log x := by
  rw [← log_le_log_iff (by positivity) (zero_lt_one.trans_le h.vp),log_pow,Nat.cast_ofNat]
  nlinarith only [h.guard,h.kp,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

theorem tail (vp : 0 < V) (hy : j::z ∈ Switched.negativeSet) :
    1 ≤ z.length ∧ z.length ≤ 16 ∧
    (∀ b ∈ z, 4 ≤ b ∧ b ≤ 64) ∧
    ∀ m, Term.count V z m ∈ Set.Icc (0:ℝ) (10^16) := by
  have pr := List.mem_toFinset.mp (mem_filter.mp hy).1
  have len := (Reverse.fullRange.mp pr).2.2.1
  obtain ⟨_,up,g⟩ := profileSize pr
  rw [List.length_cons] at len up
  refine ⟨by omega,by omega,fun b hb => g b (.tail _ hb),fun m => ?_⟩
  exact ⟨SBV.countPos _ _ _,SBV.countBound vp (by omega)
    (fun b hb => (g b (.tail _ hb)).1) m⟩

theorem longEq (x t : ℝ) :
    longSet x t = Icc (max 1 ⌈exp (t-Thin.delta x)⌉₊)
      (min ⌊x⌋₊ (⌈exp t⌉₊-1)) := longIcc (by decide : 0 < 1) _ _

private lemma headPrime (vp : 0 < V) (hp : p ∈ shortSet V x j t) : p.Prime :=
  ((memBin vp).mp (mem_filter.mp hp).1).1

private lemma convex (vp : 0 < V) (xp : 0 < x)
    (hl : L ∈ shortSet V x j t) (hn : N ∈ shortSet V x j t)
    (pr : p.Prime) (pl : L ≤ p) (pn : p ≤ N) :
    p ∈ shortSet V x j t := by
  have yp : 0 < Thin.Y x := div_pos xp (exp_pos _)
  have low : (L:ℝ) ≤ p := Nat.cast_le.mpr pl
  have high : (p:ℝ) ≤ N := Nat.cast_le.mpr pn
  obtain ⟨bl,a,_⟩ := (memShort (headPrime vp hl).pos _ xp yp _ _).mp hl
  obtain ⟨bn,_,d⟩ := (memShort (headPrime vp hn).pos _ xp yp _ _).mp hn
  apply (memShort pr.pos _ xp yp _ _).mpr
  refine ⟨?_,a.trans_le low,high.trans d⟩
  rw [memBin vp,Reverse.physicalInterval vp] at bl bn ⊢
  exact ⟨pr,bl.2.1.trans low,high.trans_lt bn.2.2⟩

/-- L and N are actual primes, even when the bin boundaries are integral. -/
theorem shortEq (vp : 0 < V) (xp : 0 < x) (h : (shortSet V x j t).Nonempty) :
    shortSet V x j t =
      (Icc ((shortSet V x j t).min' h) ((shortSet V x j t).max' h)).filter Nat.Prime := by
  ext p
  rw [mem_filter,mem_Icc]
  exact ⟨fun hp => ⟨⟨min'_le _ _ hp,le_max' _ _ hp⟩,headPrime vp hp⟩,
    fun hp => convex vp xp (min'_mem _ h) (max'_mem _ h) hp.2 hp.1.1 hp.1.2⟩

theorem inside (vp : 0 < V) (xp : 0 < x) (hm : m ∈ longSet x t)
    (hp : p ∈ shortSet V x j t) :
    256*Thin.Y x < (m:ℝ)*p ∧ (m:ℝ)*p < x := by
  have yp : 0 < Thin.Y x := div_pos xp (exp_pos _)
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr (headPrime vp hp).pos
  obtain ⟨im,a,b⟩ := mem_filter.mp hm
  obtain ⟨_,c,d⟩ := mem_filter.mp hp
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp im).1
  rw [← log_lt_log_iff (by positivity : 0 < 256*Thin.Y x) (mul_pos mp pp),
    ← log_lt_log_iff (mul_pos mp pp) xp,log_mul mp.ne' pp.ne']
  constructor <;> linarith only [a,b,c,d]

theorem spread (vp : 0 < V) (xp : 0 < x) (h : Marked.Height k (log x))
    (hl : L ∈ shortSet V x j t) (hn : N ∈ shortSet V x j t) :
    (N:ℝ)/exp ((log x)^(0.05:ℝ)) ≤ L := by
  have lp : (0:ℝ) < L := Nat.cast_pos.mpr (headPrime vp hl).pos
  have np : (0:ℝ) < N := Nat.cast_pos.mpr (headPrime vp hn).pos
  have yp : 0 < Thin.Y x := div_pos xp (exp_pos _)
  have u := (mem_filter.mp hl).2.1
  have v := (mem_filter.mp hn).2.2
  rw [log_mul (by norm_num) yp.ne',Thin.Y,log_div xp.ne' (exp_pos _).ne',log_exp] at u
  rw [← log_le_log_iff (div_pos np (exp_pos _)) lp,log_div np.ne' (exp_pos _).ne',log_exp]
  linarith only [u,v,(Thin.delta_le h).1,log_nonneg (by norm_num : (1:ℝ) ≤ 256),
    rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.04:ℝ) ≤ 0.05)]

theorem frame (vp : 0 < V) (xp : 0 < x) (h : Marked.Height k (log x))
    (cap : V ≤ log x) (near : log x ≤ (1+0.0000000001)*V)
    (low : 4 ≤ j) (high : j ≤ 14)
    (e : longSet x t = Icc M U) (mu : M ≤ U)
    (hl : L ∈ shortSet V x j t) (hn : N ∈ shortSet V x j t) (ln : L ≤ N) :
    Frame x M U L N := by
  have ma : M ∈ longSet x t := by rw [e]; exact mem_Icc.mpr ⟨le_rfl,mu⟩
  have ua : U ∈ longSet x t := by rw [e]; exact mem_Icc.mpr ⟨mu,le_rfl⟩
  obtain ⟨im,_,b⟩ := mem_filter.mp ma
  obtain ⟨iu,c,_⟩ := mem_filter.mp ua
  have mp := (mem_Icc.mp im).1
  have mr : (0:ℝ) < M := Nat.cast_pos.mpr mp
  have ur : (0:ℝ) < U := Nat.cast_pos.mpr (mem_Icc.mp iu).1
  have th : (U:ℝ) < exp (Thin.delta x)*M := by
    rw [← log_lt_log_iff ur (by positivity),log_mul (exp_pos _).ne' mr.ne',log_exp]
    linarith only [b,c]
  have four : U ≤ 4*M := by
    have f := (exp_le_exp.mpr (Thin.delta_le h).2).trans
      (show exp 1 ≤ 4 by linarith only [exp_one_lt_d9])
    exact_mod_cast th.le.trans (mul_le_mul_of_nonneg_right f mr.le)
  have ls := Ordered.sizes vp cap near low high (mem_filter.mp hl).1
  have ns := Ordered.sizes vp cap near low high (mem_filter.mp hn).1
  exact ⟨mp,mu,th,four,ls.1,ns.1,ln,ls.2.1,ns.2.2,spread vp xp h hl hn,
    (inside vp xp ma hl).1,(inside vp xp ua hn).2⟩

theorem Frame.product (e : Frame x M U L N) :
    256 * Thin.Y x < (M:ℝ)*N ∧ (M:ℝ)*N < x :=
  ⟨e.low.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e.ln) (Nat.cast_nonneg _)),
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.mu) (Nat.cast_nonneg _)).trans_lt e.top⟩

theorem Frame.size (e : Frame x M U L N) :
    0.0588*log x < log N ∧ log N < 0.221*log x :=
  ⟨e.lo.trans_le (log_le_log (Nat.cast_pos.mpr e.lp.pos) (Nat.cast_le.mpr e.ln)),e.hi⟩

theorem Frame.lower (e : Frame x M U L N) (h : Marked.Height k (log x)) :
    0.05 * log x ≤ log ((L-1:ℕ):ℝ) := by
  have t := e.lp.two_le
  have p : (0:ℝ) < ((L-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have d : (L:ℝ) ≤ 2 * ((L-1:ℕ):ℝ) := by exact_mod_cast (show L ≤ 2*(L-1) by omega)
  have l := log_le_log (Nat.cast_pos.mpr e.lp.pos) d
  rw [log_mul (by norm_num) p.ne'] at l
  linarith only [e.lo,l,log_two_lt_d9,large h]

/-- A single signed box becomes an exact rectangle. Empty windows vanish. -/
theorem classify (vp : 0 < V) (xp : 0 < x) (h : Marked.Height k (log x))
    (cap : V ≤ log x) (near : log x ≤ (1+0.0000000001)*V) (low : 4 ≤ j) (high : j ≤ 14)
    (t : ℝ) (a K : ℕ → ℝ) :
    let S := piece (Icc 1 ⌊x⌋₊) (bin V j) x (Thin.Y x) (Thin.delta x) t
      (fun m p => a m * K (m*p))
    S = 0 ∨ ∃ M U L N, Frame x M U L N ∧ S = sample M U L N a K := by
  let P := longSet x t
  let Q := shortSet V x j t
  change (∑ m ∈ P, ∑ p ∈ Q, a m * K (m*p)) = 0 ∨ _
  by_cases hp : P.Nonempty
  · by_cases hq : Q.Nonempty
    · let M := max 1 ⌈exp (t-Thin.delta x)⌉₊
      let U := min ⌊x⌋₊ (⌈exp t⌉₊-1)
      have pu : P = Icc M U := longEq _ _
      have mu : M ≤ U := by rw [pu] at hp; exact nonempty_Icc.mp hp
      refine Or.inr ⟨M,U,Q.min' hq,Q.max' hq,frame vp xp h cap near low high pu mu
        (min'_mem Q hq) (max'_mem Q hq) (min'_le _ _ (max'_mem Q hq)),?_⟩
      have qs : Q = (Icc (Q.min' hq) (Q.max' hq)).filter Nat.Prime := shortEq vp xp hq
      change (∑ m ∈ P, ∑ p ∈ Q, a m * K (m*p)) = _
      unfold sample
      conv_lhs => rw [pu,qs]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
    left
    rw [not_nonempty_iff_eq_empty.mp hq]
    simp
  left
  rw [not_nonempty_iff_eq_empty.mp hp,sum_empty]

#print axioms large
#print axioms tail
#print axioms shortEq
#print axioms spread
#print axioms frame
#print axioms Frame.product
#print axioms Frame.size
#print axioms Frame.lower
#print axioms classify
end Gap287.G41.HB.OrderBox
end
