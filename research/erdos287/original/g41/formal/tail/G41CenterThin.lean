import G41CenterKernel

/-! For the low endpoint and short boundary windows it is cheaper to
count ordinary residue classes than to estimate a global square norm.
The weights on the thin interval may have either sign. -/
noncomputable section
namespace Gap287.G41.Thin
open Real Finset Center Term Large
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 3000000

def width (x : ℝ) := x / (cutoff (log x))^2

def Band (x : ℝ) (s : Finset ℕ) : Prop :=
  s ⊆ Icc 1 ⌊x⌋₊ ∧ ∃ m : ℕ, ∀ n ∈ s, m ≤ n ∧ ((n-m:ℕ):ℝ) ≤ width x

def Lives (x : ℝ) (wt : ℕ → ℝ) (S : Finset ℕ) : Prop :=
  Band x S ∧ (∀ n : ℕ, |wt n| ≤ log x) ∧ ∀ n : ℕ, n ∉ S → wt n = 0

variable {x : ℝ} {w : ℕ → ℝ} {S : Finset ℕ} {q k a0 : ℕ}
variable {a : Main.Data} {i j v L : ℕ} {F : Finset Roots.Assignment} {c : Roots.Assignment → ℝ}

theorem width_bound (h : Marked.Height k (log x)) (xp : 0 < x) :
    x^(0.99:ℝ) ≤ width x ∧ width x ≤ x ∧ 256*(x / exp ((log x)^(0.04:ℝ))) ≤ width x := by
  have p := zero_lt_one.trans_le h.vp
  have small := h.small
  have l : (log x)^(0.03:ℝ) ≤ (log x)^(0.1:ℝ) :=
    rpow_le_rpow_of_exponent_le h.vp (by norm_num)
  have w : 100000*(log x)^(0.03:ℝ) ≤ (log x)^(0.04:ℝ) := by
    apply (mul_le_mul_of_nonneg_right h.large.le
      (rpow_pos_of_pos p (0.03:ℝ)).le).trans
    rw [← rpow_add p]
    exact rpow_le_rpow_of_exponent_le h.vp (by norm_num)
  have t : 1 ≤ (log x)^(0.03:ℝ) := one_le_rpow h.vp (by norm_num)
  unfold width cutoff
  refine ⟨?_,?_,?_⟩
  all_goals
    rw [← log_le_log_iff (by positivity) (by positivity)]
    repeat' first | rw [log_div (by positivity) (by positivity)] |
      rw [log_mul (by positivity) (by positivity)] | rw [log_pow] | rw [log_rpow xp] | rw [log_exp]
    push_cast
    linarith only [small,t,w,l,log_le_self (by norm_num : (0:ℝ) ≤ 256)]

theorem range (h : Marked.Height k (log x)) (xp : 0 < x) (m : q ∈ mainRange x) :
    0 < q ∧ (q:ℝ) ≤ width x := by
  have a := mem_Icc.mp (mem_sdiff.mp (mem_filter.mp m).1).1
  have u := (one_le_exp (zero_le_one.trans h.vp)).trans_eq (exp_log xp)
  refine ⟨a.1,((Nat.cast_le.mpr a.2).trans (Nat.floor_le (by positivity))).trans ?_⟩
  exact (rpow_le_rpow_of_exponent_le u (by norm_num : (0.596585:ℝ) ≤ 0.99)).trans
    (width_bound h xp).1

theorem count {S : Finset ℕ} {d : ℝ} (m : ℕ) (b : ∀ n ∈ S, m ≤ n ∧ ((n-m:ℕ):ℝ) ≤ d)
    (_qp : 0 < q) (qd : (q:ℝ) ≤ d) (t : ℕ) :
    (↑(S.filter fun n => n ≡ t [MOD q]).card:ℝ) * q ≤ 2*d := by
  let s := S.filter fun n => n ≡ t [MOD q]
  have inj : Set.InjOn (fun n => (n-m)/q) s := by
    intro n hn r hr e
    have c : n ≡ r [MOD q] :=
      (mem_filter.mp hn).2.trans (mem_filter.mp hr).2.symm
    have w : (n-m) % q = (r-m) % q := by
      apply Nat.ModEq.add_left_cancel' m
      rw [Nat.add_sub_of_le (b n (mem_filter.mp hn).1).1,
        Nat.add_sub_of_le (b r (mem_filter.mp hr).1).1]
      exact c
    have y := Nat.mod_add_div (n-m) q
    change (n-m)/q = (r-m)/q at e
    rw [w,e,Nat.mod_add_div] at y
    have pn := (b n (mem_filter.mp hn).1).1
    have pr := (b r (mem_filter.mp hr).1).1
    omega
  have u : s.card ≤ ⌊d⌋₊ / q + 1 := by
    rw [← card_image_of_injOn inj]
    apply le_trans _ (card_range _).le
    apply card_le_card
    intro r hr
    obtain ⟨n,h,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_floor (b n (mem_filter.mp h).1).2)))
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) (Nat.cast_nonneg (α:=ℝ) q)).trans
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← Nat.cast_mul,two_mul]
  exact add_le_add ((Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans
    (Nat.floor_le ((Nat.cast_nonneg _).trans qd))) qd


theorem absolute (l : Lives x w S) (lx : 1 ≤ log x) (qp : 0 < q) (qd : (q:ℝ) ≤ width x)
    (t : ℕ) :
    |Marked.prior w q t x| ≤ 2*log x*width x / (q.totient:ℝ) := by
  obtain ⟨⟨sub,m,b⟩,bound,off⟩ := l
  have p := zero_lt_one.trans_le lx
  have eq : Marked.prior w q t x = ∑ n ∈ S with n ≡ t [MOD q], w n := by
    symm
    apply sum_subset
    · exact fun n hn => mem_filter.mpr ⟨sub (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
    exact fun n hn hn' => off n (fun h => hn' (mem_filter.mpr ⟨h,(mem_filter.mp hn).2⟩))
  rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum fun n _ => bound n).trans
  rw [sum_const,nsmul_eq_mul,le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr qp))]
  have z := count m b qp qd t
  rw [mul_right_comm]
  have c := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le q))
    (Nat.cast_nonneg (α:=ℝ) (S.filter fun n => n ≡ t [MOD q]).card)).trans z
  exact (mul_le_mul_of_nonneg_right c p.le).trans_eq (by ring)

theorem average (l : Lives x w S) (h : Marked.Height k (log x)) (xp : 0 < x) :
    Short.Average k (mainRange x) w x 0 (Error.loss x) := by
  have p := zero_lt_one.trans_le h.vp
  refine ⟨cost x,?_,complete h xp (range_bound xp h.vp)⟩
  intro q hq
  refine ⟨by unfold cost Large.cutoff;positivity,?_⟩
  intro t _
  obtain ⟨qp,qd⟩ := range h xp hq
  rw [zero_div,sub_zero]
  apply (absolute l h.vp qp qd t).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have cp : 1 ≤ cutoff (log x) := one_le_exp (by positivity)
  rw [width,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith only [cp]) (le_self_pow₀ cp (by decide))

theorem part (l : Lives x w S) (u : Context a i x) : Part a i w x 0 := by
  have lp := zero_lt_one.trans_le u.last.vp
  have xp := u.pos
  have hp := zero_lt_one.trans_le u.height.vp
  obtain ⟨⟨_,m,b⟩,bound,off⟩ := l
  have fp : ((Setup.F a.b i).totient:ℝ) ≤ cutoff (log x) := by
    apply (Nat.cast_le.mpr (Nat.totient_le _)).trans
    apply u.fs.trans
    exact exp_le_exp.mpr ((rpow_le_rpow hp.le u.lo (by norm_num : (0:ℝ) ≤ 0.005)).trans
      (rpow_le_rpow_of_exponent_le u.last.vp (by norm_num)))
  intro q _ _
  let T := (Marked.classSet (Setup.F a.b i) (a.b.T i a.b.r) x).filter (fun n => n.Coprime q)
  have z : |∑ n ∈ T, w n| ≤ 2*width x*log x := by
    have one : (1:ℝ) ≤ width x :=
      (one_le_rpow ((one_le_exp lp.le).trans_eq (exp_log xp)) (by norm_num)).trans
        (width_bound u.last xp).1
    have eq : ∑ n ∈ T ∩ S, w n = ∑ n ∈ T, w n :=
      sum_subset inter_subset_left fun n hn h => off n (fun s => h (mem_inter.mpr ⟨hn,s⟩))
    have v := count (S:=S) m b (show 0 < (1:ℕ) by decide) (by simpa using one) 1
    have a : (S.filter fun n => n ≡ 1 [MOD 1]) = S := by ext; simp [Nat.ModEq,Nat.mod_one]
    rw [a,Nat.cast_one,mul_one] at v
    rw [← eq]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum fun n _ => bound n).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans v) lp.le
  unfold correction adjusted cost
  rw [sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),
    abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Setup.F a.b i).totient)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (mul_le_mul fp z (abs_nonneg _) (by unfold cutoff;positivity)).trans_eq
  have cp : 0 < cutoff (log x) := exp_pos _
  rw [width]
  field_simp


def choose (x : ℝ) (S : Finset ℕ) (K : ℕ → ℝ) (n : ℕ) :=
  if n ∈ S then (if 0 ≤ K n then log x else -log x) else 0

theorem sign (lx : 1 ≤ log x) (b : Band x S) (K : ℕ → ℝ) :
    Lives x (choose x S K) S ∧ run (choose x S K) x K = log x * ∑ n ∈ S, |K n| := by
  have p := zero_le_one.trans lx
  refine ⟨⟨b,?_,by intro n hn; simp [choose,hn]⟩,?_⟩
  · intro n
    unfold choose
    split
    · split <;> simp [abs_of_nonneg p]
    simpa using p
  rw [run,mul_sum]
  symm
  apply Eq.trans _ (sum_subset (f:=fun n => choose x S K n * K n) b.1
    fun n _ hn => by simp [choose,hn])
  apply sum_congr rfl
  intro n hn
  by_cases z : 0 ≤ K n
  · simp [choose,hn,z,abs_of_nonneg z]
  rw [abs_of_neg (lt_of_not_ge z)]
  simp [choose,hn,z]

theorem low (h : Marked.Height k (log x)) (xp : 0 < x) :
    Band x (Icc 1 ⌊256 * (x / exp ((log x)^(0.04:ℝ)))⌋₊) := by
  have z := width_bound h xp
  refine ⟨Icc_subset_Icc le_rfl (Nat.floor_mono (z.2.2.trans z.2.1)),0,?_⟩
  intro n hn
  rw [Nat.sub_zero]
  exact ⟨Nat.zero_le _,(Nat.cast_le.mpr (mem_Icc.mp hn).2).trans
    ((Nat.floor_le (by positivity)).trans z.2.2)⟩

theorem bill (vp : 1 ≤ a.v) (xp : 0 < x) :
    6*(Error.loss x * (1+a.v)^(2*a.b.k)) ≤ allowance a x / 1000000 := by
  have v0 := zero_lt_one.trans_le vp
  have ep := show 0 < Error.loss x from mul_pos xp (exp_pos _)
  rw [Term.allowance,Error.exterior]
  have mul : 6*Error.loss x ≤ 10^16*(2*a.v)*Error.loss x/1000000 := by
    linarith only [mul_le_mul_of_nonneg_right vp ep.le,ep]
  rw [← mul_assoc 6]
  apply (mul_le_mul_of_nonneg_right mul (show 0 ≤ (1+a.v)^(2*a.b.k) by positivity)).trans
  exact le_of_eq (by ring)

variable (u : Context a i x) (g : Setup.Genuine a.b v)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j)
    (e : Roots.Expansion a v i j F c)
include u g hi hj ne e

theorem all {T : Finset (List ℕ)} {req : List ℕ → Request} (l : Lives x w S)
    (len : L ≤ 5) (tlen : ∀ t ∈ T, t.length = L)
    (ok : ∀ t ∈ T, Allowed a v (req t) t.toFinset) :
    (∑ t ∈ T, |run w x (kernel a v i j F c t.toFinset x (req t))|) ≤
      2*(Error.loss x * (1+a.v)^(2*a.b.k)) := by
  have b := Short.aggregate g hi hj ne e
    (fun q hq => (range u.last u.pos hq).1) (average l u.last u.pos) len tlen ok
  have d := Center.aggregate u hi e (part l u) len tlen ok
  rw [two_mul]
  apply le_trans _ (add_le_add b d)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rw [expand]
  exact (abs_le.mpr (by
    have a := abs_le.mp (abs_sub
      (run w x (kernel a v i j F c t.toFinset x (req t)) +
       charge a v i F c t.toFinset w x 0 (req t)) (charge a v i F c t.toFinset w x 0 (req t)))
    rw [add_sub_cancel_right] at a
    exact a))

theorem prime {r : Cells.Row} {y : List ℕ} (b : Band x S)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (sv : ReservedSmall a v) (hr : r ∈ Cells.signedRows) (hy : y ∈ Price.pieces r.bins) :
    log x * (∑ n ∈ S, |directKernel a v i j F c r y x n|) ≤ allowance a x/1000000 := by
  obtain ⟨l,d⟩ := sign u.last.vp b (directKernel a v i j F c r y x)
  let wt := choose x S (directKernel a v i j F c r y x)
  let f := fun (t : List ℕ) (q : Request) => run wt x (kernel a v i j F c t.toFinset x q)
  have eq : run wt x (directKernel a v i j F c r y x) = Short.collect a r y f := by
    unfold directKernel run Short.collect f
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    unfold mix
    split
    · rfl
    split
    · simp only [mul_neg,mul_sub,sum_neg_distrib,sum_sub_distrib]
      rfl
    simp
  rw [← d,eq]
  apply (le_abs_self _).trans
  have p := zero_lt_one.trans_le u.height.vp
  have xp := u.pos
  apply le_trans (Center.total f (P:=2*(Error.loss x*(1+a.v)^(2*a.b.k))) ?_ ?_)
  · rw [← mul_assoc,show (3:ℝ)*2=6 by norm_num]
    exact bill u.height.vp xp
  · unfold Error.loss
    positivity
  intro req z
  apply all u g hi hj ne e l (LogSwap.cellRange hr hy).2.1
  · intro t h
    have m := (DirectTerms.slots p (mem_filter.mp h).1 hy).2.1
    simpa only [List.length_map] using congrArg List.length m
  intro t h
  exact allowed big sv hr hy (mem_filter.mp h).1 (z t)

theorem list (b : Band x S) :
    log x * (∑ n ∈ S, |listKernel a v i j F c x n|) ≤ allowance a x/1000000 := by
  obtain ⟨l,d⟩ := sign u.last.vp b (listKernel a v i j F c x)
  have z := all u g hi hj ne e (T := {[]}) (req := fun _ => Term.switched)
    l (by decide : 0 ≤ 5) (by simp) (by
      intro t ht
      simp only [mem_singleton] at ht
      subst t
      exact Allowed.empty ..)
  rw [sum_singleton,List.toFinset_nil] at z
  rw [← d]
  apply (le_abs_self _).trans
  apply le_trans z
  have w := (abs_nonneg _).trans z
  linarith only [w,bill (a:=a) u.height.vp u.pos]


#print axioms width_bound
#print axioms range
#print axioms count
#print axioms absolute
#print axioms average
#print axioms part
#print axioms sign
#print axioms low
#print axioms bill
#print axioms all
#print axioms prime
#print axioms list
end Gap287.G41.Thin
