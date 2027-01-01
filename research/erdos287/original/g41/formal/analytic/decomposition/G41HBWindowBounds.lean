import G41HBOrdered
import G41HBSeparate
import G41HBWindowII

/-! Uniform size estimates for the two nonsmooth windows. Direct convolutions
use the full upper support of the short factor. Reversed terms use the actual
largest head prime. The two packing ranges are kept separate. -/
noncomputable section
namespace Gap287.G41.HB.Windows
open Finset Real Separate
open scoped Classical
set_option maxHeartbeats 2400000

variable {k j M U L N : ℕ} {x V t : ℝ} {b : Box x j} {z : List ℕ}

structure Size (x : ℝ) (M U N : ℕ) : Prop where
  mp : 1 ≤ M
  mu : M ≤ U
  four : U ≤ 4*M
  np : 1 ≤ N
  lo : 0.0588*log x < log N
  hi : log N < 0.33334*log x
  low : 256*Thin.Y x < (M:ℝ)*N
  top : (M:ℝ)*N < 256*x

def Square (x : ℝ) (M U : ℕ) (α : ℕ → ℝ) : Prop :=
  (∑ m ∈ Icc M U, |α m|^2) ≤
    (2+log x)^(8*2:ℕ) * ((U:ℝ) * (1+log (256*x))^(2^(8*2):ℕ))

def Spread (x : ℝ) (N : ℕ) (β : ℕ → ℂ) : Prop :=
  ∀ n, β n ≠ 0 → (N:ℝ)/exp ((log x)^(0.05:ℝ)) ≤ n ∧ n ≤ N

theorem Square.shrink {α γ : ℕ → ℝ} (h : Square x M U α)
    (e : ∀ m, |γ m| ≤ |α m|) : Square x M U γ :=
  (sum_le_sum (s := Icc M U) (fun m _ => pow_le_pow_left₀ (abs_nonneg _) (e m) 2)).trans h

theorem Square.gated {F : ℕ} {α : ℕ → ℝ} (h : Square x M U α)
    (a : ZMod F) : Square x M U (gate a α) := h.shrink (gate_le a α)

theorem Size.bound (e : Size x M U N) (h : Marked.Height k (log x)) : (U:ℝ) ≤ 256*x := by
  have f : (4:ℝ) ≤ N := by
    rw [← log_le_log_iff (by norm_num) (Nat.cast_pos.mpr e.np)]
    linarith only [e.lo,OrderBox.large h,log_le_self (by norm_num : (0:ℝ) ≤ 4)]
  calc
    _ ≤ 4*(M:ℝ) := by exact_mod_cast e.four
    _ ≤ (N:ℝ)*M := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact e.top.le

theorem Size.upper (e : Size x M U N) : (M:ℝ) ≤ 256*x :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr e.np)).trans e.top.le

theorem xt (h : Marked.Height k (log x)) (xp : 0 < x) : 1 < x :=
  (log_pos_iff xp.le).mp (zero_lt_one.trans_le h.vp)

theorem yt (h : Marked.Height k (log x)) (xp : 0 < x) : 1 ≤ Thin.Y x :=
  (one_le_rpow (xt h xp).le (by norm_num : (0:ℝ) ≤ 0.99)).trans (Thin.scale h xp).1

theorem orderedSize (h : Marked.Height k (log x)) (xp : 0 < x)
    (e : OrderBox.Frame x M U L N) : Size x M U N :=
  ⟨e.mp,e.mu,e.four,e.np.pos,e.size.1,by linarith only [e.hi,h.vp],
    e.product.1,by linarith only [e.product.2,xp]⟩

theorem orderedNu (h : Marked.Height k (log x)) (e : OrderBox.Frame x M U L N) :
    log N / log x ∈ Set.Icc (0.0588:ℝ) 0.221 := by
  have p := zero_lt_one.trans_le h.vp
  exact ⟨(le_div_iff₀ p).mpr e.size.1.le,(div_le_iff₀ p).mpr e.hi.le⟩

theorem orderedSquare (h : Marked.Height k (log x)) (xp : 0 < x) (vp : 0 < V)
    (hy : j::z ∈ Switched.negativeSet) (mp : 1 ≤ M) (U : ℕ) :
    Square x M U (Term.count V z) := by
  have w := (OrderBox.tail vp hy).2.2.2
  have val : (10:ℝ)^16 ≤ (2+log x)^8 := by
    calc
      _ ≤ (100:ℝ)^8 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [OrderBox.large h]) _
  have ge : 1 ≤ (1+log (256*x))^(2^(8*2):ℕ) := by
    apply one_le_pow₀
    have l := log_nonneg (show 1 ≤ 256*x by linarith only [xt h xp])
    linarith
  unfold Square
  calc
    _ ≤ ∑ _m ∈ Icc 1 U, (2+log x)^(8*2:ℕ) := by
      apply le_trans (b := ∑ _m ∈ Icc M U, (2+log x)^(8*2:ℕ))
      · refine sum_le_sum fun m _ => ?_
        rw [abs_of_nonneg (w m).1,pow_mul]
        exact pow_le_pow_left₀ (w m).1 ((w m).2.trans val) _
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc mp le_rfl)
        (fun _ _ _ => by rw [pow_mul]; exact sq_nonneg _)
    _ = (2+log x)^(8*2:ℕ) * (U:ℝ) := by simp [Nat.card_Icc,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) ge)
      (by rw [pow_mul]; exact sq_nonneg _)

theorem directSquare (hx : 1 ≤ x) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (hb : b ∈ active x (Thin.Y x) j) (mp : 1 ≤ M) (up : (U:ℝ) ≤ 256*x) :
    Square x M U (left x j b) :=
  WindowII.divisorMoment hx (Icc_subset_Icc mp le_rfl) up
    (fun n => (coefficients hj hj4 hb n).1.trans (envelope_le hx n)) 2

theorem directLimits (h : Marked.Height k (log x)) (xp : 0 < x)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x (Thin.Y x) j) (hII : TypeII x j b) :
    0.06499*log x < log ((256*WindowI.N x j b:ℕ):ℝ) ∧
      log ((256*WindowI.N x j b:ℕ):ℝ) < 0.33334*log x := by
  obtain ⟨_,_,ν,lo,hi,_,_,a,c⟩ := WindowII.geometry (xt h xp).le (yt h xp) hj hj4 hb hII
  have yp : 0 < Thin.Y x := zero_lt_one.trans_le (yt h xp)
  have np : (0:ℝ) < WindowI.N x j b := Nat.cast_pos.mpr (WindowI.positiveN _ _ _)
  have d : 0.99999*log x ≤ log (Thin.Y x) := by
    rw [Thin.Y,log_div xp.ne' (exp_pos _).ne',log_exp]
    linarith only [h.small,rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.04:ℝ) ≤ 0.1)]
  have e := log_le_log (rpow_pos_of_pos yp ν) a
  have f := log_le_log np c
  rw [log_rpow xp] at f
  rw [log_rpow yp] at e
  have p := zero_lt_one.trans_le h.vp
  have g := mul_le_mul d lo (by norm_num : (0:ℝ) ≤ 0.065) (log_nonneg (yt h xp))
  have r := mul_le_mul_of_nonneg_left hi p.le
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) np.ne']
  constructor
  · linarith only [g,e,p,log_nonneg (by norm_num : (1:ℝ) ≤ 256)]
  linarith only [f,r,OrderBox.large h,log_le_self (by norm_num : (0:ℝ) ≤ 256)]

theorem directNu (h : Marked.Height k (log x)) (xp : 0 < x)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x (Thin.Y x) j) (hII : TypeII x j b) :
    let ν := log ((256*WindowI.N x j b:ℕ):ℝ)/log x
    ν ∈ Set.Icc (0.06499:ℝ) 0.33334 ∧ ν - 0.025002 ∈ Set.Icc (0.03998:ℝ) 0.30834 := by
  have p := zero_lt_one.trans_le h.vp
  obtain ⟨a,c⟩ := directLimits h xp hj hj4 hb hII
  have lo := (le_div_iff₀ p).mpr a.le
  have hi := (div_le_iff₀ p).mpr c.le
  exact ⟨⟨lo,hi⟩,by constructor <;> linarith only [lo,hi]⟩

theorem directSpread (h : Marked.Height k (log x)) {n : ℕ}
    (hn : n ∈ Icc (WindowI.N x j b) (256*WindowI.N x j b)) :
    (((256*WindowI.N x j b:ℕ):ℝ)/exp ((log x)^(0.05:ℝ)) ≤ n) ∧ n ≤ 256*WindowI.N x j b := by
  obtain ⟨a,c⟩ := mem_Icc.mp hn
  have e : 256 ≤ exp ((log x)^(0.05:ℝ)) := by
    rw [← log_le_log_iff (by norm_num) (exp_pos _),log_exp]
    linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 256),h.large,
      rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.005:ℝ) ≤ 0.05)]
  refine ⟨?_,c⟩
  rw [div_le_iff₀ (exp_pos _),Nat.cast_mul,Nat.cast_ofNat,mul_comm (n:ℝ)]
  exact mul_le_mul e (Nat.cast_le.mpr a) (Nat.cast_nonneg _) (exp_pos _).le

theorem directSize (h : Marked.Height k (log x)) (xp : 0 < x)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x (Thin.Y x) j) (hII : TypeII x j b)
    (mu : WindowI.loU x j b (Thin.delta x) t ≤ WindowI.hiU x j b t)
    (ln : WindowI.loV x j b (Thin.Y x) (Thin.delta x) t ≤ WindowI.hiV x j b t) :
    Size x (WindowI.loU x j b (Thin.delta x) t) (WindowI.hiU x j b t)
      (256 * WindowI.N x j b) := by
  have yp := zero_lt_one.trans_le (yt h xp)
  obtain ⟨m,_,l,u⟩ := WindowII.ranges x (Thin.Y x) hj hj4 b (Thin.delta x) t
  have mp := (WindowI.positiveM _ _ _).trans_le m
  have r := WindowI.inside xp yp (mem_Icc.mpr ⟨le_rfl,mu⟩) (mem_Icc.mpr ⟨le_rfl,ln⟩)
  have c := directLimits h xp hj hj4 hb hII
  refine ⟨mp,mu,?_,Nat.mul_pos (by decide) (WindowI.positiveN _ _ _),
    by linarith only [c.1,h.vp],c.2,?_,?_⟩
  · have u4 := (exp_le_exp.mpr (Thin.delta_le h).2).trans
      (show exp 1 ≤ 4 by linarith only [exp_one_lt_d9])
    exact_mod_cast (WindowI.thin x j b (Thin.delta x) t).le.trans
      (mul_le_mul_of_nonneg_right u4 (Nat.cast_nonneg _))
  · exact r.1.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ln.trans u)) (Nat.cast_nonneg _))
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]
  exact mul_lt_mul_of_pos_left
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (Nat.cast_nonneg _)).trans_lt r.2)
    (by norm_num : (0:ℝ) < 256)

#print axioms Square.gated
#print axioms Size.bound
#print axioms Size.upper
#print axioms orderedSize
#print axioms orderedNu
#print axioms orderedSquare
#print axioms directSquare
#print axioms directLimits
#print axioms directNu
#print axioms directSpread
#print axioms directSize
end Gap287.G41.HB.Windows
end
