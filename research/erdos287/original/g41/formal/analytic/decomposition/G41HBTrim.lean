import G41HBReturn
import G41HBCap

/-! Initial truncation of the physical short factor. The long variable
is untouched. Every bound is taken before expanding the moving kernel.
The quarter-power saving of the first square leaves room for the integer
dilation and the finite sum of separated kernels. -/
noncomputable section
namespace Gap287.G41.HB.Windows
open Finset Real Separate
open scoped Classical
set_option maxHeartbeats 2700000

variable {x : ℝ} {k M U N F : ℕ} {a c : ZMod F} {α K : ℕ → ℝ}
  {γ : ℕ → ℂ} {β : ℕ → ℕ → ℂ}

def credit (x : ℝ) := exp ((log x)^(0.037:ℝ))
def weight (x : ℝ) := exp ((log x)^(0.038:ℝ))
def limit (x : ℝ) := exp ((log x)^(0.045:ℝ))
def factor (x : ℝ) := (Real.sqrt (Real.sqrt (limit x)))⁻¹
def room (x : ℝ) := exp (-((log x)^(0.045:ℝ)/8))
def kept (x : ℝ) (γ : ℕ → ℂ) (n : ℕ) := if ‖γ n‖ ≤ limit x then γ n else 0

theorem credit_le (h : Marked.Height k (log x)) : credit x ≤ weight x :=
  exp_le_exp.mpr (rpow_le_rpow_of_exponent_le h.vp (by norm_num))

theorem credit_cube (h : Marked.Height k (log x)) : credit x^3 ≤ weight x := by
  have p := zero_lt_one.trans_le h.vp
  have e : 3 ≤ (log x)^(0.001:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos p _),log_rpow p]
    nlinarith only [h.guard,h.kp,log_le_self (by norm_num : (0:ℝ) ≤ 3)]
  rw [credit,weight,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_right e (rpow_pos_of_pos p _).le).trans
  rw [← rpow_add p]
  norm_num

theorem weightOne (h : Marked.Height k (log x)) : 1 ≤ weight x :=
  one_le_exp (rpow_nonneg (zero_le_one.trans h.vp) _)

theorem limitOne (h : Marked.Height k (log x)) : 1 ≤ limit x :=
  one_le_exp (rpow_nonneg (zero_le_one.trans h.vp) _)

theorem factor_pos (x : ℝ) : 0 < factor x := by
  unfold factor limit
  positivity

theorem factor_eq (x : ℝ) : factor x = exp (-((log x)^(0.045:ℝ)/2/2)) := by
  rw [factor,limit,← exp_half,← exp_half,exp_neg]

theorem factor_room (h : Marked.Height k (log x)) : factor x ≤ room x := by
  rw [factor_eq,room,exp_le_exp]
  linarith only [rpow_nonneg (zero_le_one.trans h.vp) (0.045:ℝ)]

theorem pay (h : Marked.Height k (log x)) :
    5*weight x^3 / limit x ≤ factor x := by
  have p := zero_lt_one.trans_le h.vp
  have a : 100000*(log x)^(0.038:ℝ) ≤ (log x)^(0.045:ℝ) := by
    apply (mul_le_mul_of_nonneg_right h.large.le (rpow_pos_of_pos p _).le).trans
    rw [← rpow_add p]
    exact rpow_le_rpow_of_exponent_le h.vp (by norm_num)
  rw [weight,limit,factor_eq,← log_le_log_iff (by positivity) (exp_pos _),
    log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_exp,log_exp,log_exp]
  push_cast
  linarith only [a,log_le_self (by norm_num : (0:ℝ) ≤ 5),
    one_le_rpow h.vp (by norm_num : (0:ℝ) ≤ 0.038)]

theorem Size.pay (s : Size x M U N) (h : Marked.Height k (log x)) (xp : 0 < x)
    (fp : 0 < F) (small : (F:ℝ) ≤ exp ((log x)^(0.005:ℝ))) :
    (M:ℝ)*N*room x ≤ Thin.Y x/(2*(F:ℝ)) := by
  have p := zero_lt_one.trans_le h.vp
  have a : 100000*(log x)^(0.04:ℝ) ≤ (log x)^(0.045:ℝ) := by
    apply (mul_le_mul_of_nonneg_right h.large.le (rpow_pos_of_pos p _).le).trans
    rw [← rpow_add p]
    norm_num
  apply (mul_le_mul_of_nonneg_right s.top.le (show 0 ≤ room x from (exp_pos _).le)).trans
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*F)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (by positivity) (show 0 ≤ room x from (exp_pos _).le))).trans
  rw [room,Thin.Y,← log_le_log_iff (by positivity) (by positivity)]
  repeat' first | rw [log_mul (by positivity) (by positivity)] |
    rw [log_div (by positivity) (by positivity)] | rw [log_exp]
  linarith only [a,h.large,rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.005:ℝ) ≤ 0.04),
    log_le_self (by norm_num : (0:ℝ) ≤ 256),log_le_self (by norm_num : (0:ℝ) ≤ 2)]

private theorem squarePrice (h : Marked.Height k (log x)) (xp : 0 < x) :
    4 * (2+log x)^(8*2:ℕ) * (1+log (256*x))^(2^(8*2):ℕ) ≤ credit x := by
  have p := zero_lt_one.trans_le h.vp
  have l := OrderBox.large h
  have c : 2+log x ≤ (log x)^2 := by nlinarith only [l]
  have d : 1+log (256*x) ≤ (log x)^2 := by
    rw [log_mul (by norm_num) xp.ne']
    nlinarith only [l,log_le_self (by norm_num : (0:ℝ) ≤ 256)]
  have q : 0 ≤ 1+log (256*x) :=
    add_nonneg zero_le_one (log_nonneg (by linarith only [xt h xp]))
  have w : 10^8*(log x)^(0.005:ℝ) ≤ (log x)^(0.037:ℝ) := by
    have e : 10^8 ≤ (log x)^(0.032:ℝ) := by
      rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos p _),log_pow,log_rpow p]
      push_cast
      nlinarith only [h.guard,h.kp,log_le_self (by norm_num : (0:ℝ) ≤ 10)]
    apply (mul_le_mul_of_nonneg_right e (rpow_pos_of_pos p _).le).trans
    rw [← rpow_add p]
    norm_num
  calc
    _ ≤ log x * ((log x)^2)^(8*2:ℕ) * ((log x)^2)^(2^(8*2):ℕ) := by
      have a : (4:ℝ) ≤ log x := by linarith only [l]
      gcongr
    _ = (log x)^(1+2*(8*2)+2*(2^(8*2)):ℕ) := by
      rw [pow_add,pow_add,pow_one,pow_mul (log x) 2,pow_mul (log x) 2]
    _ ≤ credit x := by
      rw [credit,← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
      push_cast
      linarith only [Cap.vl h,w,h.large]

private theorem squarePriceAt (h : Marked.Height k (log x)) (xp : 0 < x)
    {D L : ℕ} (u : D ≤ 4*L) :
    (2+log x)^(8*2:ℕ) * ((D:ℝ) * (1+log (256*x))^(2^(8*2):ℕ)) ≤ (L:ℝ)*credit x := by
  have up : (D:ℝ) ≤ 4*(L:ℝ) := by exact_mod_cast u
  have p := zero_lt_one.trans_le h.vp
  have q := log_nonneg (show 1 ≤ 256*x by linarith only [xt h xp])
  calc
    _ ≤ (2+log x)^(8*2:ℕ) * ((4*(L:ℝ)) * (1+log (256*x))^(2^(8*2):ℕ)) := by gcongr
    _ = (L:ℝ) * (4 * (2+log x)^(8*2:ℕ) * (1+log (256*x))^(2^(8*2):ℕ)) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (squarePrice h xp) (Nat.cast_nonneg _)

theorem Square.reserve (r : Square x M U α) (s : Size x M U N)
    (h : Marked.Height k (log x)) (xp : 0 < x) :
    (∑ m ∈ Icc M U, α m ^ 2) ≤ (M:ℝ) * credit x := by
  unfold Square at r
  simp_rw [sq_abs] at r
  exact r.trans (squarePriceAt h xp s.four)

theorem Square.energy (r : Square x M U α) (s : Size x M U N)
    (h : Marked.Height k (log x)) (xp : 0 < x) :
    (∑ m ∈ Icc M U, α m ^ 2) ≤ (M:ℝ) * weight x :=
  (r.reserve s h xp).trans (mul_le_mul_of_nonneg_left (credit_le h) (Nat.cast_nonneg _))

theorem Input.energy (e : Input x a N β) (h : Marked.Height k (log x)) (xp : 0 < x) :
    (∑ n ∈ Icc 1 N, ‖β 1 n‖^2) ≤ (N:ℝ) * weight x :=
  (e.moments 2 (by decide) (by decide)).trans ((squarePriceAt h xp
    (D:=N) (L:=N) (by omega)).trans (mul_le_mul_of_nonneg_left (credit_le h) (Nat.cast_nonneg _)))

theorem Square.mass (r : Square x M U α) (s : Size x M U N)
    (h : Marked.Height k (log x)) (xp : 0 < x) :
    (∑ m ∈ Icc M U, |α m|) ≤ 5*(M:ℝ)*weight x := by
  have up : (U:ℝ) ≤ 4*(M:ℝ) := by exact_mod_cast s.four
  have w := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) M) (weightOne h)
  have c : (∑ _m ∈ Icc M U, (1:ℝ)) ≤ U := by
    rw [sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    simpa [Nat.card_Icc] using card_le_card (Icc_subset_Icc s.mp (le_refl U))
  calc
    _ ≤ ∑ m ∈ Icc M U, (α m^2 + 1) := by
      refine sum_le_sum fun m _ => ?_
      linarith only [sq_nonneg (|α m|-1),sq_abs (α m),sq_nonneg (α m)]
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith only [c,w,up,r.energy s h xp]

theorem removed (x : ℝ) (γ : ℕ → ℂ) (n : ℕ) :
    |(γ n).re - (kept x γ n).re| ≤ ‖γ n‖^2 / limit x := by
  have p : 0 < limit x := exp_pos _
  by_cases g : ‖γ n‖ ≤ limit x
  · rw [kept,ite_eq_left g,sub_self,abs_zero]
    positivity
  rw [kept,ite_eq_right g,Complex.zero_re,sub_zero]
  apply (Complex.abs_re_le_norm _).trans
  rw [le_div_iff₀ p,sq]
  exact mul_le_mul_of_nonneg_left (le_of_not_ge g) (norm_nonneg _)

theorem kept_same (h : Marked.Height k (log x)) (bound : ∀ n, ‖γ n‖ ≤ 1) :
    kept x γ = γ := by
  funext n
  exact ite_eq_left ((bound n).trans (limitOne h))

theorem Input.physical (e : Input x a N β) (h : Marked.Height k (log x)) (xp : 0 < x)
    (s : Size x M U N) (r : Square x M U α) (inside : Inside x M U β)
    (cap : ∀ n : ℕ, 256*Thin.Y x < n → (n:ℝ) < x → |K n| ≤ weight x) :
    |rect (Icc M U) N α (fun n => (β 1 n).re) K -
      rect (Icc M U) N α (fun n => (kept x (β 1) n).re) K| ≤ (M:ℝ)*N*factor x := by
  have p : 0 < limit x := exp_pos _
  have q : 0 < weight x := exp_pos _
  unfold rect
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ m ∈ Icc M U, |α m| * ((∑ n ∈ Icc 1 N, ‖β 1 n‖^2) / limit x * weight x) := by
      refine sum_le_sum fun m hm => ?_
      rw [← mul_sub,abs_mul,← sum_sub_distrib,sum_div,sum_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (abs_sum_le_sum_abs ..).trans
      refine sum_le_sum fun n _ => ?_
      rw [← sub_mul,abs_mul]
      by_cases hn : β 1 n = 0
      · simp [kept,hn]
      obtain ⟨u,l⟩ := inside m hm n hn
      rw [← Nat.cast_mul] at u l
      exact mul_le_mul (removed _ _ _) (cap _ u l) (abs_nonneg _) (by positivity)
    _ ≤ 5*(M:ℝ)*weight x * (((N:ℝ)*weight x) / limit x * weight x) := by
      rw [← sum_mul]
      exact mul_le_mul (r.mass s h xp) (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (e.energy h xp) p.le) q.le) (by positivity) (by positivity)
    _ = (M:ℝ)*N*(5*weight x^3/limit x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pay h) (by positivity)

/-- Exact analytic target on the truncated coefficient. The long support and
the signed kernel are unchanged. The final step only needs half the class budget. -/
def Estimate (x : ℝ) (c : ZMod F) (K : ℕ → ℝ) (l u : ℝ) (max : ℕ → ℝ) : Prop :=
  ∀ (a : ZMod F) (M U N : ℕ) (α : ℕ → ℝ) (β : ℕ → ℕ → ℂ),
    Size x M U N → log N / log x ∈ Set.Icc l u → Square x M U α →
    Input x a N β → Inside x M U β → (∀ n, ‖β 1 n‖ ≤ max n) →
    |rect (Icc M U) N (gate (c*a⁻¹) α) (fun n => (kept x (β 1) n).re) K| ≤
      (M:ℝ)*N*room x

theorem smallFixed {V : ℝ} {m : ℕ} (s : Center.Scale k V x F m) :
    (F:ℝ) ≤ exp ((log x)^(0.005:ℝ)) :=
  s.fs.trans (exp_le_exp.mpr (rpow_le_rpow (zero_le_one.trans s.height.vp) s.lo (by norm_num)))

theorem Estimate.direct (h : Marked.Height k (log x)) (xp : 0 < x)
    (fp : 0 < F) (small : (F:ℝ) ≤ exp ((log x)^(0.005:ℝ)))
    (cap : ∀ n : ℕ, 256*Thin.Y x < n → (n:ℝ) < x → |K n| ≤ weight x)
    (est : Estimate x c K 0.06499 0.33334 (priceCap x)) :
    Require x c K 0.06499 0.33334 (priceCap x) := by
  intro a M U N α β s nu r e inside bd
  have err := e.physical h xp s (r.gated (c*a⁻¹)) inside cap
  have main := est a M U N α β s nu r e inside bd
  have gap := mul_le_mul_of_nonneg_left (factor_room h) (show 0 ≤ (M:ℝ)*N by positivity)
  have y := s.pay h xp fp small
  let X := rect (Icc M U) N (gate (c*a⁻¹) α) (fun n => (β 1 n).re) K
  let Y := rect (Icc M U) N (gate (c*a⁻¹) α) (fun n => (kept x (β 1) n).re) K
  have add := abs_add_le (X-Y) Y
  rw [sub_add_cancel] at add
  change |X-Y| ≤ _ at err
  change |Y| ≤ _ at main
  change |X| ≤ _
  rw [show Thin.Y x/(2*(F:ℝ)) = (Thin.Y x/F)/2 by rw [div_div,mul_comm (2:ℝ)]] at y
  linarith only [err,main,y,add,gap]

theorem Estimate.ordered (h : Marked.Height k (log x)) (xp : 0 < x)
    (fp : 0 < F) (small : (F:ℝ) ≤ exp ((log x)^(0.005:ℝ)))
    (est : Estimate x c K 0.0588 0.221 (fun _ => 1)) :
    Require x c K 0.0588 0.221 (fun _ => 1) := by
  intro a M U N α β s nu r e inside bd
  have main := est a M U N α β s nu r e inside bd
  rw [kept_same h bd] at main
  have y := s.pay h xp fp small
  rw [show Thin.Y x/(2*(F:ℝ)) = (Thin.Y x/F)/2 by rw [div_div,mul_comm (2:ℝ)]] at y
  linarith only [main,y,abs_nonneg
    (rect (Icc M U) N (gate (c*a⁻¹) α) (fun n => (β 1 n).re) K)]

section Actual
open Setup Short Receipt

def directTarget (w : Main.Data) (i j : ℕ) : Prop :=
  ∀ r ∈ Cells.signedRows, ∀ y ∈ Price.pieces r.bins, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    let z := Setup.x w.b w.M i t
    let G := Center.directKernel w 1 i j (supportSet w i j) (coefficient w i j) r y z
    Smooth z G ∧ Estimate z (target w i) G 0.06499 0.33334 (priceCap z)

def reverseTarget (w : Main.Data) (i j : ℕ) : Prop :=
  ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    let z := Setup.x w.b w.M i t
    Estimate z (target w i)
      (Center.listKernel w 1 i j (supportSet w i j) (coefficient w i j) z)
      0.0588 0.221 (fun _ => 1)

def remaining (M : ℕ) : Prop :=
  let w := PairReturn.sample M
  ∀ i ∈ w.test.labels, ∀ j ∈ w.test.labels, w.b.g i = w.b.g j → i ≠ j →
    directTarget w i j ∧ reverseTarget w i j

theorem boxes (big : cut ≤ M) (r : remaining M) : Boxes.required M := by
  let s := chosenSpec 1 (Or.inl rfl)
  let w := PairReturn.sample M
  intro i hi j hj hg ne
  obtain ⟨d,u⟩ := r i hi j hj hg ne
  have e := expansion s big hi hj ne
  constructor
  · apply smoothTest s big hi
    intro row hr y hy t ht
    have ctx := Center.context (a:=w) s big hi ht
    obtain ⟨smooth,est⟩ := d row hr y hy t ht
    exact ⟨smooth,est.direct ctx.last ctx.pos ctx.fp (smallFixed ctx)
      (fun _ low up => Cap.direct ctx hi hj e big (Term.plain _ (Length.logPower w.b big))
        hr hy low up)⟩
  apply reversedTest s big hi
  intro t ht
  have ctx := Center.context (a:=w) s big hi ht
  exact Estimate.ordered ctx.last ctx.pos ctx.fp (smallFixed ctx) (u t ht)

end Actual

#print axioms pay
#print axioms Size.pay
#print axioms credit_cube
#print axioms Square.reserve
#print axioms Square.energy
#print axioms Input.energy
#print axioms Square.mass
#print axioms removed
#print axioms kept_same
#print axioms Input.physical
#print axioms Estimate.direct
#print axioms Estimate.ordered
#print axioms boxes
end Gap287.G41.HB.Windows
end
