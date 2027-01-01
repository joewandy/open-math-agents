import G41SignedCalibrate
import G41SignedChart

noncomputable section G41DetectMargin

/-! Pay the full, unnormalised physical price at both signs.
The endpoint allowance includes the layer count, every explicit
numerical constant and the upward rounding of the gain. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Invoice Real Finset Bars
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

variable {s : Column.Sizes} {k : ℕ} {X U V D C G : ℝ}
    {o : Bars (log X)} (t : Invoice.Scale k X) (p : Alignment s X U V D C G o)

include t p in
theorem first_cost :
    log (topWindow eta X V C D) ≤ log V+log C-log D+Bars.margin (log X) := by
  have v := zero_lt_one.trans_le p.v
  have c := zero_lt_one.trans_le p.c
  have d := zero_lt_one.trans_le p.d
  have j := t.sp
  have a : 1 ≤ V*C/D := by
    rw [← Real.log_le_log_iff zero_lt_one (by positivity),Real.log_one,
      Real.log_div (by positivity) d.ne',Real.log_mul v.ne' c.ne']
    linarith only [(o.edges p.level).2.2.2.2.1,t.huge]
  change log (30*small X*max 1 (V*C/D)) ≤ _
  rw [max_eq_right a,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) j.ne',Real.log_div (by positivity) d.ne',
    Real.log_mul v.ne' c.ne',t.log_small]
  have e := Real.log_le_log (show (0:ℝ)<30 by norm_num) (t.up (by norm_num))
  rw [t.log_small] at e
  simp only [Bars.margin,eta] at *
  linarith only [e,t.huge]

theorem second_cost (s : Column.Sizes) :
    2*log s.J-log s.F-2*log s.Q-4*log s.D ≤ log (liftHeight s) := by
  have f : 0 < (s.F:ℝ) := Nat.cast_pos.mpr s.fp
  have j : 0 < (s.J:ℝ) := Nat.cast_pos.mpr s.jp
  have q : 0 < (s.Q:ℝ) := Nat.cast_pos.mpr s.qp
  have d : 0 < (s.D:ℝ) := Nat.cast_pos.mpr s.dp
  rw [liftHeight,log_max1 (by positivity),Real.log_div (by positivity) (by positivity)]
  apply le_trans _ (le_max_right ..)
  simp (disch := positivity) only [Real.log_pow,Real.log_mul]
  push_cast
  exact le_of_eq (by ring)

theorem excess {R : ℝ} {U V C : ℝ} (h : 0 < U) (j : 0 < V) (k : 0 < C) (r : 0 < R) :
    log (exc U V C R) = max 0 (2*log C+log V-(2*(log U+log V)+log R))/4 := by
  rw [exc,Real.log_rpow (by positivity),log_max1 (by positivity)]
  simp (disch := positivity) only [Real.log_pow,Real.log_mul,Real.log_div]
  push_cast
  ring

def goal (s : Column.Sizes) {v : ℝ} (o : Bars v) :=
  (s.A:ℝ)*exp (2*o.NR-0.00009*v)/s.Q

include p t in
theorem tariff_bound (sp : 1 ≤ s.G) :
    small X * billAt s X U V D C (liftHeight s) ≤ goal s o := by
  have total := o.total p.level (first_cost t p) (second_cost s)
  have b := t.sp
  have a : 0 < (s.A:ℝ) := Nat.cast_pos.mpr s.ap
  have f : 0 < (s.F:ℝ) := Nat.cast_pos.mpr s.fp
  have j : 0 < (s.J:ℝ) := Nat.cast_pos.mpr s.jp
  have g : 0 < (s.G:ℝ) := Nat.cast_pos.mpr sp
  have q : 0 < (s.Q:ℝ) := Nat.cast_pos.mpr s.qp
  have u := zero_lt_one.trans p.u
  have v := zero_lt_one.trans_le p.v
  have c := zero_lt_one.trans_le p.c
  have d := zero_lt_one.trans_le p.d
  have r := zero_lt_one.trans_le (lift_low s)
  have i := zero_lt_one.trans_le (t.frequency (mature t p).ranges).1
  have z := zero_lt_one.trans_le (exc_one U V C (liftHeight s))
  unfold billAt goal Invoice.price common baseline
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_div,
    Real.log_sqrt,Real.log_exp,excess u v c r,t.log_small]
  push_cast
  unfold Bars.margin at total
  unfold eta at total ⊢
  linarith only [total,t.huge]

variable {α : ℤ} {L : Chart s.Δ α} {m : ℕ} {Z M N κ : ℝ}

include t p in
theorem price_bound (a : Params s α L Z M N κ) (w : Width s α L X)
    (h : Family s α L G X m) (y : Normal s Z M N κ X) (b : Bool)
    (l : L.Located U V) :
    ‖L.aggregate b D C‖ ≤ goal s o :=
  (pay_all a h w t y (mature t p) b l).trans (tariff_bound t p h.sp)

end Gap287.G41.Detector.Chart
end G41DetectMargin

noncomputable section G41DetectPad

/-! Identify the signed physical kernel on the actual finite
rectangle. Both reciprocals are taken only on the unit locus. -/
namespace Gap287.G41.Detector.Chart
open Erdos287 Finset Gap287.Signed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

def axis (T : ℝ) := Icc (1:ℤ) (⌈5*T⌉₊:ℤ)
def pad (D C : ℝ) (c z : ℤ) :=
  DICutoff.phi DICutoff.order (c/C) * DICutoff.phi DICutoff.order (z/D)

theorem pad_bounds (D C : ℝ) (c z : ℤ) :
    0 ≤ pad D C c z ∧ pad D C c z ≤ 1 := by
  obtain ⟨a,b⟩ := DICutoff.phi_bounds DICutoff.order (c/C)
  obtain ⟨x,y⟩ := DICutoff.phi_bounds DICutoff.order (z/D)
  exact ⟨mul_nonneg a x,(mul_le_mul b y x zero_le_one).trans_eq (mul_one _)⟩

theorem pad_core {D C : ℝ} {c z : ℤ} (x : 0 < C) (y : 0 < D)
    (l : C ≤ c) (u : (c:ℝ) ≤ 4*C) (a : D ≤ z) (b : (z:ℝ) ≤ 4*D) :
    pad D C c z = 1 := by
  have h : (c:ℝ)/C ∈ Set.Icc (1:ℝ) 4 := ⟨(one_le_div x).mpr l,(div_le_iff₀ x).mpr u⟩
  have i : (z:ℝ)/D ∈ Set.Icc (1:ℝ) 4 := ⟨(one_le_div y).mpr a,(div_le_iff₀ y).mpr b⟩
  rw [pad,DICutoff.phi_eq_one h,DICutoff.phi_eq_one i,one_mul]

theorem axis_card {C : ℝ} (h : 1 ≤ C) : ((axis C).card:ℝ) ≤ 6*C := by
  have a : (axis C).card = ⌈5*C⌉₊ := by
    rw [axis,Int.card_Icc]
    omega
  rw [a]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ 5*C by linarith),h]

theorem axis_pos {C : ℝ} {c : ℤ} (h : c ∈ axis C) : 0 < c :=
  lt_of_lt_of_le Int.zero_lt_one (mem_Icc.mp h).1

theorem in_axis {C : ℝ} (p : 0 < C) {c : ℤ} (l : C ≤ c) (r : (c:ℝ) ≤ 4*C) :
    c ∈ axis C := by
  have a : 0 < c := by exact_mod_cast p.trans_le l
  have b : (c:ℝ) ≤ (⌈5*C⌉₊:ℝ) := le_trans (by linarith) (Nat.le_ceil _)
  exact mem_Icc.mpr ⟨by omega,by exact_mod_cast b⟩

theorem cut_out {D : ℝ} (p : 0 < D) {z : ℤ} (e : z ∉ axis D) :
    cutoff ((z:ℝ)/D) = 0 := by
  change (DICutoff.phi DICutoff.order (z/D):ℂ) = 0
  rw [Complex.ofReal_eq_zero]
  by_cases l : (1:ℤ) ≤ z
  · have m : (⌈5*D⌉₊:ℤ) ≤ z := le_of_lt (lt_of_not_ge (fun a => e (mem_Icc.mpr ⟨l,a⟩)))
    have b : (⌈5*D⌉₊:ℝ) ≤ z := by exact_mod_cast m
    exact DICutoff.phi_eq_zero_right ((le_div_iff₀ p).mpr ((Nat.le_ceil _).trans b))
  have u : (z:ℝ) ≤ 0 := by exact_mod_cast (show z ≤ 0 by omega)
  exact DICutoff.phi_eq_zero_left ((div_nonpos_of_nonpos_of_nonneg u p.le).trans (by norm_num))

def rationalWave (n m : ℤ) :=
  Complex.exp (Complex.I * ((2*Real.pi*(((n:ℚ)/m:ℚ):ℝ):ℝ):ℂ))

theorem character {N u : ℕ} [NeZero N] {z a w : ℤ}
    (r : u.Coprime N) (t : IsUnit (z:ZMod N)) (e : (u:ℤ)*z*a ≡ 1 [ZMOD N]) :
    ZMod.stdAddChar ((w:ZMod N)*(u:ZMod N)⁻¹*(z:ZMod N)⁻¹) = rationalWave (w*a) N := by
  have q : (u:ZMod N)*(z:ZMod N)*(a:ZMod N) = 1 := by
    simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_one] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr e
  have u₀ := ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime u N).mpr r)
  have z₀ := ZMod.inv_mul_of_unit _ t
  have h : (w:ZMod N)*(u:ZMod N)⁻¹*(z:ZMod N)⁻¹ = ((w*a:ℤ):ZMod N) := by
    rw [Int.cast_mul]
    calc
      _ = w*(u:ZMod N)⁻¹*(z:ZMod N)⁻¹*(u*z*a) := by rw [q,mul_one]
      _ = w*((u:ZMod N)⁻¹*u)*((z:ZMod N)⁻¹*z)*a := by ring
      _ = _ := by rw [u₀,z₀,mul_one,mul_one]
  rw [h,ZMod.stdAddChar_coe,rationalWave]
  congr 1
  push_cast
  ring

theorem free_locus (u N : ℕ) {z : ℤ} (l : 0 < z) :
    IsCoprime ((u:ℤ)*z) (N:ℤ) ↔ u.Coprime N ∧ IsUnit (z:ZMod N) := by
  lift z to ℕ using l.le
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    Int.natAbs_natCast,Int.cast_natCast,Nat.coprime_mul_iff_left,ZMod.isUnit_iff_coprime]

/-- The exact normalized phase on an arithmetic pair. This also
specifies the value when the two grid variables are not units. -/
def Matches (u v : ℕ+) (w : ℤ) (f : ℤ → ℤ → ℂ) (c z : ℤ) :=
  (IsCoprime ((u:ℤ)*z) ((v:ℤ)*c) → ∃ a : ℤ,
    (u:ℤ)*z*a ≡ 1 [ZMOD (v:ℤ)*c] ∧ f c z = rationalWave (w*a) ((v:ℤ)*c)) ∧
  (¬ IsCoprime ((u:ℤ)*z) ((v:ℤ)*c) → f c z = 0)

theorem on_row {u v c : ℕ+} {w : ℤ} (D C : ℝ) (dc : 0 < D)
    {f : ℤ → ℤ → ℂ} (h : ∀ z ∈ axis D, Matches u v w f c z) :
    original D C u v c w = ∑ z ∈ axis D, (pad D C c z:ℂ)*f c z := by
  let N := DIPoisson.cellModulus v c
  have e : (N:ℤ) = (v:ℤ)*c := Nat.cast_mul v.val c.val
  have : NeZero N := DIPoisson.cellModulus_neZero v c
  unfold original
  dsimp only
  by_cases r : (u:ℕ).Coprime N
  · rw [ite_eq_left r,tsum_eq_sum (s:=axis D) (fun z hz => by
        rw [cut_out dc hz]; split <;> simp),mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have y := h z hz
    unfold Matches at y
    rw [← e,free_locus _ _ (axis_pos hz)] at y
    by_cases t : IsUnit (z:ZMod N)
    · obtain ⟨a,o,g⟩ := y.1 ⟨r,t⟩
      rw [ite_eq_left t,g,character r t o,pad,Complex.ofReal_mul,Int.cast_natCast]
      simp only [cutoff,DICutoff.schwartzPhi_apply,DICutoff.order]
      ring
    rw [ite_eq_right t,y.2 (fun q => t q.2),mul_zero,mul_zero]
  rw [ite_eq_right r]
  symm
  refine sum_eq_zero fun z hz => ?_
  have y := h z hz
  unfold Matches at y
  rw [← e,free_locus _ _ (axis_pos hz)] at y
  rw [y.2 (fun q => r q.1),mul_zero]

theorem on_grid {u v : ℕ+} {w : ℤ} (D C : ℝ) (dc : 0 < D)
    {f : ℤ → ℤ → ℂ} (h : ∀ c ∈ axis C, ∀ z ∈ axis D, Matches u v w f c z) :
    kernel D C u v w = ∑ c ∈ axis C, ∑ z ∈ axis D, (pad D C c z:ℂ)*f c z := by
  have map (c : ℕ+) (hc : c ∈ (Icc (1 : ℕ) ⌈5*C⌉₊).subtype (0 < ·)) :
      (c:ℤ) ∈ axis C := by
    have t := mem_Icc.mp (mem_subtype.mp hc)
    apply mem_Icc.mpr
    exact_mod_cast t
  refine sum_bij (fun c _ => (c:ℤ)) map ?_ ?_ (fun c hc => on_row D C dc (h _ (map c hc)))
  · intro c _ d _ e
    exact Subtype.ext (Int.ofNat_inj.mp e)
  intro c hc
  have l := axis_pos hc
  lift c to ℕ using l.le
  refine ⟨⟨c,by omega⟩,mem_subtype.mpr (mem_Icc.mpr ?_),rfl⟩
  exact_mod_cast (mem_Icc.mp hc)

end Gap287.G41.Detector.Chart
end G41DetectPad

noncomputable section G41DetectSigns

/-! Return both signs with one complex coefficient table. The
negative branch changes only the output index passed to the
geometric proof. It preserves the actual signed frequency in the
complete physical kernel. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Invoice Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

variable {Δ : ℕ} {α : ℤ} (L : Chart Δ α)

def reverseLine (a : Line Δ α) : Line Δ (-α) :=
  ⟨a.x,a.y,a.u,a.v,a.q,a.d₁,a.d₂,a.t,a.left,a.right,a.ldiv,a.rdiv,a.qunit,a.f,
    a.xp,a.yp,a.up,a.vp,a.qp,a.dp,a.ep,a.tp,a.hp,a.unit,a.eq⟩

def reverse : Chart Δ (-α) :=
  ⟨L.ι,L.set,fun i => reverseLine (L.row i)⟩

theorem reverse_value (a : L.Address) :
    L.reverse.value a = -L.value a := by
  change (-α)*(↑(L.row a.1).t:ℤ)*_ = -(α*(↑(L.row a.1).t:ℤ)*_)
  rw [neg_mul,neg_mul]
  rfl

def termFee (D C : ℝ) (a : L.Address) :=
  L.plain a * kernel D C (L.firstLevel a) (L.lastLevel a) (L.value a)

def nonzero (D C : ℝ) :=
  ∑ a ∈ L.all, if L.pass a ∧ L.value a ≠ 0 then L.termFee D C a else 0

def null (D C : ℝ) :=
  ∑ a ∈ L.all, if L.pass a ∧ L.value a = 0 then L.termFee D C a else 0

def allFees (D C : ℝ) :=
  ∑ a ∈ L.all, if L.pass a then L.termFee D C a else 0

theorem disjoint (D C : ℝ) : L.allFees D C = L.null D C + L.nonzero D C := by
  rw [allFees,null,nonzero,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : L.value a = 0 <;> simp [h]

theorem signs_eq (D C : ℝ) :
    L.nonzero D C = L.aggregate false D C + L.reverse.aggregate true D C := by
  have al : L.reverse.aggregate true D C =
      ∑ a ∈ L.all, if L.reverse.pass a ∧ 0 < L.reverse.value a then
        L.reverse.plain a * L.reverse.fee D C true a else 0 := rfl
  rw [al,nonzero,aggregate,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have r : L.reverse.pass a ↔ L.pass a := Iff.rfl
  have u : L.reverse.plain a = L.plain a := rfl
  have f : L.reverse.firstLevel a = L.firstLevel a := rfl
  have g : L.reverse.lastLevel a = L.lastLevel a := rfl
  simp only [fee,L.reverse_value,r,u,f,g,termFee]
  by_cases p : L.pass a
  · rcases lt_trichotomy (L.value a) 0 with n|z|b
    · have e : Gap287.Signed.signed true (-L.value a).natAbs = L.value a := by
        simp only [Gap287.Signed.signed,ite_true]
        omega
      rw [e]
      simp [p,n,n.ne,n.not_gt]
    · simp [z]
    have e : Gap287.Signed.signed false (L.value a).natAbs = L.value a := by
      simp only [Gap287.Signed.signed,Bool.false_eq_true,ite_false]
      omega
    rw [e]
    simp [p,b,b.ne',b.not_gt]
  simp [p]

variable {s : Column.Sizes} {k m : ℕ} {X G U V D C Z M N κ : ℝ}
    {o : Bars (log X)} (t : Invoice.Scale k X) (p : Alignment s X U V D C G o)

include t p in
theorem determinant_price {L : Chart s.Δ α} (a : Params s α L Z M N κ) (w : Width s α L X)
    (h : Family s α L G X m) (y : Normal s Z M N κ X) (l : L.Located U V) :
    ‖L.nonzero D C‖ ≤ 2*goal s o := by
  have a' : Params s (-α) L.reverse Z M N κ :=
    ⟨a.positive,by rw [Int.natAbs_neg,a.abs],a.z,a.mp,a.np,a.kp,a.single,a.test,
      a.ranges,a.geometry⟩
  have w' : Width s (-α) L.reverse X :=
    ⟨w.a,w.d,w.f,w.δ,w.coeff,w.j,w.length,w.lo,w.zero⟩
  have h' : Family s (-α) L.reverse G X m :=
    ⟨h.gp,h.sp,h.gc,h.mult,h.cap,h.left,h.right⟩
  rw [L.signs_eq,two_mul]
  exact (norm_add_le ..).trans (add_le_add (price_bound t p a w h y false l)
    (price_bound t p a' w' h' y true l))

theorem null_iff {a : L.Address} (e : L.pass a) (p : α ≠ 0) :
    L.value a = 0 ↔ a.2.1*((L.row a.1).y:ℤ) = a.2.2*((L.row a.1).x:ℤ) := by
  let z := L.row a.1
  have eq := (z.atMod 1).natural a.2.1 a.2.2 e
  have o : (z.atMod 1).a ≠ 0 := mul_ne_zero p (Int.natCast_ne_zero.mpr z.tp.ne')
  have b : ((z.atMod 1).G:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (z.atMod 1).gp.ne'
  have d : ((z.atMod 1).D:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (z.atMod 1).dp.ne'
  conv_rhs => rw [← sub_eq_zero]
  change (z.atMod 1).output a.2.1 a.2.2 = 0 ↔ (z.atMod 1).det a.2.1 a.2.2 = 0
  have i := congrArg (fun x : ℤ => x = 0) eq
  simpa only [mul_eq_zero,b,d,o,or_false,false_or,eq_iff_iff] using i

end Gap287.G41.Detector.Chart
end G41DetectSigns

noncomputable section G41DetectZero

/-! In the zero determinant case, one product divides the other
product times the opposite nonzero frequency. These two coordinates
and a divisor label determine the missing product and frequency. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Invoice Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {Δ : ℕ} {α : ℤ} (L : Chart Δ α)

def zeros := L.all.filter fun a => (L.pass a ∧ L.value a = 0) ∧ a.2.2 ≠ 0

def dividend (a : L.Address) := a.2.2.natAbs*(L.row a.1).x

def placeAt (a : L.Address) :=
  Norm.rank (L.dividend a).divisors (L.row a.1).y

theorem inside_zero {a : L.Address} (h : a ∈ L.zeros) :
    a.1 ∈ L.set ∧ a.2.1 ∈ (L.row a.1).f.I ∧ a.2.2 ∈ (L.row a.1).f.K := by
  obtain ⟨x,y⟩ := mem_sigma.mp (mem_filter.mp h).1
  exact ⟨x,mem_product.mp y⟩

theorem relation (e : α ≠ 0) {a : L.Address} (h : a ∈ L.zeros) :
    a.2.1*((L.row a.1).y:ℤ) = a.2.2*((L.row a.1).x:ℤ) :=
  (L.null_iff (mem_filter.mp h).2.1.1 e).mp (mem_filter.mp h).2.1.2

theorem on_list (e : α ≠ 0) {a : L.Address} (h : a ∈ L.zeros) :
    (L.row a.1).y ∈ (L.dividend a).divisors := by
  have u := congrArg Int.natAbs (L.relation e h)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at u
  refine Nat.mem_divisors.mpr ⟨⟨a.2.1.natAbs,u.symm.trans (mul_comm ..)⟩,?_⟩
  exact mul_ne_zero (Int.natAbs_ne_zero.mpr (mem_filter.mp h).2.2) (L.row a.1).xp.ne'

def zeroCode (m : ℕ) (tag : L.ι → Fin m) (a : L.Address) :=
  let z := L.row a.1
  (z.x,a.2.2,L.placeAt a,z.t,z.q,z.d₁,z.order,tag a.1)

theorem uniqueZero (e : α ≠ 0) {m : ℕ} (tag : L.ι → Fin m)
    (h : ∀ i ∈ L.set, ∀ k ∈ L.set, L.mark i = L.mark k → tag i = tag k → i = k)
    (one : ∀ i ∈ L.set, (L.row i).d₂ = 1) :
    Set.InjOn (L.zeroCode m tag) ↑L.zeros := by
  rintro ⟨i,k,l⟩ hi ⟨i',k',l'⟩ hi' eq
  have a := (L.inside_zero hi).1
  have b := (L.inside_zero hi').1
  have u := L.on_list e hi
  have v := L.on_list e hi'
  have z := L.relation e hi
  have z' := L.relation e hi'
  simp only [zeroCode,Prod.mk.injEq] at eq
  obtain ⟨x,rfl,p,t,q,d,o,r⟩ := eq
  simp only [placeAt,dividend,x] at p
  simp only [dividend,x] at u
  have y := Norm.faithful u v p
  have g : i = i' := h i a i' b
    ((L.row i).same (L.row i') x y q t d ((one i a).trans (one i' b).symm) o) r
  subst i'
  have w : k = k' := mul_right_cancel₀ (Int.natCast_ne_zero.mpr (L.row i).yp.ne')
    (z.trans z'.symm)
  subst k'
  rfl

section Cost
variable {s : Column.Sizes} {L : Chart s.Δ α} {k m : ℕ}
    {Z M N κ G X U V D C : ℝ}
    (p : Params s α L Z M N κ) (w : Width s α L X) (t : Invoice.Scale k X)
    (h : Family s α L G X m)

include p in
theorem nonvanishing : α ≠ 0 :=
  Int.natAbs_pos.mp (by rw [p.abs]; exact p.positive)

include p w t in
theorem zero_divisor {a : L.Address} (e : a ∈ L.zeros) :
    L.placeAt a < Norm.allowance X := by
  apply (Norm.ordinal (L.on_list (nonvanishing p) e)).trans_le
  apply absolute t
  obtain ⟨b,_,d⟩ := L.inside_zero e
  have j := (p.test _ b).hi _ d
  have i : (a.2.2.natAbs:ℝ) ≤ 2*s.J := by simpa using j
  have u : ((L.row a.1).x:ℝ) ≤ 2*s.A := by exact_mod_cast (p.geometry _ b).1
  have y := t.pos
  have z := t.long (show (2:ℝ) ≤ 10^60 by norm_num)
  have j₀ := w.j
  have a₀ := w.a
  rw [dividend,Nat.cast_mul]
  calc
    _ ≤ 2*(s.J:ℝ)*(2*s.A) := by gcongr
    _ ≤ X*X*(X*X) := by gcongr
    _ = X^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ t.x (by decide)

include p w t h in
theorem zero_count :
    L.zeros.card ≤ 160*s.A*s.J*s.Q*s.F*s.D^2*(Norm.allowance X)^5*m := by
  obtain ⟨f,j⟩ := h.mult
  let I := Icc (1:ℕ) (2*s.A) ×ˢ Icc (-(2*(s.J:ℤ))) (2*(s.J:ℤ)) ×ˢ
    range (Norm.allowance X) ×ˢ Icc (1:ℕ) (2*s.F) ×ˢ Icc (1:ℕ) (2*s.Q) ×ˢ
    Icc (1:ℕ) (4*s.D^2) ×ˢ range ((Norm.allowance X)^4) ×ˢ (univ : Finset (Fin m))
  have d₂ (i : L.ι) (e : i ∈ L.set) : (L.row i).d₂ = 1 := by
    obtain ⟨x,y⟩ := mem_Icc.mp (p.ranges i e).2.2.2
    exact le_antisymm y x
  have bound : L.zeros.card ≤ I.card := by
    apply card_le_card_of_injOn (L.zeroCode m f) _ (L.uniqueZero (nonvanishing p) f j d₂)
    intro a e
    obtain ⟨b,_,d⟩ := L.inside_zero e
    obtain ⟨u,v,r,_⟩ := p.ranges _ b
    have lo := abs_le.mp ((p.test _ b).hi _ d)
    change L.zeroCode m f a ∈ I
    simp only [I,zeroCode,mem_product,mem_Icc,mem_range,mem_univ]
    refine ⟨⟨(L.row a.1).xp,(p.geometry _ b).1⟩,?_,zero_divisor p w t e,
      ⟨(L.row a.1).tp,(mem_Icc.mp v).2⟩,⟨(L.row a.1).qp,(mem_Icc.mp u).2⟩,
      ⟨(L.row a.1).dp,(mem_Icc.mp r).2⟩,(L.row a.1).lt (factors_paid p w t _ b),trivial⟩
    exact_mod_cast lo
  have n : (Icc (-(2*(s.J:ℤ))) (2*(s.J:ℤ))).card ≤ 5*s.J := by
    rw [Int.card_Icc]
    have z := s.jp
    omega
  apply bound.trans
  simp only [I,card_product,Nat.card_Icc,card_range,card_univ,Fintype.card_fin,
    Nat.add_sub_cancel]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ n))
  exact le_of_eq (by ring)
end Cost

end Gap287.G41.Detector.Chart
end G41DetectZero

noncomputable section G41DetectSum

/-! Sum the diagonal without an absolute value on the nonzero
determinants. The complete grid is charged only here. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Invoice Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {k m : ℕ}
    {Z M N κ G X U V D C : ℝ} (p : Params s α L Z M N κ)
    (w : Width s α L X) (t : Invoice.Scale k X) (h : Family s α L G X m)

theorem zero_grid (d : 1 ≤ D) (c : 1 ≤ C) (u v : ℕ+) :
    ‖kernel D C u v 0‖ ≤ 36*D*C := by
  let f := fun z y : ℤ =>
    if IsCoprime ((u:ℤ)*y) ((v:ℤ)*z) then (1:ℂ) else 0
  have j (z y : ℤ) : Matches u v 0 f z y := by
    constructor
    · intro h
      obtain ⟨a,b,e⟩ := h
      refine ⟨a,Int.modEq_iff_dvd.mpr ⟨b,?_⟩,?_⟩
      · linear_combination -e
      have h' : IsCoprime ((u:ℤ)*y) ((v:ℤ)*z) := ⟨a,b,e⟩
      simp [f,h',rationalWave]
    intro h
    exact ite_eq_right h
  rw [on_grid D C (zero_lt_one.trans_le d) (fun z _ y _ => j z y)]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ (6*D) ?_).trans
  · rw [nsmul_eq_mul]
    have z := zero_le_one.trans d
    exact (mul_le_mul_of_nonneg_right (axis_card c) (by positivity : 0 ≤ 6*D)).trans_eq (by ring)
  intro z _
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ 1 ?_).trans
  · rw [nsmul_eq_mul,mul_one]; exact axis_card d
  intro y _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pad_bounds ..).1]
  exact (mul_le_mul (pad_bounds ..).2
    (by unfold f;split <;> simp : ‖f z y‖ ≤ 1) (norm_nonneg _) zero_le_one).trans_eq (mul_one _)

def zeroPrice (s : Column.Sizes) (X D C : ℝ) :=
  small X^10 * s.A*s.J*s.Q*s.F*s.D^2*D*C

include p w t h in
theorem pay_zero (d : 1 ≤ D) (c : 1 ≤ C) :
    ‖L.null D C‖ ≤ zeroPrice s X D C := by
  have rewrite : L.null D C = ∑ a ∈ L.zeros, L.termFee D C a := by
    rw [null,zeros,sum_filter]
    refine sum_congr rfl fun a ha => ?_
    by_cases l : a.2.2 = 0
    · have y := (w.zero a.1 (mem_sigma.mp ha).1).2
      simp only [termFee,plain,l,y,mul_zero,zero_mul,ne_eq,not_true_eq_false,and_false,
        ite_self]
    simp [l]
  have b := t.sp
  have dp := zero_lt_one.trans_le d
  have cp := zero_lt_one.trans_le c
  rw [rewrite]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ (small X*small X*(36*D*C)) ?_).trans
  · rw [nsmul_eq_mul]
    have e := (Nat.cast_le (α:=ℝ)).mpr (zero_count p w t h)
    push_cast at e
    have g := allowance_cost t
    have y := h.cap
    have f := t.up (show (160:ℝ) ≤ 10^60 by norm_num)
    have a := t.up (show (36:ℝ) ≤ 10^60 by norm_num)
    apply (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ small X*small X*(36*D*C))).trans
    let z := small X
    calc
      _ ≤ z*s.A*s.J*s.Q*s.F*(s.D:ℝ)^2*z^5*z*(z*z*(z*D*C)) := by
        unfold z
        gcongr
      _ = _ := by unfold z zeroPrice;ring
  intro a ha
  obtain ⟨k,i,j⟩ := L.inside_zero ha
  rw [termFee,plain,norm_mul,norm_mul,(mem_filter.mp ha).2.1.2]
  exact mul_le_mul (mul_le_mul (h.left _ k _ i) (h.right _ k _ j) (norm_nonneg _) b.le)
    (zero_grid d c _ _) (norm_nonneg _) (by positivity)

variable {o : Bars (log X)} (a : Alignment s X U V D C G o)

include t a in
theorem zero_small : zeroPrice s X D C ≤ goal s o := by
  have e : o.a+o.b-Bars.margin (log X) ≤ log s.A := by
    linarith only [(abs_le.mp a.base).1]
  have i := o.diagonal a.level e
  have y := (abs_le.mp a.level.first).2
  have z := (abs_le.mp a.level.second).2
  have b := t.sp
  have p : 0 < (s.A:ℝ) := Nat.cast_pos.mpr s.ap
  have f : 0 < (s.F:ℝ) := Nat.cast_pos.mpr s.fp
  have j : 0 < (s.J:ℝ) := Nat.cast_pos.mpr s.jp
  have q : 0 < (s.Q:ℝ) := Nat.cast_pos.mpr s.qp
  have r : 0 < (s.D:ℝ) := Nat.cast_pos.mpr s.dp
  have d := zero_lt_one.trans_le a.d
  have c := zero_lt_one.trans_le a.c
  unfold zeroPrice goal
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_div,Real.log_exp,t.log_small]
  push_cast
  unfold eta
  unfold Bars.margin at y z
  linarith only [i,y,z,t.huge,(abs_le.mp a.base).2,show
    Bars.margin (log X) = log X/10^8 by rfl]

include p w t h a in
theorem all_price (y : Normal s Z M N κ X) (l : L.Located U V) :
    ‖L.allFees D C‖ ≤ 3*goal s o := by
  rw [disjoint]
  exact (norm_add_le ..).trans ((add_le_add
    ((pay_zero p w t h a.d a.c).trans (zero_small t a))
    (determinant_price t a p w h y l)).trans_eq (by ring))

end Gap287.G41.Detector.Chart
end G41DetectSum
