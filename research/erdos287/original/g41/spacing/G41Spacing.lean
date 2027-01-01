import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The varying denominator in the norm preceding (11) of G41. -/

noncomputable section
namespace Gap287.G41.Spacing

open Finset

/-- Signed frequencies and the product of the two remaining auxiliary factors. -/
@[ext] structure Triple where
  h : ℤ
  k : ℤ
  d : ℕ
  deriving DecidableEq

def Eqn (a b l : ℤ) (x : Triple) : Prop := b*x.h - a*x.k = l*x.d

/-- The first fraction taken as a real number. -/
def value (x : Triple) : ℝ := x.h / (x.d : ℝ)

/-- The ratio C is an integer upper bound. L need not be integral. -/
def Window (J L : ℝ) (C : ℕ) (x : Triple) : Prop :=
  |(x.h : ℝ)| ≤ J ∧ L ≤ x.d ∧ (x.d : ℝ) ≤ C*L

variable {a b l : ℤ} {x y : Triple} {J L : ℝ} {C : ℕ} {s : Finset Triple}

/-- Write g for the original common divisor and q for the complete factor
    qΔ. Cancelling g requires the coprimality supplied by the disjoint
    colors in Moving. The reduced output quotient is nonzero. -/
theorem reduceDeterminant (g q : ℤ) (hg : IsCoprime (q*x.d) g)
    (hdiv : q*x.d ∣ (g*b)*x.h - (g*a)*x.k)
    (hne : (g*b)*x.h - (g*a)*x.k ≠ 0) :
    ∃ l : ℤ, Eqn a b l x ∧ l ≠ 0 ∧ q ∣ l ∧
      (g*b)*x.h - (g*a)*x.k = l*(x.d:ℤ)*g := by
  rw [mul_assoc,mul_assoc,← mul_sub] at hdiv
  obtain ⟨z,hz⟩ := hg.dvd_of_dvd_mul_left hdiv
  have he : (g*b)*x.h - (g*a)*x.k = q*z*(x.d:ℤ)*g := by
    linear_combination g * hz
  refine ⟨q*z, ?_, ?_, dvd_mul_right .., he⟩
  · unfold Eqn
    rw [hz]
    ring
  intro hh
  exact hne (by rw [he,hh,zero_mul,zero_mul])

/-- A single inverse of b works throughout the class of solutions. This
    cleared congruence is valid even without assuming d a unit modulo a. -/
theorem residue (hc : IsCoprime a b) (l : ℤ) :
    ∃ u : ℤ, u*b ≡ 1 [ZMOD a] ∧
      ∀ x, Eqn a b l x → x.h ≡ l*u*x.d [ZMOD a] := by
  obtain ⟨r,u,hu⟩ := hc
  refine ⟨u, Int.modEq_iff_dvd.mpr ⟨r, ?_⟩, ?_⟩
  · linear_combination -hu
  intro x hx
  unfold Eqn at hx
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(r*x.h + u*x.k), ?_⟩
  linear_combination x.h * hu - u * hx

/-- When d is a unit, the literal modular quotient in the draft follows. -/
theorem quotientResidue (hc : IsCoprime a b) (hd : IsCoprime a (x.d:ℤ))
    (hx : Eqn a b l x) :
    ∃ u v : ℤ, u*b ≡ 1 [ZMOD a] ∧ v*x.d ≡ 1 [ZMOD a] ∧
      x.h*v ≡ l*u [ZMOD a] := by
  obtain ⟨u,hu,h⟩ := residue hc l
  obtain ⟨v,hv,_⟩ := residue hd l
  refine ⟨u,v,hu,hv,?_⟩
  have hh := (h x hx).mul_right v
  rw [mul_assoc (l*u),mul_comm (x.d:ℤ) v] at hh
  exact hh.trans (by simpa only [mul_one] using hv.mul_left (l*u))

theorem crossDivides (hc : IsCoprime a b) (hx : Eqn a b l x) (hy : Eqn a b l y) :
    a ∣ y.h*x.d - x.h*y.d := by
  apply hc.dvd_of_dvd_mul_right
  refine ⟨y.k*x.d - x.k*y.d, ?_⟩
  unfold Eqn at hx hy
  linear_combination x.d * hy - y.d * hx

theorem separation (ha : 0 < a) (hc : IsCoprime a b)
    (hx : Eqn a b l x) (hy : Eqn a b l y) (hL : 0 < L)
    (wx : Window J L C x) (wy : Window J L C y) (h : value x < value y) :
    (a : ℝ) / (C*L)^2 ≤ value y - value x := by
  have px := hL.trans_le wx.2.1
  have py := hL.trans_le wy.2.1
  unfold value at h ⊢
  have hpos : 0 < y.h*(x.d:ℤ) - x.h*(y.d:ℤ) := by
    apply sub_pos.mpr
    exact_mod_cast (div_lt_div_iff₀ px py).mp h
  have hint := Int.le_of_dvd hpos (crossDivides hc hx hy)
  have hr : (a:ℝ) ≤ (y.h:ℝ)*x.d - (x.h:ℝ)*y.d := by exact_mod_cast hint
  have hden : (y.d:ℝ)*x.d ≤ (C*L)^2 := by
    rw [sq]
    exact mul_le_mul wy.2.2 wx.2.2 px.le (py.le.trans wy.2.2)
  rw [div_sub_div _ _ py.ne' px.ne', mul_comm (y.d:ℝ) (x.h:ℝ)]
  exact (div_le_div_of_nonneg_left (by positivity) (mul_pos py px) hden).trans
    (div_le_div_of_nonneg_right hr (mul_pos py px).le)

private lemma packing (t : Finset ℝ) {lo hi δ : ℝ}
    (hd : 0 < δ) (horder : lo ≤ hi) (hbox : ∀ x ∈ t, lo ≤ x ∧ x ≤ hi)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x < y → δ ≤ y-x) :
    (t.card:ℝ) ≤ 1 + (hi-lo)/δ := by
  induction t using Finset.induction_on_max generalizing hi with
  | empty =>
    rw [card_empty,Nat.cast_zero]
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr horder) hd.le)
  | insert z t hz ih =>
    rw [card_insert_of_notMem (fun h => (hz z h).false),Nat.cast_add,Nat.cast_one]
    have he : ∀ w ∈ t, lo ≤ w ∧ w ≤ hi-δ := by
      intro w hw
      have hw' : w ∈ insert z t := mem_insert_of_mem hw
      have hz' := mem_insert_self z t
      refine ⟨(hbox w hw').1, ?_⟩
      linarith only [(hbox z hz').2,hsep w hw' z hz' (hz w hw)]
    rcases t.eq_empty_or_nonempty with rfl|⟨w,hw⟩
    · rw [card_empty,Nat.cast_zero,zero_add]
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr horder) hd.le)
    have hl := (he w hw).1.trans (he w hw).2
    have hh := ih hl he (fun x hx y hy => hsep x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    rw [show hi-δ-lo = (hi-lo)-δ by ring,sub_div,div_self hd.ne'] at hh
    linarith only [hh]

/-- A single denominator window [L, C L], including the unit case. -/
theorem classCount (ha : 0 < a) (hc : IsCoprime a b)
    (hJ : 0 ≤ J) (hL : 0 < L) (hC : 0 < C)
    (hs : ∀ x ∈ s, Eqn a b l x ∧ Window J L C x) :
    ((s.image value).card:ℝ) ≤ 1 + 2*(C:ℝ)^2*J*L/a := by
  have hd : 0 < (a:ℝ)/(C*L)^2 := by positivity
  have hh : -(J/L) ≤ J/L := neg_le_self (by positivity)
  have hbox (r) (hr : r ∈ s.image value) : -(J/L) ≤ r ∧ r ≤ J/L := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨hw,hd',_⟩ := (hs x hx).2
    rw [← abs_le,value,abs_div,abs_of_pos (hL.trans_le hd')]
    exact div_le_div₀ hJ hw hL hd'
  apply (packing _ hd hh hbox ?_).trans_eq
  · field_simp
    ring
  intro r hr t ht hrt
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  exact separation ha hc (hs _ hx).1 (hs _ hy).1 hL (hs _ hx).2 (hs _ hy).2 hrt

/-- The scale of a signed triple. -/
def mult (x : Triple) : ℕ := Nat.gcd (Nat.gcd x.h.natAbs x.k.natAbs) x.d

def dilate (m : ℕ) (x : Triple) : Triple := ⟨m*x.h,m*x.k,m*x.d⟩

def core (x : Triple) : Triple :=
  ⟨x.h/(mult x:ℤ),x.k/(mult x:ℤ),x.d/mult x⟩

private lemma mult_pos (hd : 0 < x.d) : 0 < mult x :=
  Nat.gcd_pos_of_pos_right _ hd

private lemma mult_dilate (m : ℕ) (x : Triple) :
    mult (dilate m x) = m*mult x := by
  simp only [mult,dilate,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left]

private lemma recover (x : Triple) : dilate (mult x) (core x) = x := by
  have hg : mult x ∣ x.h.natAbs.gcd x.k.natAbs := Nat.gcd_dvd_left ..
  apply Triple.ext
  · apply Int.mul_ediv_cancel'
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact hg.trans (Nat.gcd_dvd_left ..)
  · apply Int.mul_ediv_cancel'
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact hg.trans (Nat.gcd_dvd_right ..)
  · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)

private lemma core_dilate {m : ℕ} (hm : 0 < m) (x : Triple) :
    core (dilate m x) = core x := by
  have hi : 0 < (m:ℤ) := by exact_mod_cast hm
  simp only [core,mult_dilate,Nat.cast_mul]
  apply Triple.ext
  · exact Int.mul_ediv_mul_of_pos x.h (mult x) hi
  · exact Int.mul_ediv_mul_of_pos x.k (mult x) hi
  · exact Nat.mul_div_mul_left x.d (mult x) hm

/-- Equal first fractions force equal second fractions by the equation,
    even when the output is zero. -/
theorem proportional (ha : 0 < a) (hx : Eqn a b l x) (hy : Eqn a b l y)
    (px : 0 < x.d) (py : 0 < y.d) (he : value x = value y) :
    dilate y.d x = dilate x.d y := by
  have hh : (y.d:ℤ)*x.h = (x.d:ℤ)*y.h := by
    unfold value at he
    rw [div_eq_div_iff (by positivity) (by positivity)] at he
    rw [mul_comm,mul_comm (x.d:ℤ)]
    exact_mod_cast he
  apply Triple.ext hh
  · change (y.d:ℤ)*x.k = (x.d:ℤ)*y.k
    apply mul_left_cancel₀ ha.ne'
    unfold Eqn at hx hy
    linear_combination b * hh - y.d * hx + x.d * hy
  · exact Nat.mul_comm ..

theorem primitiveClass (ha : 0 < a) (hx : Eqn a b l x) (px : 0 < x.d) :
    mult (core x) = 1 ∧ dilate (mult x) (core x) = x ∧
      ∀ y, Eqn a b l y → 0 < y.d → value y = value x →
        core y = core x ∧ dilate (mult y) (core x) = y := by
  refine ⟨?_,recover x,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (mult_pos px)
    rw [← mult_dilate,recover,mul_one]
  intro y hy py he
  have hp := congrArg core (proportional ha hy hx py px he)
  rw [core_dilate px,core_dilate py] at hp
  exact ⟨hp, hp ▸ recover y⟩

/-- The anchor x may be any member. No uniform lower bound on its
    own multiplicity is required. -/
theorem fiberCard (ha : 0 < a) (hL : 0 < L)
    (hs : ∀ y ∈ s, Eqn a b l y ∧ Window J L C y) (hx : x ∈ s) :
    (s.filter (fun y => value y = value x)).card ≤ C * mult x := by
  have hd (z) (hz : z ∈ s) : 0 < z.d := Nat.cast_pos.mp (hL.trans_le (hs z hz).2.2.1)
  have hprim := (primitiveClass ha (hs x hx).1 (hd x hx)).2.2
  have hn : (Icc 1 (C * mult x)).card = C * mult x := by
    rw [Nat.card_Icc,Nat.add_sub_cancel]
  refine le_trans ?_ hn.le
  apply card_le_card_of_injOn mult
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    apply mem_Icc.mpr
    refine ⟨mult_pos (hd _ hy), ?_⟩
    have hdy : y.d ≤ C*x.d := by
      have h := (hs y hy).2.2.2.trans
        (mul_le_mul_of_nonneg_left (hs x hx).2.2.1 (Nat.cast_nonneg C))
      exact_mod_cast h
    have hp := congrArg mult (proportional ha (hs y hy).1 (hs x hx).1 (hd y hy) (hd x hx) he)
    rw [mult_dilate,mult_dilate] at hp
    apply Nat.le_of_mul_le_mul_left _ (hd x hx)
    rw [hp,←mul_assoc,mul_comm x.d]
    exact Nat.mul_le_mul_right _ hdy
  intro y hy z hz he
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  have hr := (hprim y (hs _ hy).1 (hd y hy) ey).2
  rw [he] at hr
  exact hr.symm.trans (hprim z (hs _ hz).1 (hd z hz) ez).2

variable {E : Type*} [NormedAddCommGroup E]

private lemma cauchy {ι : Type*} (t : Finset ι) (w : ι → E) :
    ‖∑ i ∈ t, w i‖^2 ≤ (t.card:ℝ) * ∑ i ∈ t, ‖w i‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le t w) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := t) (f := fun i => ‖w i‖))

/-- Both uses of Cauchy, including the actual multiplicity loss inside
    each class. E can be the complex numbers. -/
theorem weighted (ha : 0 < a) (hc : IsCoprime a b)
    (hJ : 0 ≤ J) (hL : 0 < L) (hC : 0 < C)
    (hs : ∀ x ∈ s, Eqn a b l x ∧ Window J L C x) (w : Triple → E) :
    ‖∑ x ∈ s, w x‖^2 ≤ (1 + 2*(C:ℝ)^2*J*L/a) *
      ∑ x ∈ s, (C:ℝ)*mult x*‖w x‖^2 := by
  have hm : ∀ x ∈ s, value x ∈ s.image value := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm w, ← sum_fiberwise_of_maps_to hm
    (fun x => (C:ℝ)*mult x*‖w x‖^2)]
  refine (cauchy _ _).trans (mul_le_mul (classCount ha hc hJ hL hC hs) ?_
    (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
  apply sum_le_sum
  intro r _
  apply (cauchy _ _).trans
  rw [mul_sum]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  rw [← he]
  exact_mod_cast fiberCard ha hL hs hx

/-- Both signs are included, zero is excluded. -/
def freq (J : ℝ) : Finset ℤ := (Icc (-(⌊J⌋₊:ℤ)) (⌊J⌋₊:ℤ)).erase 0

def common (p : ℤ × ℤ) : ℕ := p.1.natAbs.gcd p.2.natAbs

def pair (x : Triple) : ℤ × ℤ := (x.h, x.k)

private lemma freq_iff (hJ : 0 ≤ J) (m : ℤ) :
    m ∈ freq J ↔ 0 < (m.natAbs:ℝ) ∧ (m.natAbs:ℝ) ≤ J := by
  rw [freq,mem_erase,mem_Icc,Nat.cast_pos,Int.natAbs_pos,← Nat.le_floor_iff hJ]
  omega

private lemma freq_abs (hJ : 0 ≤ J) (m : ℤ) :
    m ∈ freq J ↔ 0 < |(m:ℝ)| ∧ |(m:ℝ)| ≤ J := by
  rw [freq_iff hJ,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

private lemma freq_card (hJ : 0 ≤ J) : ((freq J).card:ℝ) ≤ 2*J := by
  have h0 : (0:ℤ) ∈ Icc (-(⌊J⌋₊:ℤ)) (⌊J⌋₊:ℤ) := mem_Icc.mpr (by omega)
  have hh : (freq J).card = 2*⌊J⌋₊ := by
    rw [freq,card_erase_of_mem h0,Int.card_Icc]
    omega
  rw [hh,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hJ) (by norm_num)

private lemma quotient {m : ℤ} {g : ℕ} (hg : 0 < g) (hJ : 0 ≤ J)
    (hm : m ∈ freq J) (hd : g ∣ m.natAbs) :
    m/(g:ℤ) ∈ freq (J/g) ∧ m/(g:ℤ) * g = m := by
  have hh : (g:ℤ) ∣ m := Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hd)
  have he := Int.ediv_mul_cancel hh
  have hg' : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  refine ⟨(freq_abs (by positivity) _).mpr ?_, he⟩
  obtain ⟨hl,hu⟩ := (freq_abs hJ _).mp hm
  rw [← he,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hg'] at hl hu
  exact ⟨pos_of_mul_pos_left hl hg'.le,(le_div_iff₀ hg').mpr hu⟩

private lemma common_card {g : ℕ} (hg : 0 < g) (hJ : 0 ≤ J) :
    (((freq J ×ˢ freq J).filter (fun p => common p = g)).card:ℝ) ≤ (2*(J/g))^2 := by
  let q (p : ℤ × ℤ) := (p.1/(g:ℤ), p.2/(g:ℤ))
  let t := (freq J ×ˢ freq J).filter (fun p => common p = g)
  have aux (p) (hp : p ∈ t) :
      q p ∈ freq (J/g) ×ˢ freq (J/g) ∧ ((q p).1*g,(q p).2*g) = p := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    obtain ⟨ha,hb⟩ := quotient hg hJ h1 (he ▸ Nat.gcd_dvd_left ..)
    obtain ⟨hc,hd⟩ := quotient hg hJ h2 (he ▸ Nat.gcd_dvd_right ..)
    exact ⟨mem_product.mpr ⟨ha,hc⟩,Prod.ext hb hd⟩
  have h : t.card ≤ (freq (J/g) ×ˢ freq (J/g)).card := by
    apply card_le_card_of_injOn q (fun p hp => (aux p hp).1)
    intro p hp r hr he
    have he' := (aux p hp).2
    rw [he] at he'
    exact he'.symm.trans (aux r hr).2
  apply (Nat.cast_le.mpr h).trans
  rw [card_product,Nat.cast_mul,sq]
  exact mul_self_le_mul_self (Nat.cast_nonneg _) (freq_card (by positivity))

/-- Summing the two-frequency gcd pays at most one logarithm. -/
theorem gcdSum (hJ : 1 ≤ J) :
    (∑ p ∈ freq J ×ˢ freq J, (common p:ℝ)) ≤ 4*J^2*(1+Real.log J) := by
  have hj := zero_le_one.trans hJ
  have hm (p) (hp : p ∈ freq J ×ˢ freq J) : common p ∈ Icc 1 ⌊J⌋₊ := by
    obtain ⟨hl,hu⟩ := (freq_iff hj _).mp (mem_product.mp hp).1
    have hh := Nat.cast_pos.mp hl
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hh,
      (Nat.gcd_le_left _ hh).trans (Nat.le_floor hu)⟩
  have hh : (∑ g ∈ Icc 1 ⌊J⌋₊, (g:ℝ)⁻¹) ≤ 1+Real.log J := by
    have h := harmonic_le_one_add_log ⌊J⌋₊
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
    have hf : 0 < (⌊J⌋₊:ℝ) := by
      exact Nat.cast_pos.mpr ((Nat.le_floor_iff hj).mpr
        (by simpa only [Nat.cast_one] using hJ : ((1:ℕ):ℝ) ≤ J))
    exact h.trans (add_le_add le_rfl (Real.log_le_log hf (Nat.floor_le hj)))
  rw [← sum_fiberwise_of_maps_to' hm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro g hg
  have hg' : 0 < g := (mem_Icc.mp hg).1
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (common_card hg' hj) (Nat.cast_nonneg g)).trans_eq
  field_simp
  ring

def residual (a b : ℤ) (p : ℤ × ℤ) : ℤ := b*p.1 - a*p.2

/-- Divisor counting is performed after dropping the output label. -/
theorem residualCard
    (hs : ∀ x ∈ s, residual a b (pair x) ≠ 0 ∧ (x.d:ℤ) ∣ residual a b (pair x))
    (p : ℤ × ℤ) :
    (s.filter (fun x => pair x = p)).card ≤ (residual a b p).natAbs.divisors.card := by
  apply card_le_card_of_injOn Triple.d
  · intro x hx
    obtain ⟨hsx,rfl⟩ := mem_filter.mp hx
    obtain ⟨hn,hd⟩ := hs _ hsx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,Int.natAbs_ne_zero.mpr hn⟩
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  intro x hx y hy he
  have hp := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  exact Triple.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp) he

variable {B τ : ℝ}

private lemma totalWeight (hJ : 1 ≤ J) (hτ : 0 ≤ τ)
    (hd : ∀ p ∈ freq J ×ˢ freq J, ((residual a b p).natAbs.divisors.card:ℝ) ≤ τ)
    (hf : ∀ x ∈ s, pair x ∈ freq J ×ˢ freq J)
    (hs : ∀ x ∈ s, residual a b (pair x) ≠ 0 ∧ (x.d:ℤ) ∣ residual a b (pair x))
    (w : Triple → E) (hw : ∀ x ∈ s, ‖w x‖ ≤ B) (C : ℕ) :
    (∑ x ∈ s, (C:ℝ)*mult x*‖w x‖^2) ≤ C*B^2*τ*(4*J^2*(1+Real.log J)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gcdSum hJ) (by positivity))
  rw [← sum_fiberwise_of_maps_to hf,mul_sum]
  apply sum_le_sum
  intro p hp
  let t := s.filter (fun x => pair x = p)
  have ht : (t.card:ℝ) ≤ τ := (Nat.cast_le.mpr (residualCard hs p)).trans (hd _ hp)
  calc
    _ ≤ ∑ _ ∈ t, (C:ℝ)*common p*B^2 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hsx,rfl⟩ := mem_filter.mp hx
      have hm : mult x ≤ common (pair x) :=
        Nat.gcd_le_left _ (Nat.gcd_pos_of_pos_left _
          (Nat.cast_pos.mp ((freq_iff (zero_le_one.trans hJ) _).mp
            (mem_product.mp (hf x hsx)).1).1))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (norm_nonneg _) (hw _ hsx) 2) (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
      ring

/-- One fixed reduced pair and difference. Labels may be arbitrary and
    need only determine the integer quotient l. All splittings represented
    by a single triple must already be combined in w. -/
theorem outputBound {ι : Type*} [DecidableEq ι] (out : Triple → ι) (T : Finset ι)
    (quot : ι → ℤ) (ha : 0 < a) (hc : IsCoprime a b)
    (hJ : 1 ≤ J) (hL : 0 < L) (hC : 0 < C) (hτ : 0 ≤ τ)
    (hd : ∀ p ∈ freq J ×ˢ freq J, ((residual a b p).natAbs.divisors.card:ℝ) ≤ τ)
    (hm : ∀ x ∈ s, out x ∈ T)
    (hf : ∀ x ∈ s, pair x ∈ freq J ×ˢ freq J)
    (hs : ∀ x ∈ s, Eqn a b (quot (out x)) x ∧ quot (out x) ≠ 0 ∧ Window J L C x)
    (w : Triple → E) (hw : ∀ x ∈ s, ‖w x‖ ≤ B) :
    (∑ i ∈ T, ‖∑ x ∈ s with out x = i, w x‖^2) ≤
      (1 + 2*(C:ℝ)^2*J*L/a) * (C*B^2*τ*(4*J^2*(1+Real.log J))) := by
  have hr (x) (hx : x ∈ s) :
      residual a b (pair x) ≠ 0 ∧ (x.d:ℤ) ∣ residual a b (pair x) := by
    obtain ⟨he,hn,hwin⟩ := hs x hx
    have hpos : 0 < x.d := Nat.cast_pos.mp (hL.trans_le hwin.2.1)
    change residual a b (pair x) = quot (out x)*x.d at he
    rw [he]
    exact ⟨mul_ne_zero hn (by positivity),dvd_mul_left ..⟩
  have hj := zero_le_one.trans hJ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (totalWeight hJ hτ hd hf hr w hw C)
    (by positivity))
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum fun i _ => weighted ha hc hj hL hC (l := quot i) ?_ w
  intro x hx
  obtain ⟨hsx,rfl⟩ := mem_filter.mp hx
  exact ⟨(hs x hsx).1,(hs x hsx).2.2⟩

abbrev Products := ℕ × ℕ

def g₀ (p : Products) := p.1.gcd p.2
def a₀ (p : Products) := p.1 / g₀ p
def b₀ (p : Products) := p.2 / g₀ p

/-- The common ratio bound K can cover products of two dyadic ranges. -/
def Block (A G K : ℝ) (p : Products) : Prop :=
  A ≤ p.1 ∧ (p.1:ℝ) ≤ K*A ∧ A ≤ p.2 ∧ (p.2:ℝ) ≤ K*A ∧
    G ≤ g₀ p ∧ (g₀ p:ℝ) ≤ K*G

variable {A G K F : ℝ} {P : Finset Products}

private lemma recoverProducts (p : Products) :
    (g₀ p*a₀ p, g₀ p*b₀ p) = p :=
  Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..))
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..))

private lemma blockLengths {p : Products}
    (hA : 0 < A) (hG : 0 < G) (hp : Block A G K p) :
    0 < g₀ p ∧ 0 < a₀ p ∧ 0 < b₀ p ∧
    (a₀ p:ℝ) ≤ K*A/G ∧ (b₀ p:ℝ) ≤ K*A/G ∧ A ≤ K*G*a₀ p := by
  obtain ⟨ha,ha',hb,hb',hg,hg'⟩ := hp
  have eq1 : (g₀ p:ℝ)*a₀ p = p.1 := by
    rw [← Nat.cast_mul,show g₀ p*a₀ p = p.1 from congrArg Prod.fst (recoverProducts p)]
  have eq2 : (g₀ p:ℝ)*b₀ p = p.2 := by
    rw [← Nat.cast_mul,show g₀ p*b₀ p = p.2 from congrArg Prod.snd (recoverProducts p)]
  have h1 : 0 < p.1 := Nat.cast_pos.mp (hA.trans_le ha)
  have h2 : 0 < p.2 := Nat.cast_pos.mp (hA.trans_le hb)
  refine ⟨Nat.cast_pos.mp (hG.trans_le hg),Nat.div_gcd_pos_of_pos_left _ h1,
    Nat.div_gcd_pos_of_pos_right _ h2,?_,?_,?_⟩
  · rw [le_div_iff₀ hG,mul_comm]
    exact (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)).trans (eq1.le.trans ha')
  · rw [le_div_iff₀ hG,mul_comm]
    exact (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)).trans (eq2.le.trans hb')
  · exact ha.trans (eq1.ge.trans (mul_le_mul_of_nonneg_right hg' (Nat.cast_nonneg _)))

/-- Count pairs before splitting their two products into slots. -/
theorem productCount (hA : 0 < A) (hG : 0 < G) (hK : 0 < K)
    (hp : ∀ p ∈ P, Block A G K p) :
    (P.card:ℝ) ≤ K^3*A^2/G := by
  let u := Icc 1 ⌊K*G⌋₊
  let v := Icc 1 ⌊K*A/G⌋₊
  let code (p : Products) := (g₀ p,a₀ p,b₀ p)
  have hh : P.card ≤ (u ×ˢ v ×ˢ v).card := by
    apply card_le_card_of_injOn code
    · intro p h
      obtain ⟨hg,ha,hb,ha',hb',_⟩ := blockLengths hA hG (hp _ h)
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hg,Nat.le_floor (hp p h).2.2.2.2.2⟩,
        mem_product.mpr ⟨mem_Icc.mpr ⟨ha,Nat.le_floor ha'⟩,mem_Icc.mpr ⟨hb,Nat.le_floor hb'⟩⟩⟩
    intro p _ q _ he
    simp only [code, Prod.mk.injEq] at he
    have hh := recoverProducts p
    rw [he.1,he.2.1,he.2.2] at hh
    exact hh.symm.trans (recoverProducts q)
  simp only [u,v,card_product,Nat.card_Icc,Nat.add_sub_cancel] at hh
  apply (Nat.cast_le.mpr hh).trans
  rw [Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ K*G*((K*A/G)*(K*A/G)) := by
      gcongr <;> exact Nat.floor_le (by positivity)
    _ = _ := by field_simp

variable {ι κ : Type*}

/-- A single choice of the product pair, signed difference, and optional
    splitting label. The output index can include both levels and n. -/
structure Slice (ι E : Type*) where
  rows : Finset Triple
  out : Triple → ι
  quot : ι → ℤ
  weight : Triple → E

def coeff [DecidableEq ι] (d : Slice ι E) (i : ι) : E :=
  ∑ x ∈ d.rows with d.out x = i, d.weight x

structure Valid (p : Products) (T : Finset ι) (J L : ℝ) (C : ℕ) (B : ℝ)
    (d : Slice ι E) : Prop where
  labels : ∀ x ∈ d.rows, d.out x ∈ T
  frequencies : ∀ x ∈ d.rows, pair x ∈ freq J ×ˢ freq J
  equation : ∀ x ∈ d.rows, Eqn (a₀ p) (b₀ p) (d.quot (d.out x)) x ∧
    d.quot (d.out x) ≠ 0 ∧ Window J L C x
  weights : ∀ x ∈ d.rows, ‖d.weight x‖ ≤ B

private lemma ratio {p : Products} (hA : 0 < A) (hG : 1 ≤ G)
    (hp : Block A G K p) (hsize : J*L ≤ A) (C : ℕ) :
    1 + 2*(C:ℝ)^2*J*L/a₀ p ≤ (1 + 2*(C:ℝ)^2*K)*G := by
  have hg := zero_lt_one.trans_le hG
  obtain ⟨_,ha,_,_,_,hh⟩ := blockLengths hA hg hp
  rw [add_mul,one_mul]
  refine add_le_add hG ((div_le_iff₀ (Nat.cast_pos.mpr ha)).mpr ?_)
  rw [mul_assoc (2*(C:ℝ)^2) J L, mul_assoc (2*(C:ℝ)^2*K),mul_assoc (2*(C:ℝ)^2) K,
    ← mul_assoc K G]
  exact mul_le_mul_of_nonneg_left (hsize.trans hh) (by positivity)

/-- The finite bound before combining different product pairs, differences
    or splitting labels. Unused labels can have empty rows. -/
theorem blockTotal [DecidableEq ι] (T : Finset ι) (U : Finset κ)
    (d : Products × ℤ × κ → Slice ι E)
    (hA : 0 < A) (hG : 1 ≤ G) (hK : 0 < K)
    (hp : ∀ p ∈ P, Block A G K p)
    (hF : 0 ≤ F) (hJ : 1 ≤ J) (hL : 0 < L) (hC : 0 < C)
    (hsize : J*L ≤ A) (hτ : 0 ≤ τ)
    (hd : ∀ p ∈ P, ∀ r ∈ freq J ×ˢ freq J,
      ((residual (a₀ p) (b₀ p) r).natAbs.divisors.card:ℝ) ≤ τ)
    (hv : ∀ j ∈ P ×ˢ freq F ×ˢ U, Valid j.1 T J L C B (d j)) :
    (∑ j ∈ P ×ˢ freq F ×ˢ U, ∑ i ∈ T, ‖coeff (d j) i‖^2) ≤
      8*K^3*(1 + 2*(C:ℝ)^2*K)*C*B^2*τ*U.card*F*A^2*J^2*(1+Real.log J) := by
  have hg := zero_lt_one.trans_le hG
  let M := (1 + 2*(C:ℝ)^2*K)*G * (C*B^2*τ*(4*J^2*(1+Real.log J)))
  have hlog : 0 ≤ Real.log J := Real.log_nonneg hJ
  have hM : 0 ≤ M := by unfold M; positivity
  have hcard : ((P ×ˢ freq F ×ˢ U).card:ℝ) ≤ K^3*A^2/G * (2*F*U.card) := by
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    exact mul_le_mul (productCount hA hg hK hp)
      (mul_le_mul_of_nonneg_right (freq_card hF) (Nat.cast_nonneg _))
      (by positivity) (by positivity)
  calc
    _ ≤ ∑ _ ∈ P ×ˢ freq F ×ˢ U, M := by
      apply sum_le_sum
      intro j hj
      have hj' := (mem_product.mp hj).1
      obtain ⟨hgp,ha,_,_,_,_⟩ := blockLengths hA hg (hp _ hj')
      have hc : IsCoprime (a₀ j.1:ℤ) (b₀ j.1:ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
        exact Nat.coprime_div_gcd_div_gcd hgp
      have v := hv j hj
      refine (outputBound (d j).out T (d j).quot (by exact_mod_cast ha) hc
        hJ hL hC hτ (hd j.1 hj') v.labels v.frequencies v.equation
        (d j).weight v.weights).trans ?_
      rw [Int.cast_natCast]
      exact mul_le_mul_of_nonneg_right (ratio hA hG (hp _ hj') hsize C)
        (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hcard hM).trans_eq
      unfold M
      field_simp
      ring

/-- To combine slices one needs an actual overlap bound at each output.
    This theorem leaves that arithmetic input explicit. -/
theorem pooledOutputs [DecidableEq E] (T : Finset ι) (S : Finset κ)
    (f : κ → ι → E) {R : ℝ} (hR : 0 ≤ R)
    (hov : ∀ i ∈ T, ((S.filter (fun j => f j i ≠ 0)).card:ℝ) ≤ R) :
    (∑ i ∈ T, ‖∑ j ∈ S, f j i‖^2) ≤ R * ∑ j ∈ S, ∑ i ∈ T, ‖f j i‖^2 := by
  rw [sum_comm (s := S),mul_sum]
  apply sum_le_sum
  intro i hi
  let u := S.filter fun j => f j i ≠ 0
  have hsum : ∑ j ∈ u, f j i = ∑ j ∈ S, f j i := sum_filter_ne_zero _
  rw [← hsum]
  apply (cauchy _ _).trans
  exact mul_le_mul (hov i hi)
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) hR

/-- One output with z = uv and n the absolute output frequency. Both
    original products divide z and each signed difference divides n. -/
theorem overlap {z n : ℕ} {U : Finset κ} {W : Finset (Products × ℤ × κ)}
    (hz : z ≠ 0) (hn : n ≠ 0)
    (hw : ∀ j ∈ W, j.1.1 ∣ z ∧ j.1.2 ∣ z ∧ j.2.1.natAbs ∣ n ∧ j.2.2 ∈ U) :
    W.card ≤ 2*z.divisors.card^2*n.divisors.card*U.card := by
  let code (j : Products × ℤ × κ) :=
    (j.1.1,j.1.2,j.2.1.natAbs,decide (j.2.1 < 0),j.2.2)
  have hh : W.card ≤ (z.divisors ×ˢ z.divisors ×ˢ n.divisors ×ˢ
      (univ : Finset Bool) ×ˢ U).card := by
    apply card_le_card_of_injOn code
    · intro j hj
      obtain ⟨ha,hb,ht,hu⟩ := hw _ hj
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,hz⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hb,hz⟩,
          mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ht,hn⟩,mem_product.mpr ⟨mem_univ _,hu⟩⟩⟩⟩
    rintro ⟨⟨a,b⟩,t,u⟩ _ ⟨⟨c,e⟩,v,w⟩ _ he
    simp only [code,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,ht,hs,rfl⟩ := he
    have hh : t < 0 ↔ v < 0 := by simpa using hs
    have htv : t = v := by omega
    rw [htv]
  rw [card_product,card_product,card_product,card_product,card_univ,Fintype.card_bool] at hh
  exact hh.trans_eq (by ring)

/-- Finite form of (11) for the indicated slices. The two size parameters
    B and card U retain all costs of coefficients and labels. The common
    divisor bound τ covers residuals, levels and output frequencies. -/
theorem reducedNorm [DecidableEq ι] [DecidableEq E] (T : Finset ι) (U : Finset κ)
    (d : Products × ℤ × κ → Slice ι E) (z n : ι → ℕ)
    (hA : 0 < A) (hG : 1 ≤ G) (hK : 0 < K)
    (hp : ∀ p ∈ P, Block A G K p)
    (hF : 0 ≤ F) (hJ : 1 ≤ J) (hL : 0 < L) (hC : 0 < C)
    (hsize : J*L ≤ A) (hτ : 0 ≤ τ)
    (hd : ∀ p ∈ P, ∀ r ∈ freq J ×ˢ freq J,
      ((residual (a₀ p) (b₀ p) r).natAbs.divisors.card:ℝ) ≤ τ)
    (hv : ∀ j ∈ P ×ˢ freq F ×ˢ U, Valid j.1 T J L C B (d j))
    (ht : ∀ i ∈ T, z i ≠ 0 ∧ n i ≠ 0 ∧
      ((z i).divisors.card:ℝ) ≤ τ ∧ ((n i).divisors.card:ℝ) ≤ τ)
    (hdiv : ∀ i ∈ T, ∀ j ∈ P ×ˢ freq F ×ˢ U, coeff (d j) i ≠ 0 →
      j.1.1 ∣ z i ∧ j.1.2 ∣ z i ∧ j.2.1.natAbs ∣ n i) :
    (∑ i ∈ T, ‖∑ j ∈ P ×ˢ freq F ×ˢ U, coeff (d j) i‖^2) ≤
      16*K^3*(1 + 2*(C:ℝ)^2*K)*C*B^2*τ^4*U.card^2*F*A^2*J^2*(1+Real.log J) := by
  let S := P ×ˢ freq F ×ˢ U
  have hh (i) (hi : i ∈ T) :
      ((S.filter (fun j => coeff (d j) i ≠ 0)).card:ℝ) ≤ 2*τ^3*U.card := by
    obtain ⟨hz,hn,hz',hn'⟩ := ht i hi
    have hc : (S.filter (fun j => coeff (d j) i ≠ 0)).card ≤
        2*(z i).divisors.card^2*(n i).divisors.card*U.card := by
      refine overlap hz hn ?_
      intro j hj
      obtain ⟨hs,he⟩ := mem_filter.mp hj
      obtain ⟨ha,hb,ht'⟩ := hdiv i hi j hs he
      exact ⟨ha,hb,ht',(mem_product.mp (mem_product.mp hs).2).2⟩
    apply (Nat.cast_le.mpr hc).trans
    push_cast
    calc
      _ ≤ 2*τ^2*τ*U.card := by gcongr
      _ = _ := by ring
  have hr : 0 ≤ 2*τ^3*U.card := by positivity
  refine (pooledOutputs T S (fun j => coeff (d j)) hr hh).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (blockTotal T U d hA hG hK hp hF hJ hL hC hsize hτ hd hv) hr).trans_eq ?_
  ring

#print axioms reduceDeterminant
#print axioms residue
#print axioms quotientResidue
#print axioms crossDivides
#print axioms separation
#print axioms classCount
#print axioms proportional
#print axioms primitiveClass
#print axioms fiberCard
#print axioms weighted
#print axioms gcdSum
#print axioms residualCard
#print axioms outputBound
#print axioms productCount
#print axioms blockTotal
#print axioms pooledOutputs
#print axioms overlap
#print axioms reducedNorm

end Gap287.G41.Spacing
