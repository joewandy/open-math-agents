import G41SignedLoss
import G41TraceSum
import G41SignedClose

noncomputable section G41DetectMeter

/-! Quantize full auxiliary products, both product levels and their
common divisor. The parameters retained individually are very short.
The bound on the number of choices includes singleton windows. -/
namespace Gap287.G41.Detector.Sheet
open Gap287.Signed Invoice Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

def scaleAt (a n : ℕ) := 2^Nat.log a n
def bin (n : ℕ) := scaleAt 2 n
def rootBin (n : ℕ) := scaleAt 4 n

variable {n k : ℕ} {X : ℝ}

theorem above (a n : ℕ) : 0 < scaleAt a n := by unfold scaleAt;positivity

theorem within (p : 0 < n) : bin n ≤ n ∧ n ≤ 2*bin n := by
  have z := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ'] at z
  exact ⟨Nat.pow_log_le_self 2 p.ne',z.le⟩

theorem root_within (p : 0 < n) :
    rootBin n ^ 2 ≤ n ∧ n ≤ 4*rootBin n ^ 2 := by
  have z := Nat.lt_pow_succ_log_self (by decide : 1 < 4) n
  rw [pow_succ'] at z
  have e : rootBin n ^ 2 = 4^Nat.log 4 n := by
    rw [rootBin,scaleAt,← pow_mul,mul_comm,pow_mul,show (2:ℕ)^2=4 by rfl]
  rw [e]
  exact ⟨Nat.pow_log_le_self 4 p.ne',z.le⟩

theorem level_hit (p : 0 < n) :
    (⟨n,p⟩ : ℕ+) ∈ posWin (bin n) := by
  obtain ⟨l,r⟩ := within p
  refine mem_subtype.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨p,?_⟩,?_⟩)
  · apply Nat.le_floor
    exact_mod_cast r
  exact_mod_cast l

theorem log_approx (p : 0 < n) :
    log n - 1 ≤ log (bin n) ∧ log (bin n) ≤ log n := by
  have b : 0 < (bin n:ℝ) := Nat.cast_pos.mpr (above _ _)
  have x : 0 < (n:ℝ) := Nat.cast_pos.mpr p
  obtain ⟨l,u⟩ := within p
  have h := Real.log_le_log x (by exact_mod_cast u : (n:ℝ) ≤ 2 * bin n)
  rw [Real.log_mul (by norm_num) b.ne'] at h
  exact ⟨by linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)],
    Real.log_le_log b (by exact_mod_cast l)⟩

def ticks (X : ℝ) : Finset ℕ := (range (⌊4*log X⌋₊+1)).image fun i => 2^i

theorem tick (a : ℕ) (u : log (scaleAt a n) ≤ 2*log X) :
    scaleAt a n ∈ ticks X := by
  unfold scaleAt at u
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at u
  refine mem_image.mpr ⟨Nat.log a n,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),rfl⟩
  nlinarith only [u,Nat.cast_nonneg (α:=ℝ) (Nat.log a n),Real.log_two_gt_d9]

theorem tick_count (t : Invoice.Scale k X) : ((ticks X).card : ℝ) ≤ small X := by
  have y := Nat.floor_le (show 0 ≤ 4 * log X by linarith [t.huge])
  apply (Nat.cast_le.mpr (card_image_le (s:=range (⌊4*log X⌋₊+1))
    (f:=fun i => (2:ℕ)^i))).trans
  rw [card_range,Nat.cast_add,Nat.cast_one]
  linarith only [y,t.logCost,t.huge]

def tiny (X : ℝ) := Icc (1:ℕ) ⌊small X⌋₊
def signedSet (X : ℝ) := (tiny X ×ˢ (univ:Finset Bool)).image
  fun t => if t.2 then -(t.1:ℤ) else (t.1:ℤ)

theorem short_mem (p : 0 < n) (h : (n:ℝ) ≤ small X) :
    n ∈ tiny X := mem_Icc.mpr ⟨p,Nat.le_floor h⟩

theorem short_signed {α : ℤ} (p : α ≠ 0) (h : (α.natAbs:ℝ) ≤ small X) :
    α ∈ signedSet X := by
  refine mem_image.mpr ⟨(α.natAbs,decide (α < 0)),mem_product.mpr
    ⟨short_mem (Int.natAbs_pos.mpr p) h,mem_univ _⟩,?_⟩
  simp only [decide_eq_true_eq,Int.natCast_natAbs]
  split
  · rename_i a
    rw [abs_of_neg a,neg_neg]
  rename_i a
  exact abs_of_nonneg (le_of_not_gt a)

theorem tiny_count (t : Invoice.Scale k X) : ((tiny X).card:ℝ) ≤ small X := by
  rw [tiny,Nat.card_Icc,add_tsub_cancel_right]
  exact Nat.floor_le t.sp.le

theorem signed_count (t : Invoice.Scale k X) :
    ((signedSet X).card:ℝ) ≤ small X^2 := by
  unfold signedSet
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,sq]
  exact mul_le_mul (tiny_count t) (by linarith only [t.huge_small]) (by norm_num) t.sp.le

abbrev PanelKey := ℕ × ℤ × (ℝ × ℝ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def reserves (X : ℝ) (grids : Finset (ℝ × ℝ)) : Finset PanelKey :=
  tiny X ×ˢ signedSet X ×ˢ grids ×ˢ ticks X ×ˢ ticks X ×ˢ ticks X ×ˢ ticks X ×ˢ
    ticks X ×ˢ ticks X ×ˢ ticks X

theorem reserve_count (t : Invoice.Scale k X) {grids : Finset (ℝ × ℝ)}
    (h : (grids.card:ℝ) ≤ small X^2) :
    ((reserves X grids).card:ℝ) ≤ small X^12 := by
  simp only [reserves,card_product,Nat.cast_mul]
  apply le_trans (b:=(small X*(small X^2*(small X^2*(small X*(small X*(small X*
    (small X*(small X*(small X * small X))))))))))
  · have z := t.sp
    have i := tick_count t
    have j := signed_count t
    have y := tiny_count t
    gcongr
  exact le_of_eq (by ring)

end Gap287.G41.Detector.Sheet
end G41DetectMeter

noncomputable section G41DetectSurvey

/-! The two gcds in the levels need not fill their size windows.
Use their actual logarithms truncated to the nominal lengths.
Truncation changes the accounting, never the rational phases. -/
namespace Gap287.G41.Detector.Sheet
open Gap287.Signed Invoice Chart Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

def gap (v : ℝ) := v / 10^10

structure Factors where
  l : ℕ
  l' : ℕ
  r : ℕ
  r' : ℕ
  lp : 0 < l
  l'p : 0 < l'
  rp : 0 < r
  r'p : 0 < r'

namespace Factors
variable (f : Factors)
def x := f.l*f.r
def y := f.l'*f.r'
def u (δ : ℕ) := δ*f.l.lcm f.l'
def v := f.r.lcm f.r'
def e := f.l.gcd f.l'
def h := f.r.gcd f.r'
def g := f.e*f.h
def top := max f.x f.y

theorem top_pos : 0 < f.top := (Nat.mul_pos f.lp f.rp).trans_le (le_max_left f.x f.y)

theorem xp : 0 < f.x := Nat.mul_pos f.lp f.rp
theorem yp : 0 < f.y := Nat.mul_pos f.l'p f.r'p
theorem ep : 0 < f.e := Nat.gcd_pos_of_pos_left _ f.lp
theorem hp : 0 < f.h := Nat.gcd_pos_of_pos_left _ f.rp
theorem gp : 0 < f.g := Nat.mul_pos f.ep f.hp
theorem up {δ : ℕ} (d : 0 < δ) : 0 < f.u δ := Nat.mul_pos d (Nat.lcm_pos f.lp f.l'p)
theorem vp : 0 < f.v := Nat.lcm_pos f.rp f.r'p

variable {w : ℝ} (o : Bars w)

structure Sized (f : Factors) (o : Bars w) : Prop where
  l : |log f.l - o.a| ≤ gap w
  l' : |log f.l' - o.a| ≤ gap w
  r : |log f.r - o.b| ≤ gap w
  r' : |log f.r' - o.b| ≤ gap w
  same : f.x ≤ 4*f.y ∧ f.y ≤ 4*f.x

def adjust : Bars w :=
  {o with c := min (log f.e) o.a, d := min (log f.h) o.b
          first := ⟨le_min (Real.log_nonneg (by exact_mod_cast f.ep))
            (o.short.trans o.order),min_le_right ..⟩
          second := ⟨le_min (Real.log_nonneg (by exact_mod_cast f.hp)) o.short,min_le_right ..⟩}

variable (b : f.Sized o) (m : 10^80 ≤ w) {δ : ℕ}

theorem whole :
    log f.x = log f.l + log f.r := by
  rw [x,Nat.cast_mul,Real.log_mul (by exact_mod_cast f.lp.ne') (by exact_mod_cast f.rp.ne')]

include b m in
theorem base :
    |log (bin f.top) - (o.a+o.b)| ≤ Bars.margin w := by
  obtain ⟨x,y⟩ := log_approx f.top_pos
  have t : f.top ≤ 4*f.x := max_le (by omega) b.same.2
  have w₁ : log f.x ≤ log f.top :=
    Real.log_le_log (Nat.cast_pos.mpr f.xp) (Nat.cast_le.mpr (le_max_left ..))
  have w₂ : log f.top ≤ log 4 + log f.x := by
    rw [← Real.log_mul (by norm_num) (by exact_mod_cast f.xp.ne')]
    exact Real.log_le_log (Nat.cast_pos.mpr f.top_pos) (by exact_mod_cast t)
  have q := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  rw [f.whole] at w₁ w₂
  obtain ⟨l₁,l₂⟩ := abs_le.mp b.l
  obtain ⟨r₁,r₂⟩ := abs_le.mp b.r
  unfold gap Bars.margin at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

include b in
theorem clipped :
    (f.adjust o).c ≤ log f.e ∧ log f.e ≤ (f.adjust o).c + gap w ∧
    (f.adjust o).d ≤ log f.h ∧ log f.h ≤ (f.adjust o).d + gap w := by
  have p : log f.e ≤ log f.l :=
    Real.log_le_log (Nat.cast_pos.mpr f.ep) (by exact_mod_cast Nat.le_of_dvd f.lp (Nat.gcd_dvd_left ..))
  have q : log f.h ≤ log f.r :=
    Real.log_le_log (Nat.cast_pos.mpr f.hp) (by exact_mod_cast Nat.le_of_dvd f.rp (Nat.gcd_dvd_left ..))
  have z : 0 ≤ gap w := div_nonneg o.positive.le (by norm_num)
  simp only [adjust]
  refine ⟨min_le_left ..,?_,min_le_left ..,?_⟩
  · rcases le_total (log f.e) o.a with e|e
    · rw [min_eq_left e]; linarith
    rw [min_eq_right e]
    linarith [(abs_le.mp b.l).2]
  rcases le_total (log f.h) o.b with e|e
  · rw [min_eq_left e]; linarith
  rw [min_eq_right e]
  linarith [(abs_le.mp b.r).2]

include b m in
theorem dual :
    (f.adjust o).c + (f.adjust o).d - Bars.margin w ≤ log (bin f.g) ∧
    log (256 * bin f.g : ℕ) ≤ (f.adjust o).c + (f.adjust o).d + Bars.margin w := by
  obtain ⟨el,eu,hl,hu⟩ := f.clipped o b
  obtain ⟨l,u⟩ := log_approx f.gp
  have a : log f.g = log f.e + log f.h := by
    rw [g,Nat.cast_mul,Real.log_mul (by exact_mod_cast f.ep.ne') (by exact_mod_cast f.hp.ne')]
  have y := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<256)
  have p : 0 < (bin f.g:ℝ) := Nat.cast_pos.mpr (above ..)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) p.ne']
  unfold gap Bars.margin at *
  exact ⟨by linarith,by linarith⟩

theorem log_pair {a b : ℕ} (p : 0 < a) (q : 0 < b) :
    log (a.lcm b) + log (a.gcd b) = log a + log b := by
  have u := Nat.gcd_pos_of_pos_left b p
  have v := Nat.lcm_pos p q
  rw [add_comm,← Real.log_mul (by exact_mod_cast u.ne') (by exact_mod_cast v.ne'),
    ← Nat.cast_mul,Nat.gcd_mul_lcm,Nat.cast_mul,
    Real.log_mul (by exact_mod_cast p.ne') (by exact_mod_cast q.ne')]

include b m in
theorem levels (p : 0 < δ) (d : log δ ≤ gap w) :
    |log (bin (f.u δ))-(2*o.a-(f.adjust o).c)| ≤ Bars.margin w ∧
    |log (bin f.v)-(2*o.b-(f.adjust o).d)| ≤ Bars.margin w := by
  obtain ⟨el,eu,hl,hu⟩ := f.clipped o b
  obtain ⟨l,u⟩ := log_approx (f.up p)
  obtain ⟨l',u'⟩ := log_approx f.vp
  have t := Real.log_nonneg (show (1:ℝ) ≤ δ by exact_mod_cast p)
  have a : log (f.u δ) = log δ + log (f.l.lcm f.l') := by
    rw [Factors.u,Nat.cast_mul,Real.log_mul (by exact_mod_cast p.ne')
      (by exact_mod_cast (Nat.lcm_pos f.lp f.l'p).ne')]
  have m₁ : log (f.l.lcm f.l') + log f.e = log f.l + log f.l' := log_pair f.lp f.l'p
  have m₂ : log f.v + log f.h = log f.r + log f.r' := log_pair f.rp f.r'p
  obtain ⟨x,y⟩ := abs_le.mp b.l
  obtain ⟨x',y'⟩ := abs_le.mp b.l'
  obtain ⟨z,h⟩ := abs_le.mp b.r
  obtain ⟨z',h'⟩ := abs_le.mp b.r'
  unfold gap Bars.margin at *
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

include b in
theorem ratio :
    bin f.top ≤ 8*f.x ∧ f.x ≤ 2*bin f.top ∧ bin f.top ≤ 8*f.y ∧ f.y ≤ 2*bin f.top := by
  have z := within f.top_pos
  have h := b.same
  unfold top at *
  omega

end Factors
open Factors

end Gap287.G41.Detector.Sheet
end G41DetectSurvey
