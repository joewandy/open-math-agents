import G41SheetIdentities
import G41ClassicalChart
import G41HBWindowBounds

/-! Nominal logarithmic lengths and the actual intervals after recombining
the slots. The initial two gcd logarithms are placeholders for the later
panel-dependent values. The long window admits any positive dilation. -/
noncomputable section
namespace Gap287.G41.Slot.Deal
open Finset Real Detector.Sheet
open scoped Classical
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false

variable {m l k M U N B : ℕ} {x ρ : ℝ} {p : Coord m l} (D : Deal m l)

def bars (place : D.Placed (log x) (log N/log x) ρ p)
    (shift : Shifted (log x) ρ p) : Detector.Chart.Bars (log x) :=
  let t := place.chart shift
  ⟨D.B (log x) (log N) p,D.X (log x) p,log (D.A₁ p),log (D.A₂ p),0,0,log (p .extra),
    t.positive,t.low,t.split,t.high,t.order,t.short,⟨le_rfl,t.short.trans t.order⟩,
    ⟨le_rfl,t.short⟩,t.inside,t.outside,t.sum,t.rem⟩

/-- The lower product threshold for both sorts of window pays the
entire logarithmic deficit. The integer dilation can only increase mass. -/
theorem windowMass (size : HB.Windows.Size x M U N) (h : Marked.Height k (log x))
    (xp : 0 < x) (bp : 0 < B) :
    log x ≤ log ((B:ℝ)*M) + log N + gap (log x) := by
  have vp := zero_lt_one.trans_le h.vp
  have a : 100000*(log x)^(0.04:ℝ) ≤ (log x)^(0.1:ℝ) := by
    apply (mul_le_mul_of_nonneg_right h.large.le (rpow_pos_of_pos vp _).le).trans
    rw [← rpow_add vp]
    exact rpow_le_rpow_of_exponent_le h.vp (by norm_num)
  have yp : 0 < Thin.Y x := zero_lt_one.trans_le (HB.Windows.yt h xp)
  have e := log_le_log (show 0 < 256*Thin.Y x by positivity) size.low.le
  have mp : (0:ℝ) < M := Nat.cast_pos.mpr size.mp
  have np : (0:ℝ) < N := Nat.cast_pos.mpr size.np
  rw [log_mul (by norm_num) yp.ne',Thin.Y,log_div xp.ne' (exp_pos _).ne',log_exp,
    log_mul mp.ne' np.ne'] at e
  rw [log_mul (Nat.cast_ne_zero.mpr bp.ne') mp.ne',gap]
  linarith only [a,h.small,e,log_natCast_nonneg B,log_nonneg (by norm_num : (1:ℝ) ≤ 256)]

theorem profile (place : D.Placed (log x) (log N/log x) ρ p)
    (shift : Shifted (log x) ρ p) (size : HB.Windows.Size x M U N)
    (h : Marked.Height k (log x)) (xp : 0 < x) (bp : 0 < B) :
    Binding.Profile (D.bars place shift) (p .shared) (D.S p) (D.R p) ((B:ℝ)*M) N :=
  ⟨Nat.cast_pos.mpr (shift.pos _),Nat.cast_pos.mpr (value_pos shift.pos _),
    Nat.cast_pos.mpr (value_pos shift.pos _),mul_pos (Nat.cast_pos.mpr bp)
      (Nat.cast_pos.mpr size.mp),size.np,rfl,rfl,windowMass size h xp bp,shift.joint⟩

private theorem realBand {a b : ℕ} (h : b ∈ Ico a (2*a)) :
    (a:ℝ) ≤ b ∧ (b:ℝ) ≤ 2*a := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp h
  exact ⟨Nat.cast_le.mpr lo,by exact_mod_cast hi.le⟩

private theorem logBand {a b : ℕ} (ap : 0 < a) (h : b ∈ Ico a (2*a)) :
    Detector.Sheet.Dyadic (log a) b := by
  rw [Detector.Sheet.Dyadic,exp_log (Nat.cast_pos.mpr ap)]
  exact realBand h

variable (A : Finset (Record m l)) (q d : Roots.Assignment → ℕ)
    (w : Pos m l → ℕ → ℂ) (c : Roots.Assignment → ℂ) (base : Roots.Assignment → ℕ) (α : ℤ)
    (root : Coord m l → Coord m l → Coord m l → Coord m l → Roots.Assignment → ℕ)

local notation "Z" => D.roster A q d w c base α root

/-- Only the coordinate intervals must be inherited. A recombined row and
column need not have been present together in the input roster. -/
theorem intervals (al : Aligned A q d) (within : ∀ t ∈ A, Within p t.2)
    (hm : m ≤ 5) (hl : l ≤ 10^12)
    (place : D.Placed (log x) (log N/log x) ρ p) (shift : Shifted (log x) ρ p) :
    (Z).Intervals (D.bars place shift) (p .shared) (D.S p) (D.R p) := by
  have box (i : RowAt m l) (hi : i ∈ (Z).outside) (j : Section m l) (hj : j ∈ (Z).inside i) :
      Within p (D.fill q d i.1 j) :=
    inherited al (Roster.Data.row hi) (mem_filter.mp hj).1 within
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro E hE
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (show E ∈ A.image Prod.fst from hE)
    have u := (within t ht).single .shared
    rw [(al _ ht).1] at u
    exact realBand u
  · intro E hE
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (show E ∈ A.image Prod.fst from hE)
    have u := (within t ht).single .extra
    rw [(al _ ht).2] at u
    exact logBand (shift.pos _) u
  · intro i hi
    obtain ⟨j,hj⟩ := Roster.Data.full hi
    have u := D.common_eq A q d w c base α root i.1 j
    rw [Roster.Data.group_eq hj] at u
    rw [u]
    exact realBand ((box i hi j hj).signed hm hl D).1
  · intro i hi j hj
    rw [D.rest_eq A q d w c base α root i.1 j]
    exact realBand ((box i hi j hj).signed hm hl D).2.1
  · intro i hi j hj
    rw [D.first_eq A q d w c base α root i.1 j]
    exact logBand (value_pos shift.pos _) ((box i hi j hj).signed hm hl D).2.2.1
  intro i hi j hj
  rw [D.second_eq A q d w c base α root i.1 j]
  exact logBand (value_pos shift.pos _) ((box i hi j hj).signed hm hl D).2.2.2

#print axioms bars
#print axioms windowMass
#print axioms profile
#print axioms intervals
end Gap287.G41.Slot.Deal
end
