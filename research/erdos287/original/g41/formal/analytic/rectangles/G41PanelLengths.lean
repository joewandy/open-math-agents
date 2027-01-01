import G41PanelBins

noncomputable section G41DetectAxes

/-! A common finite set of axis lengths, independent of the signed
masks. The price of the product of the two auxiliary factors includes
the whole common short gcd. -/
namespace Gap287.G41.Detector.Sheet
open Double Double.Rates Invoice Chart Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {k n j : ℕ} {X D a b : ℝ} {o : Bars (log X)}
    (t : Invoice.Scale k X)

def axisPair (a b : ℝ) (i : Dyads.Bins k) :=
  (Dyads.scale a i.1,Dyads.scale b i.2)
def axes (a b : ℝ) (k : ℕ) := (univ:Finset (Dyads.Bins k)).image (axisPair a b)

theorem member_axes (a b : ℝ) (i : Dyads.Bins k) : axisPair a b i ∈ axes a b k :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

include t in
theorem axes_card : ((axes a b (bits (log X))).card:ℝ) ≤ small X^2 :=
  (Nat.cast_le.mpr card_image_le).trans (by rw [card_univ]; exact square_count t)

def thickness (v : ℝ) := v/10^22
def leftEnd (o : Bars (log X)) (n : ℕ) (y : ℝ) :=
  exp (o.NR-log n-y-thickness (log X))
def rightEnd (o : Bars (log X)) (n : ℕ) (y : ℝ) :=
  exp (o.NR-log n-y+thickness (log X))
def lowEnd (n : ℕ) (v : ℝ) := (n:ℝ)/exp (v^(0.05:ℝ))
def loScale (o : Bars (log X)) (n : ℕ) (y : ℝ) :=
  lowEnd n (log X) * leftEnd o n y / (discard (log X):ℝ)^2

include t in
theorem dyad_location (np : 0 < n) (p : 0 < D)
    (l : loScale o n a ≤ D) (u : D ≤ (n:ℝ)*rightEnd o n a) :
    |log D-(o.NR-a)| ≤ slop (log X) := by
  have r := horizon t
  have y : (0:ℝ) < n := Nat.cast_pos.mpr np
  have w : (0:ℝ) < discard (log X) := Nat.cast_pos.mpr (Rates.divisorPos r)
  unfold loScale lowEnd leftEnd at l
  unfold rightEnd at u
  have a₀ := Real.log_le_log (by positivity) l
  have b₀ := Real.log_le_log p u
  simp (disch := positivity) only [Real.log_div,Real.log_mul,Real.log_pow,Real.log_exp] at a₀ b₀
  push_cast at a₀
  have z := (tolerance_log t).1
  have f := Real.rpow_le_rpow_of_exponent_le r.one
    (by norm_num : (0.05:ℝ) ≤ 0.07)
  rw [abs_le,slop]
  unfold thickness at a₀ b₀
  constructor <;> linarith only [z,a₀,b₀,f,Rates.tinyLog r,t.huge]

include t in
theorem easier {u w : ℝ} (h : |u-w| ≤ slop (log X)) :
    |u-w| ≤ gap (log X) := by
  apply h.trans
  unfold slop gap
  linarith only [t.huge]

include t in
theorem wide {u w : ℝ} (h : |u-w| ≤ slop (log X)) :
    |u-w| ≤ Bars.margin (log X) := by
  apply h.trans
  unfold slop Bars.margin
  linarith only [t.huge]

def oriented (α t : ℤ) := if t < 0 then -α else α

theorem oriented_eq (α t : ℤ) : α*t = oriented α t * (t.natAbs:ℤ) := by
  rw [Int.natCast_natAbs,oriented]
  split
  · rename_i h
    rw [abs_of_neg h,neg_mul_neg]
  rename_i h
  rw [abs_of_nonneg (le_of_not_gt h)]

theorem same_abs (α t : ℤ) : (oriented α t).natAbs = α.natAbs := by
  unfold oriented
  split <;> simp

end Gap287.G41.Detector.Sheet
end G41DetectAxes
