import G41PanelMeter
import G41SignedClose

noncomputable section G41DetectFace

/-! Build a size certificate from the actual arithmetic lengths
of a panel. The sign of the difference is absorbed in the
coefficient of the phase. -/
namespace Gap287.G41.Detector.Sheet
open Gap287.Signed Invoice Chart Finset Real Slices
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

structure Face where
  δ : ℕ
  α : ℤ
  D : ℝ
  C : ℝ
  q : ℕ
  t : ℕ
  aux : ℕ
  dp : 0 < δ
  nz : α ≠ 0
  qp : 0 < q
  tp : 0 < t
  ap : 0 < aux
  positive : 0 < D
  cp : 0 < C

variable {X : ℝ} {k j : ℕ} {o : Bars (log X)} {Q : ℝ} {grids : Finset (ℝ × ℝ)}

structure Extent (X : ℝ) (o : Bars (log X)) (Q : ℝ) (grids : Finset (ℝ × ℝ))
    (u : Face) : Prop where
  fixed : (u.δ:ℝ) ≤ small X
  phase : (u.α.natAbs:ℝ) ≤ small X
  inGrid : (u.D,u.C) ∈ grids
  common : Q ≤ u.q
  shared : log u.q + o.ε ≤ 0.025*log X + Bars.margin (log X)
  aux : log u.aux ≤ 2*(o.ε + Bars.margin (log X))
  span : log u.t ≤ o.B-o.X+Bars.margin (log X)
  rows : |log u.C-(o.NR-o.b)| ≤ Bars.margin (log X)
  cols : |log u.D-(o.NR-o.a)| ≤ Bars.margin (log X)

namespace Face

def key (u : Face) (f : Factors) : PanelKey :=
  (u.δ,u.α,(u.D,u.C),bin u.q,bin u.t,rootBin u.aux,bin f.top,bin f.g,bin (f.u u.δ),bin f.v)

def scales (u : Face) (f : Factors) (X : ℝ) :=
  u.C ≤ small X * bin (f.u u.δ) * u.D

variable {u : Face} {f : Factors} (t : Invoice.Scale k X)
    (e : Extent X o Q grids u) (a : f.Sized o) (v : u.scales f X)
    (s : log (size j) ≤ o.B+o.X-0.95*log X+Bars.margin (log X))

include t e in
theorem costδ : log u.δ ≤ gap (log X) := by
  have z := Real.log_le_log (Nat.cast_pos.mpr u.dp) e.fixed
  rw [t.log_small] at z
  unfold eta at z
  unfold gap
  linarith [t.huge]

include e in
theorem cost_aux : log (rootBin u.aux) ≤ o.ε + Bars.margin (log X) := by
  have p : 0 < (rootBin u.aux:ℝ) := Nat.cast_pos.mpr (above ..)
  have q := Real.log_le_log (pow_pos p 2)
    (by exact_mod_cast (root_within u.ap).1 : (rootBin u.aux:ℝ)^2 ≤ u.aux)
  rw [Real.log_pow] at q
  push_cast at q
  linarith only [q,e.aux]

def certify (t : Invoice.Scale k X)
    (e : Extent X o Q grids u) (a : f.Sized o) (v : u.scales f X)
    (s : log (size j) ≤ o.B+o.X-0.95*log X+Bars.margin (log X)) :
    Specification X where
  Δ := u.δ
  α := u.α
  Q := bin u.q
  D := rootBin u.aux
  F := bin u.t
  A := bin f.top
  G := bin f.g
  J := size j
  U := bin (f.u u.δ)
  V := bin f.v
  height := u.D
  width := u.C
  o := f.adjust o
  delta := u.dp
  nz := u.nz
  qp := above ..
  dp := above ..
  fp := above ..
  ap := above ..
  gp := above ..
  jp := size_pos j
  low := by exact_mod_cast (above 2 f.v)
  aux := e.fixed
  amp := e.phase
  speed := v
  base := f.base o a t.huge
  gcd := (f.dual o a t.huge).1
  lengths := by
    obtain ⟨lu,lv⟩ := f.levels o a t.huge u.dp (costδ t e)
    exact ⟨(add_le_add (log_approx u.qp).2 le_rfl).trans e.shared,cost_aux (o:=o) e,
      s,(log_approx u.tp).2.trans e.span,lu,lv,e.rows,e.cols,(f.dual o a t.huge).2⟩
  up := Nat.cast_pos.mpr (above ..)
  hp := u.positive
  wp := u.cp

include t e a v s in
theorem placed : u.key f ∈ reserves X grids := by
  let z := certify t e a v s
  obtain ⟨a₀,q,r,d,_⟩ := z.bounds t
  obtain ⟨u₀,v₀,_⟩ := z.upper t
  have m : (z.G:ℝ) ≤ X := by
    have p : f.g ≤ f.top :=
      (Nat.mul_le_mul (Nat.le_of_dvd f.lp (Nat.gcd_dvd_left ..))
        (Nat.le_of_dvd f.rp (Nat.gcd_dvd_left ..))).trans (le_max_left f.x f.y)
    have y : bin f.g ≤ bin f.top :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.log_mono_right p)
    exact (Nat.cast_le.mpr y).trans a₀
  have h {l n : ℕ} (v : (scaleAt l n:ℝ) ≤ X) : scaleAt l n ∈ ticks X := by
    apply tick
    apply (Real.log_le_log (Nat.cast_pos.mpr (above ..)) v).trans
    linarith only [t.huge]
  simp only [key,reserves,mem_product]
  exact ⟨short_mem u.dp e.fixed,short_signed u.nz e.phase,e.inGrid,h (l:=2) (n:=u.q) q,
    h (l:=2) (n:=u.t) r,h (l:=4) (n:=u.aux) d,h (l:=2) (n:=f.top) a₀,
    h (l:=2) (n:=f.g) m,h (l:=2) (n:=f.u u.δ) u₀,h (l:=2) (n:=f.v) v₀⟩

def fee (o : Bars (log X)) (Q : ℝ) :=
  small X^2 * (6 * (exp (o.a+o.b+Bars.margin (log X))*exp (2*o.NR-0.00009*log X)/Q))

theorem fee_ge (o : Bars (log X)) {Q : ℝ} (h : 0 < Q) : 0 ≤ fee o Q := by
  unfold fee
  positivity

include t e a v s in
theorem paid (q : 0 < Q) : Chart.maximumCost (certify t e a v s) ≤ fee o Q := by
  have h : (bin f.top:ℝ) ≤ exp (o.a+o.b+Bars.margin (log X)) := by
    have bp : (0:ℝ) < bin f.top := Nat.cast_pos.mpr (above ..)
    rw [← Real.log_le_log_iff bp (Real.exp_pos _),Real.log_exp]
    linarith only [(abs_le.mp (f.base o a t.huge)).2]
  have r : Q ≤ 2*(bin u.q:ℝ) := e.common.trans (by exact_mod_cast (within u.qp).2)
  have y : 0 < (bin u.q:ℝ) := Nat.cast_pos.mpr (above ..)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (small X))
  let z := exp (2*o.NR-0.00009*log X)
  change 3*((bin f.top:ℝ)*z/bin u.q) ≤ 6*(exp _*z/Q)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ y q]
  have p : 0 < z := exp_pos _
  calc
    _ ≤ 3*(exp (o.a+o.b+Bars.margin (log X))*z)*(2*(bin u.q:ℝ)) := by gcongr
    _ = _ := by ring

end Face
open Face

end Gap287.G41.Detector.Sheet
end G41DetectFace
