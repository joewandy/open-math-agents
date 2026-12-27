import OddLayout

/-!
The chosen row band supplies the required product for any three quarters
of the rows. The large common product of the columns yields the overlap
condition. The resulting energy bound is uniform in all permitted losses.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real Rect
open scoped Classical

variable {n x p : ℕ} {a b Z : ℝ} (g : Layout n x a b Z)

include g in
theorem Layout.row_log : log (200*a) ≤ 1.1*b := by
  rw [log_mul (by norm_num) g.s.ap.ne',g.s.log_a]
  have h : log 200 ≤ log ((2:ℝ)^8) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  norm_num at h
  linarith only [h, log_two_lt_d9,g.s.large]

theorem Layout.nrow : 8*a/b ≤ #(part g.u) := by
  have cmp := log_le_log g.up g.rows.high
  have hi := band_upper (l := 0.75*g.u) (by linarith [g.up]) g.up.le (cmp.trans g.row_log)
  have low := g.rows.weight
  rw [div_le_iff₀ g.s.bp]
  unfold part at *
  linarith only [hi,low,g.s.ap]

theorem Layout.row_supply (pp : 0 < p) (cap : p ≤ n) :
    log (p*(200*a)) < 3*(#(part g.u):ℝ)/4 * log (60*a) := by
  have := g.s.ap
  rw [log_mul (by exact_mod_cast pp.ne') (by positivity)]
  have small : log p ≤ a := g.s.log_n ▸ log_le_log (by exact_mod_cast pp) (by exact_mod_cast cap)
  have hi : b ≤ log (60*a) := by
    rw [← g.s.log_a]
    exact log_le_log g.s.ap (by linarith)
  have low := (div_le_iff₀ g.s.bp).mp g.nrow
  linarith only [g.s.ba,g.s.ap,g.row_log,small,low,
    mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) #(part g.u))]

theorem Layout.column_supply : log (200*a) < (#(part g.v):ℝ)/2 * log (15000*b) := by
  have := g.s.bp
  have sq : 10000000*b ≤ (15000*b)^2 := by
    linarith only [mul_le_mul_of_nonneg_left g.s.large g.s.bp.le,g.s.bp]
  have high (j) (hj : j ∈ part g.v) : log (j:ℝ) ≤ 2 * log (15000*b) := by
    obtain ⟨pr,_,hi⟩ := g.col hj
    have e := log_le_log (show 0 < (j:ℝ) by exact_mod_cast pr.pos)
      (show (j:ℝ) ≤ (15000*b)^2 by linarith only [hi,sq,g.s.bp])
    rw [log_pow] at e
    norm_num at e
    exact e
  have upper := g.cols.weight.trans (sum_le_sum high)
  rw [sum_const, nsmul_eq_mul] at upper
  linarith only [upper,g.row_log,g.s.bp]

theorem Layout.rectangle (hp : p ∈ tests n) :
    Rectangle p g.d (200*a) (50000*b) (part g.u) (part g.v) := by
  obtain ⟨pp,lo,cap⟩ := mem_tests.mp hp
  have := g.s.ap
  refine rectangle_of_logs pp.pos (by positivity) (by linarith [g.s.ba,g.s.large] : 1 ≤ 60*a)
    (by linarith [g.s.large] : 1 ≤ 15000*b) (fun _ hr => g.row hr) (fun _ hc => g.col hc)
    ?_ (g.row_supply pp.pos cap) g.column_supply
  intro r hr c hc
  have bounds := (g.cell hr hc).2
  have xp : (x:ℝ) < p := by exact_mod_cast (g.s.test lo).1
  exact_mod_cast (show 0 < (g.d:ℝ)*r*c ∧ (g.d:ℝ)*r*c < p from
    ⟨by linarith only [bounds.1,Nat.cast_nonneg (α := ℝ) x],bounds.2.trans_lt xp⟩)

theorem Layout.margin :
    Z * (128*(50000*b)^2) ≤ (#(part g.u):ℝ) * #(part g.v) := by
  have := g.s.bp
  have live : 1 ≤ #(part g.v) := by
    by_contra! e
    have zero : part g.v = ∅ := card_eq_zero.mp (by omega)
    have low := g.cols.weight
    rw [zero,sum_empty] at low
    linarith only [low,g.s.bp]
  have lb := (div_le_iff₀ g.s.bp).mp g.nrow
  have cc : (1:ℝ) ≤ #(part g.v) := by exact_mod_cast live
  refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg _) cc)
  conv_lhs => rw [g.s.threshold]
  field_simp
  linarith only [lb,g.s.ap]

theorem Layout.energy [Fact p.Prime] {D : Finset ℕ} (hp : p ∈ tests n)
    (lost : (#D:ℝ) ≤ Z/100) (h : ZMod p) (nz : h ≠ 0) :
    Z ≤ phaseEnergy (g.products \ D) (invMod p) h := by
  have := g.s.bp
  have rect := g.rectangle hp
  have clear := g.bands_disjoint
  have f : 1 ≤ 128*(50000*b)^2 := by
    have l : 1 ≤ 50000*b := by linarith [g.s.large]
    linarith only [one_le_pow₀ l (n := 2)]
  have lb := le_mul_of_one_le_right g.s.zp.le f
  have er : 32*#D ≤ #(cofactors g.d (part g.u) (part g.v)) := by
    rw [rect.card clear]
    exact_mod_cast (show 32*(#D:ℝ) ≤ (#(part g.u):ℝ) * #(part g.v) by
      linarith only [g.margin,lb,lost,g.s.zp])
  have margin := (le_div_iff₀ (show 0 < 128*(50000*b)^2 by positivity)).mpr g.margin
  simpa only [Layout.products,phaseEnergy,invMod,div_eq_mul_inv] using
    margin.trans (rect.cofactor_energy clear (by positivity) nz er)

#print axioms Layout.row_log
#print axioms Layout.nrow
#print axioms Layout.row_supply
#print axioms Layout.column_supply
#print axioms Layout.rectangle
#print axioms Layout.margin
#print axioms Layout.energy
end Gap287.G23.OddSupport
end
