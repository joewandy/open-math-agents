import FlexFrame

/-!
The chosen row band supplies the required product for any three quarters
of the rows. The large common product of the columns yields the overlap
condition. The resulting energy bound is uniform in all permitted losses.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {n x p : ℕ} {a b q Z : ℝ} (g : Frame n x a b q Z)

include g in
theorem Frame.row_log : log (10000*a) ≤ 1.1*b := by
  rw [log_mul (by norm_num) g.s.basic.ap.ne',g.s.basic.log_a]
  have h : log 10000 ≤ log ((2:ℝ)^14) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  norm_num at h
  linarith only [h, log_two_lt_d9,g.s.basic.large]

theorem Frame.nrow : 8*a/b ≤ #(narrow g.u) := by
  have cmp := log_le_log g.up g.rows.high
  have hi := band_upper (l := 0.99*g.u) (by linarith [g.up]) g.up.le (cmp.trans g.row_log)
  have low := g.rows.weight
  rw [div_le_iff₀ g.s.basic.bp]
  unfold narrow at *
  linarith only [hi,low,g.s.basic.ap]

theorem Frame.row_supply (pp : 0 < p) (cap : p ≤ n) :
    log (p*(10000*a)) < 3*(#(narrow g.u):ℝ)/4 * log (2800*a) := by
  have := g.s.basic.ap
  rw [log_mul (by exact_mod_cast pp.ne') (by positivity)]
  have small : log p ≤ a := g.s.basic.log_n ▸ log_le_log (by exact_mod_cast pp) (by exact_mod_cast cap)
  have hi : b ≤ log (2800*a) := by
    rw [← g.s.basic.log_a]
    exact log_le_log g.s.basic.ap (by linarith)
  have low := (div_le_iff₀ g.s.basic.bp).mp g.nrow
  linarith only [g.s.basic.ba,g.s.basic.ap,g.row_log,small,low,
    mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) #(narrow g.u))]

theorem Frame.column_supply : log (10000*a) < (#(broad g.v):ℝ)/2 * log (4*10^18*q^2*b) := by
  have := g.s.basic.bp
  have low : 1 ≤ q^2*b := by linarith only [g.qb,g.s.basic.large]
  have sq : 4*10^19*q^2*b ≤ (4*10^18*q^2*b)^2 := by
    linarith only [one_le_pow₀ low (n := 2), le_self_pow₀ low (show (2:ℕ) ≠ 0 by decide)]
  have high (j) (hj : j ∈ broad g.v) : log (j:ℝ) ≤ 2 * log (4*10^18*q^2*b) := by
    obtain ⟨pr,_,hi⟩ := g.col hj
    have e := log_le_log (show 0 < (j:ℝ) by exact_mod_cast pr.pos)
      (show (j:ℝ) ≤ (4*10^18*q^2*b)^2 by linarith only [hi,sq,g.s.basic.bp])
    rw [log_pow] at e
    norm_num at e ⊢
    exact e
  have upper := g.cols.trans (sum_le_sum high)
  rw [sum_const, nsmul_eq_mul] at upper
  linarith only [upper,g.row_log,g.qb,g.low,g.s.basic.bp]

theorem Frame.rectangle (hp : p ∈ tests n) :
    Rectangle p 1 (10000*a) (4*10^19*q^2*b) (narrow g.u) (broad g.v) := by
  obtain ⟨pp,lo,cap⟩ := mem_tests.mp hp
  have := g.s.basic.ap
  refine rectangle_of_logs pp.pos (by positivity) (by linarith [g.s.basic.ba,g.s.basic.large] : 1 ≤ 2800*a)
    (by linarith [g.qb,g.s.basic.large] : 1 ≤ 4*10^18*q^2*b) (fun _ hr => g.row hr) (fun _ hc => g.col hc)
    ?_ (g.row_supply pp.pos cap) g.column_supply
  intro r hr c hc
  have bounds := (g.cell hr hc).2
  have xp : (x:ℝ) < p := by exact_mod_cast (g.s.test lo).1
  rw [one_mul]
  exact_mod_cast (show 0 < (r:ℝ)*c ∧ (r:ℝ)*c < p from
    ⟨by linarith only [bounds.1,Nat.cast_nonneg (α := ℝ) x],bounds.2.trans_lt xp⟩)

theorem Frame.margin :
    (limit q)^2*Z * (128*(4*10^19*q^2*b)^2) ≤ (#(narrow g.u):ℝ) * #(broad g.v) := by
  have := g.s.basic.bp
  have live : 1 ≤ #(broad g.v) := by
    by_contra! e
    have zero : broad g.v = ∅ := card_eq_zero.mp (by omega)
    have low := g.cols
    rw [zero,sum_empty] at low
    linarith only [low,g.qb,g.low,g.s.basic.bp]
  have lb := (div_le_iff₀ g.s.basic.bp).mp g.nrow
  have cc : (1:ℝ) ≤ #(broad g.v) := by exact_mod_cast live
  refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg _) cc)
  have := g.s.up
  conv_lhs => rw [g.s.threshold,limit]
  field_simp
  linarith only [lb,g.s.basic.ap]

theorem Frame.energy [Fact p.Prime] {D : Finset ℕ} (hp : p ∈ tests n)
    (lost : (#D:ℝ) ≤ Z/100) (h : ZMod p) (nz : h ≠ 0) :
    (limit q)^2*Z ≤ phaseEnergy (g.products \ D) (invMod p) h := by
  have := g.s.basic.bp
  have rect := g.rectangle hp
  have clear := g.bands_disjoint
  have f : 1 ≤ 128*(4*10^19*q^2*b)^2 := by
    have l : 1 ≤ 4*10^19*q^2*b := by linarith only [g.qb,g.s.basic.large]
    linarith only [one_le_pow₀ l (n := 2)]
  have lim : 1 ≤ limit q := by unfold limit; linarith only [g.s.base]
  have lb : Z ≤ (limit q)^2*Z * (128*(4*10^19*q^2*b)^2) :=
    (le_mul_of_one_le_left g.s.zp.le (one_le_pow₀ lim)).trans
      (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) g.s.zp.le) f)
  have := g.s.up
  have er : 32*#D ≤ #(cofactors 1 (narrow g.u) (broad g.v)) := by
    rw [rect.card clear]
    exact_mod_cast (show 32*(#D:ℝ) ≤ (#(narrow g.u):ℝ) * #(broad g.v) by
      linarith only [g.margin,lb,lost,g.s.zp])
  have margin := (le_div_iff₀ (show 0 < 128*(4*10^19*q^2*b)^2 by positivity)).mpr g.margin
  simpa only [Frame.products,phaseEnergy,invMod,div_eq_mul_inv] using
    margin.trans (rect.cofactor_energy clear (by positivity) nz er)

#print axioms Frame.row_log
#print axioms Frame.nrow
#print axioms Frame.row_supply
#print axioms Frame.column_supply
#print axioms Frame.rectangle
#print axioms Frame.margin
#print axioms Frame.energy
end Gap287.G23.Flex
end
