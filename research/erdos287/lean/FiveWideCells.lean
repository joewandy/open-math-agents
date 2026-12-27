import FiveCells
import FiveTolerance

/-! The wider outer row band. The label, multiplier and prime-unit
conditions remain unchanged. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level

structure WideValid (g : Level) (j : Cell) : Prop where
  prime : j.1.Prime
  rlo : 90*g.L < j.1
  rhi : (j.1:ℝ) ≤ 218*g.L
  diff : j.1 ≠ g.p
  hlo : 0.45*g.x < j.2
  hhi : (j.2:ℝ) ≤ g.x
  rough : ∀ q : ℕ, q.Prime → q ∣ j.2 → g.M < q

variable {g : Level} {l c : ℕ} {i j : Cell}

/-- The logarithmic bound already proved at the original scales has
ample slack at the lower endpoint 90 L. -/
theorem wide_room (s : Scale g.L g.u) (w : g.x = width g.L g.u) : g.M*g.x ≤ 90*g.L := by
  have up := g.up
  have xp := g.xp
  have h : g.M*g.x ≤ g.L := by
    apply (Real.log_le_log_iff (mul_pos (by linarith [g.mp]) xp) g.lp).mp
    change _ ≤ ell g.L
    rw [w,M]
    linarith only [s.log_multiplier,s.b_high,s.large]
  linarith only [h,g.lp]

theorem four_unit (g : Level) : g.p.Coprime 4 :=
  g.prime.coprime_iff_not_dvd.mpr fun dv =>
    not_le.mpr (show 4 < g.p by have := g.p_big; omega) (Nat.le_of_dvd (by decide) dv)

theorem WideValid.pos (h : g.WideValid j) : 0 < j.2 :=
  Nat.cast_pos.mp ((mul_pos (by norm_num) g.xp).trans h.hlo)

theorem WideValid.unit (h : g.WideValid j) (c1 : 0 < c) (cm : (c:ℝ) ≤ g.M) :
    j.2.Coprime c :=
  Nat.coprime_of_dvd fun q pr d e =>
    not_lt_of_ge ((Nat.cast_le.mpr (Nat.le_of_dvd c1 e)).trans cm) (h.rough q pr d)

theorem WideValid.modulus (h : g.WideValid j) (δ : g.Dilation l)
    (room : g.M*g.x ≤ 90*g.L) : (g.d*(4*base l j)).Coprime 165 := by
  have pc : g.p.Coprime 165 :=
    g.prime.coprime_iff_not_dvd.mpr fun dv => not_le.mpr g.p_big (Nat.le_of_dvd (by decide) dv)
  have lc := δ.cop.of_dvd_right (Nat.dvd_mul_right 165 g.p)
  have hi : 165 < j.1 := by
    have large := mul_le_mul_of_nonneg_left g.size (by linarith [g.mp] : 0 ≤ g.M)
    exact_mod_cast (show (165:ℝ) < j.1 by linarith only [large,g.mp,room,h.rlo])
  have rc := h.prime.coprime_iff_not_dvd.mpr
    (show ¬ j.1 ∣ 165 from fun dv => not_le.mpr hi (Nat.le_of_dvd (by decide) dv))
  rw [g.power]
  exact (pc.pow_left _).mul_left ((by decide : Nat.Coprime 4 165).mul_left
    ((lc.mul_left rc).mul_left (h.unit (by decide) (by norm_num; exact g.mp.le))))

theorem WideValid.column (h : g.WideValid j) (sm : g.Small c) :
    (↑(j.2*c):ℝ) ≤ g.M*g.x := by
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul sm.2 h.hhi (Nat.cast_nonneg _) (by linarith [g.mp])

theorem WideValid.field (h : g.WideValid j) (δ : g.Dilation l) (sm : g.Small c) :
    ¬ g.p ∣ base l j*c := by
  have small : j.2*c < g.p := by exact_mod_cast (h.column sm).trans_lt g.field
  have last := g.prime.coprime_iff_not_dvd.mpr
    (show ¬ g.p ∣ j.2*c from fun dv => not_le.mpr small (Nat.le_of_dvd (Nat.mul_pos h.pos sm.1) dv))
  have first := δ.cop.of_dvd_right (Nat.dvd_mul_left g.p 165)
  have middle := (Nat.coprime_primes g.prime h.prime).mpr h.diff.symm
  rw [base,Nat.mul_assoc (l*j.1)]
  exact g.prime.coprime_iff_not_dvd.mp ((first.symm.mul_right middle).mul_right last)

theorem WideValid.recover (v : g.WideValid i) (w : g.WideValid j) (δ : g.Dilation l)
    (room : g.M*g.x ≤ 90*g.L) {a b : ℕ} (sa : g.Small a) (sb : g.Small b) (eq : base l i*a = base l j*b) : i = j := by
  simp only [base,Nat.mul_assoc] at eq
  have row := Nat.eq_of_mul_eq_mul_left δ.pos eq
  have dv : i.1 ∣ j.1*(j.2*b) := row ▸ Nat.dvd_mul_right i.1 (i.2*a)
  have small : j.2*b < i.1 := by exact_mod_cast (w.column sb).trans_lt (room.trans_lt v.rlo)
  have hit := (v.prime.dvd_mul.mp dv).resolve_right
    (fun bad => not_le.mpr small (Nat.le_of_dvd (Nat.mul_pos w.pos sb.1) bad))
  have r := ((Nat.dvd_prime w.prime).mp hit).resolve_left v.prime.ne_one
  rw [← r] at row
  have col := Nat.eq_of_mul_eq_mul_left v.prime.pos row
  have left : i.2 ∣ j.2*b := by rw [← col]; exact Nat.dvd_mul_right ..
  have right : j.2 ∣ i.2*a := by rw [col]; exact Nat.dvd_mul_right ..
  exact Prod.ext r (Nat.dvd_antisymm ((v.unit sb.1 sb.2).dvd_of_dvd_mul_right left)
    ((w.unit sa.1 sa.2).dvd_of_dvd_mul_right right))

end Level

end Gap287.G23.Five
end
