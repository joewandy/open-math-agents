import FiveLevel

/-! Cells, independent multipliers and recovery of a cell from its index. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

abbrev Cell := ℕ × ℕ

def base (l : ℕ) (j : Cell) := l*j.1*j.2

def sites (l : ℕ) (m : Cell → ℕ) (j : Cell) := base l j*m j

namespace Level

variable (g : Level)

structure Dilation (l : ℕ) : Prop where
  low : 0.95*g.X < l
  high : (l:ℝ) ≤ g.X
  cop : l.Coprime (165*g.p)

/-- The column has no prime factor at most M. -/
structure Valid (j : Cell) : Prop where
  prime : j.1.Prime
  rlo : 200*g.L < j.1
  rhi : (j.1:ℝ) ≤ 218*g.L
  diff : j.1 ≠ g.p
  hlo : 0.45*g.x < j.2
  hhi : (j.2:ℝ) ≤ g.x
  rough : ∀ q : ℕ, q.Prime → q ∣ j.2 → g.M < q

def Small (c : ℕ) := 0 < c ∧ (c:ℝ) ≤ g.M

/-- The multiplier at each cell can depend on all the data. -/
def Supply (C : Finset Cell) (l : ℕ) (η : ℝ) :=
  ∀ m : Cell → ℕ, (∀ j ∈ C, g.Small (m j)) →
    (∀ j ∈ C, ¬ g.p ∣ sites l m j) →
    ∀ D ⊆ C, (#D:ℝ) ≤ η → ∀ z : ZMod g.p,
      ∃ S ⊆ (C \ D).image (sites l m), (∑ k ∈ S, (k:ZMod g.p)⁻¹) = z

variable {g : Level} {l c : ℕ} {i j : Cell}

theorem Dilation.pos (δ : g.Dilation l) : 0 < l := by
  have u := g.up
  have L := g.lp
  have x := g.xp
  have k := g.kp
  exact Nat.cast_pos.mp ((by unfold X; positivity : 0 < 0.95*g.X).trans δ.low)

theorem Valid.pos (h : g.Valid j) : 0 < j.2 :=
  Nat.cast_pos.mp ((mul_pos (by norm_num) g.xp).trans h.hlo)

theorem Valid.wide (h : g.Valid j) : g.M*g.x < j.1 := g.rows.trans_lt h.rlo

theorem Valid.unit (h : g.Valid j) (c1 : 0 < c) (cm : (c:ℝ) ≤ g.M) :
    j.2.Coprime c := by
  apply Nat.coprime_of_dvd
  intro q hq d e
  exact not_lt_of_ge ((Nat.cast_le.mpr (Nat.le_of_dvd c1 e)).trans cm) (h.rough q hq d)

theorem Valid.modulus (h : g.Valid j) (δ : g.Dilation l) :
    (g.d * base l j).Coprime 165 := by
  have pc : g.p.Coprime 165 :=
    g.prime.coprime_iff_not_dvd.mpr fun dv => not_le.mpr g.p_big (Nat.le_of_dvd (by decide) dv)
  have lc := δ.cop.of_dvd_right (Nat.dvd_mul_right 165 g.p)
  have hi : 165 < j.1 := by exact_mod_cast (show (165:ℝ) < j.1 by linarith [h.rlo,g.log_one])
  have rc := h.prime.coprime_iff_not_dvd.mpr
    (show ¬ j.1 ∣ 165 from fun dv => not_le.mpr hi (Nat.le_of_dvd (by decide) dv))
  rw [g.power]
  exact (pc.pow_left _).mul_left ((lc.mul_left rc).mul_left
    (h.unit (by decide) (by norm_num; exact g.mp.le)))

theorem Valid.column (h : g.Valid j) (sm : g.Small c) :
    (↑(j.2*c):ℝ) ≤ g.M*g.x := by
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul sm.2 h.hhi (Nat.cast_nonneg _) (by linarith [g.mp])

theorem Valid.field (h : g.Valid j) (δ : g.Dilation l) (sm : g.Small c) :
    ¬ g.p ∣ base l j*c := by
  have small : j.2*c < g.p := by exact_mod_cast (h.column sm).trans_lt g.field
  have last := g.prime.coprime_iff_not_dvd.mpr
    (show ¬ g.p ∣ j.2*c from fun dv => not_le.mpr small (Nat.le_of_dvd (Nat.mul_pos h.pos sm.1) dv))
  have first := δ.cop.of_dvd_right (Nat.dvd_mul_left g.p 165)
  have middle := (Nat.coprime_primes g.prime h.prime).mpr h.diff.symm
  rw [base,Nat.mul_assoc (l*j.1)]
  exact g.prime.coprime_iff_not_dvd.mp ((first.symm.mul_right middle).mul_right last)

theorem Valid.recover (v : g.Valid i) (w : g.Valid j) (δ : g.Dilation l)
    {a b : ℕ} (sa : g.Small a) (sb : g.Small b) (eq : base l i*a = base l j*b) : i = j := by
  simp only [base,Nat.mul_assoc] at eq
  have row := Nat.eq_of_mul_eq_mul_left δ.pos eq
  have dv : i.1 ∣ j.1*(j.2*b) := row ▸ Nat.dvd_mul_right i.1 (i.2*a)
  have small : j.2*b < i.1 := by exact_mod_cast (w.column sb).trans_lt v.wide
  have hit := (v.prime.dvd_mul.mp dv).resolve_right
    (fun bad => not_le.mpr small (Nat.le_of_dvd (Nat.mul_pos w.pos sb.1) bad))
  have r := ((Nat.dvd_prime w.prime).mp hit).resolve_left v.prime.ne_one
  rw [← r] at row
  have col := Nat.eq_of_mul_eq_mul_left v.prime.pos row
  have left : i.2 ∣ j.2*b := by rw [← col]; exact Nat.dvd_mul_right ..
  have right : j.2 ∣ i.2*a := by rw [col]; exact Nat.dvd_mul_right ..
  exact Prod.ext r (Nat.dvd_antisymm ((v.unit sb.1 sb.2).dvd_of_dvd_mul_right left)
    ((w.unit sa.1 sa.2).dvd_of_dvd_mul_right right))

theorem injective {m : Cell → ℕ} {C : Finset Cell}
    (cells : ∀ j ∈ C, g.Valid j) (δ : g.Dilation l) (sm : ∀ j ∈ C, g.Small (m j)) :
    Set.InjOn (sites l m) ↑C :=
  fun i hi j hj eq => (cells i hi).recover (cells j hj) δ (sm i hi) (sm j hj) eq

end Level

end Gap287.G23.Five
end
