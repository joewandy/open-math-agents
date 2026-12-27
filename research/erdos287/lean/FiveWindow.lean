import FivePlace

/-! All five centers lie strictly inside the interval. A signed short
witness determines its center and the original parameter. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level

variable {g : Level} {t v i j : ℕ}

theorem margin (g : Level) : 1000*g.u ≤ g.N := by
  have h : 1 ≤ (g.d:ℝ) := by exact_mod_cast g.dp
  rw [← g.K_mul]
  exact g.K_min.trans (le_mul_of_one_le_right g.kp.le h)

theorem Window.bounds (w : g.Window t) :
    g.lo < 2*(g.d*t) ∧ 6*(g.d*t)+3 ≤ g.N := by
  have u := g.up
  have n := g.np
  have low := mul_lt_mul_of_pos_right w.low g.dr
  have high := mul_le_mul_of_nonneg_right w.high g.dr.le
  rw [mul_assoc _ g.K,g.K_mul] at low
  rw [mul_assoc _ g.K,g.K_mul] at high
  constructor
  · have hn : 0 ≤ (1/3 - 0.01/g.u)*g.N :=
      mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ u).mpr (by linarith [g.one]))) n.le
    apply (Nat.floor_lt hn).mpr
    push_cast
    field_simp at low ⊢
    linarith only [low,n]
  · have extra := g.margin
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    field_simp at high
    apply le_of_mul_le_mul_left _ u
    linarith only [high,extra,u]

theorem Window.center (h : g.Window t) (hi : Index i) :
    g.lo < g.d*(i*t) ∧ g.d*(i*t) < g.N := by
  have a := Nat.mul_le_mul_right (g.d*t) hi.1
  have b := Nat.mul_le_mul_right (g.d*t) hi.2
  rw [Nat.mul_left_comm]
  have := h.bounds
  omega

theorem Window.decode (h : g.Window t) (k : g.Window v) (hi : Index i) (hj : Index j)
    (eq : i*t = j*v) : t = v ∧ i = j := by
  have x := h.mod.mul_right i
  have y := k.mod.mul_right j
  rw [Nat.mul_assoc,Nat.mul_comm t,eq,← Nat.mul_assoc,Nat.mul_right_comm g.d j] at x
  have res := Nat.ModEq.cancel_left_of_coprime
    (by decide : Nat.gcd 165 31 = 1) (x.symm.trans y)
  have ij := res.eq_of_lt_of_lt (by have := hi.2; omega) (by have := hj.2; omega)
  subst j
  exact ⟨Nat.eq_of_mul_eq_mul_left (by have := hi.1; omega) eq,rfl⟩

theorem Window.small (h : g.Window t) (k : g.Window v) (hi : Index i) (hj : Index j)
    {R : ℕ} (big : (g.N:ℝ) < g.A*R) : i*t+j*v < R := by
  have ab : g.d*(i*t+j*v) < 2*g.N := by
    rw [Nat.mul_add]
    have := (h.center hi).2
    have := (k.center hj).2
    omega
  have cap : (g.d:ℝ)*↑(i*t+j*v) < 2*g.N := by exact_mod_cast ab
  by_contra! bad
  have f := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr bad) g.dr.le
  have u := mul_le_mul_of_nonneg_right g.room (Nat.cast_nonneg R)
  linarith only [f,u,big,cap]

/-- The same power marks an omitted neighbor and will mark a site in the new pair. -/
def Hit (g : Level) (Q : ℕ → ℕ → Prop) (Z : ℕ → Prop) (t i q e : ℕ) :=
  g.Short Q q e ∧ ∃ s : Bool, Z (Signs.neighbor (g.d*(i*t)) s) ∧
    q^(e+1) ∣ Signs.neighbor (g.d*(i*t)) s

variable {Q : ℕ → ℕ → Prop} {Z : ℕ → Prop} {q e a : ℕ}

theorem Hit.unique (h : g.Hit Q Z t i q e) (k : g.Hit Q Z v j q a)
    (w : g.Window t) (z : g.Window v) (hi : Index i) (hj : Index j) :
    t = v ∧ i = j := by
  obtain ⟨short,s,_,dv⟩ := h
  obtain ⟨other,r,_,dw⟩ := k
  have top : (g.N:ℝ) < g.A*↑(q^(min (e+1) (a+1)) : ℕ) := by
    rcases le_total (e+1) (a+1) with le | le
    · rw [min_eq_left le]; exact short.2.2
    · rw [min_eq_right le]; exact other.2.2
  have eq := Signs.local_unique ((Nat.zero_le _).trans_lt (w.center hi).1)
    ((Nat.zero_le _).trans_lt (z.center hj).1) (w.small z hi hj top)
    ((Nat.pow_dvd_pow q (min_le_left _ _)).trans dv)
    ((Nat.pow_dvd_pow q (min_le_right _ _)).trans dw)
  exact w.decode z hi hj eq.1

theorem Hit.divides (h : g.Hit Q Z t i q e) :
    q^(e+1) ∣ i*(g.d*t)-1 ∨ q^(e+1) ∣ i*(g.d*t)+1 := by
  obtain ⟨_,s,_,dv⟩ := h
  rw [Nat.mul_left_comm] at dv
  cases s
  · exact Or.inl dv
  · exact Or.inr dv

end Level

end Gap287.G23.Five
end
