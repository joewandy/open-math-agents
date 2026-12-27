import Lock
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.ModEq

/-! A single progression, even when the period is squared. The
window count has the exact integer loss from rounding and does
not assume an asymptotic distribution of the parameters. -/

namespace Gap287.G23.Signs

def period (m : ℕ) := Nat.lcmUpto (44*m)

variable {N d m t i a q p : ℕ}

theorem period_pos (m : ℕ) : 0 < period m := Nat.lcmUpto_pos _

theorem period_dvd (ip : 0 < i) (bound : i ≤ 44*m) : i ∣ period m :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨ip,bound⟩)

theorem prime_unit (hp : p.Prime) (big : 44*m < p) (e : ℕ) :
    (p^e).Coprime (period m) := by
  apply Nat.Coprime.pow_left
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact (not_le.mpr big)
    (hp.dvd_factorial.mp (h.trans (Nat.lcmUpto_dvd_factorial _)))

theorem even_parameter (mp : 0 < m) (cop : d.Coprime (period m))
    (cong : d*t ≡ 2 [MOD period m]) : 2 ∣ t := by
  have two : 2 ∣ period m := period_dvd (by decide) (by omega)
  exact (Nat.Coprime.of_dvd_left two cop.symm).dvd_of_dvd_mul_left
    ((cong.dvd_iff two).mpr dvd_rfl)

theorem class_unique (rhs : ℕ) (positive : 0 < q) (cop : d.Coprime q) :
    ∃! a, a < q ∧ ∀ t, d*t ≡ rhs [MOD q] ↔ t ≡ a [MOD q] := by
  obtain ⟨x,hx,hq⟩ := Nat.chineseRemainder cop 0 rhs
  let a := x/d % q
  have equiv : d*a ≡ rhs [MOD q] := by
    have he := (Nat.mod_modEq (x/d) q).mul_left d
    rw [Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp hx)] at he
    exact he.trans hq
  have good := Nat.mod_lt (x/d) positive
  refine ⟨a,⟨good,fun t => ⟨fun h => ?_,fun h => ?_⟩⟩,?_⟩
  · exact Nat.ModEq.cancel_left_of_coprime cop.symm (h.trans equiv.symm)
  · exact (h.mul_left d).trans equiv
  · rintro b ⟨hb,hom⟩
    exact ((hom a).mp equiv).symm.eq_of_lt_of_lt hb good

theorem progression (positive : 0 < q) (cop : d.Coprime q) :
    ∃! a, a < q ∧ ∀ t, d*t ≡ 2 [MOD q] ↔ t ≡ a [MOD q] := class_unique 2 positive cop

theorem next_parameter (positive : 0 < q) (small : a < q) (b : ℕ) :
    ∃ t, b < t ∧ t ≤ b+q ∧ t ≡ a [MOD q] := by
  have top := Nat.lt_mul_div_succ b positive
  have low := Nat.mul_div_le b q
  rw [Nat.mul_add,Nat.mul_one] at top
  by_cases lo : b < q*(b/q)+a
  · exact ⟨_,lo,by omega,Nat.ModEq.modulus_mul_add⟩
  · refine ⟨q*(b/q+1)+a,?_,?_,Nat.ModEq.modulus_mul_add⟩ <;>
      rw [Nat.mul_add,Nat.mul_one] <;> omega

/-- Explicit supply. The n parameters form an increasing progression
of step q, allowing either period in the arithmetic application. -/
theorem supply (mp : 0 < m) (dp : 0 < d) (positive : 0 < q) (cop : d.Coprime q)
    (n : ℕ) (space : 10000*(d*m)*q*n ≤ 7*N) :
    ∃ t, ∀ i < n, Window N d m (t+q*i) ∧ d*(t+q*i) ≡ 2 [MOD q] := by
  let H := 10000*(d*m)
  let b := 391*N/H
  have hp : 0 < H := Nat.mul_pos (by decide) (Nat.mul_pos dp mp)
  obtain ⟨a,⟨ha,hom⟩,_⟩ := progression positive cop
  obtain ⟨t,lo,hi,res⟩ := next_parameter positive ha b
  refine ⟨t,fun i h => ⟨?_,(hom _).mpr ?_⟩⟩
  · have limit : t+q*i ≤ b+q*n := by
      have hq := Nat.mul_le_mul_left q h
      rw [Nat.mul_succ] at hq
      omega
    have u := Nat.mul_le_mul_left H limit
    rw [Nat.mul_add H b,← Nat.mul_assoc H q] at u
    have low : 391*N ≤ H*(t+q*i) := (Nat.lt_mul_div_succ _ hp).le.trans
      (Nat.mul_le_mul_left _ (by change b+1 ≤ t+q*i; omega))
    have high : H*(t+q*i) ≤ 398*N := u.trans ((Nat.add_le_add
      (Nat.mul_div_le (391*N) H) space).trans (by omega))
    unfold Window
    rw [← Nat.mul_assoc 10000 (d*m)]
    exact ⟨low,high⟩
  · rw [Nat.add_comm]
    exact Nat.ModEq.modulus_mul_add.trans res

#print axioms period_pos
#print axioms period_dvd
#print axioms prime_unit
#print axioms even_parameter
#print axioms class_unique
#print axioms progression
#print axioms next_parameter
#print axioms supply
end Gap287.G23.Signs
