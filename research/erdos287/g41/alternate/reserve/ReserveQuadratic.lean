import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Primitive quadratic conductors have squarefree odd part and 2-part
at most 8. We need only their elementary radical bound. -/
namespace Gap287.G41.Reservation
open Finset DirichletCharacter
set_option maxHeartbeats 1800000

variable {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}

/-- If 2a is d modulo n and a² vanishes modulo n, every unit congruent
to 1 modulo d is a square. A quadratic character then factors through d. -/
private theorem descent (quad : χ^2 = 1) {d a c : ℕ}
    (dvd : d ∣ n) (twice : 2*a = d+c*n) (nil : n ∣ a^2) :
    χ.FactorsThrough d := by
  refine (factorsThrough_iff_ker_unitsMap dvd).mpr fun x hx => MonoidHom.mem_ker.mpr ?_
  have congr : x.val.val ≡ 1 [MOD d] := by
    rwa [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, ← ZMod.natCast_val,
      Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hx
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp congr.symm
  have eq := congrArg (fun t : ℤ => (t : ZMod n)) hz
  have da := congrArg (fun t : ℕ => (t : ZMod n)) twice
  have aa := (ZMod.natCast_eq_zero_iff (a^2) n).mpr nil
  push_cast at eq da aa
  rw [ZMod.natCast_val,ZMod.cast_id] at eq
  rw [ZMod.natCast_self,mul_zero,add_zero] at da
  have root : (1+(a:ZMod n)*(z:ZMod n))^2 = x.val := by
    linear_combination -eq + (z:ZMod n)*da + (z:ZMod n)^2*aa
  have unit : IsUnit (1+(a:ZMod n)*(z:ZMod n)) := by
    apply (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    rw [root]
    exact x.isUnit
  rw [Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one,← root,map_pow,
    ← χ.pow_apply' (by decide : (2:ℕ) ≠ 0),quad,MulChar.one_apply unit]

private theorem noDescent (prim : χ.IsPrimitive) (quad : χ^2 = 1)
    {d a c : ℕ} (dvd : d ∣ n) (lt : d < n)
    (twice : 2*a = d+c*n) (nil : n ∣ a^2) : False := by
  have h : χ.conductor ≤ d := Nat.sInf_le (descent quad dvd twice nil)
  change χ.conductor = n at prim
  rw [prim] at h
  exact (not_le_of_gt lt) h

theorem oddSquare (prim : χ.IsPrimitive) (quad : χ^2 = 1)
    {p : ℕ} (hp : p.Prime) (ne : p ≠ 2) : ¬ p^2 ∣ n := by
  rintro ⟨j,hj⟩
  obtain ⟨l,hl⟩ := hp.odd_of_ne_two ne
  have h : n = p*(p*j) := by rw [hj]; ring
  have dvd : p*j ∣ n := by rw [h]; exact dvd_mul_left _ _
  have lt : p*j < n := by
    have pos := Nat.pos_of_dvd_of_pos dvd (NeZero.pos n)
    exact (lt_mul_of_one_lt_left pos hp.one_lt).trans_eq h.symm
  refine noDescent prim quad (a := (l+1)*(p*j)) (c := 1) dvd lt ?_ ?_
  · have e : 2*(l+1) = p+1 := by omega
    rw [← mul_assoc,e,h]
    ring
  · exact ⟨(l+1)^2*j,by rw [hj]; ring⟩

theorem twoPower (prim : χ.IsPrimitive) (quad : χ^2 = 1) : ¬ 2^4 ∣ n := by
  rintro ⟨j,hj⟩
  have dv : 8*j ∣ n := ⟨2,by rw [hj]; ring⟩
  have pos := NeZero.pos n
  refine noDescent prim quad (a := 4*j) (c := 0) dv (by omega) (by ring) ?_
  exact ⟨j,by rw [hj]; ring⟩

theorem conductorRadical (prim : χ.IsPrimitive) (quad : χ^2 = 1) :
    n ≤ 8 * ∏ p ∈ n.primeFactors, p := by
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization (NeZero.ne n)
    _ ≤ ∏ p ∈ n.primeFactors, (if p = 2 then 8 else 1)*p := by
      refine prod_le_prod fun p hp => ?_
      have pr := Nat.prime_of_mem_primeFactors hp
      by_cases e : p = 2
      · subst p
        have lim : n.factorization 2 ≤ 3 := by
          have h := mt (Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne n)).mpr
            (twoPower prim quad)
          omega
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) lim).trans (by decide)
      · have lim : n.factorization p ≤ 1 := by
          have h := mt (pr.pow_dvd_iff_le_factorization (NeZero.ne n)).mpr
            (oddSquare prim quad pr e)
          omega
        exact (Nat.pow_le_pow_right pr.pos lim).trans (by simp [e])
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_ite_eq' _ 2 (fun _ => 8)]
      exact Nat.mul_le_mul_right _ (by split <;> decide)

#print axioms conductorRadical
end Gap287.G41.Reservation
