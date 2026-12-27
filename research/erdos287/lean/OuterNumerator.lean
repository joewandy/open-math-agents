import Mathlib

/-!
Clear denominators on each row. The common denominator is a product of
the row primes times a factorial. It need not be close to minimal.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real 
open scoped Classical

abbrev Cell := ℕ × ℕ

def Q (A : Finset ℕ) := ∏ r ∈ A, r

def coeff (A : Finset ℕ) (k : ℕ) (d : Cell → ℕ) (e : Cell) :=
  Q (A.erase e.1) * (k.factorial / d e)

def total (A : Finset ℕ) (k : ℕ) (d : Cell → ℕ) (V : Finset Cell) :=
  ∑ e ∈ V, coeff A k d e

def term (p : ℕ) (d : Cell → ℕ) (e : Cell) : ZMod p :=
  ((e.1*d e:ℕ):ZMod p)⁻¹

structure Rows (A : Finset ℕ) (k : ℕ) (d : Cell → ℕ) (C : Finset Cell) : Prop where
  prime : ∀ r ∈ A, r.Prime ∧ k < r
  range : ∀ e ∈ C, e.1 ∈ A ∧ 0 < d e ∧ d e ≤ k
  full : ∀ r ∈ A, ∀ t : ZMod r, ∃ V ⊆ C, (∀ e ∈ V, e.1 = r) ∧
    ∑ e ∈ V, (d e:ZMod r)⁻¹ = t

variable {A : Finset ℕ} {k p r : ℕ} {d : Cell → ℕ} {C V : Finset Cell}
    {e : Cell} (g : Rows A k d C)

theorem Q_mul (hr : r ∈ A) : r * Q (A.erase r) = Q A :=
  mul_prod_erase A (fun i => i) hr

theorem dvd_Q (hr : r ∈ A) : r ∣ Q A := ⟨_,(Q_mul hr).symm⟩

include g

theorem Rows.coeff_mul (he : e ∈ C) :
    coeff A k d e * d e = Q (A.erase e.1) * k.factorial := by
  obtain ⟨_,pos,cap⟩ := g.range e he
  rw [coeff,mul_assoc,Nat.div_mul_cancel (Nat.dvd_factorial pos cap)]

theorem Rows.clear (he : e ∈ C) :
    (e.1*d e) * coeff A k d e = Q A * k.factorial := by
  rw [mul_assoc,mul_comm (d e),g.coeff_mul he,← mul_assoc,Q_mul (g.range _ he).1]

theorem Rows.coeff_le (he : e ∈ C) :
    coeff A k d e ≤ Q A * k.factorial := by
  have ep := (g.prime _ (g.range e he).1).1.pos
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos ep (g.range e he).2.1)) (g.clear he).le

theorem Rows.total_le (sub : V ⊆ C) :
    total A k d V ≤ Q A * (k.factorial * #C) := by
  calc
    _ ≤ ∑ _e ∈ V, Q A * k.factorial := sum_le_sum fun _ he => g.coeff_le (sub he)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm,← mul_assoc]
      exact Nat.mul_le_mul_left _ (card_le_card sub)

theorem Rows.reduce [Fact p.Prime] (sub : V ⊆ C)
    (unit : ∀ e ∈ C, ¬ p ∣ e.1*d e) :
    (total A k d V:ZMod p) = ((Q A * k.factorial:ℕ):ZMod p) * ∑ e ∈ V, term p d e := by
  rw [total,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have nz : ((i.1*d i:ℕ):ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact unit i (sub hi)
  rw [term,← div_eq_mul_inv,eq_div_iff nz,mul_comm,← Nat.cast_mul,g.clear (sub hi)]

omit g in
theorem other (hr : r ∈ A) (ne : e.1 ≠ r) : (coeff A k d e:ZMod r) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact dvd_mul_of_dvd_left (dvd_Q (mem_erase.mpr ⟨ne.symm,hr⟩)) _

theorem Rows.unit (hr : r ∈ A) : ((Q (A.erase r)*k.factorial:ℕ):ZMod r) ≠ 0 := by
  obtain ⟨pr,large⟩ := g.prime r hr
  have cp : r.Coprime (Q (A.erase r)) := Nat.Coprime.prod_right fun j hj =>
    (Nat.coprime_primes pr (g.prime _ (mem_erase.mp hj).2).1).mpr (mem_erase.mp hj).1.symm
  rw [Ne,ZMod.natCast_eq_zero_iff,pr.dvd_mul,pr.dvd_factorial]
  exact not_or.mpr ⟨pr.coprime_iff_not_dvd.mp cp,large.not_ge⟩

theorem Rows.same (hr : r ∈ A) (he : e ∈ C) (eq : e.1 = r) :
    (coeff A k d e:ZMod r) = ((Q (A.erase r)*k.factorial:ℕ):ZMod r) * (d e:ZMod r)⁻¹ := by
  obtain ⟨pr,large⟩ := g.prime r hr
  let : Fact r.Prime := ⟨pr⟩
  have nz : (d e:ZMod r) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun dv => ((g.range e he).2.2.trans_lt large).not_ge (Nat.le_of_dvd (g.range e he).2.1 dv)
  rw [← div_eq_mul_inv,eq_div_iff nz,← Nat.cast_mul,g.coeff_mul he,eq]

#print axioms Q_mul
#print axioms dvd_Q
#print axioms Rows.coeff_mul
#print axioms Rows.clear
#print axioms Rows.coeff_le
#print axioms Rows.total_le
#print axioms Rows.reduce
#print axioms other
#print axioms Rows.unit
#print axioms Rows.same
end Gap287.G23.Outer
end
