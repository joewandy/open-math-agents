import Erdos287.DivisorTuples
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.Basic

/-! Stripping a common divisor from independent squarefree slots. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1800000


namespace Slice
variable {a b d k x y : ℕ}

def rest (d a : ℕ) := a / d.gcd a

theorem take (d a : ℕ) : d.gcd a * rest d a = a :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)

theorem dvd (d a : ℕ) : rest d a ∣ a := by
  exact ⟨d.gcd a,by rw [mul_comm,take]⟩

theorem pos (d : ℕ) (ha : 0 < a) : 0 < rest d a := by
  apply Nat.pos_of_ne_zero
  intro h
  have e := take d a
  rw [h,mul_zero] at e
  exact ha.ne' e.symm

theorem gcdMul (d : ℕ) (h : a.Coprime b) :
    d.gcd (a*b) = d.gcd a * d.gcd b := by
  have u := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime h).mpr (Nat.gcd_dvd_right d (a*b))
  rw [Nat.gcd_assoc,Nat.gcd_assoc,Nat.gcd_eq_right (dvd_mul_right a b),
    Nat.gcd_eq_right (dvd_mul_left b a)] at u
  exact u.symm

theorem triple (h : Squarefree (a*(b*k))) (u : d ∣ a*(b*k)) :
    a*(b*k) = d*(rest d a * rest d b * rest d k) := by
  have ab := Nat.coprime_of_squarefree_mul h
  have bk := Nat.coprime_of_squarefree_mul (Nat.squarefree_mul_iff.mp h).2.2
  have e := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime ab).mpr u
  rw [gcdMul _ bk] at e
  calc
    _ = (d.gcd a * rest d a) * (d.gcd b * rest d b * (d.gcd k * rest d k)) := by
      rw [take,take,take]
    _ = d.gcd a * (d.gcd b * d.gcd k) * (rest d a * rest d b * rest d k) := by ring
    _ = _ := by rw [e]

theorem recover (h : Squarefree (a*(b*k))) (u : d ∣ a*(b*k)) (ha : 0 < a) :
    d.gcd a * (b*k) = d*(rest d b * rest d k) := by
  apply Nat.eq_of_mul_eq_mul_left (pos d ha)
  calc
    _ = (d.gcd a * rest d a)*(b*k) := by ring
    _ = _ := by rw [take,triple h u]; ring

theorem newGcd (u : x ∣ d) (v : y.Coprime d) : d.gcd (x*y) = x := by
  rw [Nat.gcd_comm,mul_comm x,Nat.gcd_mul_of_coprime_of_dvd v u]

theorem newRest (h : 0 < x) (u : x ∣ d) (v : y.Coprime d) : rest d (x*y) = y := by
  rw [rest,newGcd u v,Nat.mul_div_cancel_left _ h]

#print axioms triple
#print axioms recover
#print axioms newRest
end Slice
end Gap287.G41.Double
