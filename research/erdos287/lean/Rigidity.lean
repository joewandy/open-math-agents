import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Integer arithmetic for a prime row with one common cofactor denominator.
The set T consists of cofactor primes occurring at most once in the ambient
cofactor interval. Its fixed residue is given by the sum over all T. -/

namespace Gap287.G24.Rigidity
open Finset

variable {B D p r : ℕ} {T J : Finset ℕ}

def total (D : ℕ) (J : Finset ℕ) : ℕ := ∑ j ∈ J, D / j

theorem outside (common : ∀ j, 0 < j → j ≤ B → j ∣ D)
    (prime : r.Prime) (top : B < 2*r) (smallr : r ≤ B) (inside : ∀ j ∈ J, 0 < j ∧ j ≤ B)
    (miss : r ∉ J) : r ∣ total D J := by
  apply dvd_sum
  intro j hj
  obtain ⟨pos,small⟩ := inside j hj
  have nd : ¬r ∣ j := by
    rintro ⟨k, hk⟩
    have h : k < 2 := by
      by_contra! hn
      have := Nat.mul_le_mul_left r hn
      omega
    interval_cases k
    · simp at hk
      omega
    · simp at hk
      exact miss (hk ▸ hj)
  have rd := common r prime.pos smallr
  have dv := common j pos small
  exact (prime.dvd_mul.mp (show r ∣ j * (D / j) by
    rwa [Nat.mul_div_cancel' dv])).resolve_left nd

theorem atSite (common : ∀ j, 0 < j → j ≤ B → j ∣ D)
    (prime : r.Prime) (top : B < 2*r) (inside : ∀ j ∈ J, 0 < j ∧ j ≤ B)
    (hit : r ∈ J) : (r : ℤ) ∣ (total D J : ℤ) - ↑(D/r) := by
  have dv := outside common prime top (inside r hit).2
    (J := J.erase r) (fun j hj => inside j (mem_erase.mp hj).2) (notMem_erase r J)
  have eq : total D (J.erase r) + D/r = total D J := sum_erase_add _ _ hit
  rw [← eq, Nat.cast_add, add_sub_cancel_right]
  exact_mod_cast dv

theorem bit (common : ∀ j, 0 < j → j ≤ B → j ∣ D)
    (prime : r.Prime) (top : B < 2*r) (small : r ≤ B)
    (inside : ∀ j ∈ J, 0 < j ∧ j ≤ B) (simple : ¬ r ∣ D/r)
    (unit : ¬r ∣ p) {a : ℕ} (law : total D J = p*a) :
    r ∈ J ↔ ¬ r ∣ a := by
  constructor
  · intro hit dv
    have x := atSite common prime top inside hit
    have y : r ∣ total D J := by rw [law]; exact dvd_mul_of_dvd_right dv p
    have z : (r:ℤ) ∣ (total D J:ℤ) := by exact_mod_cast y
    have t := dvd_sub z x
    rw [sub_sub_cancel] at t
    exact simple (by exact_mod_cast t)
  · intro nd
    by_contra miss
    have x := outside common prime top small inside miss
    rw [law] at x
    exact nd ((prime.dvd_mul.mp x).resolve_left unit)

theorem packet (common : ∀ j, 0 < j → j ≤ B → j ∣ D)
    (primes : ∀ r ∈ T, r.Prime ∧ B < 2*r ∧ r ≤ B ∧ ¬r ∣ p)
    (inside : ∀ j ∈ J, 0 < j ∧ j ≤ B)
    {a : ℕ} (law : total D J = p*a) :
    (↑(∏ r ∈ T, r) : ℤ) ∣ (a:ℤ) * ((p:ℤ)*a - ↑(total D T)) := by
  rw [Int.natCast_dvd]
  apply prod_primes_dvd _ (fun r hr => (primes r hr).1.prime)
  · intro r hr
    rw [← Int.natCast_dvd]
    obtain ⟨prime,top,small,unit⟩ := primes r hr
    by_cases hit : r ∈ J
    · have x := atSite common prime top inside hit
      have y := atSite common prime top (J := T)
        (fun i hi => ⟨(primes i hi).1.pos,(primes i hi).2.2.1⟩) hr
      have z := dvd_sub x y
      rw [sub_sub_sub_cancel_right,law,Nat.cast_mul] at z
      exact dvd_mul_of_dvd_right z _
    · have x := outside common prime top small inside hit
      rw [law] at x
      have dv : (r:ℤ) ∣ (a:ℤ) := by exact_mod_cast (prime.dvd_mul.mp x).resolve_left unit
      exact dvd_mul_of_dvd_left dv _

variable {a b c d H P C x y i j k l t u : ℤ}

theorem smallZero {z : ℤ} (dv : P ∣ z) (size : |z| < P) : z = 0 := by
  by_contra ne
  obtain ⟨m,hm⟩ := dv
  have pos : 1 ≤ |m| := by
    have : m ≠ 0 := by rintro rfl; simp at hm; contradiction
    have := abs_pos.mpr this
    omega
  have hp : 0 < P := lt_of_le_of_lt (abs_nonneg _) size
  rw [hm,abs_mul] at size
  rw [abs_of_pos hp] at size
  nlinarith

theorem uniqueMass (ha : 0 < a) (hb : 0 < b) (ua : a ≤ H) (ub : b ≤ H)
    (big : H^3 < P) (pa : P ∣ a*(x*a-C)) (pb : P ∣ b*(x*b-C))
    (unit : IsCoprime P x) : a = b := by
  have dv : P ∣ x * (a*b*(a-b)) := by
    rw [show x * (a*b*(a-b)) = a*(x*a-C)*b - b*(x*b-C)*a by ring]
    exact dvd_sub (dvd_mul_of_dvd_left pa b) (dvd_mul_of_dvd_left pb a)
  have dv' := unit.dvd_of_dvd_mul_left dv
  have up : 0 < H := by omega
  have sz : |a*b*(a-b)| < P := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < a*b)]
    calc
      _ ≤ H*H*H := mul_le_mul (mul_le_mul ua ub (by omega) (by omega))
        (abs_le.mpr (by constructor <;> omega)) (abs_nonneg _) (by positivity)
      _ < P := by convert big using 1; ring
  rcases mul_eq_zero.mp (smallZero dv' sz) with ab|ab
  · exact False.elim ((mul_pos ha hb).ne' ab)
  · exact sub_eq_zero.mp ab

theorem relation (pa : P ∣ a*(x*a-C)) (pb : P ∣ b*(y*b-C))
    (gap : x*i-y*j = t) :
    P ∣ a*b*(a*b*t-C*(b*i-a*j)) := by
  rw [← gap]
  rw [show a*b*(a*b*(x*i-y*j)-C*(b*i-a*j)) =
    a*(x*a-C)*(b^2*i) - b*(y*b-C)*(a^2*j) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left pa (b^2*i)) (dvd_mul_of_dvd_left pb (a^2*j))

theorem compareGaps {z w : ℤ}
    (pa : P ∣ a*(x*a-C)) (pb : P ∣ b*(y*b-C))
    (pc : P ∣ c*(z*c-C)) (pd : P ∣ d*(w*d-C))
    (first : x*i-y*j = t) (second : z*k-w*l = u)
    (size : |a*b*c*d*(a*b*t*(d*k-c*l)-c*d*u*(b*i-a*j))| < P)
    (nonzero : a*b*c*d ≠ 0) :
    a*b*t*(d*k-c*l) = c*d*u*(b*i-a*j) := by
  have dv : P ∣ a*b*c*d*(a*b*t*(d*k-c*l)-c*d*u*(b*i-a*j)) := by
    rw [show a*b*c*d*(a*b*t*(d*k-c*l)-c*d*u*(b*i-a*j)) =
        a*b*(a*b*t-C*(b*i-a*j))*(c*d*(d*k-c*l)) -
        c*d*(c*d*u-C*(d*k-c*l))*(a*b*(b*i-a*j)) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left (relation pa pb first) (c*d*(d*k-c*l)))
      (dvd_mul_of_dvd_left (relation pc pd second) (a*b*(b*i-a*j)))
  exact sub_eq_zero.mp ((mul_eq_zero.mp (smallZero dv size)).resolve_left nonzero)

#print axioms outside
#print axioms atSite
#print axioms bit
#print axioms packet
#print axioms smallZero
#print axioms uniqueMass
#print axioms relation
#print axioms compareGaps

end Gap287.G24.Rigidity
