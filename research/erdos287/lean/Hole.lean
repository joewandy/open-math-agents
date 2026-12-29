import Sites
import RenewGap

/-!
One more boundary check for the same cofactor method. When a positive
row sum is fixed, a prime with exactly two possible multiples can force
an omission below the upper half of the cofactor interval.
-/
namespace Gap287.G25
open Finset G24.Rigidity G23.RenewRow

variable {K D G H M p r : ℕ} {T J I : Finset ℕ}

theorem other_terms (c : Cap K D) (hr : r.Prime) (lo : r ≤ K) (hi : K < 3*r)
    (inside : ∀ j ∈ J, 0 < j ∧ j ≤ K) (out : r ∉ J) (out' : 2*r ∉ J) :
    r ∣ total D J := by
  apply dvd_sum
  intro j hj
  obtain ⟨pos,small⟩ := inside j hj
  have nd : ¬ r ∣ j := by
    rintro ⟨m,hm⟩
    have lt : m < 3 := by
      by_contra! h
      have a : 3*r ≤ m*r := Nat.mul_le_mul_right _ h
      rw [mul_comm m r,← hm] at a
      omega
    interval_cases m
    · rw [mul_zero] at hm
      omega
    · rw [mul_one] at hm
      exact out (hm ▸ hj)
    · rw [mul_comm] at hm
      exact out' (hm ▸ hj)
  have rd := c.clears r hr.pos lo
  have jd := c.clears j pos small
  exact (hr.dvd_mul.mp (show r ∣ j*(D/j) by rw [Nat.mul_div_cancel' jd];exact rd)).resolve_left nd

theorem two_residues (c : Cap K D) (hr : r.Prime) (lo : r ≤ K) (hi : K < 3*r)
    (inside : ∀ j ∈ J, 0 < j ∧ j ≤ K) (hit : r ∈ J) :
    total D J % r = D/r % r ∨ total D J % r = (D/r+D/(2*r)) % r := by
  have e : total D (J.erase r) + D/r = total D J := sum_erase_add _ _ hit
  have sub : ∀ j ∈ J.erase r, 0 < j ∧ j ≤ K :=
    fun j hj => inside j (mem_erase.mp hj).2
  by_cases d : 2*r ∈ J.erase r
  · right
    have f : total D ((J.erase r).erase (2*r)) + D/(2*r) = total D (J.erase r) :=
      sum_erase_add _ _ d
    have dv := other_terms c hr lo hi (J := (J.erase r).erase (2*r))
      (fun j hj => sub j (mem_erase.mp hj).2)
      (fun h => notMem_erase _ _ (mem_erase.mp h).2) (notMem_erase _ _)
    rw [← e,← f,add_assoc,add_comm (D/(2*r)),Nat.add_mod,
      Nat.mod_eq_zero_of_dvd dv,zero_add,Nat.mod_mod]
  · left
    have dv := other_terms c hr lo hi sub (notMem_erase _ _) d
    rw [← e,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,zero_add,Nat.mod_mod]

theorem forced_hole (w : Test K D G H T) (hp : Base K D G H p)
    (room : H^3 < G) (cap : M < (K+1)*p) (f : Legal K D p I)
    (hr : r.Prime) (lo : r ≤ K) (hi : K < 3*r)
    (ex1 : total D I % r ≠ D/r % r)
    (ex2 : total D I % r ≠ (D/r+D/(2*r)) % r) : Omitted M (p*r) := by
  intro S unit bounds hit
  have a := projection w hp unit bounds cap hit (dvd_mul_right _ _)
  have refl : (G:ℤ) ∣ (p:ℤ)-p := by rw [sub_self];exact dvd_zero _
  obtain ⟨b,_,u,v⟩ := equal_value w hp hp f a refl room
  have res := two_residues w.cap hr lo hi a.inside ((site hp.prime.pos).mpr hit)
  rw [← u.trans v.symm] at res
  exact res.elim ex1 ex2

#print axioms other_terms
#print axioms two_residues
#print axioms forced_hole
end Gap287.G25
