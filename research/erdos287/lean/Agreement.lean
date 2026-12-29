import Rigidity
import RenewCap
import Mathlib.RingTheory.Int.Basic

/-!
Two rows may be far apart and have different neighbours. A short signed
relation modulo a product of upper-half primes forces an exact equation
for their positive quotients. We do not cancel either unknown quotient.
-/
namespace Gap287.G25
open Finset G24.Rigidity G23.RenewRow

variable {K D G H M p q r x a b : ℕ} {T S J : Finset ℕ}

structure Test (K D G H : ℕ) (T : Finset ℕ) : Prop where
  cap : Cap K D
  high : ∀ s ∈ T, s.Prime ∧ K < 2*s ∧ s ≤ K
  product : G = ∏ s ∈ T, s
  positive : 0 < G

structure Base (K D G H p : ℕ) : Prop where
  prime : p.Prime
  big : K < p
  above : G < p
  small : total D (Icc 1 K) < p*(H+1)

structure Legal (K D p : ℕ) (J : Finset ℕ) : Prop where
  inside : ∀ j ∈ J, 0 < j ∧ j ≤ K
  nonempty : J.Nonempty
  divides : p ∣ total D J

theorem upper_unit (hp : Base K D G H p) (hr : r.Prime) (small : r ≤ K) : ¬ r ∣ p := by
  intro h
  rcases (Nat.dvd_prime hp.prime).mp h with h | h
  · exact hr.ne_one h
  · exact (lt_of_le_of_lt small hp.big).ne h

theorem cop (w : Test K D G H T) (hp : Base K D G H p) :
    IsCoprime (G:ℤ) (p:ℤ) := by
  have c := (hp.prime.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ G from fun h => hp.above.not_ge (Nat.le_of_dvd w.positive h))).symm
  exact Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using c)

theorem quotient (w : Test K D G H T) (hp : Base K D G H p) (hj : Legal K D p J) :
    ∃ a : ℕ, 0 < a ∧ a ≤ H ∧ total D J = p*a ∧
      (G:ℤ) ∣ (a:ℤ)*((p:ℤ)*a-↑(total D T)) := by
  obtain ⟨a,ha⟩ := hj.divides
  obtain ⟨n,hn⟩ := hj.nonempty
  obtain ⟨l,h⟩ := hj.inside n hn
  have pos : 0 < D/n := Nat.div_pos (Nat.le_of_dvd w.cap.pos (w.cap.clears _ l h)) l
  have v : 0 < total D J := pos.trans_le (single_le_sum (s := J) (f := fun j => D/j)
      (fun _ _ => Nat.zero_le _) hn)
  rw [ha] at v
  have u : total D J ≤ total D (Icc 1 K) := sum_le_sum_of_subset_of_nonneg
    (fun j hj' => mem_Icc.mpr (hj.inside j hj')) (fun _ _ _ => Nat.zero_le _)
  rw [ha] at u
  refine ⟨a,Nat.pos_of_mul_pos_left v,Nat.le_of_lt_succ (lt_of_mul_lt_mul_left (u.trans_lt hp.small) (Nat.zero_le _)),ha,?_⟩
  rw [w.product]
  apply packet w.cap.clears _ hj.inside ha
  intro s hs
  obtain ⟨f,g,k⟩ := w.high s hs
  exact ⟨f,g,k,upper_unit hp f k⟩

theorem small_relation {L C A B P Q u v N : ℤ}
    (one : L ∣ A*(P*A-C)) (two : L ∣ B*(Q*B-C))
    (unit : IsCoprime L P) (relation : L ∣ P*u-Q*v)
    (ap : 0 < A) (bp : 0 < B) (ah : A ≤ N) (bh : B ≤ N)
    (room : N^3*(|u|+|v|) < L) : A*v = B*u := by
  have d : L ∣ P*(A*B*(A*v-B*u)) := by
    rw [show P*(A*B*(A*v-B*u)) =
      A*(P*A-C)*(B*v)-B*(Q*B-C)*(A*v)-(P*u-Q*v)*(A*B^2) by ring]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left one _) (dvd_mul_of_dvd_left two _))
      (dvd_mul_of_dvd_left relation _)
  have np : 0 < N := ap.trans_le ah
  have bd : |A*B*(A*v-B*u)| < L := by
    rw [abs_mul,abs_of_pos (mul_pos ap bp)]
    calc
      _ ≤ N*N*(N*(|v|+|u|)) := by
        apply mul_le_mul (mul_le_mul ah bh bp.le np.le) _ (abs_nonneg _) (by positivity)
        refine (abs_sub _ _).trans ?_
        rw [abs_mul,abs_mul,abs_of_pos ap,abs_of_pos bp,mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right ah (abs_nonneg _))
          (mul_le_mul_of_nonneg_right bh (abs_nonneg _))
      _ = N^3*(|u|+|v|) := by ring
      _ < L := room
  exact sub_eq_zero.mp ((mul_eq_zero.mp (smallZero (unit.dvd_of_dvd_mul_left d) bd)).resolve_left
    (mul_pos ap bp).ne')

theorem agree {I : Finset ℕ} {u v : ℤ}
    (w : Test K D G H T) (hp : Base K D G H p) (hq : Base K D G H q)
    (first : Legal K D p I) (second : Legal K D q J)
    (relation : (G:ℤ) ∣ (p:ℤ)*u-(q:ℤ)*v)
    (room : (H:ℤ)^3*(|u|+|v|) < (G:ℤ)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ total D I = p*a ∧ total D J = q*b ∧ (a:ℤ)*v = (b:ℤ)*u := by
  obtain ⟨a,ap,ah,pa,ad⟩ := quotient w hp first
  obtain ⟨b,bp,bh,qb,bd⟩ := quotient w hq second
  exact ⟨a,b,ap,bp,pa,qb,small_relation ad bd (cop w hp) relation
    (by exact_mod_cast ap) (by exact_mod_cast bp)
    (by exact_mod_cast ah) (by exact_mod_cast bh) room⟩

/-- At unit multipliers, a difference of two positive numbers bounded
by H has magnitude at most H. This includes the four-prime control. -/
theorem equal_value {I : Finset ℕ}
    (w : Test K D G H T) (hp : Base K D G H p) (hq : Base K D G H q)
    (f : Legal K D p I) (s : Legal K D q J)
    (res : (G:ℤ) ∣ (p:ℤ)-q) (room : H^3 < G) :
    ∃ a : ℕ, 0 < a ∧ total D I = p*a ∧ total D J = q*a := by
  obtain ⟨a,ap,ah,pa,ad⟩ := quotient w hp f
  obtain ⟨b,bp,bh,qb,bd⟩ := quotient w hq s
  have moved : (G:ℤ) ∣ (b:ℤ)*((p:ℤ)*b-↑(total D T)) := by
    rw [show (b:ℤ)*((p:ℤ)*b-↑(total D T)) =
      (b:ℤ)*((q:ℤ)*b-↑(total D T))+((p:ℤ)-q)*b^2 by ring]
    exact dvd_add bd (dvd_mul_of_dvd_left res _)
  have e := uniqueMass (H := (H:ℤ)) (by exact_mod_cast ap) (by exact_mod_cast bp)
    (by exact_mod_cast ah) (by exact_mod_cast bh) (by exact_mod_cast room) ad moved (cop w hp)
  have h : a=b := by exact_mod_cast e
  exact ⟨a,ap,pa,h.symm ▸ qb⟩

#print axioms upper_unit
#print axioms cop
#print axioms quotient
#print axioms small_relation
#print axioms agree
#print axioms equal_value
end Gap287.G25
