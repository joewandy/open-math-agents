import Complement
import Separation

/-!
A nonempty collection of selected multiples at a prime power supplies
an admissible row. Two different rows need not come from the same list
in the separation proof. The last application uses one exact list.
-/
namespace Gap287.G24.Contact
open Finset G23.RenewRow

variable {M e p q K D E P B F i j : ℕ}

def Active (e M p : ℕ) : Prop :=
  p.Prime ∧ ∀ K D : ℕ, Cap K D → M < (K+1)*p^e →
    ∃ J : Finset ℕ, J ⊆ Icc 1 K ∧ J.Nonempty ∧ p ∣ ∑ j ∈ J, D/j

/-- A row used by an actual exact list is active, including the power case. -/
theorem active {S : Finset ℕ} {z : ℕ} (unit : mass S = 1)
    (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ M) (hp : p.Prime)
    (he : 0 < e) (hit : z ∈ S) (div : p^e ∣ z) : Active e M p := by
  refine ⟨hp,?_⟩
  intro K D c upper
  let d := p^e
  let A := S.filter (fun n => d ∣ n)
  have dp : 0 < d := pow_pos hp.pos _
  have cof (n : ℕ) (hn : n ∈ A) : n / d ∈ Icc 1 K := by
    obtain ⟨hnS,dv⟩ := mem_filter.mp hn
    obtain ⟨pos,le⟩ := bounds n hnS
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le dp).mpr (by
      rw [one_mul]; exact Nat.le_of_dvd pos dv),
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul dp).mpr (le.trans_lt upper))⟩
  have clear (n : ℕ) (hn : n ∈ A) : n / d ∣ D :=
    c.clears _ (mem_Icc.mp (cof n hn)).1 (mem_Icc.mp (cof n hn)).2
  have inj : Set.InjOn (fun n => n/d) ↑A := by
    intro i hi j hj eq
    change i/d = j/d at eq
    rw [← Nat.div_mul_cancel (show d ∣ i from (mem_filter.mp hi).2),
        ← Nat.div_mul_cancel (show d ∣ j from (mem_filter.mp hj).2), eq]
  have mem : z ∈ A := mem_filter.mpr ⟨hit,div⟩
  refine ⟨A.image (fun n => n/d), ?_, ⟨_,mem_image_of_mem _ mem⟩, ?_⟩
  · intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact cof m hm
  · rw [sum_image inj]
    exact row_dvd unit (fun n hn => (bounds n hn).1) hp he
      (fun n hn hd => clear n (mem_filter.mpr ⟨hn,hd⟩))

/-- No cancellation by the unknown positive cofactor sum is made here. -/
theorem packet (row : Active e M p) (cap : Cap K D) (mid : Cap (K/2) E)
    (eq : D = P*E) (pp : 0 < P) (small : P < F) (low : F ≤ p)
    (upper : M < (K+1)*p^e) :
    ∃ a : ℤ, 0 < a ∧ a ≤ (↑(whole D K / F):ℤ) ∧
      (P:ℤ) ∣ a*((p:ℤ)*a-(whole D K:ℤ)) := by
  obtain ⟨J,sub,⟨n,hn⟩,a,ha⟩ := row.2 K D cap upper
  have div := split_product cap mid eq sub
  let R := ∑ j ∈ Icc 1 K \ J, D/j
  have cut : whole D K = p*a+R := by
    rw [whole_sum, ← ha,add_comm]
    exact (sum_sdiff sub).symm
  rw [ha,mul_assoc] at div
  have cop := (row.1.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ P from fun h => (small.trans_le low).not_ge (Nat.le_of_dvd pp h))).symm
  have dv : P ∣ a*R := cop.dvd_of_dvd_mul_left div
  obtain ⟨l,h⟩ := mem_Icc.mp (sub hn)
  have pos : 0 < D/n := Nat.div_pos (Nat.le_of_dvd cap.pos (cap.clears _ l h)) l
  have pos' := pos.trans_le (single_le_sum (s := J) (f := fun j => D/j)
      (fun _ _ => Nat.zero_le _) hn)
  rw [ha] at pos'
  have ap : 0 < a := Nat.pos_of_mul_pos_left pos'
  have ah : a ≤ whole D K / F := (Nat.le_div_iff_mul_le (pp.trans small)).mpr (by
    rw [mul_comm,cut]
    exact (Nat.mul_le_mul_right a low).trans (Nat.le_add_right ..))
  refine ⟨a,by exact_mod_cast ap,by exact_mod_cast ah,?_⟩
  rw [cut,Nat.cast_add,Nat.cast_mul,show (p:ℤ)*a-((p:ℤ)*a+R) = -(R:ℤ) by ring,
    mul_neg,dvd_neg]
  exact_mod_cast dv

/-- No two admissible rows have a small relation with positive indices. -/
theorem far (rp : Active e M p) (rq : Active e M q) (ne : p ≠ q) (he : 0 < e)
    (cap : Cap K D) (mid : Cap (K/2) E) (eq : D = P*E)
    (pp : 0 < P) (small : P < F) (lp : F ≤ p) (lq : F ≤ q)
    (up : M < (K+1)*p^e) (uq : M < (K+1)*q^e)
    (cert : Both P (whole D K) (↑(whole D K/F):ℤ) B e) (bound : B < F)
    (ip : 0 < i) (jp : 0 < j) (ib : i ≤ B) (jb : j ≤ B)
    (close : p^e*i ≤ q^e*j+B) (other : q^e*j ≤ p^e*i+B) : False := by
  obtain ⟨a,ap,ah,pa⟩ := packet rp cap mid eq pp small lp up
  obtain ⟨b,bp,bh,qb⟩ := packet rq cap mid eq pp small lq uq
  have ii : (0:ℤ) ≤ i := by positivity
  have jj : (0:ℤ) ≤ j := by positivity
  have iu : (i:ℤ) ≤ B := by exact_mod_cast ib
  have ju : (j:ℤ) ≤ B := by exact_mod_cast jb
  rcases lt_trichotomy (p^e*i) (q^e*j) with lt | same | gt
  · refine separate cert qb pa bp ap bh ah jj ii ju iu ?_ ?_
    · exact sub_pos.mpr (by exact_mod_cast lt)
    · apply sub_le_iff_le_add'.mpr
      exact_mod_cast other
  · have d : p ∣ q^e*j := same ▸ dvd_mul_of_dvd_left (dvd_pow_self p he.ne') i
    have nd : ¬ p ∣ q^e := fun h =>
      ne ((Nat.prime_dvd_prime_iff_eq rp.1 rq.1).mp (rp.1.dvd_of_dvd_pow h))
    have jbig := Nat.le_of_dvd jp ((rp.1.dvd_mul.mp d).resolve_left nd)
    omega
  · refine separate cert pa qb ap bp ah bh ii jj iu ju ?_ ?_
    · exact sub_pos.mpr (by exact_mod_cast gt)
    · apply sub_le_iff_le_add'.mpr
      exact_mod_cast close

#print axioms active
#print axioms packet
#print axioms far
end Gap287.G24.Contact
