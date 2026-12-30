import G28Seed
import G28Examples

/-! No analytic estimate is hidden in the tail hypothesis. Without
it the grid seed is still a theorem, as are all forward bounds. -/
namespace Gap287.G28
open Finset G27

variable {p e K M a : ℕ} {J : Finset ℕ}

def Tail (M p : ℕ) : Prop :=
  ∀ F, Seed M p F → ∃ S, F ⊆ S ∧ S ⊆ Icc 2 M ∧ rs S = 1 ∧
    ∀ n ∈ S, n ∉ F → M ≤ 3*n ∧ ¬bottom M p ∣ n

def Late (M A : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Icc A M ∧ M ∈ S ∧ rs S = 1

theorem highSeed (hp : p.Prime) (he : 0 < e) (two : 2 ≤ K) (cut : K < p)
    (pos : 0 < a) (size : 2*a ≤ K) (sub : J ⊆ Icc a K) (last : K ∈ J)
    (legal : p ∣ ∑ j ∈ J, K.factorial / j) :
    ∃ F, Seed (K*p^e) p F ∧ F ⊆ Icc (a*p^e) (K*p^e) ∧
       (∀ j, j*p^e ∈ F ↔ j ∈ J) := by
  obtain ⟨A,ok,same,extra⟩ := seedMask hp he two cut
    (sub.trans (Icc_subset_Icc pos le_rfl)) last legal
  refine ⟨A,ok,?_,same⟩
  intro n hn
  refine mem_Icc.mpr ⟨?_,(ok.2.1 n hn).2.1⟩
  by_cases h : n / p^e ∈ J
  · exact (Nat.le_div_iff_mul_le (pow_pos hp.pos e)).mp (mem_Icc.mp (sub h)).1
  have low := Nat.mul_le_mul_right (p^e) size
  rw [Nat.mul_assoc] at low
  have more := extra n hn h
  omega

theorem lateFromMask (hp : p.Prime) (he : 0 < e) (two : 2 ≤ K) (cut : K < p)
    (pos : 0 < a) (size : 3*a ≤ K) (sub : J ⊆ Icc a K) (last : K ∈ J)
    (legal : p ∣ ∑ j ∈ J, K.factorial / j) (tail : Tail (K*p^e) p) :
    ∃ S : Finset ℕ, S ⊆ Icc (a*p^e) (K*p^e) ∧ K*p^e ∈ S ∧ rs S = 1 ∧
       (∀ j, j*p^e ∈ S ↔ j ∈ J) := by
  obtain ⟨F,ok,subF,same⟩ := highSeed hp he two cut pos (by omega) sub last legal
  obtain ⟨S,inc,bnd,unit,clean⟩ := tail F ok
  have tp := pow_pos hp.pos e
  have tall : (K*p^e).sqrt < p^e := Nat.sqrt_lt.mpr
    (Nat.mul_lt_mul_of_pos_right (cut.trans_le (Nat.le_self_pow he.ne' _)) tp)
  have mp : 0 < (K*p^e).sqrt := Nat.sqrt_pos.mpr (Nat.mul_pos (by omega) tp)
  have dv : bottom (K*p^e) p ∣ p^e :=
    pow_dvd_pow p ((Nat.log_lt_iff_lt_pow hp.one_lt mp.ne').mpr tall)
  refine ⟨S,?_,inc ok.1,unit,?_⟩
  · intro n hn
    by_cases h : n ∈ F
    · exact subF h
    refine mem_Icc.mpr ⟨?_,(mem_Icc.mp (bnd hn)).2⟩
    have low := Nat.mul_le_mul_right (p^e) size
    rw [Nat.mul_assoc] at low
    have more := (clean n hn h).1
    omega
  intro j
  rw [← same]
  exact ⟨fun h => by
    by_contra no
    exact (clean _ h no).2 (dv.trans (dvd_mul_left _ _)), fun h => inc h⟩

theorem late_iff (hp : p.Prime) (he : 0 < e) (two : 2 ≤ K) (cut : K < p)
    (pos : 0 < a) (size : 3*a ≤ K) (tail : Tail (K*p^e) p) :
    Late (K*p^e) (a*p^e) ↔
      ∃ J : Finset ℕ, J ⊆ Icc a K ∧ K ∈ J ∧ p ∣ ∑ j ∈ J, K.factorial / j := by
  constructor
  · rintro ⟨S,sub,last,unit⟩
    have tp := pow_pos hp.pos e
    have cast : mass S = 1 := by
      unfold rs at unit
      unfold mass
      have h := congrArg (fun v : ℚ => (v:ℝ)) unit
      push_cast at h
      exact h
    obtain ⟨A,inc,hit,taken,legal⟩ := realRow hp he last (fun n hn =>
      ⟨(Nat.mul_pos pos tp).trans_le (mem_Icc.mp (sub hn)).1,(mem_Icc.mp (sub hn)).2⟩) cast
    refine ⟨A,?_,hit,legal _ (fun j hj => Nat.dvd_factorial (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)⟩
    intro j hj
    exact mem_Icc.mpr ⟨Nat.le_of_mul_le_mul_right (mem_Icc.mp (sub (taken j hj))).1 tp,
      (mem_Icc.mp (inc hj)).2⟩
  · rintro ⟨A,sub,last,legal⟩
    obtain ⟨S,bnd,hit,unit,_⟩ := lateFromMask hp he two cut pos size sub last legal tail
    exact ⟨S,bnd,hit,unit⟩

private theorem sharpWith {F : Finset ℕ}
    (loss : RowLoss K p) (he : 0 < e) (two : 2 ≤ K) (ok : 0 < a)
    (eq : a = cutoff K) (sub : F ⊆ Icc a K) (last : K ∈ F)
    (legal : p ∣ ∑ j ∈ F, K.factorial / j) :
    (∃ A, Seed (K*p^e) p A ∧ A ⊆ Icc (a*p^e) (K*p^e)) ∧
    (Tail (K*p^e) p → Late (K*p^e) (a*p^e)) ∧ ¬Late (K*p^e) (a*p^e+1) := by
  have small : 3*a ≤ K := by unfold cutoff at eq; omega
  obtain ⟨A,grid,bnd,_⟩ := highSeed loss.prime he two loss.cut ok (by omega) sub last legal
  refine ⟨⟨A,grid,bnd⟩,fun tail =>
    (late_iff loss.prime he two loss.cut ok small tail).mpr ⟨F,sub,last,legal⟩,?_⟩
  rintro ⟨S,s,lastS,h⟩
  have cast : mass S = 1 := by
    unfold rs at h
    unfold mass
    have hh := congrArg (fun v : ℚ => (v:ℝ)) h
    push_cast at hh
    exact hh
  obtain ⟨j,hj,hit⟩ := forced loss he lastS
    (fun n hn => ⟨(Nat.succ_pos _).trans_le (mem_Icc.mp (s hn)).1,(mem_Icc.mp (s hn)).2⟩) cast
  have le := Nat.mul_le_mul_right (p^e) (mem_Icc.mp hj).2
  rw [← eq] at le
  exact (Nat.not_succ_le_self _ ((mem_Icc.mp (s hit)).1.trans le))

set_option maxHeartbeats 2000000 in
theorem bestTwo (he : 0 < e) :
    (∃ A, Seed (16*1181^e) 1181 A ∧ A ⊆ Icc (2*1181^e) (16*1181^e)) ∧
    (Tail (16*1181^e) 1181 → Late (16*1181^e) (2*1181^e)) ∧
    ¬Late (16*1181^e) (2*1181^e+1) :=
  sharpWith (F := {2,3,4,5,9,10,12,16}) first he (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem bestThree (he : 0 < e) :
    (∃ A, Seed (24*20107^e) 20107 A ∧ A ⊆ Icc (3*20107^e) (24*20107^e)) ∧
    (Tail (24*20107^e) 20107 → Late (24*20107^e) (3*20107^e)) ∧
    ¬Late (24*20107^e) (3*20107^e+1) :=
  sharpWith (F := {3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,20,21,23,24}) triple he (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms highSeed
#print axioms lateFromMask
#print axioms late_iff
#print axioms bestTwo
#print axioms bestThree
end Gap287.G28
