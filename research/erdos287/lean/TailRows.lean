import TailPrime

/-! A common displacement works at every successful row. -/

noncomputable section
namespace Gap287.G23.Tail
open Finset Real
open scoped Classical

variable {N T : ℕ} {H B : ℝ} {A J : Finset ℕ}

/-- The column primes give an anchor longer than the interval. -/
structure Frame (N T : ℕ) (H : ℝ) (A J : Finset ℕ) : Prop where
  primes : ∀ j ∈ J, Nat.Prime j
  product : N < ∏ j ∈ J, j
  sizes : ∀ n ∈ A, 0 < n ∧ n ≤ N
  rows : ∀ p ∈ T.primesLE, ∃ D : Finset ℕ, H ^ 6 ≤ (#D:ℝ) ∧
    ∀ d ∈ D, p ^ Nat.log p T ∣ d ∧ (N:ℝ) / (2 * H) < d ∧
      ∀ j ∈ J, ∃ n ∈ A, d ∣ n ∧ j ∣ n

def near (z : ℤ) (B : ℝ) (n : ℕ) :=
  ∃ y : ℤ, (n:ℤ) ∣ y ∧ |(z:ℝ) - y| < B

def bad (A : Finset ℕ) (z : ℤ) (B : ℝ) := A.filter fun n => ¬ near z B n

theorem near_unique {d : ℕ} {z y v : ℤ} (big : 2*B < d)
    (dy : (d:ℤ) ∣ y) (dv : (d:ℤ) ∣ v)
    (cy : |(z:ℝ)-y| < B) (cv : |(z:ℝ)-v| < B) :
    y = v := by
  by_contra e
  have l : d ≤ (y-v).natAbs := Nat.le_of_dvd
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr e)) (Int.natCast_dvd.mp (dvd_sub dy dv))
  have l' : (d:ℤ) ≤ |y-v| := by rw [← Int.natCast_natAbs]; omega
  have l'' : (d:ℝ) ≤ |(y:ℝ)-v| := by exact_mod_cast l'
  rcases abs_lt.mp cy with ⟨a,b⟩
  rcases abs_lt.mp cv with ⟨a',b'⟩
  rcases le_abs.mp l'' with g|g <;> linarith

theorem Frame.anchor (s : Frame N T H A J) (hn : 1 ≤ N)
    (bp : 0 < B) (narrow : 2*B ≤ N) (z : ℤ) :
    ∃ y : ℤ, |(z:ℝ)-y| < B ∧ ∀ d : ℕ, 2*B < d →
      (∀ j ∈ J, ∃ n ∈ A, d ∣ n ∧ j ∣ n ∧ near z B n) → (d:ℤ) ∣ y := by
  let G := ∏ j ∈ J, j
  have ne : J.Nonempty := by
    by_contra! empty
    have le := s.product
    rw [empty,prod_empty] at le
    omega
  have one : ∀ d : ℕ, 2*B < d →
      (∀ j ∈ J, ∃ n ∈ A, d ∣ n ∧ j ∣ n ∧ near z B n) →
      ∃ v : ℤ, (G:ℤ) ∣ v ∧ |(z:ℝ)-v| < B ∧ (d:ℤ) ∣ v := by
    intro d hd hits
    obtain ⟨i,hi⟩ := ne
    obtain ⟨m,_,dm,_,v,mv,cv⟩ := hits i hi
    have dv : (d:ℤ) ∣ v := (show (d:ℤ) ∣ (m:ℤ) by exact_mod_cast dm).trans mv
    refine ⟨v,Int.natCast_dvd.mpr (prod_primes_dvd _ (fun j hj => (s.primes j hj).prime)
      (fun j hj => ?_)),cv,dv⟩
    obtain ⟨n,_,dn,jn,y,ny,cy⟩ := hits j hj
    have dy : (d:ℤ) ∣ y := (show (d:ℤ) ∣ (n:ℤ) by exact_mod_cast dn).trans ny
    rw [near_unique hd dv dy cv cy]
    exact jn.trans (Int.natCast_dvd.mp ny)
  by_cases h : near z B G
  · obtain ⟨y,dy,cy⟩ := h
    refine ⟨y,cy,fun d hd h => ?_⟩
    obtain ⟨v,dv,cv,e⟩ := one d hd h
    rwa [near_unique (narrow.trans_lt (Nat.cast_lt.mpr s.product)) dy dv cy cv]
  · refine ⟨z,by simpa using bp,fun d hd hh => ?_⟩
    obtain ⟨v,dv,cv,_⟩ := one d hd hh
    exact (h ⟨v,dv,cv⟩).elim

#print axioms near_unique
#print axioms Frame.anchor
end Gap287.G23.Tail
end
