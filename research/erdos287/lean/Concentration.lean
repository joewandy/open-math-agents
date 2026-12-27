import Mathlib

/-!
The integer packing estimate in section 2 of rounds.md.
Every prime r in R has an available multiple of r*d at some scale
at most three, for every d in the same set J. If the free residues
have small total absolute value, most primes must divide a single
small nonzero integer. No asymptotic estimates are assumed.
-/

namespace Gap287.G22.Concentration
open Finset
open scoped Classical

variable {p d r t T D H : ℕ} {x y h : ℤ} {R J U : Finset ℕ} {z : ℕ → ℤ}

theorem agree (cp : p.Coprime d) (dx : (d : ℤ) ∣ x) (dy : (d : ℤ) ∣ y)
    (xy : x ≡ y [ZMOD p])
    (sx : 2 * x.natAbs < p * d) (sy : 2 * y.natAbs < p * d) : x = y := by
  by_contra ne
  have hd : p * d ∣ (y - x).natAbs :=
    cp.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp xy.dvd)
      (Int.natCast_dvd.mp (Int.dvd_sub dy dx))
  have hn : 0 < (y - x).natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ne)))
  have := (Nat.le_of_dvd hn hd).trans (Int.natAbs_sub_le y x)
  omega

def pool (U : Finset ℕ) (t r : ℕ) := U.filter (fun j => r ∣ j ∧ j ≤ 3*t*r)

def cost (U : Finset ℕ) (z : ℕ → ℤ) (t r : ℕ) : ℕ :=
  ∑ j ∈ pool U t r, (z j).natAbs

theorem total (hu : ∀ j ∈ U, 0 < j)
    (hr : ∀ r ∈ R, Nat.Prime r ∧ 3*t < r) :
    ∑ r ∈ R, cost U z t r ≤ ∑ j ∈ U, (z j).natAbs := by
  have disj : (R : Set ℕ).PairwiseDisjoint (pool U t) := by
    intro r rr s ss ne
    obtain ⟨ar, _⟩ := hr r rr
    obtain ⟨as', hs⟩ := hr s ss
    apply Finset.disjoint_left.mpr
    intro j jr js
    obtain ⟨ju, rj, jle⟩ := mem_filter.mp jr
    have div := ((Nat.coprime_primes ar as').mpr ne).mul_dvd_of_dvd_of_dvd
        rj (mem_filter.mp js).2.1
    have le := (Nat.le_of_dvd (hu j ju) div).trans jle
    rw [mul_comm r] at le
    exact hs.not_ge (Nat.le_of_mul_le_mul_right le ar.pos)
  unfold cost
  rw [← Finset.sum_biUnion disj]
  apply Finset.sum_le_sum_of_subset
  intro j hj
  obtain ⟨_, _, hj⟩ := mem_biUnion.mp hj
  exact (mem_filter.mp hj).1

def light (U : Finset ℕ) (z : ℕ → ℤ) (t T p D r : ℕ) : Prop :=
  6*t*cost U z t r < p ∧ 6*T*cost U z t r < p*D

theorem witness (pr : Nat.Prime r) (cp : p.Coprime r) (rt : r ≤ T)
    (dj : D = J.lcm id) (one : 1 ∈ J) (jt : ∀ d ∈ J, d ≤ t)
    (choose : ∀ d ∈ J, ∃ j ∈ U, r ∣ j ∧ d ∣ j ∧ j ≤ 3*d*r)
    (hz : ∀ j ∈ U, (j : ℤ) * z j ≡ h [ZMOD p])
    (hr : light U z t T p D r) :
    ∃ x : ℤ, (D : ℤ) ∣ x ∧ (r : ℤ) ∣ x ∧ x ≡ h [ZMOD p] ∧ 2*x.natAbs < p*D := by
  have get (d : ℕ) (hd : d ∈ J) :
      ∃ x : ℤ, (d : ℤ) ∣ x ∧ (r : ℤ) ∣ x ∧ x ≡ h [ZMOD p] ∧
        2*x.natAbs < p*r ∧ x.natAbs ≤ 3*d*r*cost U z t r := by
    obtain ⟨j, ju, rj, dj', jl⟩ := choose d hd
    have jtr := jl.trans (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 3 (jt d hd)))
    have cc : (z j).natAbs ≤ cost U z t r :=
      Finset.single_le_sum (f := fun j => (z j).natAbs) (fun _ _ => Nat.zero_le _)
        (show j ∈ pool U t r from mem_filter.mpr ⟨ju,rj,jtr⟩)
    refine ⟨(j : ℤ) * z j, dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr dj') _,
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr rj) _, hz j ju, ?_, ?_⟩
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc
        _ ≤ 2*(3*t*r*cost U z t r) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul jtr cc)
        _ = 6*t*cost U z t r*r := by ring
        _ < p*r := Nat.mul_lt_mul_of_pos_right hr.1 pr.pos
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul jl cc
  obtain ⟨x, _, rx, xh, xs, xu⟩ := get 1 one
  refine ⟨x, ?_, rx, xh, ?_⟩
  · rw [Int.natCast_dvd, dj]
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨y, dy, ry, yh, ys, _⟩ := get d hd
    have eq := agree cp rx ry (xh.trans yh.symm) xs ys
    exact Int.natCast_dvd.mp (eq.symm ▸ dy)
  · calc
      _ ≤ 2*(3*1*T*cost U z t r) := Nat.mul_le_mul_left 2
        (xu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rt)))
      _ = 6*T*cost U z t r := by ring
      _ < p*D := hr.2

private theorem primes_divide {n : ℕ} (pp : ∀ r ∈ R, Nat.Prime r)
    (dv : ∀ r ∈ R, r ∣ n) : (∏ r ∈ R, r) ∣ n := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert r s rs ih =>
    have pp' (i) (hi : i ∈ s) := pp i (mem_insert_of_mem hi)
    have cp : r.Coprime (∏ i ∈ s, i) := by
      apply Nat.Coprime.prod_right
      intro i hi
      exact (Nat.coprime_primes (pp r (mem_insert_self _ _)) (pp' i hi)).mpr
        (by rintro rfl; exact rs hi)
    rw [prod_insert rs]
    exact cp.mul_dvd_of_dvd_of_dvd (dv r (mem_insert_self _ _))
      (ih pp' (fun i hi => dv i (mem_insert_of_mem hi)))

theorem packing (pp : p.Prime) (pt : T < p) (pd : p.Coprime D) (pos : 0 < D)
    (dj : D = J.lcm id) (one : 1 ∈ J) (jt : ∀ d ∈ J, d ≤ t)
    (prime : ∀ r ∈ R, Nat.Prime r ∧ 3*t < r ∧ r ≤ T)
    (hu : ∀ j ∈ U, 0 < j)
    (choose : ∀ r ∈ R, ∀ d ∈ J, ∃ j ∈ U, r ∣ j ∧ d ∣ j ∧ j ≤ 3*d*r)
    (hh : ¬(p : ℤ) ∣ h)
    (hz : ∀ j ∈ U, (j : ℤ) * z j ≡ h [ZMOD p])
    (small : (∑ j ∈ U, (z j).natAbs) ≤ p*H) :
    ∃ b : ℕ, b*D ≤ 6*(t*D+T)*H ∧ (∏ r ∈ R, r) ≤ T^b * (p*D) := by
  let G := R.filter (light U z t T p D)
  have sub : G ⊆ R := filter_subset _ _
  have wit (r) (rg : r ∈ G) :
      ∃ x : ℤ, (D : ℤ) ∣ x ∧ (r : ℤ) ∣ x ∧ x ≡ h [ZMOD p] ∧ 2*x.natAbs < p*D := by
    obtain ⟨rr,rl⟩ := mem_filter.mp rg
    obtain ⟨pr,_,rt⟩ := prime r rr
    have cp := (Nat.coprime_primes pp pr).mpr (show p ≠ r from (rt.trans_lt pt).ne')
    exact witness pr cp rt dj one jt (choose r rr) hz rl
  have good : (∏ r ∈ G, r) ≤ p*D := by
    by_cases e : G.Nonempty
    · obtain ⟨r,rg⟩ := e
      obtain ⟨x,dx,_,xh,xs⟩ := wit r rg
      have dv (i) (ig : i ∈ G) : i ∣ x.natAbs := by
        obtain ⟨y,dy,iy,yh,ys⟩ := wit i ig
        have eq := agree pd dx dy (xh.trans yh.symm) xs ys
        exact Int.natCast_dvd.mp (eq.symm ▸ iy)
      have ne : x ≠ 0 := by
        intro zero
        apply hh
        simpa [zero] using xh.dvd
      have le := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ne))
        (primes_divide (fun i ig => (prime i (sub ig)).1) dv)
      omega
    · rw [not_nonempty_iff_eq_empty.mp e, prod_empty]
      exact Nat.mul_pos pp.pos pos
  refine ⟨(R \ G).card, ?_, ?_⟩
  · have cst (r) (hr : r ∈ R \ G) : D*p ≤ 6*(t*D+T)*cost U z t r := by
      obtain ⟨rr,ng⟩ := mem_sdiff.mp hr
      have bad : ¬ light U z t T p D r := fun l => ng (mem_filter.mpr ⟨rr,l⟩)
      unfold light at bad
      by_cases a : 6*t*cost U z t r < p
      · have := not_lt.mp (fun b => bad ⟨a,b⟩)
        nlinarith [Nat.zero_le (6*t*D*cost U z t r)]
      · have := Nat.mul_le_mul_left D (not_lt.mp a)
        nlinarith [Nat.zero_le (6*T*cost U z t r)]
    have bound : (∑ r ∈ R \ G, cost U z t r) ≤ p*H :=
      (Finset.sum_le_sum_of_subset sdiff_subset).trans
        ((total hu (fun i hi => ⟨(prime i hi).1, (prime i hi).2.1⟩)).trans small)
    apply Nat.le_of_mul_le_mul_right _ pp.pos
    calc
      _ = ∑ _ ∈ R \ G, D*p := by rw [sum_const, smul_eq_mul, mul_assoc]
      _ ≤ ∑ r ∈ R \ G, 6*(t*D+T)*cost U z t r := Finset.sum_le_sum cst
      _ ≤ 6*(t*D+T)*(p*H) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ bound
      _ = _ := by ring
  · rw [← prod_sdiff sub]
    exact Nat.mul_le_mul (prod_le_pow_card _ _ T (fun i hi =>
      (prime i (mem_sdiff.mp hi).1).2.2)) good

end Gap287.G22.Concentration
#print axioms Gap287.G22.Concentration.packing
