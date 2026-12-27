import ReserveNumbers

/-! A maximal prime power q below T already satisfies N ≤ q*T.
We need only insert a single 2 for odd p, with no dyadic rescaling. -/

namespace Gap287.G23.Reserve
open Finset

variable {p N T c t M : ℕ} {H A : ℝ}

def parity (p : ℕ) := if p = 2 then 1 else 2

def seed (p T : ℕ) := p^Nat.log p T * parity p

theorem parity_spec (hp : p.Prime) :
    parity p ∣ 2 ∧ p.Coprime (parity p) := by
  unfold parity
  split
  · simp
  · exact ⟨dvd_rfl,(Nat.coprime_primes hp Nat.prime_two).mpr (by assumption)⟩

theorem seed_spec (hp : p ∈ T.primesLE) :
    0 < seed p T ∧ (seed p T:ℝ) ≤ 2*T ∧ Even (seed p T) ∧
      p ∣ p^Nat.log p T := by
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
  have lt : 0 < T := pr.pos.trans_le le
  have ub := Nat.pow_log_le_self p lt.ne'
  have dv : p ∣ p^Nat.log p T :=
    dvd_pow_self p (Nat.ne_of_gt
      (show 1 ≤ Nat.log p T from Nat.le_log_of_pow_le pr.one_lt (by simpa)))
  have qp := pow_pos pr.pos (Nat.log p T)
  unfold seed
  refine ⟨Nat.mul_pos qp (Nat.pos_of_dvd_of_pos (parity_spec pr).1 (by decide)),?_,?_,dv⟩
  · rw [mul_comm (2:ℝ)]
    exact_mod_cast Nat.mul_le_mul ub (Nat.le_of_dvd (by decide) (parity_spec pr).1)
  · rw [even_iff_two_dvd]
    unfold parity
    split
    · subst p
      simpa
    · exact dvd_mul_left _ _

theorem seed_free (hp : p ∈ T.primesLE) (pc : p.Coprime M) (odd : Nat.Coprime 2 M) :
    (seed p T).Coprime M :=
  (pc.pow_left _).mul_left (odd.of_dvd_left (parity_spec (Nat.mem_primesLE.mp hp).2).1)

namespace Numbers
variable (s : Numbers N T H A)
include s

theorem room (hp : p ∈ T.primesLE) : N ≤ p^Nat.log p T * T := by
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
  have bound := Nat.lt_pow_succ_log_self pr.one_lt T
  rw [pow_succ] at bound
  have lower : H^20 ≤ ((p^Nat.log p T:ℕ):ℝ) := by
    have pos := pow_pos pr.pos (Nat.log p T)
    have grow := Nat.le_of_dvd pos (seed_spec hp).2.2.2
    have lt := bound.trans_le (Nat.mul_le_mul_left _ grow)
    by_contra! bad
    have cmp := pow_le_pow_left₀ (Nat.cast_nonneg _) bad.le 2
    rw [← pow_mul] at cmp
    have out := (cmp.trans (pow_le_pow_right₀ s.one (by decide : 20*2 ≤ 980))).trans s.low
    rw [sq] at out
    exact lt.not_ge (by exact_mod_cast out)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,← s.power,show H^1000 = H^20*H^980 by ring]
  exact mul_le_mul lower s.low (pow_nonneg s.hp.le _) (Nat.cast_nonneg _)

theorem smooth (hp : p ∈ T.primesLE) (cc : p.Coprime c) (tc : p.Coprime t)
    (pos : 1 < seed p T * c * t) (high : seed p T * c * t < N) :
    seed p T * c * t ∣ Nat.lcmUpto T := by
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
  let q := p^Nat.log p T
  let y := parity p * c * t
  have eq : seed p T * c * t = q*y := by unfold q y seed; ring
  rw [eq] at pos high ⊢
  have qp : 0 < q := pow_pos pr.pos _
  have yp : 0 < y := Nat.pos_of_mul_pos_left (by omega : 0 < q*y)
  have ub : q ≤ T := Nat.pow_log_le_self p (pr.pos.trans_le le).ne'
  have le' : y ≤ T := Nat.le_of_mul_le_mul_left (high.le.trans (s.room hp)) qp
  have cp : q.Coprime y := (((parity_spec pr).2.mul_right cc).mul_right tc).pow_left _
  exact cp.mul_dvd_of_dvd_of_dvd
    (dvd_lcm (f := id) (mem_Icc.mpr ⟨qp,ub⟩)) (dvd_lcm (f := id) (mem_Icc.mpr ⟨yp,le'⟩))

#print axioms room
#print axioms smooth
end Numbers
#print axioms parity_spec
#print axioms seed_spec
#print axioms seed_free
end Gap287.G23.Reserve
