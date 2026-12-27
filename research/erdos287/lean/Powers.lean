import Progression

/-! Coprimality can be imposed on the bases with period Q. With
period Q² only the powers themselves need to exceed 44m. -/

namespace Gap287.G23.Signs

def LargeBases (M : ℕ → Prop) (m : ℕ) : Prop :=
  ∀ R, M R → ∃ p e : ℕ, p.Prime ∧ 44*m < p ∧ R = p^e

def LargePowers (M : ℕ → Prop) (m : ℕ) : Prop :=
  ∀ R, M R → 44*m < R ∧ ∃ p e : ℕ, p.Prime ∧ R = p^e

variable {N d m t i q z D p e : ℕ} {M : ℕ → Prop}

theorem right_congruence (cong : d*t ≡ 2 [MOD q]) :
    d*i*t+1 ≡ i+(i+1) [MOD q] := by
  rw [show d*i*t = i*(d*t) by ring,show i+(i+1) = i*2+1 by ring]
  exact (cong.mul_left i).add_right 1

theorem left_congruence (cong : d*t ≡ 2 [MOD q]) (pos : 0 < d*(i+1)*t) :
    d*(i+1)*t-1 ≡ i+(i+1) [MOD q] := by
  have eq : d*(i+1)*t ≡ (i+1)*2 [MOD q] := by
    rw [show d*(i+1)*t = (i+1)*(d*t) by ring]
    exact cong.mul_left _
  rw [show i+(i+1) = (i+1)*2-1 by omega]
  exact eq.sub_right pos (by omega)

/-- If z ≡ D mod Dp, then z/D ≡ 1 mod p. This excludes all
p-powers exceeding D, including larger powers of primes dividing D. -/
theorem exclude_base (hp : p.Prime) (pos : 0 < D) (big : D < p^e)
    (cong : z ≡ D [MOD D*p]) : ¬p^e ∣ z := by
  have dq : D ∣ z := (cong.dvd_iff (Nat.dvd_mul_right D p)).mpr dvd_rfl
  have reduced : z/D ≡ 1 [MOD p] := by
    apply Nat.ModEq.mul_left_cancel' pos.ne'
    rw [Nat.mul_div_cancel' dq,Nat.mul_one]
    exact cong
  have cop := hp.coprime_iff_not_dvd.mpr
    (fun dv => hp.not_dvd_one ((reduced.dvd_iff dvd_rfl).mp dv))
  intro hit
  have dv : p^e ∣ D := (cop.pow_left e).dvd_of_dvd_mul_right (by
    rw [Nat.mul_div_cancel' dq]; exact hit)
  exact (not_le.mpr big) (Nat.le_of_dvd pos dv)

theorem LargeBases.coprime (h : LargeBases M m) (pos : 0 < D) (limit : D ≤ 44*m) :
    ∀ R, M R → R.Coprime D := by
  intro R hr
  obtain ⟨p,e,hp,big,rfl⟩ := h R hr
  exact Nat.Coprime.of_dvd_right (period_dvd pos limit) (prime_unit hp big e)

theorem LargePowers.coprime (h : LargePowers M m) (pos : 0 < D) (limit : D ≤ 44*m)
    (cong : z ≡ D [MOD period m ^ 2]) :
    ∀ R, M R → R ∣ z → R.Coprime D := by
  intro R hr hit
  obtain ⟨big,p,e,hp,rfl⟩ := h R hr
  have dp := period_dvd pos limit
  by_cases upper : 44*m < p
  · exact Nat.Coprime.of_dvd_right dp (prime_unit hp upper e)
  have pp : p ∣ period m := period_dvd hp.pos (le_of_not_gt upper)
  have dq : D*p ∣ period m ^ 2 := by rw [sq]; exact Nat.mul_dvd_mul dp pp
  exact (exclude_base hp pos (limit.trans_lt big) (cong.of_dvd dq) hit).elim

theorem LargeBases.chain (h : LargeBases M m) (large : 67 ≤ N)
    (w : Window N d m t) (cong : d*t ≡ 2 [MOD period m]) : Chain M N d m t := by
  intro i lo hi plus minus
  have dp : 0 < i+(i+1) := by omega
  have bound : i+(i+1) ≤ 44*m := by omega
  have clear : i+(i+1) ∣ d*i*t+1 :=
    ((right_congruence cong).dvd_iff (period_dvd dp bound)).mpr dvd_rfl
  exact pair_of_cross large (w.high lo (by omega)) (w.high (by omega) hi)
    clear (h.coprime dp bound) plus minus

theorem LargePowers.chain (h : LargePowers M m) (large : 67 ≤ N)
    (w : Window N d m t) (cong : d*t ≡ 2 [MOD period m ^ 2]) : Chain M N d m t := by
  intro i lo hi plus minus
  have dp : 0 < i+(i+1) := by omega
  have bound : i+(i+1) ≤ 44*m := by omega
  have dv : i+(i+1) ∣ period m ^ 2 := (period_dvd dp bound).trans
    (dvd_pow_self _ (by decide))
  have l := w.high lo (by omega : i < 22*m)
  have u := w.high (by omega) hi
  have lc := left_congruence cong (u.positive large)
  have rc := right_congruence (i := i) cong
  have clear := (rc.dvd_iff dv).mpr dvd_rfl
  obtain ⟨R,hr,r⟩ := plus
  obtain ⟨S,hs,s⟩ := minus
  have cr := h.coprime dp bound rc R hr r
  have cs := h.coprime dp bound lc S hs s
  obtain ⟨eq,bot,top,right,left⟩ := transform large l u clear cr cs r s
  rw [eq] at top right
  exact ⟨_,bot,top,⟨S,hs,left⟩,⟨R,hr,right⟩⟩

#print axioms right_congruence
#print axioms left_congruence
#print axioms exclude_base
#print axioms LargeBases.coprime
#print axioms LargePowers.coprime
#print axioms LargeBases.chain
#print axioms LargePowers.chain
end Gap287.G23.Signs
