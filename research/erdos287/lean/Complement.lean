import RenewOmit

/-!
A certificate for excluding a nonempty selection on a prime-power row.
The clearers D and E need not be least. The crucial sum is over all
cofactors, including those missing from the actual interval.
-/
namespace Gap287.G24
open Finset G23.RenewRow

variable {K D E P i j a p u v C g z M : ℕ}

/-- Any common divisor of two different cofactors is at most half the cap. -/
theorem half {d : ℕ} (lo : i ∈ Icc 1 K) (hi : j ∈ Icc 1 K) (ne : i ≠ j)
    (di : d ∣ i) (dj : d ∣ j) : d ≤ K/2 := by
  obtain ⟨ip, iu⟩ := mem_Icc.mp lo
  obtain ⟨jp, ju⟩ := mem_Icc.mp hi
  rcases ne.lt_or_gt with lt | gt
  · have := Nat.le_of_dvd ip di
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub dj di)
    omega
  · have := Nat.le_of_dvd jp dj
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) (Nat.dvd_sub di dj)
    omega

/-- The two weights have product divisible by D/E. -/
theorem cross (cap : Cap K D) (mid : Cap (K/2) E) (eq : D = P*E)
    (lo : i ∈ Icc 1 K) (hi : j ∈ Icc 1 K) (ne : i ≠ j) :
    P ∣ (D/i)*(D/j) := by
  have ip := (mem_Icc.mp lo).1
  have jp := (mem_Icc.mp hi).1
  have di := cap.clears _ ip (mem_Icc.mp lo).2
  have dj := cap.clears _ jp (mem_Icc.mp hi).2
  have gd : Nat.gcd i j ∣ E :=
    mid.clears _ (Nat.gcd_pos_of_pos_left _ ip)
      (half lo hi ne (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
  have dv : i*j ∣ E*D := by
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_dvd_mul gd (Nat.lcm_dvd di dj)
  apply (Nat.mul_dvd_mul_iff_left (Nat.mul_pos ip jp)).mp
  rw [mul_mul_mul_comm i j, Nat.mul_div_cancel' di, Nat.mul_div_cancel' dj,
      mul_comm (i*j), ← (show P*(E*D) = D*D by rw [← mul_assoc, ← eq])]
  exact Nat.mul_dvd_mul_left P dv

/-- Pair every selected cofactor with every missing cofactor. -/
theorem split_product {J : Finset ℕ} (cap : Cap K D) (mid : Cap (K/2) E)
    (eq : D = P*E) (sub : J ⊆ Icc 1 K) :
    P ∣ (∑ i ∈ J, D/i) * (∑ j ∈ Icc 1 K \ J, D/j) := by
  rw [sum_mul]
  refine Finset.dvd_sum fun i hi => ?_
  rw [mul_sum]
  refine Finset.dvd_sum fun j hj => ?_
  obtain ⟨hj, out⟩ := mem_sdiff.mp hj
  exact cross cap mid eq (sub hi) hj (fun e => out (e ▸ hi))

/-- The modular calculation uses no squarefreeness or factorisation assumption. -/
theorem eliminate {R : ℕ} (cop : Nat.Coprime P p) (eq : C = p*a+R)
    (product : P ∣ p*a*R) (res : P ∣ u*C+v*p) :
    P ∣ a*(a*u+v) := by
  rw [mul_assoc] at product
  have d := cop.dvd_of_dvd_mul_left product
  have h := dvd_mul_of_dvd_right res a
  rw [show a*(u*C+v*p) = a*R*u + p*(a*(a*u+v)) by rw [eq]; ring] at h
  exact cop.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left d u)).mpr h)

/-- Computable version of the sum over the entire cofactor interval. -/
def whole (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (whole D k) (Nat.div D (k+1))

theorem whole_sum : whole D K = ∑ j ∈ Icc 1 K, D/j := by
  induction K with
  | zero => simp [whole]
  | succ k ih =>
    change whole D k + D/(k+1) = _
    rw [ih, sum_Icc_succ_top (by omega : 1 ≤ k+1)]

/-- Certificate applicable to every selection including the empty one. -/
theorem only_zero {J : Finset ℕ} (cap : Cap K D) (mid : Cap (K/2) E)
    (eq : D = P*E) (sum : whole D K = C) (cop : Nat.Coprime P p)
    (hp : 0 < p) (vp : 0 < v) (res : P ∣ u*C+v*p)
    (size : C/p*(C/p*u+v) < P)
    (sub : J ⊆ Icc 1 K) (legal : p ∣ ∑ j ∈ J, D/j) : (∑ j ∈ J, D/j) = 0 := by
  have h := split_product cap mid eq sub
  have cut : C = (∑ i ∈ J, D/i) + (∑ j ∈ Icc 1 K \ J, D/j) := by
    rw [← sum, whole_sum, add_comm]
    exact (sum_sdiff sub).symm
  obtain ⟨a, ha⟩ := legal
  rw [ha] at h cut ⊢
  have dv := eliminate cop cut h res
  have bound : a ≤ C/p := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; omega)
  by_contra hne
  have ap : 0 < a := Nat.pos_of_ne_zero (fun e => hne (by rw [e, mul_zero]))
  have small : a*(a*u+v) ≤ C/p*(C/p*u+v) :=
    Nat.mul_le_mul bound (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _)
  exact (small.trans_lt size).not_ge (Nat.le_of_dvd (Nat.mul_pos ap (by omega)) dv)

#print axioms half
#print axioms cross
#print axioms split_product
#print axioms eliminate
#print axioms whole_sum
#print axioms only_zero

/-- Apply the certificate to an actual reciprocal identity. The passage to
    cofactors follows G23 RenewRow.omitted_pow, including injectivity. -/
theorem omitted (c : Cap K D) (mid : Cap (K/2) E)
    (eq : D = P*E) (sum : whole D K = C)
    (pp : 0 < P) (small : P < p) (vp : 0 < v) (res : P ∣ u*C+v*p)
    (size : C/p*(C/p*u+v) < P)
    (hp : p.Prime) (hg : 0 < g) (upper : M < (K+1)*p^g) (div : p^g ∣ z) :
    Omitted M z := by
  intro S unit bounds hit
  let d := p^g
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
  let T := ∑ n ∈ A, D / (n / d)
  have dvd : p ∣ T := row_dvd unit (fun n hn => (bounds n hn).1) hp hg
    (fun n hn hd => clear n (mem_filter.mpr ⟨hn,hd⟩))
  have hz : z ∈ A := mem_filter.mpr ⟨hit, div⟩
  have pos : 0 < D / (z/d) :=
    Nat.div_pos (Nat.le_of_dvd c.pos (clear z hz)) (mem_Icc.mp (cof z hz)).1
  have good : 0 < T := pos.trans_le
    (single_le_sum (f := fun n => D / (n/d)) (fun _ _ => Nat.zero_le _) hz)
  let J := A.image (fun n => n/d)
  have sub : J ⊆ Icc 1 K := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
    exact cof n hn
  have same : (∑ j ∈ J, D/j) = T := sum_image inj
  have cop := (hp.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ P from fun h => small.not_ge (Nat.le_of_dvd pp h))).symm
  have zero := only_zero c mid eq sum cop hp.pos vp res size sub (same.symm ▸ dvd)
  exact good.ne' (same.symm.trans zero)

#print axioms omitted
end Gap287.G24
