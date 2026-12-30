import G28Rows
import G27OneStep

/-! Correct lower digits near the right endpoint. The new terms are at least
half the maximum. This gives a full grid seed, before the paper mass repair. -/
namespace Gap287.G28
open Finset G27

variable {p i j e K M : ℕ}

private theorem noPowerSub {x y : ℚ} (hp : p.Prime)
    (hx : ¬ p^i ∣ x.den) (hy : ¬ p^i ∣ y.den) :
    ¬p^i ∣ (x-y).den := by
  intro h
  have l := h.trans (Rat.sub_den_dvd_lcm x y)
  rw [hp.pow_dvd_iff_le_factorization x.den_ne_zero] at hx
  rw [hp.pow_dvd_iff_le_factorization y.den_ne_zero] at hy
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero x.den_ne_zero y.den_ne_zero),
    Nat.factorization_lcm x.den_ne_zero y.den_ne_zero] at l
  exact (not_le_of_gt (sup_lt_iff.mpr ⟨not_le.mp hx,not_le.mp hy⟩)) l

private theorem shiftDigit {r : ℚ} {h : ℕ} (hp : p.Prime)
    (hi : 0 < i) (hh : 0 < h) (hlt : h < p) (a : ℕ)
    (clear : ¬ p^i ∣ (r + 1 / (↑(h*p^i) : ℚ)).den) :
    ¬p^i ∣ (r + 1 / (↑((h+p*a)*p^i) : ℚ)).den := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have nz := hp.pos
  have u : ¬ p ∣ h := Nat.not_dvd_of_pos_of_lt hh hlt
  have v : ¬ p ∣ h+p*a := fun h' => u ((Nat.dvd_add_iff_left (Nat.dvd_mul_right p a)).mpr h')
  let d := p^k * (h*(h+p*a))
  have safe : ¬p^(k+1) ∣ d := by
    unfold d
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos nz k)]
    exact fun H => (hp.dvd_mul.mp H).elim u v
  have dvd : ((a : ℚ)/d).den ∣ d := by
    have H := Rat.den_dvd (a : ℤ) d
    rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast,Int.natCast_dvd_natCast] at H
    exact H
  have eq : r + 1 / (↑((h+p*a)*p^(k+1)) : ℚ) =
      (r + 1 / (↑(h*p^(k+1)) : ℚ)) - (a:ℚ)/d := by
    unfold d
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [eq]
  exact noPowerSub hp clear fun hd => safe (hd.trans dvd)

private theorem highStep {r : ℚ} (hp : p.Prime) (hi : 0 < i)
    (ie : i < e) (two : 2 ≤ K) (den : ¬p^(i+1) ∣ r.den) :
    ∃ C : Finset ℕ, (∀ n ∈ C, K*p^e ≤ 2*n ∧ n < K*p^e ∧ p^i ∣ n ∧ ¬p^(i+1) ∣ n) ∧
       ¬p^i ∣ (r + rs C).den := by
  by_cases hd : p^i ∣ r.den
  · have val : r.den.factorization p = i := by
      rw [hp.pow_dvd_iff_le_factorization r.den_ne_zero] at hd den
      omega
    obtain ⟨h,hh,hlt,hc⟩ := cancelLeadingPower hp ((dvd_pow_self p hi.ne').trans hd)
    rw [val] at hc
    let a := K*p^(e-(i+1))-1
    have pos := hp.pos
    have large : 2 ≤ K*p^(e-(i+1)) :=
      two.trans (Nat.le_mul_of_pos_right K (pow_pos pos _))
    have ha : 1 ≤ a := by unfold a; omega
    have size : K*p^e = (p*a+p)*p^i := by
      rw [show p*a+p = (a+1)*p by ring, show a+1=K*p^(e-(i+1)) by unfold a; omega]
      conv => rhs; rw [Nat.mul_assoc, ← pow_succ', Nat.mul_assoc, Nat.pow_sub_mul_pow _ ie]
    have low : p*a+p ≤ 2*(h+p*a) := by have := Nat.le_mul_of_pos_right p ha; omega
    have nv : ¬p ∣ h+p*a := fun h' => Nat.not_dvd_of_pos_of_lt hh hlt
      ((Nat.dvd_add_iff_left (Nat.dvd_mul_right p a)).mpr h')
    refine ⟨{(h+p*a)*p^i},?_,by simpa [rs] using shiftDigit hp hi hh hlt a hc⟩
    intro n hn
    obtain rfl := mem_singleton.mp hn
    rw [size, ← Nat.mul_assoc 2]
    refine ⟨Nat.mul_le_mul_right _ low,Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos pos _),
      dvd_mul_left _ _,?_⟩
    rw [pow_succ', Nat.mul_dvd_mul_iff_right (pow_pos pos i)]
    exact nv
  exact ⟨∅, by simp, by simpa [rs] using hd⟩

theorem highDigits {i : ℕ} {r : ℚ} (hp : p.Prime) (hi : 0 < i)
    (ie : i ≤ e) (two : 2 ≤ K) (den : ¬p^e ∣ r.den) :
    ∃ C : Finset ℕ, (∀ n ∈ C, K*p^e ≤ 2*n ∧ n < K*p^e ∧ p^i ∣ n ∧ ¬p^e ∣ n) ∧
       ¬p^i ∣ (r + rs C).den := by
  rcases ie.eq_or_lt with eq|lt
  · subst e
    exact ⟨∅,by simp,by simpa [rs] using den⟩
  obtain ⟨A,bndA,hA⟩ := highDigits (i := i+1) hp (show 0 < i+1 by omega) lt two den
  obtain ⟨C,bndC,hC⟩ := highStep hp hi lt two hA
  have sep : Disjoint A C :=
    disjoint_left.mpr fun n hn hn' => (bndC n hn').2.2.2 (bndA n hn).2.2.1
  refine ⟨A ∪ C,?_,?_⟩
  · intro n hn
    rcases mem_union.mp hn with h|h
    · obtain ⟨lo,up,dv,ne⟩ := bndA n h
      exact ⟨lo,up,(pow_dvd_pow p (by omega : i ≤ i+1)).trans dv,ne⟩
    obtain ⟨lo,up,dv,ne⟩ := bndC n h
    exact ⟨lo,up,dv,fun ht => ne ((pow_dvd_pow p lt).trans ht)⟩
  unfold rs
  rw [sum_union sep, ← add_assoc]
  exact hC
termination_by e-i
decreasing_by omega

#print axioms highDigits
end Gap287.G28
