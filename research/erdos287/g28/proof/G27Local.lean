import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Gap287.G27

open Finset

private theorem unitDenDvd (a b : ℕ) : ((a : ℚ) / b).den ∣ b := by
  have hd := Rat.den_dvd (a : ℤ) b
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, Int.natCast_dvd_natCast] at hd
  exact hd

private theorem powerAvoidLcm {p i a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : ¬p ^ i ∣ a) (hb' : ¬p ^ i ∣ b) : ¬p ^ i ∣ Nat.lcm a b := by
  rw [hp.pow_dvd_iff_le_factorization ha] at ha'
  rw [hp.pow_dvd_iff_le_factorization hb] at hb'
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb), Nat.factorization_lcm ha hb]
  exact not_le.mpr (sup_lt_iff.mpr ⟨not_le.mp ha', not_le.mp hb'⟩)

private theorem offRowDen {p i : ℕ} (hp : p.Prime) (hi : 0 < i)
    {G : Finset ℕ} (hG : ∀ n ∈ G, ¬p ^ i ∣ n) :
    ¬p ^ i ∣ (∑ n ∈ G, 1 / (n : ℚ)).den := by
  induction G using Finset.induction_on with
  | empty =>
    rw [sum_empty, Rat.den_zero]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (one_lt_pow₀ hp.one_lt hi.ne')
  | @insert n G hn ih =>
    have ho := ih fun m hm => hG m (mem_insert_of_mem hm)
    have hn' : ¬p ^ i ∣ (1 / (n : ℚ)).den := by
      have hd : (1 / (n : ℚ)).den ∣ n := by simpa using unitDenDvd 1 n
      exact fun h => hG n (mem_insert_self n G) (dvd_trans h hd)
    rw [sum_insert hn]
    exact fun h => powerAvoidLcm hp (Rat.den_ne_zero _) (Rat.den_ne_zero _) hn' ho
      (dvd_trans h (Rat.add_den_dvd_lcm _ _))

/-- At every power of a prime, including powers below the top one,
all terms outside the filtered row can be discarded when testing whether
that power divides the reduced denominator. -/
theorem powerRowLocal {p i : ℕ} (hp : p.Prime) (F : Finset ℕ) :
    (¬p ^ i ∣ (∑ n ∈ F, 1 / (n : ℚ)).den) ↔
      (¬p ^ i ∣ (∑ n ∈ F.filter (fun n => p ^ i ∣ n), 1 / (n : ℚ)).den) := by
  by_cases hi : i = 0
  · simp [hi]
  let A := ∑ n ∈ F.filter (fun n => p ^ i ∣ n), 1 / (n : ℚ)
  let B := ∑ n ∈ F.filter (fun n => ¬p ^ i ∣ n), 1 / (n : ℚ)
  have hb : ¬p ^ i ∣ B.den :=
    offRowDen hp (Nat.pos_of_ne_zero hi) fun _ hn => (mem_filter.mp hn).2
  rw [← sum_filter_add_sum_filter_not F (fun n => p ^ i ∣ n)]
  change (¬p ^ i ∣ (A + B).den) ↔ (¬p ^ i ∣ A.den)
  constructor
  · intro h
    have hd := Rat.sub_den_dvd_lcm (A + B) B
    rw [add_sub_cancel_right] at hd
    exact fun h' => powerAvoidLcm hp (Rat.den_ne_zero _) (Rat.den_ne_zero _) h hb
      (dvd_trans h' hd)
  · intro h
    exact fun h' => powerAvoidLcm hp (Rat.den_ne_zero _) (Rat.den_ne_zero _) h hb
      (dvd_trans h' (Rat.add_den_dvd_lcm A B))

/-- Clearing by `p^i * D` removes the full prime power from the reduced
denominator precisely when the numerator supplies at least one factor `p`. -/
private theorem clearedPower {p i D : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hD : 0 < D) (hfree : ¬p ∣ D) (s : ℕ) :
    (¬p ^ i ∣ ((s : ℚ) / ↑(p ^ i * D)).den) ↔ p ∣ s := by
  have hp0 := hp.pos
  constructor
  · intro hden
    by_contra hs
    let r : ℚ := s / ↑(p ^ i * D)
    have he : (s : ℤ) * r.den = r.num * ↑(p ^ i * D) := by
      have hf : (s : ℚ) / ↑(p ^ i * D) = r.num / (r.den : ℚ) := (Rat.num_div_den r).symm
      have hrd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
      have hcross := (div_eq_div_iff (by positivity) hrd).mp hf
      exact_mod_cast hcross
    apply hden
    apply ((hp.coprime_iff_not_dvd.mpr hs).pow_left i).dvd_of_dvd_mul_left
    change p ^ i ∣ s * r.den
    rw [← Int.natCast_dvd_natCast, Int.natCast_mul, he]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_right _ _)) _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rintro ⟨t, rfl⟩
    have he : ((p * t : ℕ) : ℚ) / ↑(p ^ (k + 1) * D) = (t : ℚ) / ↑(p ^ k * D) := by
      rw [pow_succ', Nat.mul_assoc, Nat.cast_mul, Nat.cast_mul]
      exact mul_div_mul_left _ _ (by positivity)
    rw [he]
    intro hd
    have h := dvd_trans hd (unitDenDvd t (p ^ k * D))
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp0 k)] at h
    exact hfree h

/-- The exact top-power row test. A positive common multiple `D` of the
cofactors, with `p ∤ D`, already ensures that each selected multiple of
`p^i` is positive and has no additional factor of `p`. Consequently no
separate ambient interval hypothesis is required. -/
theorem topLocal {p i D : ℕ} {F : Finset ℕ} (hp : p.Prime) (hi : 0 < i)
    (hD : 0 < D) (hfree : ¬p ∣ D) (hdiv : ∀ n ∈ F, p ^ i ∣ n → n / p ^ i ∣ D) :
    (¬p ^ i ∣ (∑ n ∈ F, 1 / (n : ℚ)).den) ↔
      p ∣ ∑ n ∈ F.filter (fun n => p ^ i ∣ n), D / (n / p ^ i) := by
  have hq := pow_pos hp.pos i
  let G := F.filter (fun n => p ^ i ∣ n)
  have hclear : (∑ n ∈ G, 1 / (n : ℚ)) =
      (↑(∑ n ∈ G, D / (n / p ^ i)) : ℚ) / ↑(p ^ i * D) := by
    rw [eq_div_iff (by positivity), sum_mul, Nat.cast_sum]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hnF, hqn⟩ := mem_filter.mp hn
    have hd := hdiv n hnF hqn
    have hnpos : 0 < n :=
      (Nat.mul_div_cancel' hqn) ▸ Nat.mul_pos hq (Nat.pos_of_dvd_of_pos hd hD)
    have he : p ^ i * D = n * (D / (n / p ^ i)) := by
      calc
        _ = p ^ i * (n / p ^ i * (D / (n / p ^ i))) := by rw [Nat.mul_div_cancel' hd]
        _ = _ := by rw [← Nat.mul_assoc, Nat.mul_div_cancel' hqn]
    rw [he, Nat.cast_mul, one_div, inv_mul_cancel_left₀ (by positivity)]
  rw [powerRowLocal hp F, hclear]
  exact clearedPower hp hi hD hfree _

#print axioms powerRowLocal
#print axioms topLocal

end Gap287.G27
