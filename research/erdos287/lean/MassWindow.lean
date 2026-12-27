import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
A gain over the plain harmonic comparison. Charge the missing reciprocals of
all k p with 1 ≤ k ≤ 128, p prime, z < k p ≤ 2.7 z. The coefficient 2.719
uses log(3z+2) ≤ 2500. It is not claimed for arbitrarily large z.
-/
open Real Finset Chebyshev
namespace Gap287
noncomputable section

private def primes (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
private def row (x : ℝ) := primes (2.7*x) \ primes x
private def missing (z k : ℕ) := (row (z / (k:ℝ))).image (fun p => k*p)

private lemma row_spec {p : ℕ} {x : ℝ} (hx : 0 ≤ x) (hp : p ∈ row x) :
    p.Prime ∧ x < p ∧ (p:ℝ) ≤ 2.7*x := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  obtain ⟨ha, hb⟩ := mem_filter.mp h1
  have h3 := (mem_Ioc.mp ha).1
  refine ⟨hb, ?_, ?_⟩
  · by_contra! h
    exact h2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h3,Nat.le_floor h⟩,hb⟩)
  · exact (Nat.cast_le.mpr (mem_Ioc.mp ha).2).trans (Nat.floor_le (by positivity))

private lemma row_lower {x : ℝ} (hx : 10^16 ≤ x) (hlog : log (2.7*x+2) ≤ 2500) :
    0.47*x ≤ 2500 * (row x).card := by
  have hx' : 0 < x := by linarith
  have sub : primes x ⊆ primes (2.7*x) := by
    intro r hr
    obtain ⟨ht,hp⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp ht).1,
      (mem_Ioc.mp ht).2.trans (Nat.floor_mono (by linarith))⟩, hp⟩
  have heq : (∑ p ∈ row x, log p) + theta x = theta (2.7*x) := sum_sdiff sub
  have upper : theta x ≤ 2 * log 2 * x := by
    convert theta_le_log4_mul_x hx'.le using 1
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have lower := theta_ge' (show 1 ≤ 2.7*x by linarith)
  have hroot : √(2.7*x) ≤ x/1000000 := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right hx hx'.le]⟩
  have hlog' : log (2.7*x) ≤ 2500 :=
    (log_le_log (by positivity) (by linarith : 2.7*x ≤ 2.7*x+2)).trans hlog
  have hcost : 2 * √(2.7*x) * log (2.7*x) ≤ 2 * (x/1000000) * 2500 := by
    have : 0 ≤ log (2.7*x) := log_nonneg (by linarith)
    gcongr
  have hsum : ∑ p ∈ row x, log p ≤ 2500 * (row x).card := by
    rw [mul_comm, ← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro p hp
    obtain ⟨pp,_,le⟩ := row_spec hx'.le hp
    exact (log_le_log (by exact_mod_cast pp.pos) le).trans hlog'
  linarith only [heq,upper,lower,hcost,hsum,hx,hlog,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hx'.le]

lemma missing_spec {z k n : ℕ} (hk : k ∈ Icc 1 128) (hn : n ∈ missing z k) :
    z < n ∧ 10*n ≤ 27*z ∧ ∃ p : ℕ, p.Prime ∧ n = k*p := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  obtain ⟨pp,hx,hy⟩ := row_spec (by positivity) hp
  have hu : (10:ℝ)*(k*p) ≤ 27*z := by
    rw [← mul_div_assoc] at hy
    linarith [(le_div_iff₀ hk').mp hy]
  have hl : (z:ℝ) < k*p := by rw [mul_comm]; exact (div_lt_iff₀ hk').mp hx
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu, p, pp, rfl⟩

private def sitesUpTo (z r : ℕ) := (Icc 1 r).biUnion (missing z)


private lemma sites_card {z : ℕ} (hz : 10^20 ≤ z) (hlog : log (3*(z:ℝ)+2) ≤ 2500) :
    (0.47:ℝ) * z * 4.8 ≤ 2500 * (sitesUpTo z 128).card := by
  have hdis : (↑(Icc 1 128 : Finset ℕ) : Set ℕ).PairwiseDisjoint (missing z) := by
    intro k hk j hj hne
    apply disjoint_left.mpr
    intro n hnk hnj
    obtain ⟨hn,_,p,hp,ek⟩ := missing_spec hk hnk
    obtain ⟨_,_,q,hq,ej⟩ := missing_spec hj hnj
    have hk' := (mem_Icc.mp hk).2
    have hj' := (mem_Icc.mp hj).2
    have hpj : j < p := by
      by_contra! h
      have hsmall := Nat.mul_le_mul hk' (h.trans hj')
      omega
    have hd : p ∣ j*q := ej ▸ (show p ∣ n by rw [ek]; exact dvd_mul_left p k)
    have hpq := (hp.dvd_mul.mp hd).resolve_left
      (fun h => hpj.not_ge (Nat.le_of_dvd (mem_Icc.mp hj).1 h))
    have epq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    rw [epq] at ek
    exact hne (Nat.eq_of_mul_eq_mul_right hq.pos (ek.symm.trans ej))
  have hsum : (4.8 : ℝ) ≤ ∑ k ∈ Icc (1:ℕ) 128, (k:ℝ)⁻¹ := by
    have h := log_add_one_le_harmonic 128
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    refine le_trans ?_ h
    have ht := log_le_log (show (0:ℝ)<2^7 by norm_num)
      (by norm_num : (2:ℝ)^7 ≤ 128 + 1)
    rw [log_pow] at ht
    norm_num at ht
    linarith [Real.log_two_gt_d9]
  unfold sitesUpTo
  rw [card_biUnion hdis, Nat.cast_sum, mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left hsum (by positivity)) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
  have hk0 : 0 < (k:ℝ) := by linarith
  have hz' : (10:ℝ)^20 ≤ z := by exact_mod_cast hz
  have hx : (10:ℝ)^16 ≤ (z:ℝ)/k := by
    apply (le_div_iff₀ hk0).mpr
    linarith [show (k:ℝ) ≤ 128 by exact_mod_cast (mem_Icc.mp hk).2]
  have hle : (z:ℝ)/k ≤ z := div_le_self (by positivity) hk'
  have hlog' : log (2.7*((z:ℝ)/k)+2) ≤ 2500 :=
    (log_le_log (by positivity) (by linarith : 2.7*((z:ℝ)/k)+2 ≤ 3*(z:ℝ)+2)).trans hlog
  unfold missing
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (mem_Icc.mp hk).1 h)]
  simpa only [div_eq_mul_inv, mul_assoc] using row_lower hx hlog'


lemma window {z m : ℕ} (hz : 0 < z) (hm : z ≤ m) :
    ∑ n ∈ Ioc z m, 1/(n:ℝ) ≤ log m - log z := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm]
    have ha : (0:ℝ) < m := by exact_mod_cast hz.trans_le hm
    have hb : (0:ℝ) < ↑(m+1:ℕ) := by positivity
    have h := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at h
    have he : 1/(↑(m+1:ℕ):ℝ) + ((m:ℝ)/↑(m+1:ℕ)-1) = 0 := by
      push_cast
      field_simp
      ring
    linarith

private lemma log_window {z w : ℕ} (hz : 0 < z) (hm : z ≤ w) (hu : 1000*w ≤ 2719*z) :
    log w - log z ≤ 1.00029 := by
  have hz' : (0:ℝ) < z := by exact_mod_cast hz
  have hw : (0:ℝ) < w := by exact_mod_cast hz.trans_le hm
  have h := log_le_sub_one_of_pos (div_pos (div_pos hw hz') (exp_pos 1))
  rw [log_div (div_pos hw hz').ne' (exp_pos 1).ne', log_exp, log_div hw.ne' hz'.ne'] at h
  have hb : (w:ℝ)/z ≤ 2.719 := (div_le_iff₀ hz').2 (by
    linarith [show 1000*(w:ℝ) ≤ 2719*z by exact_mod_cast hu])
  have hl : (w:ℝ)/z/exp 1 ≤ 1.00029 :=
    (div_le_iff₀ (exp_pos 1)).mpr (by linarith [exp_one_gt_d9])
  linarith

private lemma in_sites {z n : ℕ} (r : ℕ) (h : n ∈ sitesUpTo z r) :
    ∃ k ∈ Icc (1:ℕ) r, n ∈ missing z k := by
  unfold sitesUpTo at h
  exact mem_biUnion.mp h

attribute [local irreducible] sitesUpTo

/-- Compared with log(2.719), even a weak lower bound for the missing mass suffices. -/
theorem insufficient {s : Finset ℕ} {z : ℕ}
    (hz : 10^20 ≤ z) (hlog : log (3*(z:ℝ)+2) ≤ 2500)
    (hs : ∀ n ∈ s, z < n ∧ 1000*n ≤ 2719*z)
    (hex : ∀ k ∈ Icc (1:ℕ) 128, ∀ p : ℕ, p.Prime → z < k*p → k*p ∉ s) :
    ∑ n ∈ s, 1/(n:ℝ) < 1 := by
  let w := 2719*z/1000
  have hz0 : 0 < z := by omega
  have hz' : (0:ℝ) < z := by exact_mod_cast hz0
  have hm : z ≤ w := by dsimp [w]; omega
  have hu : 1000*w ≤ 2719*z := by dsimp [w]; omega
  have hdis : Disjoint s (sitesUpTo z 128) := by
    refine disjoint_left.mpr fun n hn hn' => ?_
    obtain ⟨k,hk,h⟩ := in_sites (z := z) (n := n) 128 hn'
    obtain ⟨hlo,_,p,hp,rfl⟩ := missing_spec hk h
    exact hex k hk p hp hlo hn
  have hsub : s ∪ sitesUpTo z 128 ⊆ Ioc z w := by
    intro n hn
    refine mem_Ioc.mpr ?_
    dsimp [w]
    rcases mem_union.mp hn with h|h
    · have := hs n h
      omega
    · obtain ⟨k,hk,h⟩ := in_sites (z := z) (n := n) 128 h
      obtain ⟨hl,hu',_⟩ := missing_spec hk h
      omega
  let f := fun n : ℕ => 1/(n:ℝ)
  have upper : ∑ n ∈ s, f n + ∑ n ∈ sitesUpTo z 128, f n ≤ 1.00029 := by
    rw [← sum_union hdis]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by dsimp [f]; positivity)).trans ?_
    exact (window hz0 hm).trans (log_window hz0 hm hu)
  have lower : (0.0003:ℝ) ≤ ∑ n ∈ sitesUpTo z 128, f n := by
    refine le_trans ?_ (card_nsmul_le_sum _ _ (1/(3*(z:ℝ))) ?_)
    · rw [nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith [sites_card hz hlog]
    · intro n hn
      obtain ⟨k,hk,h⟩ := in_sites (z := z) (n := n) 128 hn
      obtain ⟨hl,hu',_⟩ := missing_spec hk h
      apply one_div_le_one_div_of_le
      · exact_mod_cast hz0.trans hl
      · exact_mod_cast (show n ≤ 3*z by omega)
  change ∑ n ∈ s, f n < 1
  linarith

#print axioms insufficient
end
end Gap287
