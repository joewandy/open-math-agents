import G41ActualSquares
import G41EndpointPrimes

/-! Restrict the von Mangoldt factor on the first coordinate to primes
before applying the switch on the second. Higher powers use injectivity
of the first coordinate and the full elementary prime-power bound. -/
noncomputable section
namespace Gap287.G41.Switched
open Finset Real Setup Length
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)
set_option maxHeartbeats 3400000

/-- Same square and normalization as Test.base, with the exact log
weight divided by V retained at the primes. -/
def primeBase (a : Main.Data) (E : Finset ℕ) (i n : ℕ) : ℝ :=
  a.test.w * (a.unmarked E n)^2 * a.primeWeight i n

theorem primeRestriction (a : Main.Data) (E : Finset ℕ) (i n : ℕ) :
    primeBase a E i n =
      if (a.test.T i n).Prime then Test.base a.test a.v (a.unmarked E) i n else 0 := by
  rw [primeBase,Main.Data.primeWeight,Test.base]
  change _ * (if (a.test.T i n).Prime then log (a.test.T i n:ℝ)/a.v else 0) = _
  split
  · rename_i p
    rw [vonMangoldt_apply_prime p]
  · rw [mul_zero]

private def delta (n : ℕ) := vonMangoldt n - Marked.theta n

private lemma deltaPos (n : ℕ) : 0 ≤ delta n := by
  unfold delta Marked.theta
  split
  · rename_i p
    simp only [vonMangoldt_apply_prime p,sub_self,le_refl]
  · rw [sub_zero]
    exact vonMangoldt_nonneg

private lemma difference (a : Main.Data) (E : Finset ℕ) (i n : ℕ) :
    Test.base a.test a.v (a.unmarked E) i n - primeBase a E i n =
      a.test.w * (a.unmarked E n)^2 * (delta (a.test.T i n) / a.v) := by
  have h : a.primeWeight i n = Marked.theta (a.test.T i n) / a.v := by
    rw [Main.Data.primeWeight,Marked.theta]
    change (if (a.test.T i n).Prime then log (a.test.T i n:ℝ)/a.v else 0) = _
    split
    · rfl
    · rw [zero_div]
  rw [primeBase,h,Test.base,← mul_sub,← sub_div,delta]

private lemma sumDelta {S : Finset ℕ} {T : ℕ → ℕ} {r : ℝ} (hr : 1 ≤ r)
    (inj : Set.InjOn T (S : Set ℕ)) (cut : ∀ n ∈ S, 0 < T n ∧ (T n:ℝ) ≤ r) :
    (∑ n ∈ S, delta (T n)) ≤ 2*√r*log r := by
  have sub : S.image T ⊆ Marked.classSet 1 0 r := by
    intro y hy
    obtain ⟨n,m,rfl⟩ := mem_image.mp hy
    exact (Marked.memClass (zero_le_one.trans hr)).mpr
      ⟨cut n m,Nat.modEq_zero_iff_dvd.mpr (one_dvd _)⟩
  have e : (∑ n ∈ S, delta (T n)) = ∑ m ∈ S.image T, delta m := by rw [sum_image inj]
  rw [e]
  apply (sum_le_sum_of_subset_of_nonneg sub (fun m _ _ => deltaPos m)).trans
  unfold delta
  rw [sum_sub_distrib]
  exact (le_abs_self _).trans (Endpoint.powers hr 1 0)

variable {b : Forms} {v M i j : ℕ}
variable (s : Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

/-- This bound permits signs in the tested multiplier, including the
original signed subset score. -/
theorem higherPowers (hi : i ∈ range b.k) (E : Finset ℕ) (f : ℕ → ℝ)
    (cap : ∀ n ∈ b.sample M, |f n| ≤ (2:ℝ)^17) :
    let a := Progression.data M s
    |(∑ n ∈ a.test.nodes, Test.base a.test a.v (a.unmarked E) i n * f n) -
      ∑ n ∈ a.test.nodes, primeBase a E i n * f n| ≤ 0.000000005*a.d^2 := by
  let a := Progression.data M s
  let r := x b M i 2.999
  have vp := logPower b big
  have ap : 0 < a.v := vp
  obtain ⟨lp,_,_⟩ := endRange big hi (c := 2.997) (by norm_num) (by norm_num)
  obtain ⟨rp,rl,ru⟩ := endRange big hi (c := 2.999) (by norm_num) (by norm_num)
  have one : 1 ≤ r := (log_nonneg_iff rp).mp (vp.le.trans rl)
  have cut (n : ℕ) (hn : n ∈ b.sample M) : 0 < b.T i n ∧ (b.T i n:ℝ) ≤ r := by
    obtain ⟨l,u⟩ := actualInterval hi hn
    exact ⟨Nat.cast_pos.mp (lp.trans l),u⟩
  have sum := sumDelta one (increasing b hi).injective.injOn cut
  have root : √r ≤ exp (0.95*V b M) := by
    rw [← log_le_iff_le_exp (sqrt_pos_of_pos rp),log_sqrt rp.le]
    linarith only [vp,ru]
  have ratio : log r / V b M ≤ 2 := by
    rw [div_le_iff₀ vp]
    unfold r
    linarith only [vp,ru]
  let C := exp (-0.971*V b M) * (2:ℝ)^17 / V b M
  have cp : 0 ≤ C := by unfold C; positivity
  apply le_trans (b := C * (∑ n ∈ b.sample M, delta (b.T i n)))
  · rw [← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro n hn
    rw [← sub_mul,difference,abs_mul,abs_of_nonneg
      (mul_nonneg (mul_nonneg a.test.wp (sq_nonneg _)) (div_nonneg (deltaPos _) ap.le))]
    have d : 0 ≤ delta (b.T i n) / V b M := div_nonneg (deltaPos _) vp.le
    apply (mul_le_mul (mul_le_mul_of_nonneg_right (normalizedPointwise s big E n) d)
      (cap n hn) (abs_nonneg _) (mul_nonneg (exp_pos _).le d)).trans
    change exp (-0.971*V b M) * (delta (b.T i n) / V b M) * 2^17 ≤ C * delta (b.T i n)
    exact le_of_eq (by unfold C; ring)
  apply (mul_le_mul_of_nonneg_left sum cp).trans
  apply le_trans _ (payTail s big root)
  calc
    C * (2*√r*log r) =
        2^18 * exp (-0.971*V b M) * √r * (log r/V b M) := by unfold C; ring
    _ ≤ 2^18 * exp (-0.971*V b M) * √r * 2 :=
      mul_le_mul_of_nonneg_left ratio (by positivity)
    _ = _ := by ring

omit big in
private lemma reverseNonneg (u : ℝ) (m : ℕ) : 0 ≤ Test.reverse u m := by
  have h : (0:ℤ) ≤ Cells.correction (Test.profile u m) := le_max_left _ _
  exact div_nonneg (mul_nonneg (Test.roughPos _ _) (by exact_mod_cast h)) (by norm_num)

omit big in
theorem directCap {u : ℝ} {n : ℕ} (up : 0 < u) (lo : u ≤ log (n:ℝ))
    (hi : log (n:ℝ) ≤ (1+0.0000000001)*u) :
    |Test.direct u n| ≤ (2:ℝ)^17 := by
  by_cases ok : passes u n
  · have a := absoluteScore (Test.profile u n)
    have h : (2:ℤ)^(Test.profile u n).length ≤ 2^17 :=
      pow_le_pow_right₀ (by norm_num) (atMost up lo hi ok)
    have b := a.trans (mul_le_mul_of_nonneg_left h (by norm_num))
    unfold passes at ok
    rw [Test.direct,Test.rough,if_pos ok,one_mul,abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 100000000),div_le_iff₀ (by norm_num),
      mul_comm _ (100000000:ℝ)]
    exact_mod_cast b
  · unfold passes at ok
    rw [Test.direct,Test.rough,if_neg ok,zero_mul,zero_div,abs_zero]
    positivity

theorem actualDirectPowers (hi : i ∈ range b.k) (hj : j ∈ range b.k) :
    let a := Progression.data M s
    |Test.upper a.test a.v (a.unmarked {i,j}) i j Test.direct -
      ∑ n ∈ a.test.nodes, primeBase a {i,j} i n * Test.direct a.v (a.test.T j n)| ≤
      0.000000005*a.d^2 := by
  apply higherPowers s big hi {i,j} (fun n => Test.direct (V b M) (b.T j n))
  intro n hn
  obtain ⟨lo,up⟩ := sampleRange big hj hn
  exact directCap (logPower b big) lo up

theorem actualPrimePowers (hi : i ∈ range b.k) (hj : j ∈ range b.k) :
    let a := Progression.data M s
    |Test.upper a.test a.v (a.unmarked {i,j}) i j Test.reverse -
      ∑ n ∈ a.test.nodes, primeBase a {i,j} i n * Test.reverse a.v (a.test.T j n)| ≤
      0.000000005*a.d^2 := by
  apply higherPowers s big hi {i,j} (fun n => Test.reverse (V b M) (b.T j n))
  intro n hn
  obtain ⟨lo,up⟩ := sampleRange big hj hn
  rw [abs_of_nonneg (reverseNonneg _ _)]
  exact crudePrice (logPower b big) lo up

/-- Higher powers at i and repeated large prime factors at j together
cost at most the same 10^-8 times squared rate. -/
theorem actualPrimeSwitch (hi : i ∈ range b.k) (hj : j ∈ range b.k) :
    let a := Progression.data M s
    Test.upper a.test a.v (a.unmarked {i,j}) i j Test.reverse ≤
      products a.test.nodes (primeBase a {i,j} i) (a.test.T j)
        a.v (x b M j 2.997) (x b M j 2.999) + 0.00000001*a.d^2 := by
  let a := Progression.data M s
  let W := primeBase a {i,j} i
  have vp := logPower b big
  have nn (n : ℕ) (_ : n ∈ b.sample M) : 0 ≤ W n := by
    rw [show W n = primeBase a {i,j} i n by rfl,primeRestriction]
    split
    · exact mul_nonneg (mul_nonneg a.test.wp (sq_nonneg _))
        (div_nonneg vonMangoldt_nonneg vp.le)
    · exact le_rfl
  have cap (n : ℕ) (hn : n ∈ b.sample M) : W n ≤ 2*exp (-0.971 * V b M) := by
    rw [show W n = primeBase a {i,j} i n by rfl,primeRestriction]
    split
    · exact basePointwise s big hi _ hn
    · positivity
  obtain ⟨lp,lo,_⟩ := endRange big hj (c := 2.997) (by norm_num) (by norm_num)
  obtain ⟨_,_,top⟩ := endRange big hj (c := 2.999) (by norm_num) (by norm_num)
  have switched := distribution vp lp lo top (fun _ hn => actualInterval hj hn) nn
  have bound := switched.trans (add_le_add le_rfl (smallWeightSquares s big hj W cap))
  have power := le_of_abs_le (actualPrimePowers s big hi hj)
  apply (sub_le_iff_le_add'.mp power).trans
  apply (add_le_add bound le_rfl).trans
  rw [add_assoc,← add_mul]
  exact le_of_eq (by norm_num; rfl)

#print axioms primeRestriction
#print axioms higherPowers
#print axioms directCap
#print axioms actualDirectPowers
#print axioms actualPrimePowers
#print axioms actualPrimeSwitch
end Gap287.G41.Switched
