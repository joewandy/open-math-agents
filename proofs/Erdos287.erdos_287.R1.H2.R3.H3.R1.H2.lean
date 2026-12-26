import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3_H3_R1
import Mathlib

-- Step Erdos287.erdos_287.R1.H2.R3.H3.R1.H2
-- Credit: @joewandy
/-!
# From one-prime counts and divisor tests to a separated pair

We compare 145 sums of prime majorants on label values that can
be quotients of the original forms. Only the error in the common
mixed moment matters after centering. We bound the diagonal second
moment by counting two surviving subsets. For a fixed first subset,
the new factors in the other one give a divisor in a short interval.
We switch to its complement for large divisors. A comparison with
piecewise cubics controls the resulting integral over a single subset.

Everything from the stated inequalities to the two primes is proved
below. The separate analytic problem is to supply those inequalities.
-/
noncomputable section

/- ArcBound -/
-- Credit: @joewandy
/-
Two integer vectors give a simultaneous upper bound on all rotations
of the 39 closest blocks. Their entries were found by factoring the
Fourier transform of the centered interval, then rounded and verified
by direct integer arithmetic. All computations use the Lean kernel.
-/

namespace Gap287.Geometry
open Finset

def Hit (c : ℕ → ℕ) : Prop :=
  ∃ i < 145, ∃ j < 145, 0 < c i ∧ 0 < c j ∧ 39 ≤ j - i ∧ j - i ≤ 106

def separation (i j : ℕ) : ℕ :=
  min (i - j + (j-i)) (145 - (i - j + (j-i)))

def active (c : ℕ → ℕ) : Finset ℕ := (range 145).filter fun i => 0 < c i

def liftArc (m i : ℕ) : ℤ := if i < m + 39 then i else (i:ℤ) - 145

lemma lift_close (m i j : ℕ) (hi : i < 145) (hj : j < 145)
    (hmi : m ≤ i) (hmj : m ≤ j)
    (hbad : ∀ x ∈ ({m,i,j} : Finset ℕ), ∀ y ∈ ({m,i,j} : Finset ℕ),
      ¬(39 ≤ y-x ∧ y-x ≤ 106)) :
    liftArc m i ≤ liftArc m j + 38 ∧
    ((separation i j : ℤ) = liftArc m i - liftArc m j ∨
     (separation i j : ℤ) = liftArc m j - liftArc m i) := by
  have h1 := hbad m (by simp) i (by simp)
  have h2 := hbad m (by simp) j (by simp)
  have h3 := hbad i (by simp) j (by simp)
  have h4 := hbad j (by simp) i (by simp)
  unfold liftArc separation
  split_ifs <;> omega

def counts {L : ℕ} (a : Fin (145*L) → ℕ → ℕ) (n g : ℕ) : ℕ :=
  (univ.filter fun i => (a i n).Prime ∧ i.val / L = g).card

theorem pair {L : ℕ} (a : Fin (145*L) → ℕ → ℕ) (n : ℕ) (h : Hit (counts a n)) :
    ∃ i j : Fin (145 * L), i < j ∧ (a i n).Prime ∧
      (a j n).Prime ∧
      39 ≤ j.val / L - i.val / L ∧ j.val / L - i.val / L ≤ 106 := by
  obtain ⟨g, _, h, _, hg, hh, hlo, hhi⟩ := h
  unfold counts at hg hh
  obtain ⟨i, hi⟩ := card_pos.mp hg
  obtain ⟨j, hj⟩ := card_pos.mp hh
  obtain ⟨_, pi, rfl⟩ := mem_filter.mp hi
  obtain ⟨_, pj, rfl⟩ := mem_filter.mp hj
  refine ⟨i, j, ?_, pi, pj, hlo, hhi⟩
  by_contra! hji
  have := Nat.div_le_div_right (show j.val ≤ i.val from hji) (c := L)
  omega

end Gap287.Geometry


namespace Gap287.Arc

open Finset
abbrev G := Fin 145

private def left : List ℤ :=
  [458946, 291516, 235962, 206371, 187337, 169511, 166236, 159275, 154198, 151137, 152260, 115622, 121333, 121291, 120349, 118871, 113624, 124112, 123100, 122842, 123100, 124112, 113624, 118871, 120349, 121291, 121333, 115622, 152260, 151137, 154198, 159275, 166236, 169511, 187337, 206371, 235962, 291516, 458946, -390631, -219912, -163779, -133955, -115156, -106151, -88891, -80711, -73808, -67469, -60009, -79239, -69582, -65356, -62508, -60805, -63499, -48170, -47730, -46689, -45520, -44177, -52669, -47745, -47125, -47655, -50177, -61740, -5217, -13483, -15524, -15946, -15677, -20245, -13393, -10579, -6402, 1335, 23989, -97438, -71561, -63417, -59262, -57012, -59575, -50201, -49230, -48226, -47015, -44722, -61607, -56099, -55107, -55107, -56099, -61607, -44722, -47015, -48226, -49230, -50201, -59575, -57012, -59262, -63417, -71561, -97438, 23989, 1335, -6402, -10579, -13393, -20245, -15677, -15946, -15524, -13483, -5217, -61740, -50177, -47655, -47125, -47745, -52669, -44177, -45520, -46689, -47730, -48170, -63499, -60805, -62508, -65356, -69582, -79239, -60009, -67469, -73808, -80711, -88891, -106151, -115156, -133955, -163779, -219912, -390631]

private def right : List ℤ :=
  [1191980, 341993, 221214, 165835, 131779, 106198, 87401, 77651, 67200, 57252, 46467, 21011, 33379, 31788, 28250, 23877, 17902, 7875, 12376, 10673, 7774, 3735, -5392, -3386, -4097, -6829, -11045, -18495, -49973, -22942, -20834, -21929, -24843, -31159, -34181, -36463, -42944, -54537, -80035, -249492, -81711, -57622, -47500, -42469, -41326, -41482, -35470, -33579, -33227, -34854, -47636, -34873, -31803, -30946, -31343, -33786, -42771, -32996, -31488, -31568, -32974, -38821, -36163, -35187, -36663, -40338, -49254, -104754, -49449, -41280, -38255, -37519, -39937, -39937, -37519, -38255, -41280, -49449, -104754, -49254, -40338, -36663, -35187, -36163, -38821, -32974, -31568, -31488, -32996, -42771, -33786, -31343, -30946, -31803, -34873, -47636, -34854, -33227, -33579, -35470, -41482, -41326, -42469, -47500, -57622, -81711, -249492, -80035, -54537, -42944, -36463, -34181, -31159, -24843, -21929, -20834, -22942, -49973, -18495, -11045, -6829, -4097, -3386, -5392, 3735, 7774, 10673, 12376, 7875, 17902, 23877, 28250, 31788, 33379, 21011, 46467, 57252, 67200, 77651, 87401, 106198, 131779, 165835, 221214, 341993]

def a (x : G) : ℤ := left.getD x.val 0
def b (x : G) : ℤ := right.getD x.val 0


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem mean : (∑ x : G, b x) = 0 := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem a_sq : (∑ x : G, a x ^ 2) ≤ 2220000000000 := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem b_sq : (∑ x : G, b x ^ 2) ≤ 2220000000000 := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem convolve : ∀ i : G, (if i.val < 39 then 731000000000 else -269000000000) ≤
    ∑ x : G, a x * b (x-i) := by decide +kernel
end Gap287.Arc

namespace Gap287.Arc
open Finset Gap287.Geometry

def A (i : G) : ℝ := (a i : ℝ) / 1000000
def B (i : G) : ℝ := (b i : ℝ) / 1000000

theorem norm_A : ∑ i : G, (A i)^2 ≤ 2.22 := by
  have h : ∑ i : G, (a i : ℝ)^2 ≤ 2220000000000 := by exact_mod_cast a_sq
  simp only [A, div_pow, ← sum_div]
  linarith

theorem norm_B : ∑ i : G, (B i)^2 ≤ 2.22 := by
  have h : ∑ i : G, (b i : ℝ)^2 ≤ 2220000000000 := by exact_mod_cast b_sq
  simp only [B, div_pow, ← sum_div]
  linarith

theorem mean_B : ∑ i : G, B i = 0 := by
  simp only [B, ← sum_div, ← Int.cast_sum, mean, Int.cast_zero, zero_div]

lemma mask (i : G) : (if i.val < 39 then (1:ℝ) else 0) ≤
    0.269 + ∑ x : G, A x * B (x-i) := by
  have h : (if i.val < 39 then (731000000000:ℝ) else -269000000000) ≤
      ∑ x : G, (a x:ℝ) * (b (x-i):ℝ) := by exact_mod_cast convolve i
  simp only [A, B, div_mul_div_comm, ← sum_div]
  split_ifs at * <;> linarith

lemma rotated (i j : G) : (if (i-j).val < 39 then (1:ℝ) else 0) ≤
    0.269 + ∑ x : G, A (x-j) * B (x-i) := by
  have eq : ∑ x : G, A (x-j) * B (x-i) = ∑ x : G, A x * B (x-(i-j)) := by
    refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun x => ?_
    change _ = A (x-j) * B (x-j-(i-j))
    rw [sub_sub_sub_cancel_right]
  rw [eq]
  exact mask _

lemma one_arc (c : ℕ → ℕ) (h : ¬Hit c) : ∃ j : G, ∀ i : G, 0 < c i.val → (i-j).val < 39 := by
  by_cases hn : (active c).Nonempty
  · let m := (active c).min' hn
    have hm : m ∈ active c := min'_mem (active c) hn
    have same (i : ℕ) (hi : i ∈ active c) (j : ℕ) (hj : j ∈ active c) :
        liftArc m i ≤ liftArc m j + 38 := by
      apply (lift_close m i j (mem_range.mp (mem_filter.mp hi).1)
        (mem_range.mp (mem_filter.mp hj).1) (min'_le _ i hi) (min'_le _ j hj) ?_).1
      have sub : ({m,i,j} : Finset ℕ) ⊆ active c := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl|rfl|rfl <;> assumption
      intro x hx y hy hd
      obtain ⟨hx',hc⟩ := mem_filter.mp (sub hx)
      obtain ⟨hy',hd'⟩ := mem_filter.mp (sub hy)
      exact h ⟨x,mem_range.mp hx',y,mem_range.mp hy',hc,hd',hd⟩
    obtain ⟨j,hj,hmin⟩ := exists_min_image (active c) (liftArc m) hn
    have hj' : j < 145 := mem_range.mp (mem_filter.mp hj).1
    refine ⟨⟨j,hj'⟩, ?_⟩
    intro i hi
    have hi' : i.val ∈ active c := mem_filter.mpr ⟨mem_range.mpr i.isLt, hi⟩
    have h1 := hmin _ hi'
    have h2 := same _ hi' j hj
    rw [Fin.val_sub]
    change (145-j+i.val)%145 < 39
    unfold liftArc at h1 h2
    split_ifs at h1 h2 <;> omega
  · refine ⟨0, fun i hi => ?_⟩
    exact (hn ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt,hi⟩⟩).elim

def filtered (y : G → ℝ) (x : G) : ℝ := ∑ i, B (x-i) * y i

theorem pointwise (c : ℕ → ℕ) (h : ¬Hit c) (y : G → ℝ) (z : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hdom : ∀ i : G, z * c i.val ≤ y i) :
    ∑ i : G, z * c i.val ≤
      0.269 * (∑ i, y i) + 2.22 / 320 + 80 * ∑ x, (filtered y x)^2 := by
  obtain ⟨j, hj⟩ := one_arc c h
  have h1 : ∀ i : G, z * c i.val ≤
      (0.269 + ∑ x, A (x-j) * B (x-i)) * y i := by
    intro i
    apply le_trans _ (mul_le_mul_of_nonneg_right (rotated i j) (hy i))
    by_cases hc : 0 < c i.val
    · simpa only [if_pos (hj i hc), one_mul] using hdom i
    · have h0 : c i.val = 0 := by omega
      simp only [h0, Nat.cast_zero, mul_zero]
      split_ifs <;> simp [hy i]
  have h2 := sum_le_sum (s := univ) (fun i _ => h1 i)
  simp only [add_mul, sum_add_distrib, sum_mul, mul_assoc] at h2
  rw [← mul_sum, sum_comm (f := fun i x => A (x-j) * (B (x-i)*y i))] at h2
  simp only [← mul_sum] at h2
  change _ ≤ 0.269 * (∑ i, y i) + ∑ x, A (x-j) * filtered y x at h2
  have h3 : ∑ x, A (x-j) * filtered y x ≤
      ∑ x, ((A (x-j))^2 / 320 + 80 * (filtered y x)^2) := by
    refine sum_le_sum fun x _ => ?_
    nlinarith [sq_nonneg (A (x-j) - 160 * filtered y x)]
  have h4 : ∑ x, (A (x-j))^2 ≤ 2.22 :=
    ((Equiv.subRight j).sum_comp (fun i => (A i)^2)).trans_le norm_A
  rw [sum_add_distrib, ← sum_div, ← mul_sum] at h3
  rw [← mul_sum]
  linarith

end Gap287.Arc

namespace Gap287.Arc
open Finset Gap287.Geometry

variable {α : Type*}

/-- Finite integration against a weight. -/
def avg (s : Finset α) (w : α → ℝ) (f : α → ℝ) : ℝ := ∑ n ∈ s, w n * f n

lemma avg_le {s : Finset α} {w f g : α → ℝ}
    (hw : ∀ n ∈ s, 0 ≤ w n) (h : ∀ n ∈ s, f n ≤ g n) :
    avg s w f ≤ avg s w g :=
  sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h n hn) (hw n hn)

lemma avg_add (s : Finset α) (w f g : α → ℝ) :
    avg s w (fun n => f n + g n) = avg s w f + avg s w g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_mul (s : Finset α) (w : α → ℝ) (c : ℝ) (g : α → ℝ) :
    avg s w (fun n => c * g n) = c * avg s w g := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma avg_const (s : Finset α) (w : α → ℝ) (c : ℝ) :
    avg s w (fun _ => c) = c * ∑ n ∈ s, w n := by
  rw [avg, ← sum_mul, mul_comm]

lemma avg_sum {ι : Type*} [Fintype ι] (s : Finset α) (w : α → ℝ) (f : α → ι → ℝ) :
    avg s w (fun n => ∑ i, f n i) = ∑ i, avg s w (fun n => f n i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

def Balanced (s : Finset α) (w : α → ℝ) (y : α → G → ℝ) : Prop :=
  ∀ u : G → ℝ, ∑ i, u i = 0 →
    avg s w (fun n => (∑ i, u i * y n i)^2) ≤ 0.000000245 * ∑ i, (u i)^2

lemma fluctuations {s : Finset α} {w : α → ℝ} {y : α → G → ℝ}
    (h : Balanced s w y) :
    avg s w (fun n => ∑ x, (filtered (y n) x)^2) ≤ 145 * (0.000000245 * 2.22) := by
  rw [avg_sum]
  have single (x : G) :
      avg s w (fun n => (filtered (y n) x)^2) ≤ 0.000000245 * 2.22 := by
    have hz : ∑ i : G, B (x-i) = 0 :=
      ((Equiv.subLeft x).sum_comp B).trans mean_B
    have h2 : ∑ i : G, B (x-i)^2 ≤ 2.22 :=
      ((Equiv.subLeft x).sum_comp fun i => B i ^ 2).trans_le norm_B
    exact (h (fun i => B (x-i)) hz).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  apply (sum_le_sum (fun x _ => single x)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card G = 145 := Fintype.card_fin _
  rw [hcard]
  norm_num

structure Input (s : Finset α) (w : α → ℝ) (c : α → ℕ → ℕ) (z : ℝ)
    (y : α → G → ℝ) : Prop where
  weight : ∀ n ∈ s, 0 ≤ w n
  mass : ∑ n ∈ s, w n ≤ 1.001
  nonneg : ∀ n ∈ s, ∀ i, 0 ≤ y n i
  dominates : ∀ n ∈ s, ∀ i : G, z * c n i.val ≤ y n i
  primes : 0.9999 ≤ avg s w (fun n => ∑ i : G, z * c n i.val)
  upper : avg s w (fun n => ∑ i, y n i) ≤ 3.664
  centered : Balanced s w y

theorem force {s : Finset α} {w : α → ℝ} {c : α → ℕ → ℕ} {z : ℝ}
    {y : α → G → ℝ} (h : Input s w c z y) :
    ∃ n ∈ s, Hit (c n) := by
  by_contra! hn
  have low := h.primes
  have major : avg s w (fun n => ∑ i : G, z * c n i.val) ≤
      avg s w (fun n => 0.269 * (∑ i, y n i) + 2.22 / 320 +
        80 * ∑ x, (filtered (y n) x)^2) :=
    avg_le h.weight (fun n hs =>
      pointwise _ (hn n hs) _ _ (h.nonneg n hs) (h.dominates n hs))
  rw [avg_add, avg_add, avg_const, avg_mul, avg_mul] at major
  linarith only [low, major, h.mass, h.upper, fluctuations h.centered]

end Gap287.Arc

namespace Gap287.Arc
open Finset

variable {α ι : Type*} [Fintype ι]

structure Common (s : Finset α) (w : α → ℝ) (x : α → ι → ℝ) (c d e : ℝ) : Prop where
  main : 0 ≤ c
  error : 0 ≤ e
  diagonal : ∀ i, avg s w (fun n => (x n i)^2) ≤ d
  mixed : ∀ i j, i ≠ j → |avg s w (fun n => x n i * x n j) - c| ≤ e

lemma quad (s : Finset α) (w : α → ℝ) (x : α → ι → ℝ) (a : ι → ℝ) :
    avg s w (fun n => (∑ i, a i * x n i)^2) =
      ∑ i, ∑ j, a i * a j * avg s w (fun n => x n i * x n j) := by
  conv_lhs =>
    arg 3
    ext n
    rw [sq, sum_mul]
    arg 2
    ext i
    rw [mul_sum]
  rw [avg_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← avg_mul]
  congr 1
  funext n
  ring

lemma centered_quad {s : Finset α} {w : α → ℝ} {x : α → ι → ℝ} {c d e : ℝ}
    (h : Common s w x c d e) (a : ι → ℝ) (ha : ∑ i, a i = 0) :
    avg s w (fun n => (∑ i, a i * x n i)^2) ≤
      (d + Fintype.card ι * e) * ∑ i, (a i)^2 := by
  classical
  let M := fun i j => avg s w (fun n => x n i * x n j)
  have hp (i j : ι) : a i * a j * M i j ≤
      a i * a j * c + (if i = j then d * (a i)^2 else 0) + e * |a i| * |a j| := by
    by_cases hij : i = j
    · subst j
      have he : 0 ≤ e * |a i| * |a i| := by have := h.error; positivity
      have hc : 0 ≤ a i * a i * c := mul_nonneg (mul_self_nonneg _) h.main
      rw [if_pos rfl]
      have hd : M i i ≤ d := by simpa only [M, sq] using h.diagonal i
      nlinarith only [he, hc, mul_le_mul_of_nonneg_left hd (sq_nonneg (a i))]
    · rw [if_neg hij]
      have hc : |M i j - c| ≤ e := h.mixed i j hij
      have le : a i * a j * (M i j - c) ≤ |a i * a j| * e := by
        apply le_trans (le_abs_self _)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      rw [abs_mul] at le
      linarith only [le]
  rw [quad]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hp i j))).trans ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← sum_mul, ← mul_sum, ha,
    mul_zero, zero_mul, zero_add]
  have hsq : (∑ i, |a i|)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, (a i)^2 := by
    simpa only [card_univ, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |a i|))
  nlinarith only [mul_le_mul_of_nonneg_left hsq h.error]

variable {L : ℕ}

def group (i : Fin (145*L)) : G := i.divNat

def block (x : α → Fin (145*L) → ℝ) (n : α) (u : G) : ℝ :=
  ∑ j : Fin L, x n (finProdFinEquiv (u,j))

lemma grouped (x : α → Fin (145*L) → ℝ) (n : α) (a : G → ℝ) :
    ∑ i, a (group i) * x n i = ∑ u, a u * block x n u := by
  rw [← finProdFinEquiv.sum_comp (fun i => a (group i) * x n i),
      Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [block, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change a (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 * _ = _
  rw [Equiv.symm_apply_apply]

lemma replicate (a : G → ℝ) :
    (∑ i : Fin (145*L), a (group i)) = (L:ℝ) * ∑ i, a i := by
  rw [← finProdFinEquiv.sum_comp (fun i : Fin (145*L) => a (group i)),
      Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have eq (j : Fin L) : group (finProdFinEquiv (i,j)) = i :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j))
  simp only [eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma balanced_of_common {s : Finset α} {w : α → ℝ} {x : α → Fin (145*L) → ℝ}
    {c d e : ℝ} (h : Common s w x c d e)
    (hd : (145 * (L:ℝ)) * d ≤ 0.0000354)
    (he : (145 * (L:ℝ))^2 * e ≤ 0.00000001) :
    Balanced s w (block x) := by
  intro u hu
  have h0 : ∑ i : Fin (145*L), u (group i) = 0 := by rw [replicate, hu, mul_zero]
  have h1 := centered_quad h _ h0
  rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
    replicate (L := L) (fun i => (u i)^2)] at h1
  simp_rw [grouped] at h1
  apply h1.trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd, he])
    (sum_nonneg fun _ _ => sq_nonneg _)

end Gap287.Arc

namespace Gap287.Arc
open Finset Gap287.Geometry

variable {L : ℕ}

def indicator (a : Fin (145*L) → ℕ → ℕ) (z : ℝ) (n : ℕ) (i : Fin (145*L)) : ℝ :=
  if (a i n).Prime then z else 0

lemma sum_blocks (x : ℕ → Fin (145*L) → ℝ) (n : ℕ) :
    (∑ j, block x n j) = ∑ i, x n i := by
  simpa only [one_mul] using (grouped x n (fun _ => 1)).symm

lemma block_count (a : Fin (145*L) → ℕ → ℕ) (z : ℝ) (n : ℕ) (j : G) :
    z * counts a n j.val = block (indicator a z) n j := by
  let f (u : G) : ℝ := if u = j then 1 else 0
  have h := grouped (indicator a z) n f
  have h2 : (∑ u : G, f u * block (indicator a z) n u) = block (indicator a z) n j := by
    simp [f, ite_mul]
  rw [h2] at h
  rw [← h]
  let s : Finset (Fin (145*L)) :=
    univ.filter fun i => (a i n).Prime ∧ i.val / L = j.val
  have ht (i : Fin (145*L)) : group i = j ↔ i.val / L = j.val := Fin.ext_iff
  calc
    z * counts a n j.val = ∑ _i ∈ s, z := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      rfl
    _ = _ := by
      unfold s
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      simp only [f, indicator, ht]
      by_cases hi : i.val / L = j.val <;> simp [hi]

end Gap287.Arc

open Finset Gap287.Arc Gap287.Geometry

theorem Gap287.Finish.ArcBound :
  ∀ (L : ℕ) (a : Fin (145*L) → ℕ → ℕ) (D X : ℕ),
    (∃ (s : Finset ℕ) (w : ℕ → ℝ) (z : ℝ) (x : ℕ → Fin (145*L) → ℝ) (c d e : ℝ),
      (∀ n ∈ s, 38997 * X < 1000 * (D * n) ∧ 1000 * (D * n) ≤ 38999 * X) ∧
      (∀ n ∈ s, 0 ≤ w n) ∧ (∑ n ∈ s, w n) ≤ 1.001 ∧ 0 < z ∧
      (∀ n ∈ s, ∀ i, (if Nat.Prime (a i n) then z else 0) ≤ x n i) ∧
      0.9999 ≤ (∑ n ∈ s, w n * ∑ i, (if Nat.Prime (a i n) then z else 0)) ∧
      (∑ n ∈ s, w n * ∑ i, x n i) ≤ 3.664 ∧
      0 ≤ c ∧ 0 ≤ e ∧
      (∀ i, (∑ n ∈ s, w n * (x n i)^2) ≤ d) ∧
      (∀ i j, i ≠ j → |(∑ n ∈ s, w n * (x n i * x n j)) - c| ≤ e) ∧
      (145 * (L:ℝ)) * d ≤ 0.0000354 ∧ (145 * (L:ℝ))^2 * e ≤ 0.00000001) →
    ∃ n : ℕ, (38997 * X < 1000 * (D*n) ∧ 1000 * (D*n) ≤ 38999 * X) ∧
      ∃ i j : Fin (145*L), i < j ∧ (a i n).Prime ∧
        (a j n).Prime ∧ 39 ≤ j.val / L - i.val / L ∧ j.val / L - i.val / L ≤ 106 := by
  intro L a D X h
  obtain ⟨s,w,z,x,c,d,e,hwnd,hw,hm,hz,hd,hp,ha,hc,he0,hdiag0,hpair,hdiag,he⟩ := h
  have hC : Common s w x c d e := ⟨hc,he0,hdiag0,hpair⟩
  change 0.9999 ≤ avg s w (fun n => ∑ i, indicator a z n i) at hp
  change avg s w (fun n => ∑ i, x n i) ≤ 3.664 at ha
  have hdom (n : ℕ) (hn : n ∈ s) (j : G) : z * counts a n j.val ≤ block x n j := by
    rw [block_count, block, block]
    exact sum_le_sum fun i _ => hd n hn _
  have hnon (n : ℕ) (hn : n ∈ s) (j : G) : 0 ≤ block x n j :=
    (mul_nonneg hz.le (Nat.cast_nonneg _)).trans (hdom n hn j)
  have hprime : 0.9999 ≤ avg s w (fun n => ∑ i : G, z * counts a n i.val) := by
    simp_rw [block_count, sum_blocks]
    exact hp
  have hup : avg s w (fun n => ∑ j, block x n j) ≤ 3.664 := by
    simp_rw [sum_blocks]
    exact ha
  have hI : Input s w (counts a) z (block x) :=
    ⟨hw,hm,hnon,hdom,hprime,hup,balanced_of_common hC hdiag he⟩
  obtain ⟨n,hn,hit⟩ := force hI
  exact ⟨n,hwnd n hn,pair _ _ hit⟩

/- RosserPaths -/
/-
A finite identity for the linear upper sieve. The elements of a finite set
are the logarithms of its distinct prime factors in the sieve range.
Every surviving error path ends at the actual smallest element.
-/
namespace Gap287.RosserPaths
open Finset

/-- Elements encountered before x in decreasing order. -/
noncomputable def prior (s : Finset ℝ) (x : ℝ) : Finset ℝ :=
  s.filter fun y => x < y

/-- Test each odd prefix. -/
def legal (b : ℝ) (s : Finset ℝ) : Prop :=
  ∀ x ∈ s, Even (prior s x).card → (∑ y ∈ prior s x, y) + 3*x < b

noncomputable def coeff (b : ℝ) (s : Finset ℝ) : ℤ := by
  classical
  exact if legal b s then (-1)^s.card else 0

noncomputable def upper (b : ℝ) (s : Finset ℝ) : ℤ :=
  ∑ u ∈ s.powerset, coeff b u

def ends (b t : ℝ) (u : Finset ℝ) : Prop :=
  legal b u ∧ Even u.card ∧ b ≤ (∑ x ∈ u, x) + 3*t

noncomputable def paths (b t : ℝ) (s : Finset ℝ) : Finset (Finset ℝ) := by
  classical
  exact s.powerset.filter (ends b t)

theorem test_insert {b t : ℝ} {s : Finset ℝ} (h : ∀ x ∈ s, t < x) :
    legal b (insert t s) ↔ legal b s ∧ (Even s.card → (∑ y ∈ s, y) + 3*t < b) := by
  have ht : prior (insert t s) t = s := by
    ext x
    simp only [prior, mem_filter, mem_insert]
    exact ⟨fun ⟨h1,h2⟩ => h1.resolve_left h2.ne', fun hx => ⟨Or.inr hx, h x hx⟩⟩
  have hx (x : ℝ) (hxs : x ∈ s) : prior (insert t s) x = prior s x := by
    ext y
    simp only [prior, mem_filter, mem_insert]
    constructor
    · rintro ⟨he|hy,hlt⟩
      · subst y
        exact (not_lt_of_ge (h x hxs).le hlt).elim
      · exact ⟨hy,hlt⟩
    · exact fun ⟨hy,hlt⟩ => ⟨Or.inr hy,hlt⟩
  simp only [legal, forall_mem_insert, ht]
  rw [and_comm]
  refine and_congr_left fun _ => ?_
  exact forall_congr' fun x => forall_congr' fun hxs => by rw [hx x hxs]

theorem cancel {b t : ℝ} {s : Finset ℝ} (h : ∀ x ∈ s, t < x) [Decidable (ends b t s)] :
    coeff b s + coeff b (insert t s) = if ends b t s then 1 else 0 := by
  classical
  have ht : t ∉ s := fun hm => lt_irrefl _ (h _ hm)
  simp only [coeff, test_insert h, card_insert_of_notMem ht, pow_succ]
  by_cases hs : legal b s
  · by_cases he : Even s.card
    · simp only [ends, hs, he, he.neg_one_pow, true_and, true_implies, ↓reduceIte]
      split_ifs <;> norm_num <;> linarith
    · simp [ends, hs, he]
  · simp [ends, hs]

theorem path_count {b t : ℝ} {s : Finset ℝ} (h : ∀ x ∈ s, t < x) :
    upper b (insert t s) = (paths b t s).card := by
  classical
  have ht : t ∉ s := fun hm => lt_irrefl _ (h _ hm)
  rw [upper, sum_powerset_insert ht, ← sum_add_distrib, paths, ← sum_boole]
  exact sum_congr rfl fun u hu => cancel fun x hx => h x (mem_powerset.mp hu hx)

theorem pair_count {b t : ℝ} {s : Finset ℝ} (h : ∀ x ∈ s, t < x) :
    upper b (insert t s) ^ 2 = ((paths b t s ×ˢ paths b t s).card : ℤ) := by
  rw [path_count h, card_product, Nat.cast_mul, sq]

theorem nonnegative (b : ℝ) (s : Finset ℝ) : 0 ≤ upper b s := by
  rcases eq_empty_or_nonempty s with h|h
  · subst s
    simp [upper, coeff, legal]
  obtain ⟨m,hm,hmin⟩ := s.exists_min_image id h
  have hlt : ∀ x ∈ s.erase m, m < x := by
    intro x hx
    exact lt_of_le_of_ne (hmin x (mem_erase.mp hx).2) (mem_erase.mp hx).1.symm
  rw [← insert_erase hm, path_count hlt]
  exact Int.natCast_nonneg _

private theorem greater_after_erase {a : ℝ} {s : Finset ℝ}
    (h : ∀ x ∈ s, a ≤ x) : prior s a = s.erase a := by
  ext x
  simp only [prior, mem_filter, mem_erase]
  exact ⟨fun ⟨hx, hlt⟩ => ⟨hlt.ne', hx⟩, fun ⟨hne,hx⟩ => ⟨hx, lt_of_le_of_ne (h x hx) hne.symm⟩⟩

/-- After a legal even prefix, a smaller new prime still fits in the budget. -/
theorem room {b t : ℝ} {u : Finset ℝ} (hb : t < b)
    (h : ∀ x ∈ u, t < x) (hu : legal b u) (he : Even u.card) :
    (∑ x ∈ u, x) + t < b := by
  rcases eq_empty_or_nonempty u with hempty|hne
  · simpa [hempty] using hb
  obtain ⟨m,hm,hmin⟩ := u.exists_min_image id hne
  let v := u.erase m
  have hodd : Odd v.card := by
    have hk := card_pos.mpr hne
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff, show v = u.erase m from rfl, card_erase_of_mem hm]
    omega
  have hne' : v.Nonempty := card_pos.mp hodd.pos
  obtain ⟨y,hy,hymin⟩ := v.exists_min_image id hne'
  have hmy : m < y := (lt_of_le_of_ne (hmin y (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm)
  have hp : prior u y = v.erase y := by
    rw [← greater_after_erase (s:=v) (a:=y) hymin]
    ext x
    simp only [prior, mem_filter, v, mem_erase]
    exact ⟨fun ⟨hx,hxy⟩ => ⟨⟨(hmy.trans hxy).ne',hx⟩,hxy⟩, fun ⟨⟨_,hx⟩,hxy⟩ => ⟨hx,hxy⟩⟩
  have he' : Even (prior u y).card := by
    rw [hp, Nat.even_iff, card_erase_of_mem hy]
    rw [Nat.odd_iff] at hodd
    omega
  have hh := hu y (mem_erase.mp hy).2 he'
  rw [hp] at hh
  have hs : (∑ x ∈ v, x) + m = ∑ x ∈ u, x := sum_erase_add u id hm
  have hs' : (∑ x ∈ v.erase y, x) + y = ∑ x ∈ v, x := sum_erase_add v id hy
  linarith [h m hm]

theorem endpoint {b t : ℝ} {s u : Finset ℝ}
    (hb : t < b) (h : ∀ x ∈ s, t < x) (hu : u ∈ paths b t s) :
    t < b - (∑ x ∈ u, x) ∧ b - (∑ x ∈ u, x) ≤ 3*t := by
  classical
  obtain ⟨hs, hl, he, hend⟩ := mem_filter.mp hu
  have hh : ∀ x ∈ u, t < x := fun x hx => h x (mem_powerset.mp hs hx)
  have hroom := room hb hh hl he
  constructor <;> linarith

/-- The common endpoint is counted only once in the union modulus. -/
theorem union_cost {b t : ℝ} {s u v : Finset ℝ}
    (ht : 0 < t) (hb : t < b) (h : ∀ x ∈ s, t < x) (hu : u ∈ paths b t s)
    (hv : v ∈ paths b t s) :
    (∑ x ∈ u ∪ v, x) + t < 2*b - t := by
  classical
  have hpos : 0 ≤ ∑ x ∈ u ∩ v, x := by
    apply sum_nonneg
    intro x hx
    exact (ht.trans (h x (mem_powerset.mp (mem_filter.mp hu).1 (mem_inter.mp hx).1))).le
  have hsum : (∑ x ∈ u ∪ v, x) + ∑ x ∈ u ∩ v, x = (∑ x ∈ u, x) + ∑ x ∈ v, x :=
    sum_union_inter (f:=id) (s₁:=u) (s₂:=v)
  linarith [(endpoint hb h hu).1, (endpoint hb h hv).1]
end Gap287.RosserPaths

/- Cubics -/
/-
# A bound for the weighted upper-sieve path integral

The two coefficient inequalities in path.md can be proved one cubic at a
time. From the seventh interval on, a common geometric tail works for
both parities. All numbers are exact.
-/

namespace Gap287.Path
open Set Filter Topology

structure Row where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def zero : Row := ⟨0, 0, 0, 0⟩

def Row.scale (c : Row) (v : ℝ) : Row := ⟨v*c.a, v*c.b, v*c.c, v*c.d⟩

def Row.nn (c : Row) : Prop := 0 ≤ c.a ∧ 0 ≤ c.b ∧ 0 ≤ c.c ∧ 0 ≤ c.d

def Row.val (c : Row) (t : ℝ) : ℝ :=
  (c.a * (1-t)^3 + 3*c.b*t*(1-t)^2 + 3*c.c*t^2*(1-t) + c.d*t^3) / 10000

def Row.grad (c : Row) (t : ℝ) : ℝ :=
  (3*(c.b-c.a)*(1-t)^2 + 6*(c.c-c.b)*t*(1-t) + 3*(c.d-c.c)*t^2) / 10000

lemma Row.val_nonneg {c : Row} (h : c.nn) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ c.val t := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have h1 := sub_nonneg.mpr ht'
  unfold Row.val
  positivity

lemma Row.hasDeriv (c : Row) (x i : ℝ) :
    HasDerivAt (fun y => c.val (y-i)) (c.grad (x-i)) x := by
  have ht := (hasDerivAt_id' x).sub_const i
  have hv := ht.const_sub 1
  have h := (((((hv.pow 3).const_mul c.a).add
    ((ht.const_mul (3*c.b)).mul (hv.pow 2))).add
      (((ht.pow 2).const_mul (3*c.c)).mul hv)).add
        ((ht.pow 3).const_mul c.d)).div_const 10000
  convert! h using 1
  simp only [Row.grad, Pi.pow_apply]
  ring

/-- Bernstein coefficients of `x * d/dx` in interval `[i,i+1]`. -/
def Row.op (f : Row) (i : ℝ) : Row :=
  ⟨3*i*(f.b-f.a), (i+1)*(f.b-f.a) + 2*i*(f.c-f.b),
    2*(i+1)*(f.c-f.b) + i*(f.d-f.c), 3*(i+1)*(f.d-f.c)⟩

def slack (f g : Row) (i m k : ℝ) : Row :=
  ⟨m*f.a-25*(f.op i).a-50*g.a-k, m*f.b-25*(f.op i).b-50*g.b-k,
   m*f.c-25*(f.op i).c-50*g.c-k, m*f.d-25*(f.op i).d-50*g.d-k⟩

def second (f h g : Row) (i k : ℝ) : Row :=
  let l := slack h g i (-25) k
  ⟨32*f.a+l.a, 32*f.b+l.b, 32*f.c+l.c, 32*f.d+l.d⟩

theorem slope {f g : Row} {t i : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : (slack f g i 7 0).nn) :
    2 * g.val t ≤ (7/25) * f.val t - (i+t) * f.grad t := by
  have eq : (slack f g i 7 0).val t =
      25 * ((7/25)*f.val t - (i+t)*f.grad t - 2*g.val t) := by
    unfold Row.val slack Row.op Row.grad
    ring
  linarith only [eq, Row.val_nonneg hs ht ht']

theorem source {f h g : Row} {t i c : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : (second f h g i (250000*c)).nn) :
    2*g.val t + c ≤ (32/25)*f.val t - h.val t - (i+t)*h.grad t := by
  have eq : (second f h g i (250000*c)).val t =
      25 * ((32/25)*f.val t - h.val t - (i+t)*h.grad t - 2*g.val t - c) := by
    simp only [Row.val, second, slack, Row.op, Row.grad]
    ring
  linarith only [eq, Row.val_nonneg hs ht ht']

def tail : Row := ⟨108,56,38,27⟩

def main (p : Bool) : ℕ → Row
  | 0 => zero
  | 1 => if p then zero else ⟨3402,3630,3852,4037⟩
  | 2 => if p then ⟨6417,5578,4774,4001⟩ else ⟨4037,4217,4374,4513⟩
  | 3 => if p then ⟨4001,3228,2487,1776⟩ else ⟨4513,3227,2350,1723⟩
  | 4 => if p then ⟨1776,1065,702,481⟩ else ⟨1723,1096,709,481⟩
  | 5 => ⟨481,253,160,108⟩
  | n+6 => tail.scale ((1/4 : ℝ)^n)

def aux (p : Bool) : ℕ → Row
  | 0 => zero
  | 1 => if p then zero else ⟨10864,5360,3512,2319⟩
  | 2 => if p then ⟨2887,153,0,0⟩ else ⟨2319,1126,470,0⟩
  | _+3 => zero

def toll (p : Bool) (n : ℕ) : ℝ :=
  if p then (if n < 5 then 0.0002 else 0) else (if n < 3 then 1 else 0)

def Valid (p : Bool) (n : ℕ) : Prop :=
  (main p n).nn ∧ (aux p n).nn ∧
  (main p n).d = (main p (n+1)).a ∧ (aux p n).d = (aux p (n+1)).a ∧
  (slack (main p n) (main (!p) (n-1)) n 7 0).nn ∧
  (second (main p n) (aux p n) (aux (!p) (n-1)) n (250000 * toll p n)).nn

set_option maxHeartbeats 1000000 in
theorem geometric (p : Bool) (n : ℕ) : Valid p (n+7) := by
  have hb : (5 : ℕ) ≤ n + 7 ∧ 3 ≤ n + 7 := by omega
  have hv : 0 ≤ (1 / 4 : ℝ)^n := by positivity
  have he : toll p (n+7) = 0 := by unfold toll; split <;> simp [not_lt.mpr hb.1, not_lt.mpr hb.2]
  simp only [Valid, main, aux, he, tail, Row.scale, second, slack, Row.op,
    Row.nn, zero, Nat.cast_add, Nat.cast_ofNat, pow_succ]
  have hnx : 0 ≤ (1/4:ℝ)^n * n := by positivity
  constructor
  · repeat' first | constructor | positivity
  norm_num
  all_goals repeat' first | constructor | linarith only [hnx, hv]

set_option maxHeartbeats 3000000 in
theorem valid (p : Bool) (n : ℕ) (h : (if p then 2 else 1) ≤ n) : Valid p n := by
  by_cases hn : 7 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    exact geometric p m
  cases p <;> simp at h <;> interval_cases n <;>
    norm_num [Valid, main, aux, zero, tail, Row.scale, Row.nn, second, slack, Row.op, toll]

end Gap287.Path

/- Curves -/
/-
# The cubic functions on the half-line

Right derivatives at integer joints make the inequalities valid at
every point where the differential comparison needs them.
-/

namespace Gap287.Path
open Set Filter Topology

def curve (r : ℕ → Row) (x : ℝ) : ℝ := (r ⌊x⌋₊).val (x-⌊x⌋₊)
def rate (r : ℕ → Row) (x : ℝ) : ℝ := (r ⌊x⌋₊).grad (x-⌊x⌋₊)

lemma curve_deriv (r : ℕ → Row) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (curve r) (rate r x) (Ioi x) x := by
  refine ((r ⌊x⌋₊).hasDeriv x ⌊x⌋₊).hasDerivWithinAt.congr_of_eventuallyEq ?_ rfl
  filter_upwards [Ioo_mem_nhdsGT (Nat.lt_floor_add_one x)] with y hy
  rw [curve, Nat.floor_eq_on_Ico ⌊x⌋₊ y ⟨(Nat.floor_le hx).trans hy.1.le, hy.2⟩]

theorem curve_cont {r : ℕ → Row} {k : ℕ}
    (hj : ∀ i : ℕ, k ≤ i → (r i).d = (r (i+1)).a) :
    ContinuousOn (curve r) (Ici (k : ℝ)) := by
  intro x hx
  have hle : (k : ℝ) ≤ x := hx
  have hx' : 0 ≤ x := (Nat.cast_nonneg k).trans hle
  have hr := continuousWithinAt_Ioi_iff_Ici.mp (curve_deriv r hx').continuousWithinAt
  rcases hle.eq_or_lt with rfl|hlt
  · exact hr
  suffices left : ContinuousWithinAt (curve r) (Iio x) x from
    (continuousAt_iff_continuous_left_right.mpr
      ⟨continuousWithinAt_Iio_iff_Iic.mp left,hr⟩).continuousWithinAt
  rcases (Nat.floor_le hx').lt_or_eq with h|h
  · refine ((r ⌊x⌋₊).hasDeriv x ⌊x⌋₊).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ rfl
    filter_upwards [Ioo_mem_nhdsLT h] with y hy
    rw [curve, Nat.floor_eq_on_Ico ⌊x⌋₊ y ⟨hy.1.le,hy.2.trans (Nat.lt_floor_add_one _)⟩]
  have hk : k < ⌊x⌋₊ := by exact_mod_cast hlt.trans_eq h.symm
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))
  have hxj : (i:ℝ) + 1 = x := by simpa [hi] using h
  refine ((r i).hasDeriv x i).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (a := (i:ℝ)) (b := x) (by linarith)] with y hy
    rw [curve, Nat.floor_eq_on_Ico i y ⟨hy.1.le,hy.2.trans_eq hxj.symm⟩]
  · have hm : k ≤ i := by omega
    simp only [curve, hi, Nat.cast_succ, hxj, sub_self, show x-i=1 by linarith]
    simp [Row.val, hj i hm]

def start (p : Bool) : ℕ := if p then 2 else 1

lemma coords (p : Bool) {x : ℝ} (hx : (start p : ℝ) ≤ x) :
    0 ≤ curve (main p) x ∧ 0 ≤ curve (aux p) x := by
  have hn := valid p _ (Nat.le_floor hx)
  have lo : 0 ≤ x - ⌊x⌋₊ := sub_nonneg.mpr (Nat.floor_le ((Nat.cast_nonneg _).trans hx))
  have hi := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)).le
  exact ⟨Row.val_nonneg hn.1 lo hi, Row.val_nonneg hn.2.1 lo hi⟩

lemma shift (r : ℕ → Row) {x : ℝ} (hx : 1 ≤ x) :
    curve r (x-1) = (r (⌊x⌋₊-1)).val (x-⌊x⌋₊) := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  have e : ((⌊x⌋₊-1:ℕ) : ℝ) = ⌊x⌋₊ - (1:ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hf : ⌊x-1⌋₊ = ⌊x⌋₊-1 := by
    refine Nat.floor_eq_on_Ico _ _ ?_
    rw [e, Set.mem_Ico]
    have ha := Nat.lt_floor_add_one x
    have hb := Nat.floor_le (show 0 ≤ x by linarith)
    constructor <;> linarith
  rw [curve, hf, e, show x-1-(⌊x⌋₊ - (1:ℝ)) = x-⌊x⌋₊ by ring]

lemma start_le (p : Bool) : 1 ≤ (start p : ℝ) := by cases p <;> norm_num [start]

theorem cells (p : Bool) {x : ℝ} (hx : (start p : ℝ) ≤ x) :
    2 * curve (main (!p)) (x-1) ≤ 7/25 * curve (main p) x - x * rate (main p) x ∧
    2 * curve (aux (!p)) (x-1) + toll p ⌊x⌋₊ ≤
      32/25 * curve (main p) x - curve (aux p) x - x * rate (aux p) x := by
  have hx1 := (start_le p).trans hx
  have hn := valid p _ (Nat.le_floor hx)
  have lo : 0 ≤ x - ⌊x⌋₊ := sub_nonneg.mpr (Nat.floor_le ((Nat.cast_nonneg _).trans hx))
  have hi := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)).le
  have hf := slope lo hi hn.2.2.2.2.1
  have hh := source lo hi hn.2.2.2.2.2
  rw [shift _ hx1,shift _ hx1]
  rw [add_sub_cancel] at hf hh
  exact ⟨hf,hh⟩

end Gap287.Path

/- PathODE -/
/-
# Pointwise comparison with the one-path integral kernel
-/

namespace Gap287.Path
open Set Filter Topology

def corr (p : Bool) (x : ℝ) : ℝ :=
  if p then 0 else min 0.0001 (max 0 (3.0001-x))

def corrD (p : Bool) (x : ℝ) : ℝ :=
  if p then 0 else if x < 3 then 0 else if x < 3.0001 then -1 else 0

def stop (p : Bool) (x : ℝ) : ℝ :=
  if p then 0 else if x < 3.0001 then 1 else 0

lemma corr_nonneg (p : Bool) (x : ℝ) : 0 ≤ corr p x := by
  unfold corr
  split
  · exact le_rfl
  · exact le_min (by norm_num) (le_max_left _ _)

lemma d_corr (p : Bool) (x : ℝ) :
    HasDerivWithinAt (corr p) (corrD p x) (Ioi x) x := by
  cases p
  · have eq (u : ℝ) (hu : u < 3) : corr false u = 0.0001 := by
      simp only [corr, Bool.false_eq_true, ↓reduceIte]
      exact min_eq_left ((show (0.0001:ℝ) ≤ 3.0001-u by linarith).trans (le_max_right _ _))
    by_cases h : x < 3
    · simp only [corrD, Bool.false_eq_true, h, ↓reduceIte]
      refine (hasDerivAt_const x (0.0001:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (eq x h)
      filter_upwards [Ioo_mem_nhdsGT h] with y hy using eq y hy.2
    by_cases hj : x < 3.0001
    · have hub (y : ℝ) (h1 : x ≤ y) (h2 : y < 3.0001) : corr false y = 3.0001-y := by
        simp only [corr, Bool.false_eq_true, ↓reduceIte]
        rw [max_eq_right, min_eq_right] <;> linarith
      simp only [corrD, Bool.false_eq_true, h, hj, ↓reduceIte]
      refine ((hasDerivAt_id' x).const_sub (3.0001:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        ?_ (hub x le_rfl hj)
      filter_upwards [Ioo_mem_nhdsGT hj] with y hy using hub y hy.1.le hy.2
    · have hz (y : ℝ) (hy : x ≤ y) : corr false y = 0 := by
        simp only [corr, Bool.false_eq_true, ↓reduceIte]
        rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
      simp only [corrD, Bool.false_eq_true, h, hj, ↓reduceIte]
      exact (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr
        (fun y hy => hz y (le_of_lt hy)) (hz x le_rfl)
  · exact (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt

def gain (Z x : ℝ) := (Z/x)^(32/25:ℝ) - 1

lemma gain_nonneg {Z x : ℝ} (hx : 0 < x) (h : x ≤ Z) : 0 ≤ gain Z x :=
  sub_nonneg.mpr (Real.one_le_rpow ((one_le_div hx).mpr h) (by norm_num))

lemma gain_deriv {Z x : ℝ} (hx : 0 < x) (h : 0 < Z) :
    HasDerivAt (gain Z) (-(32/25)*(gain Z x+1)/x) x := by
  have hv := (hasDerivAt_const x Z).div (hasDerivAt_id' x) hx.ne'
  have e := (hv.rpow_const (p := 32/25) (Or.inr (by norm_num))).sub_const 1
  convert! e using 1
  simp only [Pi.div_apply, gain, Real.rpow_sub_one (div_pos h hx).ne']
  field_simp
  ring

def bound (p : Bool) (Z x : ℝ) :=
  x * (gain Z x * curve (main p) x + curve (aux p) x) + corr p x

def flux (p : Bool) (Z x : ℝ) :=
  gain Z x * (7/25 * curve (main p) x - x * rate (main p) x) +
    (32/25 * curve (main p) x - curve (aux p) x - x * rate (aux p) x) - corrD p x

theorem d_bound (p : Bool) {Z x : ℝ} (hx : 0 < x) (hz : 0 < Z) :
    HasDerivWithinAt (fun y => -bound p Z y) (flux p Z x) (Ioi x) x := by
  have h1 := ((gain_deriv hx hz).hasDerivWithinAt.fun_mul (curve_deriv (main p) hx.le)).fun_add
    (curve_deriv (aux p) hx.le)
  have h2 := ((hasDerivAt_id' x).hasDerivWithinAt.fun_mul h1).fun_add (d_corr p x)
  convert! h2.neg using 1
  unfold flux
  field_simp
  ring

theorem bound_nn (p : Bool) {Z x : ℝ} (hx : (start p : ℝ) ≤ x) (hz : x ≤ Z) :
    0 ≤ bound p Z x := by
  have hx' : 0 < x := lt_of_lt_of_le zero_lt_one ((start_le p).trans hx)
  have hg := gain_nonneg hx' hz
  have hd := corr_nonneg p x
  obtain ⟨hf,hh⟩ := coords p hx
  unfold bound
  positivity

theorem bound_cont (p : Bool) (Z : ℝ) :
    ContinuousOn (bound p Z) (Ici ↑(start p)) := by
  have hc : Continuous (corr p) := by cases p <;> unfold corr <;> simp <;> fun_prop
  have hd : ContinuousOn (gain Z) (Ici ↑(start p)) := by
    have hh : ContinuousOn (fun y : ℝ => Z/y) (Ici ↑(start p)) :=
      continuousOn_const.div continuousOn_id fun _ h =>
        ne_of_gt (lt_of_lt_of_le zero_lt_one ((start_le p).trans h))
    exact (hh.rpow_const (p := 32/25) (fun _ _ => Or.inr (by norm_num))).sub continuousOn_const
  have hf : ContinuousOn (curve (main p)) (Ici ↑(start p)) :=
    curve_cont (fun i hi => (valid p i hi).2.2.1)
  have hh : ContinuousOn (curve (aux p)) (Ici ↑(start p)) :=
    curve_cont (fun i hi => (valid p i hi).2.2.2.1)
  exact (continuousOn_id.mul ((hd.mul hf).add hh)).add hc.continuousOn

lemma off_gate (p : Bool) {x : ℝ} (hx : (start p : ℝ) ≤ x)
    (hg : ¬(start (!p) : ℝ) ≤ x-1) :
    curve (main (!p)) (x-1) = 0 ∧ curve (aux (!p)) (x-1) = 0 := by
  cases p <;> norm_num [start] at hx hg ⊢
  · have h : ⌊x-1⌋₊ < 2 := (Nat.floor_lt (by linarith)).mpr (by simpa using hg)
    unfold curve
    interval_cases ⌊x-1⌋₊ <;> norm_num [main, aux, zero, Row.val]
  · linarith

lemma cover_stop (p : Bool) {x : ℝ} (hx : (start p : ℝ) ≤ x) :
    stop p x + 2/(x-1) * corr (!p) (x-1) ≤ toll p ⌊x⌋₊ - corrD p x := by
  cases p
  · have hx' := (start_le false).trans hx
    have e : ⌊x⌋₊ < 3 ↔ x < 3 := by simpa using (Nat.floor_lt (show 0 ≤ x by linarith) (n := 3))
    simp only [stop, corr, toll, corrD, Bool.not_false, Bool.false_eq_true, e, ↓reduceIte]
    split_ifs <;> linarith
  · norm_num [start] at hx
    have e : ⌊x⌋₊ < 5 ↔ x < 5 := by simpa using (Nat.floor_lt (show 0 ≤ x by linarith) (n := 5))
    simp only [stop, corr, toll, corrD, Bool.not_true, Bool.false_eq_true, e, ↓reduceIte,
      zero_add, sub_zero]
    by_cases h : x < 5
    · rw [if_pos h]
      have h2 : 2/(x-1) ≤ (2:ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
      apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (by
        exact div_nonneg (by norm_num) (by linarith))).trans
      linarith
    · rw [if_neg h, max_eq_left (by linarith), min_eq_right (by norm_num), mul_zero]

def kernel (H : Bool → ℝ → ℝ → ℝ) (p : Bool) (Z x : ℝ) :=
  stop p x + if (start (!p) : ℝ) ≤ x-1 then
    2/(x-1) * H (!p) (Z*(x-1)/x) (x-1) else 0

lemma child {p : Bool} {x Z : ℝ} (hy : (start (!p) : ℝ) ≤ x-1) (hz : x ≤ Z) :
    x-1 ≤ Z*(x-1)/x := by
  have h1 := (start_le (!p)).trans hy
  rw [le_div_iff₀ (by linarith), mul_comm]
  exact mul_le_mul_of_nonneg_right hz (by linarith)

theorem dominates (p : Bool) {Z x : ℝ} (hx : (start p : ℝ) ≤ x) (hz : x ≤ Z) :
    kernel bound p Z x ≤ flux p Z x := by
  have hx1 := (start_le p).trans hx
  have hg := gain_nonneg (show 0 < x by linarith) hz
  have h1 := mul_le_mul_of_nonneg_left (cells p hx).1 hg
  have h2 := (cells p hx).2
  have h3 := cover_stop p hx
  unfold flux kernel
  split
  next h =>
    have hx2 := (start_le (!p)).trans h
    have he : gain (Z*(x-1)/x) (x-1) = gain Z x := by
      unfold gain
      rw [show Z*(x-1)/x/(x-1) = Z/x by
        have : x-1 ≠ 0 := by linarith
        field_simp]
    rw [bound, he, mul_add, ← mul_assoc, div_mul_cancel₀ _ (by linarith : x-1 ≠ 0)]
    linarith only [h1, h2, h3]
  next h =>
    obtain ⟨hf,hh⟩ := off_gate p hx h
    have hk : corr (!p) (x-1) = 0 := by
      cases p
      · rfl
      · norm_num [start] at hx h
        linarith
    rw [hf, mul_zero, mul_zero] at h1
    rw [hh, mul_zero] at h2
    rw [hk, mul_zero] at h3
    linarith only [h1,h2,h3]

end Gap287.Path

/- PathIntegral -/
/-
# An integral upper bound with arbitrary finite depth

`paths d p Z y` sums paths with at most `d-1` further marks. At each
step we integrate against the actual ordered logarithmic measure after
the change of variables in path.md. Integrability is proved separately.
-/

namespace Gap287.Path
open Set Filter MeasureTheory

def paths : ℕ → Bool → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | d+1, p, Z, y => ∫ x in Ioc y Z, kernel (paths d) p Z x

lemma mk_meas (p : Bool) {H : Bool → ℝ → ℝ → ℝ}
    (h : Measurable (fun q : ℝ × ℝ => H (!p) q.1 q.2)) :
    Measurable (fun q : ℝ × ℝ => kernel H p q.1 q.2) := by
  have h0 : Measurable (stop p) := by
    cases p
    · change Measurable (fun x : ℝ => if x < 3.0001 then (1:ℝ) else 0)
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    · exact measurable_const
  have hh := h.comp (show Measurable (fun q : ℝ × ℝ =>
    (q.1*(q.2-1)/q.2,q.2-1)) by fun_prop)
  apply (h0.comp measurable_snd).add
  exact Measurable.ite (measurableSet_le measurable_const (measurable_snd.sub measurable_const))
    ((measurable_const.div (measurable_snd.sub measurable_const)).mul hh) measurable_const

lemma path_meas (d : ℕ) (p : Bool) :
    Measurable (fun q : ℝ × ℝ => paths d p q.1 q.2) := by
  induction d generalizing p with
  | zero => exact measurable_const
  | succ d ih =>
    let g (q : ℝ × ℝ) := (Ioc q.2 q.1).indicator (kernel (paths d) p q.1)
    have hg : Measurable (Function.uncurry g) := by
      have he : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ Ioc q.1.2 q.1.1} :=
        (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
      exact ((mk_meas p (ih (!p))).comp
        (show Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) by fun_prop)).indicator he
    have ht := (hg.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
    simpa only [g, integral_indicator measurableSet_Ioc, paths] using ht

lemma km (d : ℕ) (p : Bool) (Z : ℝ) :
    Measurable (kernel (paths d) p Z) :=
  (mk_meas p (path_meas d (!p))).comp (show Measurable (fun x : ℝ => (Z,x)) by fun_prop)

lemma child_smaller (p : Bool) {x Z : ℝ} (hx : (start p : ℝ) ≤ x) (hz : x ≤ Z) :
    Z*(x-1)/x ≤ Z := by
  have h1 := (start_le p).trans hx
  rw [div_le_iff₀ (by linarith)]
  nlinarith

def Small (d : ℕ) (A : ℝ) : Prop :=
  ∀ (p : Bool) {Z y : ℝ}, (start p : ℝ) ≤ y → y ≤ Z → Z ≤ A →
    0 ≤ paths d p Z y ∧ paths d p Z y ≤ (1+3*A)^d

lemma crude {d : ℕ} {A : ℝ} (ih : Small d A) (p : Bool) {Z x : ℝ}
    (hx : (start p : ℝ) ≤ x) (hz : x ≤ Z) (ha : Z ≤ A) :
    0 ≤ kernel (paths d) p Z x ∧ kernel (paths d) p Z x ≤ 3*(1+3*A)^d := by
  have h1 := (start_le p).trans hx
  have hv : 1 ≤ (1+3*A)^d := one_le_pow₀ (by linarith)
  have hs : 0 ≤ stop p x ∧ stop p x ≤ 1 := by unfold stop; split_ifs <;> norm_num
  unfold kernel
  split
  next hn =>
    obtain ⟨hnn,hc⟩ := ih (!p) hn (child hn hz) ((child_smaller p hx hz).trans ha)
    have hp := (start_le (!p)).trans hn
    have hl : 0 ≤ 2/(x-1) := div_nonneg (by norm_num) (by linarith)
    have hu : 2/(x-1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact ⟨add_nonneg hs.1 (mul_nonneg hl hnn), by
      linarith [mul_le_mul hu hc hnn (by norm_num : (0:ℝ) ≤ 2), hs.2]⟩
  next => constructor <;> linarith [hs.1,hs.2]

lemma interval {d : ℕ} {A : ℝ} (ih : Small d A) (p : Bool) {Z y : ℝ}
    (hy : (start p : ℝ) ≤ y) (hz : y ≤ Z) (ha : Z ≤ A) :
    IntervalIntegrable (kernel (paths d) p Z) volume y Z := by
  refine (intervalIntegrable_const (c := 3*(1+3*A)^d)).mono_fun'
    (km d p Z).aestronglyMeasurable ?_
  rw [uIoc_of_le hz]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  obtain ⟨h0,hb⟩ := crude ih p (hy.trans hx.1.le) hx.2 ha
  simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using hb

lemma simple (d : ℕ) (A : ℝ) : Small d A := by
  induction d with
  | zero => intro p Z y hy hz ha; simp [paths]
  | succ d ih =>
    intro p Z y hy hz ha
    have h1 := (start_le p).trans hy
    have hA : 0 ≤ A := by linarith
    have hc (x : ℝ) (h : x ∈ Icc y Z) := crude ih p (hy.trans h.1) h.2 ha
    rw [paths, ← intervalIntegral.integral_of_le hz]
    refine ⟨intervalIntegral.integral_nonneg hz (fun x h => (hc x h).1), ?_⟩
    apply (intervalIntegral.integral_mono_on hz (interval ih p hy hz ha)
      (intervalIntegrable_const (c := 3*(1+3*A)^d)) (fun x h => (hc x h).2)).trans
    rw [intervalIntegral.integral_const, smul_eq_mul, pow_succ]
    calc
      _ ≤ A*(3*(1+3*A)^d) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by linarith [show 0 ≤ (1+3*A)^d by positivity]

lemma integrable (d : ℕ) (p : Bool) {Z y : ℝ} (hy : (start p : ℝ) ≤ y) (hz : y ≤ Z) :
    IntegrableOn (kernel (paths d) p Z) (Icc y Z) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hz).mp
    (interval (simple d Z) p hy hz le_rfl)

/-- Every mark decreases the scaled budget by at least one. -/
theorem stabilizes (d : ℕ) : ∀ m : ℕ, d ≤ m → ∀ (p : Bool) {Z y : ℝ},
    (start p : ℝ) ≤ y → y ≤ Z → Z ≤ d → paths m p Z y = paths d p Z y := by
  induction d with
  | zero =>
    intro m _ p Z y hy hz ha
    norm_num at ha
    linarith [(start_le p).trans hy]
  | succ d ih =>
    rintro (_|m) hm p Z y hy hz ha
    · omega
    rw [paths, paths]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [kernel]
    split
    next hn =>
      have h1 := (start_le p).trans (hy.trans hx.1.le)
      have hs : Z*(x-1)/x ≤ d := by
        rw [div_le_iff₀ (by linarith)]
        push_cast at ha
        nlinarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ x by linarith), hx.2]
      rw [ih m (by omega) _ hn (child hn hx.2) hs]
    next => rfl

theorem comparison (d : ℕ) :
    ∀ p : Bool, ∀ {Z y : ℝ}, (start p : ℝ) ≤ y → y ≤ Z → paths d p Z y ≤ bound p Z y := by
  induction d with
  | zero => exact fun p _ _ hy hz => bound_nn p hy hz
  | succ d ih =>
    intro p Z y hy hz
    have h0 : 0 < y := lt_of_lt_of_le zero_lt_one ((start_le p).trans hy)
    have hm : ContinuousOn (fun y => -bound p Z y) (Icc y Z) :=
      (bound_cont p Z).neg.mono (fun _ h => hy.trans h.1)
    have hd (x : ℝ) (hx : x ∈ Ioo y Z) :
        HasDerivWithinAt (fun u => -bound p Z u) (flux p Z x) (Ioi x) x :=
      d_bound p (h0.trans hx.1) (h0.trans_le hz)
    have hdom (x : ℝ) (hx : x ∈ Ioo y Z) :
        kernel (paths d) p Z x ≤ flux p Z x := by
      apply le_trans _ (dominates p (hy.trans hx.1.le) hx.2.le)
      unfold kernel
      split
      next h =>
        have hx' := (start_le (!p)).trans h
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _ h (child h hx.2.le))
          (div_nonneg (by norm_num) (by linarith)))
      next => exact le_rfl
    rw [paths, ← intervalIntegral.integral_of_le hz]
    have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hz hm hd
      (integrable d p hy hz) hdom
    exact h.trans (by linarith only [bound_nn p (hy.trans hz) le_rfl])

lemma power : (332:ℝ)^(32/25:ℝ) ≤ 1688 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (n := 25) (by decide)).mp
  rw [← Real.rpow_mul_natCast (by norm_num), show (32/25:ℝ) * (↑(25:ℕ)) = ↑(32:ℕ) by norm_num,
    Real.rpow_natCast]
  norm_num

/-- Starting at the upper limit z = 0.182 with budget 0.546 and
smallest allowed endpoint 0.000549, the normalized integral is below
777 at every finite truncation. -/
theorem path_bound (d : ℕ) :
    paths d false (0.546/0.000549) 3 / 3 < 777 := by
  have h := comparison d false (y := 3) (Z := 0.546/0.000549) (by norm_num [start]) (by norm_num)
  have hf : ⌊(3:ℝ)⌋₊ = 3 := Nat.floor_eq_on_Ico 3 3 (by norm_num)
  have hg := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 0.546/0.000549/3)
    (by norm_num : (0.546:ℝ)/0.000549/3 ≤ 332) (by norm_num : (0:ℝ) ≤ 32/25)
  norm_num [bound, gain, corr, curve, hf, main, aux, zero, Row.val] at h
  linarith only [hg.trans power,h]

end Gap287.Path

/- SwitchBase -/
/- Logarithmic conditions for the complementary divisor estimate. -/

namespace Gap287.Switch
open Finset
open scoped Classical

def mark (V : ℝ) (m : ℕ) := Real.log m / V

def rough (V : ℝ) (m : ℕ) (t : ℝ) := ∀ p ∈ m.primeFactors, t ≤ mark V p

theorem mark_mul (V : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    mark V (m*n) = mark V m + mark V n := by
  unfold mark
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

theorem rough_of_dvd {V t : ℝ} {m n : ℕ} (hn : 0 < n) (hd : m ∣ n)
    (hr : rough V n t) : rough V m t :=
  fun p hp => hr p (Nat.primeFactors_mono hd hn.ne' hp)

theorem rough_mul {V t : ℝ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h1 : rough V m t) (h2 : rough V n t) : rough V (m*n) t := by
  intro p hp
  rw [Nat.primeFactors_mul hm.ne' hn.ne', mem_union] at hp
  exact hp.elim (h1 p) (h2 p)

def harmonic (s : Finset ℕ) := ∑ d ∈ s, 1/(d:ℝ)

/-- Short harmonic sums. The upper alternative permits the unit alone
when it lies below the first possible prime. -/
def Short (V : ℝ) : Prop :=
  ∀ (t l u : ℝ) (s : Finset ℕ), 0.00055 ≤ t → t ≤ 0.182 → l ≤ u → u ≤ 1 →
  (∀ d ∈ s, 0 < d ∧ rough V d t ∧ l ≤ mark V d ∧ mark V d ≤ u) →
  t * harmonic s ≤ 1.01*(u-l) + 0.0202*t ∨ (u < t ∧ harmonic s ≤ 1)

end Gap287.Switch

/- FirstBase -/
/- Input to the one-list estimate for the square of the sieve. -/

namespace Gap287.Switch
open Finset
open scoped Classical

def First (V : ℝ) (p : ℕ) (U : Finset ℕ) : Prop :=
  Nat.Prime p ∧ 0.00055 ≤ mark V p ∧ mark V p < 0.182 ∧
  (∀ q ∈ U, Nat.Prime q ∧ mark V p < mark V q ∧ mark V q < 0.182) ∧
  Gap287.RosserPaths.ends 0.546 (mark V p) (U.image (mark V))

def cost (V : ℝ) (p : ℕ) (U : Finset ℕ) : ℝ :=
  (2:ℝ)^U.card / (((p * ∏ q ∈ U, q : ℕ) : ℝ) * mark V p)

end Gap287.Switch

/- PrimeLog -/
/-
# Elementary logarithmic intervals

Use all prime powers to set out disjoint intervals for the primes.
The same estimate controls the full prime-power sum in the recurrence
for short intervals of rough integers.
-/

namespace Gap287.Switch
open Finset ArithmeticFunction

def total (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, Λ d / d

lemma total_mono : Monotone total := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hab)
    (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity))

lemma log_factor_sum (n : ℕ) :
    (n:ℝ) * Real.log n - n ≤ ∑ d ∈ Ioc 0 n, Real.log (d : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), Nat.cast_succ]
    by_cases h : n = 0
    · simp [h]
    have hn : 0 < (n:ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+1)/n)
    rw [Real.log_div (by positivity) hn.ne'] at hlog
    have h1 : Real.log ((n:ℝ)+1) - Real.log n + 1 ≤ ((n:ℝ)+1)/n := by linarith
    rw [le_div_iff₀ hn] at h1
    linarith

lemma log_quotients (n : ℕ) :
    (∑ d ∈ Ioc 0 n, Real.log (d:ℝ)) =
      ∑ d ∈ Ioc 0 n, Λ d * ((n / d : ℕ):ℝ) := by
  simpa only [vonMangoldt_mul_zeta, log_apply] using sum_Ioc_mul_zeta_eq_sum Λ n

lemma lower_log (n : ℕ) : Real.log n - 1 ≤ total n := by
  by_cases hn : n = 0
  · simp [hn, total]
  have h := log_factor_sum n
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  rw [mul_sub, mul_one]
  refine h.trans ?_
  rw [log_quotients, total, mul_sum]
  refine sum_le_sum fun d _ => ?_
  exact (mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg).trans_eq (by ring)

lemma upper_log (n : ℕ) : total n ≤ Real.log n + 7 := by
  by_cases hn : n = 0
  · simp [hn, total]
  have hlog : ∑ d ∈ Ioc 0 n, Real.log (d:ℝ) ≤ (n:ℝ)*Real.log n := by
    calc
      _ ≤ ∑ _d ∈ Ioc 0 n, Real.log n := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨lo,hi⟩ := mem_Ioc.mp hd
        exact Real.log_le_log (by positivity) (by exact_mod_cast hi)
      _ = _ := by simp
  rw [log_quotients] at hlog
  have hpsi := Chebyshev.psi_le_const_mul_self (by positivity : 0 ≤ (n:ℝ))
  unfold Chebyshev.psi at hpsi
  rw [Nat.floor_natCast] at hpsi
  have h4 : Real.log 4 ≤ 3 := by
    simpa only [show (4:ℝ)-1 = 3 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  calc
    _ ≤ ∑ d ∈ Ioc 0 n, (Λ d * ((n/d : ℕ):ℝ) + Λ d) := by
      rw [total, mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hp := (mem_Ioc.mp hd).1
      have hw : (n:ℝ)/d ≤ ((n/d : ℕ):ℝ)+1 := by
        rw [div_le_iff₀ (by positivity), add_mul, one_mul]
        exact_mod_cast (Nat.lt_div_mul_add (a := n) hp).le
      convert (mul_le_mul_of_nonneg_left hw (vonMangoldt_nonneg (n:=d))) using 1 <;> ring
    _ ≤ _ := by
      rw [sum_add_distrib]
      nlinarith only [hpsi,hlog,mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℝ) n)]


lemma before_add {p : ℕ} (hp : 0 < p) :
    total (p-1) + Λ p / p = total p := by
  cases p with
  | zero => omega
  | succ n => exact (sum_Ioc_succ_top (Nat.zero_le n) (fun i => Λ i / (i:ℝ))).symm

lemma before_log {p : ℕ} (hp : 0 < p) : Real.log p - 2 ≤ total (p-1) := by
  have hh : Λ p / p ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact vonMangoldt_le_log.trans
      (by linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (p:ℝ))])
  linarith only [before_add hp, lower_log p, hh]

theorem prime_boxes {V : ℝ} (hv : 10^24 ≤ V) : ∃ a : ℕ → ℝ,
    (∀ p, Nat.Prime p → 0.00055 ≤ mark V p → mark V p < 0.182 →
      mark V p - 80/V ≤ a p ∧ a p + mark V p / p ≤ mark V p) ∧
    (∀ p q, Nat.Prime p → Nat.Prime q → 0.00055 ≤ mark V p → mark V p < mark V q →
      mark V q < 0.182 → a p + mark V p / p ≤ a q) := by
  have hV : 0 < V := by linarith
  let a := fun p => (total (p-1) - 7)/V
  have eq {p : ℕ} (hp : p.Prime) : a p + mark V p / p = (total p - 7)/V := by
    have h := before_add hp.pos
    rw [vonMangoldt_apply_prime hp] at h
    rw [← h]
    unfold mark a
    ring
  refine ⟨a,?_,?_⟩
  · intro p hp _ _
    rw [eq hp]
    unfold a mark
    rw [← sub_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith only [before_log hp.pos]) hV.le,
      div_le_div_of_nonneg_right (by linarith only [upper_log p]) hV.le⟩
  · intro p q hp hq _ hm _
    have hl : p < q := by
      by_contra! h
      exact hm.not_ge (div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast h)) hV.le)
    rw [eq hp]
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (total_mono (show p ≤ q - 1 by omega)) _) hV.le

/-- Every finite selection of prime powers in an interval, each
weighted by the logarithm of its base prime. -/
theorem mangoldt_interval {V a b : ℝ} (hv : 0 < V) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d ∧ a ≤ mark V d ∧ mark V d ≤ b) :
    (∑ d ∈ s, (Λ d / d)/V) ≤ (b-a) + 10/V := by
  by_cases h : s.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact add_nonneg (sub_nonneg.mpr hab) (by positivity)
  let p := s.min' h
  let q := s.max' h
  have hp : p ∈ s := min'_mem _ h
  have hq : q ∈ s := max'_mem _ h
  have ap := hs p hp
  have bq := hs q hq
  have hpd := ap.1
  have hpq : p ≤ q := min'_le _ _ hq
  have hd : Disjoint (Ioc 0 (p-1)) s := by
    refine disjoint_left.mpr fun d hd hs => ?_
    have h1 : p ≤ d := min'_le _ _ hs
    have h2 := (mem_Ioc.mp hd).2
    omega
  have m : Ioc 0 (p - 1) ∪ s ⊆ Ioc 0 q := by
    intro d hd
    rcases mem_union.mp hd with h|h
    · rw [mem_Ioc] at h ⊢
      omega
    · exact mem_Ioc.mpr ⟨(hs d h).1,le_max' _ _ h⟩
  have bound : total (p-1) + (∑ d ∈ s, Λ d / d) ≤ total q := by
    rw [total, ← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg m
      (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
  have h1 := (le_div_iff₀ hv).mp ap.2.1
  have h2 := (div_le_iff₀ hv).mp bq.2.2
  rw [← sum_div, div_le_iff₀ hv, add_mul, div_mul_cancel₀ _ hv.ne']
  linarith only [bound, before_log ap.1, upper_log q,h1,h2]

end Gap287.Switch

/- Rough -/
/- # Harmonic mass of rough numbers on a short interval -/

namespace Gap287.Switch
open Finset ArithmeticFunction
open scoped Classical

lemma rough_min {V t : ℝ} (hv : 0 < V) {n : ℕ} (hn : 1 < n) (h : rough V n t) :
    t ≤ mark V n := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hn' : 0 < n := by omega
  exact (h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn'.ne'⟩)).trans
    (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast Nat.le_of_dvd hn' hd)) hv.le)

lemma mark_nonneg {V : ℝ} (hv : 0 < V) (n : ℕ) : 0 ≤ mark V n :=
  div_nonneg (Real.log_natCast_nonneg _) hv.le

lemma split_log {d : ℕ} (_hd : 0 < d) (V : ℝ) :
    mark V d * (1 / d) =
    ∑ b ∈ d.divisors.filter (1 < ·), ((Λ b / b) / V) * (1 / ((d/b:ℕ):ℝ)) := by
  have hu : ∑ b ∈ d.divisors.filter (1 < ·), Λ b = Real.log d := by
    rw [← vonMangoldt_sum]
    apply sum_subset (filter_subset _ _)
    intro b hb hx
    have hh := Nat.pos_of_mem_divisors hb
    have : b = 1 := by
      simp only [mem_filter, hb, true_and] at hx
      omega
    simp [this]
  unfold mark
  rw [← hu, sum_div, sum_mul]
  apply sum_congr rfl
  intro b hb
  have hb' := (mem_filter.mp hb).1
  have hp := Nat.pos_of_mem_divisors hb'
  have mul : (b:ℝ) * ((d/b:ℕ):ℝ) = d := by exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hb').1
  conv_lhs => rw [← mul]
  ring


/-- Remove one prime power and sum over the complementary divisor first. -/
lemma remove_factor {V t a b : ℝ} (hv : 0 < V) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d ∧ rough V d t ∧ a ≤ mark V d ∧ mark V d ≤ b) :
    ∃ e : Finset ℕ, (∀ l ∈ e, 0 < l ∧ rough V l t ∧ mark V l ≤ b-t) ∧
      a * harmonic s ≤ (b-a+10/V) * harmonic e := by
  let r := s.sigma (fun d => d.divisors.filter (1 < ·))
  let f := fun w : Σ _ : ℕ, ℕ => w.1 / w.2
  let e := r.image f
  have info {w : Σ _ : ℕ, ℕ} (hw : w ∈ r) :
      w.1 ∈ s ∧ 1 < w.2 ∧ w.2 ∣ w.1 ∧ 0 < f w ∧
      rough V (f w) t ∧ mark V w.1 = mark V w.2 + mark V (f w) := by
    obtain ⟨hd,hb⟩ := mem_sigma.mp hw
    obtain ⟨hdiv,hb1⟩ := mem_filter.mp hb
    have dvd := (Nat.mem_divisors.mp hdiv).1
    obtain ⟨hpos,hr,_⟩ := hs _ hd
    have hp := Nat.pos_of_mem_divisors hdiv
    have hl : 0 < f w := Nat.div_pos (Nat.le_of_dvd hpos dvd) hp
    refine ⟨hd,hb1,dvd,hl,rough_of_dvd hpos (Nat.div_dvd_of_dvd dvd) hr,?_⟩
    rw [← mark_mul V hp hl, show w.2 * f w = w.1 from Nat.mul_div_cancel' dvd]
  refine ⟨e, ?_, ?_⟩
  · intro l hl
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hl
    obtain ⟨hd,hb,dvd,hp,hr,hlog⟩ := info hw
    obtain ⟨hpos,hrd,_,hu⟩ := hs _ hd
    exact ⟨hp,hr,by linarith only [hlog,hu,rough_min hv hb (rough_of_dvd hpos dvd hrd)]⟩
  let g := fun w : Σ _ : ℕ, ℕ => (Λ w.2 / w.2 / V) * (1 / (f w : ℝ))
  have base : a * harmonic s ≤ ∑ w ∈ r, g w := by
    rw [harmonic, mul_sum]
    calc
      _ ≤ ∑ d ∈ s, mark V d * (1/d) :=
        sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hs d hd).2.2.1 (by positivity)
      _ = _ := by
        unfold r g f
        rw [← sum_sigma' _ _ (fun d b => (Λ b / b / V) * (1 / ((d/b:ℕ):ℝ)))]
        exact sum_congr rfl fun d hd => split_log (hs d hd).1 V
  have hm : ∀ w ∈ r, f w ∈ e := fun w hw => mem_image_of_mem _ hw
  refine base.trans ?_
  rw [← sum_fiberwise_of_maps_to hm g,harmonic,mul_sum]
  apply sum_le_sum
  intro l hl
  let tset := r.filter fun w => f w = l
  have hinj : Set.InjOn (fun w : Σ _ : ℕ, ℕ => w.2) (↑tset : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨d,b⟩ hw ⟨d',b'⟩ hw' he
    obtain ⟨hw,hf⟩ := mem_filter.mp hw
    obtain ⟨hw',hf'⟩ := mem_filter.mp hw'
    have e1 : b*l = d := hf ▸ Nat.mul_div_cancel' (info hw).2.2.1
    have e2 : b'*l = d' := hf' ▸ Nat.mul_div_cancel' (info hw').2.2.1
    change b = b' at he
    rw [he] at e1
    rw [he,← e1,← e2]
  have bound := mangoldt_interval hv (sub_le_sub_right hab (mark V l))
    (tset.image fun w => w.2) (by
      intro d hd
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
      obtain ⟨hr,hf⟩ := mem_filter.mp hw
      obtain ⟨hd,hb,_,_,_,hlog⟩ := info hr
      rw [hf] at hlog
      obtain ⟨_,_,hlo,hhi⟩ := hs _ hd
      exact ⟨by omega, by linarith, by linarith⟩)
  rw [sum_image hinj,sub_sub_sub_cancel_right] at bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ 1/(l:ℝ)))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun w hw => by unfold g; rw [(mem_filter.mp hw).2])


/-- Intervals whose left edge is at least the roughness threshold. -/
def Band (V t B : ℝ) : Prop :=
  ∀ (l u : ℝ) (s : Finset ℕ), t ≤ l → l ≤ u → u ≤ 1 → u ≤ B →
    (∀ d ∈ s, 0 < d ∧ rough V d t ∧ l ≤ mark V d ∧ mark V d ≤ u) →
      t * harmonic s ≤ 1.01*(u-l) + 0.0202*t

lemma at_unit {V t B l u : ℝ} {s : Finset ℕ}
    (hv : 0 < V) (ht : 0 < t) (band : Band V t B)
    (hlu : l ≤ u) (hu : u ≤ 1) (hb : u ≤ B)
    (hs : ∀ d ∈ s, 0 < d ∧ rough V d t ∧ l ≤ mark V d ∧ mark V d ≤ u) :
    t * harmonic s ≤ 1.01*(u-l) + 0.0202*t ∨ (u < t ∧ harmonic s ≤ 1) := by
  by_cases ult : u < t
  · right
    refine ⟨ult,?_⟩
    have sub : s ⊆ {1} := by
      intro d hd
      obtain ⟨hp,hr,_,hi⟩ := hs d hd
      have hn : ¬ 1 < d := fun h => (rough_min hv h hr).not_gt (hi.trans_lt ult)
      exact mem_singleton.mpr (by omega)
    calc
      harmonic s ≤ harmonic {1} :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
      _ = 1 := by simp [harmonic]
  have tu := not_lt.mp ult
  left
  have hsplit : harmonic s = harmonic (s.erase 1) + (if 1 ∈ s then 1 else 0) := by
    by_cases h : 1 ∈ s
    · rw [if_pos h]
      exact (show harmonic (s.erase 1) + 1 = harmonic s by
        simpa only [harmonic,Nat.cast_one, div_one] using
          (sum_erase_add _ (fun n : ℕ => 1/(n:ℝ)) h)).symm
    · rw [if_neg h, erase_eq_of_notMem h,add_zero]
  have middle (d : ℕ) (hd : d ∈ s.erase 1) :
      0 < d ∧ rough V d t ∧ max t l ≤ mark V d ∧ mark V d ≤ u := by
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    obtain ⟨hp,hr,lo,hi⟩ := hs d hd
    exact ⟨hp,hr,max_le (rough_min hv (by omega) hr) lo,hi⟩
  have bound := band _ _ _ (le_max_left t l) (max_le tu hlu) hu hb middle
  rw [hsplit]
  split
  next h =>
    have h0 := (hs _ h).2.2.1
    simp only [mark,Nat.cast_one,Real.log_one,zero_div] at h0
    linarith only [h0,bound,ht,le_max_left t l]
  next => linarith only [bound, le_max_right t l]


lemma band_top {V t a u B : ℝ} (hv : 10^24 ≤ V) (ht : 0.00055 ≤ t)
    (band : Band V t B) (ha : t ≤ a) (hau : a ≤ u)
    (hl : u-a ≤ t/100) (hu : u ≤ 1) (hb : u-t ≤ B)
    (s : Finset ℕ)
    (hs : ∀ d ∈ s, 0 < d ∧ rough V d t ∧ a ≤ mark V d ∧ mark V d ≤ u) :
    t * harmonic s ≤ 1.01*(t/100) := by
  have vp : 0 < V := by linarith
  have tp : 0 < t := by linarith
  have ap : 0 < a := tp.trans_le ha
  obtain ⟨e,he,hh⟩ := remove_factor vp hau s hs
  have he' : t * harmonic e ≤ 1.01*a - 0.01*t := by
    have bound := at_unit vp tp band (sub_nonneg.mpr (ha.trans hau))
      (by linarith only [tp,hu]) hb (s := e)
      (fun d hd => ⟨(he d hd).1,(he d hd).2.1,mark_nonneg vp _,(he d hd).2.2⟩)
    rcases bound with h|⟨_,h⟩
    · linarith only [h,hl,tp]
    · linarith only [mul_le_mul_of_nonneg_left h tp.le,ha]
  have small : 10/V ≤ (0.0000000000001:ℝ) := by
    rw [div_le_iff₀ vp]
    linarith only [hv]
  have hle : u-a+10/V ≤ t/100+0.0000000000001 := by linarith only [hl,small]
  have hnn : 0 ≤ harmonic e := sum_nonneg fun _ _ => by positivity
  apply le_of_mul_le_mul_left _ ap
  calc
    _ = t*(a*harmonic s) := by ring
    _ ≤ t*((u-a+10/V)*harmonic e) := mul_le_mul_of_nonneg_left hh tp.le
    _ = (u-a+10/V)*(t*harmonic e) := by ring
    _ ≤ (t/100+0.0000000000001)*(1.01*a-0.01*t) :=
      mul_le_mul hle he' (by positivity) (by positivity)
    _ ≤ _ := by
      nlinarith only [sq_nonneg (t-0.00055),ht, hau.trans hu]


theorem band {V t : ℝ} (hv : 10^24 ≤ V) (ht : 0.00055 ≤ t) (n : ℕ) :
    Band V t (n*(t/100)) := by
  induction n with
  | zero =>
    intro l u s hl h hu hb _
    rw [Nat.cast_zero] at hb
    linarith
  | succ n ih =>
    intro l u s hl h hu hb hs
    rw [Nat.cast_succ] at hb
    have bn : u-t ≤ (n:ℝ)*(t/100) := by linarith only [hb,ht]
    by_cases small : u-l ≤ t/100
    · have htop := band_top hv ht ih hl h small hu bn s hs
      linarith only [htop,h,ht]
    let a := u-t/100
    have la : l ≤ a := by unfold a; linarith only [small]
    have au : a ≤ u := by unfold a; linarith only [ht]
    let pred := fun d => mark V d ≤ a
    have lo : t * harmonic (s.filter pred) ≤ 1.01*(a-l)+0.0202*t := by
      refine ih _ _ _ hl la (au.trans hu) (by unfold a; linarith only [hb]) ?_
      intro d hd
      obtain ⟨hd,hp⟩ := mem_filter.mp hd
      exact ⟨(hs d hd).1,(hs d hd).2.1,(hs d hd).2.2.1,hp⟩
    have hi : t * harmonic (s.filter (fun d => ¬ pred d)) ≤ 1.01*(t/100) := by
      refine band_top hv ht ih (hl.trans la) au (by unfold a; linarith) hu bn _ ?_
      intro d hd
      obtain ⟨hd,hp⟩ := mem_filter.mp hd
      exact ⟨(hs d hd).1,(hs d hd).2.1,le_of_not_ge hp,(hs d hd).2.2.2⟩
    have eq : harmonic (s.filter pred) + harmonic (s.filter (fun d => ¬ pred d)) =
        harmonic s := sum_filter_add_sum_filter_not _ _ _
    rw [← eq, mul_add]
    unfold a at lo
    linarith only [lo,hi]

/-- A uniform bound for every finite selection, including the possible unit. -/
theorem short {V : ℝ} (hv : 10^24 ≤ V) : Short V := by
  intro t l u s ht _ hu hup hs
  refine at_unit (by linarith only [hv]) (by linarith only [ht]) (band hv ht 200000)
    hu hup ?_ hs
  norm_num
  linarith only [ht,hup]

end Gap287.Switch

/- Switch -/
/-
# Replacing a long divisor by its short complement

The short-interval input concerns ordinary harmonic sums of rough
integers. The measure on the finite sample may be arbitrary, subject
only to the cofactor bound used in the estimates reduction.
-/

namespace Gap287.Switch
open Finset
open scoped Classical

/-- Both intervals end above t whenever both are present. The total
length increases only by the two endpoint errors in v(L). -/
theorem intervals {V t R a c : ℝ} (short : Short V)
    (ht : 0.00055 ≤ t) (hu : t ≤ 0.182)
    (hR : 0.454 ≤ R) (hR1 : R ≤ 1) (hd : c = a+2*t) (s r : Finset ℕ)
    (hs : ∀ d ∈ s, 0 < d ∧ rough V d t ∧ a ≤ mark V d ∧
        mark V d ≤ min c (R/2))
    (hr : ∀ d ∈ r, 0 < d ∧ rough V d t ∧ R-c-1/10^12 ≤ mark V d ∧
        mark V d ≤ R-max a (R/2)+1/10^12 ∧ R/2 < c) :
    harmonic s + harmonic r ≤ 2.10 := by
  have ht0 : 0 < t := by linarith
  have hhalf : t < R/2 := by linarith
  have hr' : ∀ d ∈ r, 0 < d ∧ rough V d t ∧ R-c-1/10^12 ≤ mark V d ∧
      mark V d ≤ R-max a (R/2)+1/10^12 :=
    fun d h => ⟨(hr d h).1,(hr d h).2.1,(hr d h).2.2.1,(hr d h).2.2.2.1⟩
  by_cases hlow : c ≤ R/2
  · have he : r = ∅ := eq_empty_iff_forall_notMem.mpr fun d h => hlow.not_gt (hr d h).2.2.2.2
    rw [he, show harmonic ∅ = 0 by simp [harmonic], add_zero]
    rw [min_eq_left hlow] at hs
    have h := short t a c s ht hu (by linarith) (by linarith) hs
    rcases h with h | h
    · apply (mul_le_mul_iff_right₀ ht0).mp
      linarith
    · linarith [h.2]
  by_cases hhi : R/2 < a
  · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun d h =>
      hhi.not_ge ((hs d h).2.2.1.trans ((hs d h).2.2.2.trans (min_le_right ..)))
    rw [he, show harmonic ∅ = 0 by simp [harmonic], zero_add]
    rw [max_eq_left hhi.le] at hr'
    have h := short t (R-c-1/10^12) (R-a+1/10^12) r ht hu (by linarith) (by linarith) hr'
    rcases h with h | h
    · apply (mul_le_mul_iff_right₀ ht0).mp
      linarith
    · linarith [h.2]
  rw [max_eq_right (le_of_not_gt hhi)] at hr'
  rw [min_eq_right (le_of_not_ge hlow)] at hs
  have hx := short t a (R/2) s ht hu (by linarith) (by linarith) hs
  have hy := short t (R-c-1/10^12) (R-R/2+1/10^12) r ht hu (by linarith) (by linarith) hr'
  apply (mul_le_mul_iff_right₀ ht0).mp
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · linarith
    · linarith [hy.1]
  · linarith [hx.1]

def Counts (V : ℝ) (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ) (T : ℝ) : Prop :=
  ∀ (m : ℕ) (r : ℝ), 0 < m → rough V m 0.00055 → 0.00055 ≤ r → r ≤ 0.1001 → mark V m ≤ 0.774 →
    (∑ n ∈ s, if m ∣ f n ∧ rough V (f n / m) r then w n else 0) ≤ 0.95/(m*r)*T

def hit (V t : ℝ) (m : ℕ) (f : ℕ → ℕ) (E : Finset ℕ) (n : ℕ) :=
  E.filter fun d => m*d ∣ f n ∧ rough V (f n/(m*d)) t

variable {V t T : ℝ} {s : Finset ℕ} {w : ℕ → ℝ} {f : ℕ → ℕ} {m : ℕ}

theorem counting (hc : Counts V s w f T) (ht : 0.00055 ≤ t) (hu : t ≤ 0.1001)
    (hm : 0 < m) (hmr : rough V m 0.00055) (hb : mark V m < 0.546)
    (E : Finset ℕ) (hE : ∀ d ∈ E, 0 < d ∧ rough V d t ∧
      mark V d ≤ (1-mark V m)/2 + 1/10^12) :
    (∑ n ∈ s, w n * ((hit V t m f E n).card : ℝ)) ≤ 0.95/(m*t)*T * harmonic E := by
  have ht' : 0 < t := by linarith
  simp only [hit, ← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm, harmonic, mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hd0, hr, hv⟩ := hE d hd
  have hmr' := rough_mul hm hd0 hmr (fun p h => ht.trans (hr p h))
  have hmv : mark V (m*d) ≤ 0.774 := by rw [mark_mul V hm hd0]; linarith
  apply (hc (m*d) t (by positivity) hmr' ht hu hmv).trans_eq
  push_cast
  field_simp

theorem complement {N d : ℕ} (hN : 0 < N) (hR : rough V N t) (h : m*d ∣ N) :
    0 < N/(m*d) ∧ m*(N/(m*d)) ∣ N ∧
    rough V (N/(m*d)) t ∧ rough V (N/(m*(N/(m*d)))) t ∧
    mark V m + mark V d + mark V (N/(m*d)) = mark V N := by
  have he := Nat.mul_div_cancel' h
  have hp : 0 < m*d := Nat.pos_of_dvd_of_pos h hN
  have hp' := Nat.div_pos (Nat.le_of_dvd hN h) hp
  have hd : m*(N/(m*d)) ∣ N := ⟨d, by rw [mul_right_comm, he]⟩
  refine ⟨hp', hd, rough_of_dvd hN (Nat.div_dvd_of_dvd h) hR,
    rough_of_dvd hN (Nat.div_dvd_of_dvd hd) hR, ?_⟩
  have hm := Nat.pos_of_dvd_of_pos (dvd_mul_right m d) hp
  have hd' := Nat.pos_of_dvd_of_pos (dvd_mul_left d m) hp
  rw [← mark_mul V hm hd', ← mark_mul V hp hp', he]

theorem complement_injective {N : ℕ} (hN : 0 < N) (hm : 0 < m) :
    Set.InjOn (fun d => N/(m*d)) {d | m*d ∣ N} := by
  intro d hd e he hdv
  change N/(m*d) = N/(m*e) at hdv
  have hp := Nat.div_pos (Nat.le_of_dvd hN he) (Nat.pos_of_dvd_of_pos he hN)
  have hg := Nat.mul_div_cancel' hd
  rw [hdv] at hg
  exact Nat.eq_of_mul_eq_mul_left hm
    (Nat.eq_of_mul_eq_mul_right hp (hg.trans (Nat.mul_div_cancel' he).symm))

/-- Each element of ds n divides the remaining cofactor and falls in a
given window of width 2t. The second list is recovered from that divisor.
The sample itself need only be t-rough on the nonempty fibers. -/
theorem switched (hv : 0 < V) (short : Short V)
    (hw : ∀ n ∈ s, 0 ≤ w n) (hT : 0 < T) (hc : Counts V s w f T)
    (hf : ∀ n ∈ s, 2 ≤ f n ∧ |mark V (f n) - 1| ≤ 1/10^12)
    (ht : 0.00055 ≤ t) (hu : t ≤ 0.1001)
    (hm : 0 < m) (hmr : rough V m 0.00055) (hb : mark V m < 0.546)
    (a : ℝ) (ds : ℕ → Finset ℕ)
    (hd : ∀ n ∈ s, ∀ d ∈ ds n, m*d ∣ f n ∧ rough V (f n) t ∧ a ≤ mark V d ∧
       mark V d ≤ a+2*t) :
    (∑ n ∈ s, w n * ((ds n).card : ℝ)) ≤ 0.95/(m*t)*T * 2.10 := by
  let R := 1 - mark V m
  have hR : 0.454 ≤ R := by unfold R; linarith
  have hR1 : R ≤ 1 := sub_le_self _ (div_nonneg (Real.log_natCast_nonneg m) hv.le)
  let c := a+2*t
  let ambient := Icc 1 (∑ n ∈ s, f n)
  let low := ambient.filter (fun d => 0 < d ∧ rough V d t ∧ a ≤ mark V d ∧
        mark V d ≤ min c (R/2))
  let high := ambient.filter (fun d => 0 < d ∧ rough V d t ∧ R-c-1/10^12 ≤ mark V d ∧
        mark V d ≤ R-max a (R/2)+1/10^12 ∧ R/2 < c)
  have hlim := intervals (a := a) (c := c) short ht (by linarith) hR hR1 rfl low high
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2)
  have hlo := counting hc ht hu hm hmr hb low fun d h => by
    obtain ⟨_,h1,h2,_,h3⟩ := mem_filter.mp h
    refine ⟨h1,h2,(h3.trans (min_le_right ..)).trans ?_⟩
    exact le_add_of_nonneg_right (by norm_num)
  have hhi := counting hc ht hu hm hmr hb high fun d h => by
    obtain ⟨_,h1,h2,_,h3,_⟩ := mem_filter.mp h
    refine ⟨h1,h2,h3.trans ?_⟩
    change R - max a (R/2) + 1/10^12 ≤ R/2 + 1/10^12
    linarith only [le_max_right a (R/2)]
  have ht' : 0 < t := by linarith
  have hfinal := mul_le_mul_of_nonneg_left hlim (show 0 ≤ 0.95/(m*t)*T by positivity)
  rw [mul_add] at hfinal
  apply le_trans _ ((add_le_add hlo hhi).trans hfinal)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hN : 0 < f n := lt_of_lt_of_le (by decide : 0 < 2) (hf n hn).1
  have hall {z : ℕ} (hz : z ∣ f n) : z ∈ ambient :=
    mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hz hN,
      (Nat.le_of_dvd hN hz).trans (single_le_sum (f := f) (fun i _ => Nat.zero_le _) hn)⟩
  let pred := fun d => mark V d ≤ R/2
  have h1 : (ds n).filter pred ⊆ hit V t m f low n := by
    intro d hd'
    obtain ⟨hdn, hdv⟩ := mem_filter.mp hd'
    obtain ⟨hmd, hrough, hlo1, hhi1⟩ := hd n hn d hdn
    have hdd := (dvd_mul_left d m).trans hmd
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hall hdd,Nat.pos_of_dvd_of_pos hdd hN,
      rough_of_dvd hN hdd hrough,hlo1,le_min hhi1 hdv⟩,hmd,
      rough_of_dvd hN (Nat.div_dvd_of_dvd hmd) hrough⟩
  have h2 : ((ds n).filter (fun d => ¬pred d)).card ≤ (hit V t m f high n).card := by
    apply card_le_card_of_injOn (fun d => f n/(m*d))
    · intro d hd'
      obtain ⟨hdn, hdv⟩ := mem_filter.mp hd'
      change ¬mark V d ≤ R/2 at hdv
      obtain ⟨hmd, hrough, hlo1, hhi1⟩ := hd n hn d hdn
      obtain ⟨hp,hdv',hr,hr',hv'⟩ := complement hN hrough hmd
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hall (Nat.div_dvd_of_dvd hmd),
        hp, hr, ?_, ?_, lt_of_lt_of_le (lt_of_not_ge hdv) hhi1⟩,hdv',hr'⟩
      · have hsize := (abs_le.mp (hf n hn).2).1
        unfold c R
        linarith only [hv',hhi1,hsize]
      · have hsize := (abs_le.mp (hf n hn).2).2
        have hmax := max_le hlo1 (lt_of_not_ge hdv).le
        unfold R at *
        linarith only [hv',hmax,hsize]
    · exact (complement_injective hN hm).mono fun d h => (hd n hn d (mem_filter.mp h).1).1
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw n hn)
  exact_mod_cast (card_filter_add_card_filter_not (s := ds n) pred).symm.le.trans
    (add_le_add (card_le_card h1) h2)

end Gap287.Switch

/- Pairs -/
/-
# Counting both lists by the first list and a short divisor

The sample-wise square counts ordered pairs of survivors. To count a
second survivor, specify its intersection with the first survivor and
the product of its new primes. No squarefreeness of the full integer
and no restriction on the size of the union are needed.
-/

namespace Gap287.Switch.Count
open Finset
open scoped Classical

variable {V : ℝ} {L p : ℕ} {U : Finset ℕ}

lemma mark_inj (hv : 0 < V) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (he : mark V p = mark V q) : p = q :=
  Nat.cast_injective (R := ℝ) (Real.log_injOn_pos (Nat.cast_pos.mpr hp : (0:ℝ) < p)
    (Nat.cast_pos.mpr hq : (0:ℝ) < q) ((div_left_inj' hv.ne').mp he))

lemma mark_prod (V : ℝ) {s : Finset ℕ} (hs : ∀ q ∈ s, 0 < q) :
    mark V (∏ q ∈ s, q) = ∑ q ∈ s, mark V q := by
  have h (q : ℕ) (hq : q ∈ s) : (q:ℝ) ≠ 0 := (Nat.cast_pos.mpr (hs q hq)).ne'
  unfold mark
  rw [Nat.cast_prod, Real.log_prod h, sum_div]

lemma budget (hv : 0 < V) (h : First V p U) :
    mark V p + ∑ q ∈ U, mark V q < 0.546 ∧
    0.546 ≤ (∑ q ∈ U, mark V q) + 3 * mark V p := by
  obtain ⟨_,_,hu,hq,hleg,he,hend⟩ := h
  have hi : Set.InjOn (mark V) ↑U :=
    fun _ ha _ hb hab => mark_inj hv (hq _ ha).1.pos (hq _ hb).1.pos hab
  have hm : ∀ x ∈ U.image (mark V), mark V p < x := by
    intro x hx
    obtain ⟨q,hq',rfl⟩ := mem_image.mp hx
    exact (hq _ hq').2.1
  have hb := RosserPaths.room (b := 0.546) (by linarith) hm hleg he
  rw [sum_image hi] at hend hb
  exact ⟨by linarith, hend⟩

def base (p : ℕ) (U : Finset ℕ) : ℕ := p * ∏ q ∈ U, q

lemma base_bounds (hv : 0 < V) (h : First V p U) :
    0 < base p U ∧ rough V (base p U) 0.00055 ∧ mark V (base p U) < 0.546 := by
  have hU : ∀ q ∈ U, Nat.Prime q := fun q hq => (h.2.2.2.1 q hq).1
  have hU' : ∀ q ∈ U, 0 < q := fun q hq => (hU q hq).pos
  have hp : 0 < p := h.1.pos
  have prod : 0 < ∏ q ∈ U, q := prod_pos hU'
  refine ⟨Nat.mul_pos hp prod, rough_mul hp prod ?_ ?_, ?_⟩
  · simpa only [rough, h.1.primeFactors, mem_singleton, forall_eq] using h.2.1
  · intro q hq
    rw [Nat.primeFactors_prod hU] at hq
    exact h.2.1.trans (h.2.2.2.1 q hq).2.1.le
  · rw [base, mark_mul V hp prod, mark_prod V hU']
    exact (budget hv h).1

def marks (V : ℝ) (L : ℕ) : Finset ℝ :=
  (L.primeFactors.image (mark V)).filter (· < 0.182)

def survivors (V : ℝ) (L : ℕ) : Finset (ℕ × Finset ℕ) :=
  (L.primeFactors ×ˢ L.primeFactors.powerset).filter fun x =>
    First V x.1 x.2 ∧ rough V L (mark V x.1)

lemma survive_iff {y : ℕ × Finset ℕ} :
    y ∈ survivors V L ↔ y.1 ∈ L.primeFactors ∧ y.2 ⊆ L.primeFactors ∧
    First V y.1 y.2 ∧ rough V L (mark V y.1) := by
  simp [survivors, and_assoc]

lemma same_prime (hv : 0 < V) {x y : ℕ × Finset ℕ}
    (hx : x ∈ survivors V L) (hy : y ∈ survivors V L) : x.1 = y.1 := by
  obtain ⟨hx',_,hx1,hx2⟩ := survive_iff.mp hx
  obtain ⟨hy',_,hy1,hy2⟩ := survive_iff.mp hy
  exact mark_inj hv hx1.1.pos hy1.1.pos (le_antisymm (hx2 _ hy') (hy2 _ hx'))

def count (r : Finset ℝ) : ℕ := if h : r.Nonempty then
  let t := r.min' h
  ((r.erase t).powerset.filter (RosserPaths.ends 0.546 t)).card
  else 1

def g (V : ℝ) (L : ℕ) : ℝ :=
  if rough V L 0.00055 then (count (marks V L) : ℝ) else 0

lemma mark_count (hr : rough V L 0.00055) (hm : (marks V L).Nonempty) :
    count (marks V L) ≤ (survivors V L).card := by
  let t := (marks V L).min' hm
  have ht : t ∈ marks V L := min'_mem _ hm
  obtain ⟨ht',htz⟩ := mem_filter.mp ht
  obtain ⟨p,hp,he⟩ := mem_image.mp ht'
  have hmin (q : ℕ) (hq : q ∈ L.primeFactors) : t ≤ mark V q := by
    by_cases hq' : mark V q < 0.182
    · exact min'_le _ _ (mem_filter.mpr ⟨mem_image_of_mem _ hq,hq'⟩)
    · exact htz.le.trans (le_of_not_gt hq')
  have ht' : mark V p = t := he
  unfold count
  rw [dif_pos hm]
  apply card_le_card_of_surjOn fun y => y.2.image (mark V)
  intro A hA
  obtain ⟨hA',hleg⟩ := mem_filter.mp hA
  have ha : A ⊆ (marks V L).erase t := mem_powerset.mp hA'
  let U := L.primeFactors.filter fun q => mark V q ∈ A
  have im : U.image (mark V) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hq).2
    · intro hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_filter.mp (mem_erase.mp (ha hx)).2).1
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hq,hx⟩)
  refine ⟨(p,U),survive_iff.mpr ⟨hp,filter_subset ..,?_,?_⟩,im⟩
  · change First V p U
    refine ⟨Nat.prime_of_mem_primeFactors hp,hr _ hp,ht'.trans_lt htz,?_,?_⟩
    · intro q hq
      obtain ⟨hq1,hq2⟩ := mem_filter.mp hq
      obtain ⟨hne,hz⟩ := mem_erase.mp (ha hq2)
      exact ⟨Nat.prime_of_mem_primeFactors hq1,ht'.trans_lt
        (lt_of_le_of_ne (hmin q hq1) hne.symm),(mem_filter.mp hz).2⟩
    · rw [ht',im]
      exact hleg
  · exact fun q hq => ht'.trans_le (hmin q hq)

lemma square_le (V : ℝ) (L : ℕ) :
    (g V L)^2 ≤ (if rough V L 0.182 then (1:ℝ) else 0)
      + ((survivors V L).card : ℝ)^2 := by
  have h0 : (0:ℝ) ≤ (if rough V L 0.182 then 1 else 0) := by split <;> norm_num
  unfold g
  split
  next hr =>
    rcases (marks V L).eq_empty_or_nonempty with hem | hnm
    · have hz : rough V L 0.182 := by
        intro q hq
        by_contra! hq'
        have : mark V q ∈ marks V L := mem_filter.mpr ⟨mem_image_of_mem _ hq,hq'⟩
        simp [hem] at this
      rw [if_pos hz, hem, show count ∅ = 1 by simp [count], Nat.cast_one, one_pow]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have h : (count (marks V L) : ℝ) ≤ (survivors V L).card :=
        Nat.cast_le.mpr (mark_count hr hnm)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans (le_add_of_nonneg_left h0)
  next =>
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact add_nonneg h0 (sq_nonneg _)

def delta (U W : Finset ℕ) : ℕ := ∏ q ∈ W \ U, q

def pieces (V : ℝ) (L p : ℕ) (U A : Finset ℕ) : Finset ℕ :=
  if (p,U) ∈ survivors V L then
    ((survivors V L).filter (fun y => y.2 ∩ U = A)).image fun y => delta U y.2
  else ∅

lemma delta_inj (hv : 0 < V) (U A : Finset ℕ) :
    Set.InjOn (fun y : ℕ × Finset ℕ => delta U y.2)
      ↑((survivors V L).filter (fun y => y.2 ∩ U = A)) := by
  intro x hx y hy hxy
  obtain ⟨hx',hxA⟩ := mem_filter.mp hx
  obtain ⟨hy',hyA⟩ := mem_filter.mp hy
  have eq (u : ℕ × Finset ℕ) (hu : u ∈ survivors V L) :
      (delta U u.2).primeFactors = u.2 \ U :=
    Nat.primeFactors_prod fun q hq => Nat.prime_of_mem_primeFactors
      ((survive_iff.mp hu).2.1 (mem_sdiff.mp hq).1)
  have hs := congrArg Nat.primeFactors hxy
  change (delta U x.2).primeFactors = (delta U y.2).primeFactors at hs
  rw [eq x hx',eq y hy'] at hs
  refine Prod.ext (same_prime hv hx' hy') ?_
  ext q
  by_cases hq : q ∈ U
  · have h := congrArg (fun s => q ∈ s) (hxA.trans hyA.symm)
    simpa only [mem_inter,hq,and_true] using iff_of_eq h
  · have h := congrArg (fun s => q ∈ s) hs
    simpa only [mem_sdiff,hq,not_false_eq_true,and_true] using iff_of_eq h

theorem size_for_first (hv : 0 < V) {x : ℕ × Finset ℕ} (hx : x ∈ survivors V L) :
    (∑ A ∈ x.2.powerset, (pieces V L x.1 x.2 A).card) = (survivors V L).card := by
  calc
    _ = ∑ A ∈ x.2.powerset, ((survivors V L).filter fun y => y.2 ∩ x.2 = A).card := by
      apply sum_congr rfl
      intro A _
      rw [pieces, if_pos hx]
      exact card_image_of_injOn (delta_inj hv x.2 A)
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter (survivors V L) x.2.powerset (fun y => y.2 ∩ x.2),
          filter_true_of_mem (fun _ _ => mem_powerset.mpr inter_subset_right)]

lemma count_ordered (hv : 0 < V) (P : Finset (ℕ × Finset ℕ)) (hp : survivors V L ⊆ P) :
    (∑ x ∈ P, ∑ A ∈ x.2.powerset, ((pieces V L x.1 x.2 A).card : ℝ)) =
      ((survivors V L).card : ℝ)^2 := by
  rw [← sum_subset hp]
  · calc
      _ = ∑ _x ∈ survivors V L, ((survivors V L).card : ℝ) := by
        apply sum_congr rfl
        intro x hx
        rw [← Nat.cast_sum, size_for_first hv hx]
      _ = _ := by rw [sum_const, nsmul_eq_mul, sq]
  · intro x _ hx
    apply sum_eq_zero
    intro A _
    simp [pieces,hx]

lemma union_divides {x y : ℕ × Finset ℕ} (hx : x ∈ survivors V L)
    (hy : y ∈ survivors V L) (he : x.1 = y.1) :
    base x.1 x.2 * delta x.2 y.2 ∣ L := by
  obtain ⟨hx1,hx2,hx3,_⟩ := survive_iff.mp hx
  obtain ⟨_,hy2,hy3,_⟩ := survive_iff.mp hy
  have hn : x.1 ∉ x.2 ∪ y.2 \ x.2 := by
    intro h
    rcases mem_union.mp h with h | h
    · exact (lt_irrefl _ (hx3.2.2.2.1 x.1 h).2.1)
    · have hh := (hy3.2.2.2.1 _ (mem_sdiff.mp h).1).2.1
      rw [he] at hh
      exact lt_irrefl _ hh
  have hs : insert x.1 (x.2 ∪ (y.2 \ x.2)) ⊆ L.primeFactors :=
    insert_subset hx1 (union_subset hx2 (fun _ h => hy2 (mem_sdiff.mp h).1))
  have hd := prod_dvd_prod_of_subset _ _ (fun q => q) hs
  rw [prod_insert hn,prod_union disjoint_sdiff,← mul_assoc] at hd
  exact hd.trans (Nat.prod_primeFactors_dvd L)

def start (V : ℝ) (p : ℕ) (A : Finset ℕ) : ℝ :=
  0.546 - (∑ q ∈ A, mark V q) - 3 * mark V p

theorem piece_spec (hv : 0 < V) {x : ℕ × Finset ℕ} {A : Finset ℕ} {d : ℕ}
    (hd : d ∈ pieces V L x.1 x.2 A) :
    base x.1 x.2 * d ∣ L ∧ rough V L (mark V x.1) ∧
    start V x.1 A ≤ mark V d ∧ mark V d ≤ start V x.1 A + 2 * mark V x.1 := by
  unfold pieces at hd
  split at hd
  next hx =>
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    obtain ⟨hy',rfl⟩ := mem_filter.mp hy
    have he := same_prime hv (x := x) hx hy'
    refine ⟨union_divides hx hy' he,(survive_iff.mp hx).2.2.2,?_⟩
    have hU : ∀ q ∈ y.2 \ x.2, 0 < q := fun q hq =>
      (Nat.prime_of_mem_primeFactors ((survive_iff.mp hy').2.1 (mem_sdiff.mp hq).1)).pos
    obtain ⟨hlo,hhi⟩ := budget hv (survive_iff.mp hy').2.2.1
    have hs := sum_inter_add_sum_sdiff y.2 x.2 (mark V)
    rw [delta,mark_prod V hU]
    unfold start
    rw [he]
    constructor <;> linarith only [hlo,hhi,hs]
  next => simp at hd

end Gap287.Switch.Count

/- Estimate -/
/-
# A diagonal estimate from short harmonic sums and the first-list mass
-/

namespace Gap287.Switch.Count
open Finset
open scoped Classical

variable {V T : ℝ} {s : Finset ℕ} {w : ℕ → ℝ} {f : ℕ → ℕ}

theorem for_first (hv : 0 < V) (short : Short V)
    (hw : ∀ n ∈ s, 0 ≤ w n) (hT : 0 < T) (hc : Counts V s w f T)
    (hf : ∀ n ∈ s, 2 ≤ f n ∧ |mark V (f n) - 1| ≤ 1/10^12)
    (x : ℕ × Finset ℕ) (hx : First V x.1 x.2) (hlow : mark V x.1 ≤ 0.1001) :
    (∑ n ∈ s, w n * ∑ A ∈ x.2.powerset, ((pieces V (f n) x.1 x.2 A).card : ℝ)) ≤
      0.95 * 2.10 * T * cost V x.1 x.2 := by
  obtain ⟨hm,hmr,hb⟩ := base_bounds hv hx
  simp only [mul_sum]
  rw [sum_comm]
  apply (sum_le_sum (f := fun A => ∑ n ∈ s, w n * ((pieces V (f n) x.1 x.2 A).card : ℝ))
    (g := fun _ => 0.95/((base x.1 x.2:ℝ)* mark V x.1)*T*2.10)
    (fun A (_ : A ∈ x.2.powerset) => switched hv short hw hT hc hf hx.2.1 hlow hm hmr hb
      (start V x.1 A) (fun n => pieces V (f n) x.1 x.2 A)
      (fun _ _ _ hd => piece_spec hv (x := x) hd))).trans_eq
  rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat, base, cost]
  ring

theorem survivors_sum (hv : 0 < V) (short : Short V)
    (hw : ∀ n ∈ s, 0 ≤ w n) (hT : 0 < T) (hc : Counts V s w f T)
    (hf : ∀ n ∈ s, 2 ≤ f n ∧ |mark V (f n) - 1| ≤ 1/10^12)
    (P : Finset (ℕ × Finset ℕ)) (hp : ∀ n ∈ s, survivors V (f n) ⊆ P)
    (hP : ∀ x ∈ P, First V x.1 x.2 ∧ mark V x.1 ≤ 0.1001) :
    (∑ n ∈ s, w n * ((survivors V (f n)).card : ℝ)^2) ≤
      0.95 * 2.10 * T * ∑ x ∈ P, cost V x.1 x.2 := by
  calc
    _ = ∑ n ∈ s, ∑ x ∈ P, w n * ∑ A ∈ x.2.powerset,
        ((pieces V (f n) x.1 x.2 A).card : ℝ) := by
        apply sum_congr rfl
        intro n hn
        rw [← mul_sum, count_ordered hv P (hp n hn)]
    _ ≤ _ := by
        rw [sum_comm, mul_sum]
        exact sum_le_sum fun x hx => for_first hv short hw hT hc hf x (hP x hx).1 (hP x hx).2

/-- At the top end the ordinary upper sum is already bounded pointwise.
There are at most nine distinct prime factors, one of which is removed
before counting subsets. -/
lemma few (hv : 0 < V) {m : ℕ} (hm : 2 ≤ m) (hm' : |mark V m-1| ≤ 1/10^12)
    (hr : rough V m 0.1001) : g V m ≤ 256 := by
  have hp (p : ℕ) (h : p ∈ m.primeFactors) := (Nat.prime_of_mem_primeFactors h).pos
  have hu : (m.primeFactors.card : ℝ) * 0.1001 ≤ mark V m := by
    apply le_trans (b := ∑ p ∈ m.primeFactors, mark V p)
    · simpa using sum_le_sum (s := m.primeFactors) (f := fun _ => (0.1001:ℝ)) hr
    rw [← mark_prod V hp]
    exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (prod_pos hp))
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)))) hv.le
  have hc : m.primeFactors.card < 10 := by
    have : (m.primeFactors.card:ℝ) < 10 := by linarith only [hu,(abs_le.mp hm').2]
    exact_mod_cast this
  have hn : (marks V m).card < 10 :=
    (card_filter_le ..).trans_lt (card_image_le.trans_lt hc)
  unfold g count
  split
  · split
    next h =>
      have ht := card_erase_of_mem (min'_mem _ h)
      have he : ((marks V m).erase ((marks V m).min' h)).card ≤ 8 := by omega
      norm_cast
      apply (card_filter_le ..).trans
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) he
    · norm_num
  · norm_num

/-- We need the expensive divisor switch only on values with a small
prime factor. At those least primes the short complementary divisor
leaves room for a sieve of level 2.2 times the roughness threshold. -/
theorem estimate (hv : 0 < V) (short : Short V)
    (hw : ∀ n ∈ s, 0 ≤ w n) (hT : 0 < T) (hc : Counts V s w f T)
    (hf : ∀ n ∈ s, 2 ≤ f n ∧ |mark V (f n) - 1| ≤ 1/10^12)
    (hg : (∑ n ∈ s, w n * g V (f n)) ≤ 3.664*T)
    {H : ℝ}
    (lists : ∀ P : Finset (ℕ × Finset ℕ), (∀ x ∈ P, First V x.1 x.2) →
       ∑ x ∈ P, cost V x.1 x.2 ≤ H / 0.546) :
    (∑ n ∈ s, w n * g V (f n)^2) ≤
      (256*3.664 + 0.95*2.10/0.546*H)*T := by
  let B := s.filter fun n => ¬ rough V (f n) 0.1001
  let P := B.biUnion fun n => survivors V (f n)
  have hb : B ⊆ s := filter_subset ..
  have hp (n : ℕ) (hn : n ∈ B) : survivors V (f n) ⊆ P :=
    fun _ h => mem_biUnion.mpr ⟨n,hn,h⟩
  have hP (x : ℕ × Finset ℕ) (hx : x ∈ P) :
      First V x.1 x.2 ∧ mark V x.1 ≤ 0.1001 := by
    obtain ⟨n,hn,hy⟩ := mem_biUnion.mp hx
    obtain ⟨_,_,hl,hr⟩ := survive_iff.mp hy
    exact ⟨hl,le_of_not_gt (fun he => (mem_filter.mp hn).2 (fun p h => he.le.trans (hr p h)))⟩
  have hc' : Counts V B w f T := by
    intro m r hm hm' hr hu hl
    apply le_trans _ (hc m r hm hm' hr hu hl)
    apply sum_le_sum_of_subset_of_nonneg hb
    intro n hn _
    split
    · exact hw _ hn
    · exact le_rfl
  have hsum := (survivors_sum hv short (fun n hn => hw n (hb hn)) hT hc'
    (fun n hn => hf n (hb hn)) P hp hP).trans
    (mul_le_mul_of_nonneg_left (lists P fun x hx => (hP x hx).1) (by positivity))
  apply le_trans _ ((add_le_add (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 256))
    hsum).trans_eq (by ring))
  unfold B
  rw [mul_sum, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have h0 := hw n hn
  have hg0 : 0 ≤ g V (f n) := by unfold g; split <;> positivity
  by_cases hr : rough V (f n) 0.1001
  · rw [if_neg (not_not.mpr hr), add_zero, sq]
    have hu := few hv (hf n hn).1 (hf n hn).2 hr
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hu hg0) h0
  · have hnr : ¬rough V (f n) 0.182 := fun h => hr (fun p hp => le_trans (by norm_num) (h p hp))
    have ht := square_le V (f n)
    rw [if_neg hnr, zero_add] at ht
    rw [if_pos hr]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ht h0)

end Gap287.Switch.Count

/- TransportBase -/
/-
# Transporting an ordered first list

Each prime occupies a small interval ending no higher than its mark.
We peel the largest remaining prime first. The state keeps two budgets,
one for the exact prime marks and one for the points of their intervals.
-/

namespace Gap287.Switch.Transport
open Finset
open scoped Classical
open RosserPaths

abbrev Word := ℕ × Finset ℕ
def floorMark : ℝ := 0.000549
def width (V : ℝ) (q : ℕ) := mark V q / q
def edge (V : ℝ) (a : ℕ → ℝ) (q : ℕ) := a q + width V q
def cell (V : ℝ) (a : ℕ → ℝ) (q : ℕ) := Set.Ioc (a q) (edge V a q)

structure Good (V : ℝ) (q : ℕ) : Prop where
  prime : Nat.Prime q
  low : 0.00055 ≤ mark V q
  high : mark V q < 0.182

structure Grid (V : ℝ) (a : ℕ → ℝ) : Prop where
  big : 10^24 ≤ V
  bounds : ∀ p, Good V p → mark V p - 80/V ≤ a p ∧ edge V a p ≤ mark V p
  ordered : ∀ p q, Good V p → Good V q → mark V p < mark V q → edge V a p ≤ a q

variable {V : ℝ} {a : ℕ → ℝ} {p q : ℕ} {t : ℝ}

lemma Good.pos (h : Good V p) : 0 < mark V p := by linarith [h.low]

lemma Good.width_pos (h : Good V p) : 0 < width V p :=
  div_pos h.pos (Nat.cast_pos.mpr h.prime.pos)

lemma floor_pos : 0 < floorMark := by norm_num [floorMark]

lemma Grid.mark_lt (G : Grid V a) (hp : Good V p) (h : p < q) :
    mark V p < mark V q := by
  have hv : 0 < V := by linarith [G.big]
  exact div_lt_div_of_pos_right (Real.log_lt_log (Nat.cast_pos.mpr hp.prime.pos)
    (Nat.cast_lt.mpr h)) hv

lemma Grid.inj (G : Grid V a) (hp : Good V p) (hq : Good V q)
    (h : mark V p = mark V q) : p = q := by
  rcases lt_trichotomy p q with hlt | he | hlt
  · exact ((G.mark_lt hp hlt).ne h).elim
  · exact he
  · exact ((G.mark_lt hq hlt).ne h.symm).elim

lemma Grid.tiny (G : Grid V a) : 0 < 80/V ∧ 80/V ≤ 1/10^20 := by
  have hv : 0 < V := by linarith [G.big]
  exact ⟨by positivity, (div_le_iff₀ hv).mpr (by linarith [G.big])⟩

lemma Grid.cell_bounds (G : Grid V a) (hp : Good V p) (ht : t ∈ cell V a p) :
    floorMark < t ∧ t ≤ mark V p ∧ mark V p < t + 80/V := by
  obtain ⟨hl,hu⟩ := G.bounds p hp
  exact ⟨by unfold floorMark; linarith [hp.low, G.tiny.2, ht.1],
    ht.2.trans hu, by linarith [ht.1]⟩

lemma Grid.unique (G : Grid V a) (hp : Good V p) (hq : Good V q)
    (ht : t ∈ cell V a p) (ht' : t ∈ cell V a q) : p = q := by
  rcases lt_trichotomy (mark V p) (mark V q) with h | h | h
  · exact (ht'.1.not_ge (ht.2.trans (G.ordered p q hp hq h))).elim
  · exact G.inj hp hq h
  · exact (ht.1.not_ge (ht'.2.trans (G.ordered q p hq hp h))).elim

/-- Arithmetic and interval budgets at a node with n iterations left. -/
structure State (V : ℝ) (n : ℕ) (phase : Bool) (A R w : ℝ) : Prop where
  pos : 0 < R
  top : floorMark ≤ w
  level : (Path.start phase : ℝ) ≤ R/w
  down : A ≤ R
  drift : R ≤ A + (1000 - n : ℝ)*(80/V)

/-- Lists remaining at one node. A and phase are the exact budget
and the parity of the number of marks already peeled off. -/
structure Live (V : ℝ) (a : ℕ → ℝ) (n : ℕ) (phase : Bool) (A w : ℝ) (z : Word) : Prop where
  last : Good V z.1
  rest : ∀ q ∈ z.2, Good V q ∧ mark V z.1 < mark V q
  cap : ∀ q ∈ insert z.1 z.2, edge V a q ≤ w
  depth : z.2.card < n
  parity : Even (z.2.image (mark V)).card ↔ phase = false
  tests : ∀ x ∈ z.2.image (mark V),
    (Even (prior (z.2.image (mark V)) x).card ↔ phase = false) →
    (∑ y ∈ prior (z.2.image (mark V)) x, y) + 3*x < A
  endpt : A ≤ (∑ y ∈ z.2.image (mark V), y) + 3*mark V z.1

variable {n : ℕ} {phase : Bool} {A R w : ℝ} {z : Word}

lemma initial_state (V : ℝ) : State V 1000 false 0.546 0.546 0.182 := by
  constructor <;> norm_num [floorMark, Path.start]

lemma initial_live (G : Grid V a) (hz : First V z.1 z.2) :
    Live V a 1000 false 0.546 0.182 z := by
  obtain ⟨hp, hl, hu, hq, htest, he, hend⟩ := hz
  have hc : Good V z.1 := ⟨hp, hl, hu⟩
  have hg (q : ℕ) (h : q ∈ z.2) : Good V q := by
    obtain ⟨hq',h1,h2⟩ := hq q h
    exact ⟨hq',hl.trans h1.le,h2⟩
  have hi : Set.InjOn (mark V) z.2 := fun i hi j hj => G.inj (hg i hi) (hg j hj)
  have hlt : ∀ x ∈ z.2.image (mark V), mark V z.1 < x := by
    intro x hx
    obtain ⟨q,hq',rfl⟩ := mem_image.mp hx
    exact (hq q hq').2.1
  refine ⟨hc, fun q h => ⟨hg q h,(hq q h).2.1⟩, ?_, ?_,
    iff_of_true he rfl, fun x hx h => htest x hx (h.mpr rfl), hend⟩
  · intro q h
    have hgood : Good V q := by
      rcases mem_insert.mp h with rfl | h
      · exact hc
      · exact hg q h
    exact (G.bounds q hgood).2.trans hgood.high.le
  · have hroom := room (by linarith : mark V z.1 < 0.546) hlt htest he
    have hsize := card_nsmul_le_sum (z.2.image (mark V)) id 0.00055
      (fun x hx => hl.trans (hlt x hx).le)
    rw [card_image_of_injOn hi, nsmul_eq_mul] at hsize
    simp only [id_eq] at hsize
    have hreal : (z.2.card : ℝ) < 1000 := by linarith
    exact_mod_cast hreal

/-- The next prime, either the largest remaining mark or the endpoint. -/
def front (z : Word) : ℕ := if h : z.2.Nonempty then z.2.max' h else z.1

def peel (q : ℕ) (z : Word) : Word := (z.1, z.2.erase q)

lemma front_stop (h : z.2 = ∅) : front z = z.1 := by simp [front, h]

lemma front_mem (h : z.2.Nonempty) : front z ∈ z.2 := by
  rw [front, dif_pos h]
  exact max'_mem _ _

lemma Live.good_front (L : Live V a n phase A w z) : Good V (front z) := by
  rcases eq_empty_or_nonempty z.2 with h | h
  · rw [front_stop h]
    exact L.last
  · exact (L.rest _ (front_mem h)).1

lemma Live.front_cap (L : Live V a n phase A w z) : edge V a (front z) ≤ w := by
  apply L.cap
  rcases eq_empty_or_nonempty z.2 with h | h
  · rw [front_stop h]
    exact mem_insert_self _ _
  · exact mem_insert_of_mem (front_mem h)

lemma Live.less (L : Live V a n phase A w z) (G : Grid V a)
    (h : z.2.Nonempty) {r : ℕ} (hr : r ∈ z.2.erase (front z)) :
    mark V r < mark V (front z) := by
  apply G.mark_lt (L.rest _ (mem_erase.mp hr).2).1
  apply lt_of_le_of_ne _ (mem_erase.mp hr).1
  rw [front, dif_pos h]
  exact le_max' _ _ (mem_erase.mp hr).2

lemma Live.less_image (L : Live V a n phase A w z) (G : Grid V a)
    (h : z.2.Nonempty) {x : ℝ} (hx : x ∈ (z.2.erase (front z)).image (mark V)) :
    x < mark V (front z) := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  exact L.less G h hr

lemma front_image (h : z.2.Nonempty) :
    z.2.image (mark V) = insert (mark V (front z)) ((z.2.erase (front z)).image (mark V)) := by
  rw [← image_insert, insert_erase (front_mem h)]

lemma flip (phase : Bool) (m : ℕ) :
    (Even (m+1) ↔ phase = false) ↔ (Even m ↔ (!phase) = false) := by
  cases phase <;> simp [Nat.even_iff] <;> omega

lemma Live.child (L : Live V a (n+1) phase A w z) (G : Grid V a)
    (h : z.2.Nonempty) (ht : t ∈ cell V a (front z)) :
    Live V a n (!phase) (A - mark V (front z)) t (peel (front z) z) := by
  let q := front z
  let s := (z.2.erase q).image (mark V)
  have hm : q ∈ z.2 := front_mem h
  have hq : Good V q := L.good_front
  have hin : mark V q ∉ s := fun hx => (L.less_image G h hx).false
  have heq : z.2.image (mark V) = insert (mark V q) s := front_image h
  refine ⟨L.last, fun r hr => L.rest _ (mem_erase.mp hr).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    apply le_trans _ ht.1.le
    rcases mem_insert.mp hr with hr|hr
    · rw [hr]
      exact G.ordered _ _ L.last hq (L.rest q hm).2
    · exact G.ordered _ _ (L.rest _ (mem_erase.mp hr).2).1 hq (L.less G h hr)
  · change (z.2.erase q).card < n
    rw [card_erase_of_mem hm]
    have hpos := card_pos.mpr h
    have hdepth := L.depth
    omega
  · have hpar := L.parity
    rw [heq, card_insert_of_notMem hin] at hpar
    exact (flip phase s.card).mp hpar
  · intro x hx hxpar
    have hlt : x < mark V q := L.less_image G h hx
    have hp : prior (z.2.image (mark V)) x = insert (mark V q) (prior s x) := by
      simp [heq, prior, filter_insert, hlt]
    have hpn : mark V q ∉ prior s x := fun h' => hin (mem_filter.mp h').1
    have hx' : x ∈ z.2.image (mark V) := heq.symm ▸ mem_insert_of_mem hx
    have htest := L.tests x hx' (by
      rw [hp, card_insert_of_notMem hpn]
      exact (flip phase _).mpr hxpar)
    rw [hp, sum_insert hpn] at htest
    change (∑ y ∈ prior s x, y) + 3*x < A - mark V q
    linarith
  · have hsum := L.endpt
    rw [heq, sum_insert hin] at hsum
    change A - mark V q ≤ (∑ y ∈ s, y) + 3*mark V z.1
    linarith

lemma Live.test_front (L : Live V a n false A w z) (G : Grid V a)
    (h : z.2.Nonempty) : 3*mark V (front z) < A := by
  have hf : prior (z.2.image (mark V)) (mark V (front z)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hmem,hlt⟩ := mem_filter.mp hy
    rw [front_image h] at hmem
    exact (L.less_image G h ((mem_insert.mp hmem).resolve_left hlt.ne')).not_ge hlt.le
  have he := L.tests _ (mem_image_of_mem (mark V) (front_mem h)) (by simp [hf])
  simpa [hf] using he

/-- A mark at even phase satisfies the odd test. At odd phase the
current ratio already exceeds two because of the previous test. -/
lemma State.pass (S : State V (n+1) phase A R w) (G : Grid V a)
    (L : Live V a (n+1) phase A w z) (h : z.2.Nonempty) (ht : t ∈ cell V a (front z)) :
    (Path.start (!phase) : ℝ) ≤ R/t-1 := by
  obtain ⟨hl,hu,_⟩ := G.cell_bounds L.good_front ht
  have hp := floor_pos.trans hl
  cases phase with
  | false =>
    norm_num [Path.start]
    have hc : 3 < R/t := (lt_div_iff₀ hp).mpr (by linarith [S.down, L.test_front G h])
    linarith
  | true =>
    have hc := S.level.trans (div_le_div_of_nonneg_left S.pos.le hp (ht.2.trans L.front_cap))
    norm_num [Path.start] at hc ⊢
    linarith

lemma State.child (S : State V (n+1) phase A R w) (G : Grid V a)
    (L : Live V a (n+1) phase A w z) (h : z.2.Nonempty) (ht : t ∈ cell V a (front z)) :
    State V n (!phase) (A - mark V (front z)) (R-t) t := by
  obtain ⟨hl,hu,hd⟩ := G.cell_bounds L.good_front ht
  have hp := floor_pos.trans hl
  have hpass := S.pass G L h ht
  have h1 := (Path.start_le (!phase)).trans hpass
  have h2 : 1 < R/t := by linarith
  have h3 := (lt_div_iff₀ hp).mp h2
  have h4 := S.drift
  push_cast at h4
  exact ⟨by linarith, hl.le, by rwa [sub_div, div_self hp.ne'],
    by linarith [S.down], by linarith⟩

/-- Across all preceding marks the budget error is far below the
extra margin in the stopping condition. -/
lemma State.endpoint (S : State V (n+1) phase A R w) (G : Grid V a)
    (L : Live V a (n+1) phase A w z) (h : z.2 = ∅) (ht : t ∈ cell V a (front z)) :
    Path.stop phase (R/t) = 1 := by
  rw [front_stop h] at ht
  obtain ⟨hl,_,hd⟩ := G.cell_bounds L.last ht
  have hp := floor_pos.trans hl
  have he := L.endpt
  have hpar := L.parity
  rw [h, image_empty, sum_empty] at he
  have hf : phase = false := hpar.mp (by simp [h])
  have h1 := S.drift
  have h2 : R ≤ A + 1000*(80/V) := h1.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) G.tiny.1.le) _)
  have h3 : R/t < 3.0001 := by
    rw [div_lt_iff₀ hp]
    unfold floorMark at hl
    linarith [G.tiny.2]
  simp [Path.stop, hf, h3]

end Gap287.Switch.Transport

/- TransportVolume -/
/-
# The one-dimensional integrals in the list transfer

Spread a list's cost uniformly in its first cell. Stopping consumes
the reciprocal square of the mark. Continuation consumes twice its
reciprocal and leaves the cost of the list with the first mark removed.
-/

namespace Gap287.Switch.Transport
open Finset MeasureTheory
open scoped Classical

variable {V : ℝ} {a : ℕ → ℝ} {n : ℕ} {phase : Bool} {A R w t : ℝ} {z : Word}

def rate (V : ℝ) (z : Word) : ℝ := cost V z.1 z.2 / width V (front z)

def spread (V : ℝ) (a : ℕ → ℝ) (z : Word) : ℝ → ℝ :=
  (cell V a (front z)).indicator fun _ => rate V z

lemma spread_int (V : ℝ) (a : ℕ → ℝ) (w : ℝ) (z : Word) :
    IntegrableOn (spread V a z) (Set.Ioc floorMark w) :=
  Integrable.indicator (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc

lemma Live.mass (L : Live V a n phase A w z) (G : Grid V a) :
    (∫ t in Set.Ioc floorMark w, spread V a z t) = cost V z.1 z.2 := by
  have hw := L.good_front.width_pos
  have hs : cell V a (front z) ⊆ Set.Ioc floorMark w := fun t ht =>
    ⟨(G.cell_bounds L.good_front ht).1, ht.2.trans L.front_cap⟩
  rw [spread, setIntegral_indicator
      (show MeasurableSet (cell V a (front z)) from measurableSet_Ioc), Set.inter_eq_right.mpr hs, setIntegral_const,
    cell, Real.volume_real_Ioc, edge, add_sub_cancel_left, max_eq_left hw.le,
    smul_eq_mul, rate, mul_div_cancel₀ _ hw.ne']

lemma Live.stop_rate (L : Live V a n phase A w z) (G : Grid V a)
    (h : z.2 = ∅) (ht : t ∈ cell V a (front z)) : rate V z ≤ 1/t^2 := by
  rw [front_stop h] at ht
  obtain ⟨hl,hu,_⟩ := G.cell_bounds L.last ht
  have hp := floor_pos.trans hl
  have hp' : (0:ℝ) < z.1 := Nat.cast_pos.mpr L.last.prime.pos
  have hm := L.last.pos
  apply le_trans _ (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hu 2))
  rw [rate, front_stop h, cost, h, prod_empty, mul_one, card_empty, pow_zero, width]
  exact le_of_eq (by field_simp)

lemma Live.go_rate (L : Live V a n phase A w z) (G : Grid V a)
    (h : z.2.Nonempty) (ht : t ∈ cell V a (front z)) :
    rate V z ≤ 2/t * cost V z.1 (z.2.erase (front z)) := by
  have hq := front_mem h
  have hp := L.last.pos
  have hp' : (0:ℝ) < front z := Nat.cast_pos.mpr L.good_front.prime.pos
  have hr : 0 ≤ cost V z.1 (z.2.erase (front z)) := by unfold cost; positivity
  obtain ⟨hl,hu,_⟩ := G.cell_bounds L.good_front ht
  have hm := L.good_front.pos
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (floor_pos.trans hl) hu) hr)
  have hc : z.2.card = (z.2.erase (front z)).card + 1 := by
    rw [card_erase_of_mem hq]
    have hpos := card_pos.mpr h
    omega
  have hprod : (∏ r ∈ z.2, r) = (front z) * ∏ r ∈ z.2.erase (front z), r :=
    (mul_prod_erase z.2 id hq).symm
  rw [rate, cost, cost, width, hc, pow_succ, hprod]
  simp only [Nat.cast_mul]
  exact le_of_eq (by field_simp)

lemma peel_inj {q : ℕ} {Q : Finset Word} (hQ : ∀ z ∈ Q, q ∈ z.2) :
    Set.InjOn (peel q) Q := by
  intro z hz z' hz' h
  refine Prod.ext ?_ ?_
  · change (peel q z).1 = (peel q z').1
    exact congrArg Prod.fst h
  have he : z.2.erase q = z'.2.erase q := congrArg Prod.snd h
  rw [← insert_erase (hQ z hz), he, insert_erase (hQ z' hz')]

/-- Undo x=R/t in the path recurrence, including its integrability. -/
lemma substitute (hr : 0 < R) (hw : floorMark ≤ w) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (R/w) (R/floorMark))) :
    IntegrableOn (fun t => f (R/t)/t^2) (Set.Ioc floorMark w) ∧
    (∫ t in Set.Ioc floorMark w, f (R/t)/t^2) =
      (∫ x in Set.Ioc (R/w) (R/floorMark), f x)/R := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc floorMark w) :
      HasDerivWithinAt (fun v => R/v) (-(R/t^2)) (Set.Icc floorMark w) t := by
    have h := (hasDerivAt_const t R).fun_div (hasDerivAt_id' t) (floor_pos.trans_le ht.1).ne'
    simpa [neg_div] using h.hasDerivWithinAt (s := Set.Icc floorMark w)
  have hmono : StrictAntiOn (fun v => R/v) (Set.Icc floorMark w) :=
    fun _ ha _ _ h => div_lt_div_of_pos_left hr (floor_pos.trans_le ha.1) h
  have he := ContinuousOn.image_Icc_of_antitoneOn hw
    (show ContinuousOn (fun v => R/v) (Set.Icc floorMark w) from
      fun t ht => (hd t ht).continuousWithinAt) hmono.antitoneOn
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd hmono.injOn f
  have hj := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd hmono.injOn f
  have ha (t : ℝ) : |-(R/t^2)| = R/t^2 := by rw [abs_neg, abs_of_nonneg (by positivity)]
  have heq (t : ℝ) : R/t^2*f (R/t)/R = f (R/t)/t^2 := by
    field_simp
  simp only [he, ha, smul_eq_mul] at hi hj
  constructor
  · have h := Integrable.div_const ((hi.mp hf).mono_set Set.Ioc_subset_Icc_self) R
    simpa only [heq, IntegrableOn] using h
  · rw [← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, hj, ← integral_div]
    simp only [heq]

variable {Q : Finset Word}

/-- All lists whose current cell contains t have the same front. With
no further marks there is consequently at most one such list. -/
lemma stop_sum (S : State V (n+1) phase A R w) (G : Grid V a)
    (hQ : ∀ z ∈ Q, Live V a (n+1) phase A w z ∧ t ∈ cell V a (front z) ∧ z.2 = ∅) :
    (∑ z ∈ Q, rate V z) ≤ Path.stop phase (R/t)/t^2 := by
  rcases eq_empty_or_nonempty Q with h | ⟨z,hz⟩
  · rw [h, sum_empty]
    exact div_nonneg (by unfold Path.stop; split_ifs <;> norm_num) (sq_nonneg _)
  obtain ⟨L,ht,hs⟩ := hQ z hz
  rw [S.endpoint G L hs ht, sum_eq_single_of_mem z hz]
  · exact L.stop_rate G hs ht
  · intro y hy hyz
    obtain ⟨M,hu,hf⟩ := hQ y hy
    have he := G.unique M.good_front L.good_front hu ht
    rw [front_stop hf, front_stop hs] at he
    exact (hyz (Prod.ext he (hf.trans hs.symm))).elim

lemma go_sum (G : Grid V a) (q : ℕ) (hq : Good V q) (htq : t ∈ cell V a q)
    (hQ : ∀ z ∈ Q, Live V a (n+1) phase A w z ∧ t ∈ cell V a (front z) ∧ z.2.Nonempty) :
    (∀ z ∈ Q.image (peel q), Live V a n (!phase) (A-mark V q) t z) ∧
    (∑ z ∈ Q, rate V z) ≤ 2/t * ∑ z ∈ Q.image (peel q), cost V z.1 z.2 := by
  have he (z : Word) (hz : z ∈ Q) : front z = q :=
    G.unique (hQ z hz).1.good_front hq (hQ z hz).2.1 htq
  have hm (z : Word) (hz : z ∈ Q) : q ∈ z.2 := by
    rw [← he z hz]
    exact front_mem (hQ z hz).2.2
  constructor
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨L,hu,hf⟩ := hQ z hz
    rw [← he z hz]
    exact L.child G hf hu
  · rw [sum_image (peel_inj hm), mul_sum]
    apply sum_le_sum
    intro z hz
    obtain ⟨L,hu,hf⟩ := hQ z hz
    rw [← he z hz]
    exact L.go_rate G hf hu

end Gap287.Switch.Transport

/- Transport -/
/-
# The first-list transfer to the two-phase path recurrence

At every coordinate the prime cells are disjoint. We add the costs
of lists that stop and lists that continue separately, then integrate
the two contributions against the next mark. No product-measure
limit or infinite-depth recurrence is required.
-/

namespace Gap287.Switch
open Finset MeasureTheory
open scoped Classical
namespace Transport

def Claim (V : ℝ) (a : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ {phase : Bool} {A R w : ℝ}, State V n phase A R w →
    ∀ P : Finset Word, (∀ z ∈ P, Live V a n phase A w z) →
      (∑ z ∈ P, cost V z.1 z.2) ≤ Path.paths n phase (R/floorMark) (R/w)/R

def onward (n : ℕ) (phase : Bool) (Z x : ℝ) : ℝ :=
  if (Path.start (!phase) : ℝ) ≤ x-1 then
    2/(x-1) * Path.paths n (!phase) (Z*(x-1)/x) (x-1) else 0

variable {V : ℝ} {a : ℕ → ℝ} {phase : Bool} {n : ℕ} {A R w t : ℝ}

lemma onward_nonneg (n : ℕ) (phase : Bool) {Z x : ℝ} (h : x ≤ Z) :
    0 ≤ onward n phase Z x := by
  unfold onward
  split
  next hn =>
    have h1 := (Path.start_le (!phase)).trans hn
    exact mul_nonneg (div_nonneg (by norm_num) (by linarith))
      (Path.simple n _ (!phase) hn (Path.child hn h) le_rfl).1
  next => exact le_rfl

lemma continue_le (G : Grid V a) (ih : Claim V a n) (S : State V (n+1) phase A R w)
    (ht : floorMark < t) (Q : Finset Word)
    (hQ : ∀ z ∈ Q, Live V a (n+1) phase A w z ∧ t ∈ cell V a (front z) ∧ z.2.Nonempty) :
    (∑ z ∈ Q, rate V z) ≤ onward n phase (R/floorMark) (R/t)/t^2 := by
  have hp := floor_pos.trans ht
  have hr := S.pos
  rcases eq_empty_or_nonempty Q with h | ⟨z,hz⟩
  · rw [h, sum_empty]
    exact div_nonneg (onward_nonneg n phase
      (div_le_div_of_nonneg_left hr.le floor_pos ht.le)) (sq_nonneg _)
  obtain ⟨L,hu,hf⟩ := hQ z hz
  obtain ⟨hlists,hsum⟩ := go_sum G (front z) L.good_front hu hQ
  have child := S.child G L hf hu
  have hsmall := ih child _ hlists
  have ht0 := floor_pos
  have hc := child.pos
  apply (hsum.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))).trans_eq
  have he : (R-t)/t = R/t-1 := by field_simp
  have hZ : (R-t)/floorMark = R/floorMark*(R/t-1)/(R/t) := by field_simp
  rw [onward, if_pos (S.pass G L hf hu), hZ, ← he]
  field_simp

lemma step (G : Grid V a) (ih : Claim V a n) (S : State V (n+1) phase A R w)
    (P : Finset Word) (hP : ∀ z ∈ P, Live V a (n+1) phase A w z) (ht : floorMark < t) :
    (∑ z ∈ P, spread V a z t) ≤
      Path.kernel (Path.paths n) phase (R/floorMark) (R/t)/t^2 := by
  let Q := P.filter (fun z => t ∈ cell V a (front z))
  have he : (∑ z ∈ P, spread V a z t) = ∑ z ∈ Q, rate V z := by
    simp only [Q, sum_filter, spread, Set.indicator]
  rw [he, ← sum_filter_add_sum_filter_not Q (fun z => z.2 = ∅), Path.kernel, add_div]
  apply add_le_add
  · apply stop_sum S G
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    obtain ⟨hz,hu⟩ := mem_filter.mp hz
    exact ⟨hP z hz,hu,h⟩
  · apply continue_le G ih S ht
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    obtain ⟨hz,hu⟩ := mem_filter.mp hz
    exact ⟨hP z hz,hu,nonempty_iff_ne_empty.mpr h⟩

theorem transfer (G : Grid V a) (n : ℕ) : Claim V a n := by
  induction n with
  | zero =>
    intro phase A R w S P hP
    have h : P = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun z hz => Nat.not_lt_zero _ (hP z hz).depth)
    simp [h, Path.paths]
  | succ n ih =>
    intro phase A R w S P hP
    have hz := div_le_div_of_nonneg_left S.pos.le floor_pos S.top
    obtain ⟨hdom,he⟩ := substitute S.pos S.top (Path.integrable n phase S.level hz)
    have hint (z : Word) (_ : z ∈ P) := spread_int V a w z
    rw [Path.paths, ← he]
    calc
      _ = ∫ t in Set.Ioc floorMark w, ∑ z ∈ P, spread V a z t := by
        rw [integral_finsetSum _ hint]
        exact sum_congr rfl (fun z hz => ((hP z hz).mass G).symm)
      _ ≤ _ := by
        apply integral_mono_ae (integrable_finsetSum _ hint) hdom
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact step G ih S P hP ht.1

end Transport

open Transport

/-- Every finite set of distinct first lists fits in depth 1000 of
the same path integral as in the estimates reduction. -/
theorem first_lists {V : ℝ} (hv : 10^24 ≤ V) (P : Finset (ℕ × Finset ℕ))
    (hP : ∀ w ∈ P, First V w.1 w.2) :
    (∑ w ∈ P, cost V w.1 w.2) ≤ Path.paths 1000 false (0.546/0.000549) 3 / 0.546 := by
  obtain ⟨a,hbounds,horder⟩ := prime_boxes hv
  have G : Grid V a := ⟨hv,
    fun p hp => hbounds p hp.prime hp.low hp.high,
    fun p q hp hq h => horder p q hp.prime hq.prime hp.low h hq.high⟩
  have h := transfer G 1000 (initial_state V) P (fun z hz => initial_live G (hP z hz))
  rw [floorMark, show (0.546/0.182 : ℝ) = 3 by norm_num] at h
  exact h

end Gap287.Switch

/- JointSwitch -/
/- The complementary divisor estimate with the exact hypotheses of the second reduction. -/

namespace Gap287.Switch
open Finset MeasureTheory Gap287.Path
open scoped Classical

set_option maxHeartbeats 1500000 in
theorem closed
    (hshort : ∀ {V : ℝ}, 10^24 ≤ V → Short V)
    (hlists : ∀ {V : ℝ}, 10^24 ≤ V → ∀ P : Finset (ℕ × Finset ℕ),
      (∀ x ∈ P, First V x.1 x.2) → ∑ x ∈ P, cost V x.1 x.2 ≤
        Gap287.Path.paths 1000 false (0.546/0.000549) 3 / 0.546) :
  ∀ V : ℝ, 10^24 ≤ V →
  ∀ (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ) (T : ℝ),
  (∀ n ∈ s, 0 ≤ w n) → 0 < T →
  let v (m : ℕ) := Real.log m / V
  let rough (m : ℕ) (t : ℝ) := ∀ p ∈ m.primeFactors, t ≤ v p
  let marks (m : ℕ) := (m.primeFactors.image v).filter (· < 0.182)
  let b : ℝ := 0.546
  let legal (u : Finset ℝ) := ∀ x ∈ u,
    let v := u.filter (x < ·)
    Even v.card → (∑ y ∈ v, y) + 3*x < b
  let count (r : Finset ℝ) : ℕ := if h : r.Nonempty then
    let t := r.min' h
    ((r.erase t).powerset.filter fun u =>
      legal u ∧ Even u.card ∧ b ≤ (∑ x ∈ u, x) + 3*t).card
    else 1
  let step (H : Bool → ℝ → ℝ → ℝ) (p : Bool) (Z y : ℝ) :=
    ∫ x in Set.Ioc y Z,
      (if p then 0 else if x < 3.0001 then 1 else (0:ℝ)) +
      if (if p then (1:ℝ) else 2) ≤ x-1 then
        2/(x-1) * H (!p) (Z*(x-1)/x) (x-1) else 0
  let g (m : ℕ) : ℝ := if rough m 0.00055 then (count (marks m) : ℝ) else 0
  (∀ n ∈ s, 2 ≤ f n ∧ |v (f n) - 1| ≤ 1/10^12) →
  (∀ (m : ℕ) (r : ℝ), 0 < m → rough m 0.00055 → 0.00055 ≤ r → r ≤ 0.1001 → v m ≤ 0.774 →
    (∑ n ∈ s, if m ∣ f n ∧ rough (f n / m) r then w n else 0) ≤ 0.95/(m*r)*T) →
  ((∑ n ∈ s, w n * g (f n)) ≤ 3.664*T) →
  (∑ n ∈ s, w n * g (f n)^2) ≤
    (256*3.664 + 0.95*2.10/0.546 *
      (step^[1000]) (fun _ _ _ => 0) false (0.546/0.000549) 3) * T := by
  intro V hv s w f T hw hT v rough marks b legal count step g hf hc hmean
  have h : ∀ d : ℕ, (step^[d]) (fun _ _ _ => 0) = paths d := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      funext p Z y
      cases p <;> simp [paths, step, kernel, start, stop]
  rw [h]
  have hcounts : Counts V s w f T := by
    intro m r hm hm' hr hr' hu
    specialize hc m r hm hm' hr hr' hu
    apply le_trans _ hc
    apply sum_le_sum
    intro n _
    split_ifs <;> first | exact le_rfl | contradiction
  have hcnt : count = Count.count := by
    funext r
    unfold count Count.count
    by_cases hr : r.Nonempty
    · rw [dif_pos hr, dif_pos hr]
      apply congrArg Finset.card
      ext e
      simp only [mem_filter]
      rfl
    · rw [dif_neg hr, dif_neg hr]
  have hg : g = Count.g V := by
    funext m
    unfold g Count.g
    rw [hcnt]
    split_ifs <;> first | rfl | contradiction
  rw [hg]
  exact Count.estimate (f := f) (by linarith only [hv]) (hshort hv) hw hT hcounts hf (hg ▸ hmean) (hlists hv)

end Gap287.Switch

/- Finish -/
namespace Gap287.Finish
open Finset MeasureTheory
open scoped Classical

/-- Transfer a square of the number of surviving subsets to a
one-path integral. The input is a single weighted sieve inequality. -/
def Volume : Prop :=
  ∀ V : ℝ, 10^24 ≤ V →
  ∀ (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ) (T : ℝ),
  (∀ n ∈ s, 0 ≤ w n) → 0 < T →
  let v (m : ℕ) := Real.log m / V
  let rough (m : ℕ) (t : ℝ) := ∀ p ∈ m.primeFactors, t ≤ v p
  let marks (m : ℕ) := (m.primeFactors.image v).filter (· < 0.182)
  let b : ℝ := 0.546
  let legal (u : Finset ℝ) := ∀ x ∈ u,
    let v := u.filter (x < ·)
    Even v.card → (∑ y ∈ v, y) + 3*x < b
  let count (r : Finset ℝ) : ℕ := if h : r.Nonempty then
    let t := r.min' h
    ((r.erase t).powerset.filter fun u =>
      legal u ∧ Even u.card ∧ b ≤ (∑ x ∈ u, x) + 3*t).card
    else 1
  let step (H : Bool → ℝ → ℝ → ℝ) (p : Bool) (Z y : ℝ) :=
    ∫ x in Set.Ioc y Z,
      (if p then 0 else if x < 3.0001 then 1 else (0:ℝ)) +
      if (if p then (1:ℝ) else 2) ≤ x-1 then
        2/(x-1) * H (!p) (Z*(x-1)/x) (x-1) else 0
  let g (m : ℕ) : ℝ := if rough m 0.00055 then (count (marks m) : ℝ) else 0
  (∀ n ∈ s, 2 ≤ f n ∧ |v (f n) - 1| ≤ 1/10^12) →
  (∀ (m : ℕ) (r : ℝ), 0 < m → rough m 0.00055 → 0.00055 ≤ r → r ≤ 0.1001 → v m ≤ 0.774 →
    (∑ n ∈ s, if m ∣ f n ∧ rough (f n / m) r then w n else 0) ≤ 0.95/(m*r)*T) →
  ((∑ n ∈ s, w n * g (f n)) ≤ 3.664*T) →
  (∑ n ∈ s, w n * g (f n)^2) ≤
    (256*3.664 + 0.95*2.10/0.546 *
      (step^[1000]) (fun _ _ _ => 0) false (0.546/0.000549) 3) * T

/-- Bound the two-state path integral uniformly at all finite depths. -/
def Integral : Prop :=
  let step (H : Bool → ℝ → ℝ → ℝ) (p : Bool) (Z y : ℝ) :=
    ∫ x in Set.Ioc y Z,
      (if p then 0 else if x < 3.0001 then 1 else (0:ℝ)) +
      if (if p then (1:ℝ) else 2) ≤ x-1 then
        2/(x-1) * H (!p) (Z*(x-1)/x) (x-1) else 0
  ∀ d : ℕ, (step^[d]) (fun _ _ _ => 0) false (0.546/0.000549) 3 / 3 < 777

/-- Cancel the signed sieve at the least prime and count exactly
the even subsets at which the next odd test fails. -/
def Terminal : Prop :=
  ∀ b : ℝ,
  let legal (u : Finset ℝ) := ∀ x ∈ u,
    let v := u.filter (x < ·)
    Even v.card → (∑ y ∈ v, y) + 3*x < b
  let upper (r : Finset ℝ) := ∑ u ∈ r.powerset, if legal u then (-1:ℤ)^u.card else 0
  let count (r : Finset ℝ) : ℕ := if h : r.Nonempty then
    let t := r.min' h
    ((r.erase t).powerset.filter fun u =>
      legal u ∧ Even u.card ∧ b ≤ (∑ x ∈ u, x) + 3*t).card
    else 1
  ∀ r : Finset ℝ, upper r = (count r : ℤ)

lemma square_limit (x T : ℝ) (h : x/3 < 777) (ht : 0 ≤ T) :
    (256*3.664 + 0.95*2.10/0.546*x)*T ≤ 9700*T :=
  mul_le_mul_of_nonneg_right (by linarith only [h]) ht

lemma scaled (T k : ℝ) (h : 290000000 ≤ T) (hk : 0 < k) :
    k * (9700*(T/k)/T^2) ≤ 0.0000354 ∧
    k^2 * (0.00000001*(T/k)^2/T^2) ≤ 0.00000001 := by
  have ht : 0 < T := by linarith
  constructor
  · rw [← mul_div_assoc, show k*(9700*(T/k)) = 9700*T by field_simp]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h ht.le, ht]
  · field_simp
    norm_num

theorem square_transfer : Volume :=
  Switch.closed Switch.short Switch.first_lists

open Gap287.Path

theorem integral : Integral := by
  unfold Integral
  intro step d
  have h : (step^[d]) (fun _ _ _ => 0) = paths d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      funext p Z y
      cases p <;> simp [paths, step, kernel, start, stop]
  rw [h]
  exact path_bound d

open Gap287.RosserPaths

theorem terminal : Terminal := by
  classical
  intro b legal upper count r
  have eq : upper r = Gap287.RosserPaths.upper b r := by
    apply sum_congr rfl
    intro u hu
    unfold coeff
    have hu' : legal u ↔ Gap287.RosserPaths.legal b u := by rfl
    by_cases hv : legal u
    · rw [if_pos hv, if_pos (hu'.mp hv)]
    · rw [if_neg hv, if_neg (mt hu'.mpr hv)]
  rw [eq]
  by_cases hr : r.Nonempty
  · let t := r.min' hr
    have ht : t ∈ r := min'_mem r hr
    have hs (x : ℝ) (hx : x ∈ r.erase t) : t < x :=
      lt_of_le_of_ne (min'_le r x (mem_erase.mp hx).2) (mem_erase.mp hx).1.symm
    conv_lhs => rw [← insert_erase ht, path_count hs]
    unfold count
    rw [dif_pos hr]
    apply congrArg (fun s : Finset (Finset ℝ) => (s.card : ℤ))
    ext u
    simp only [Gap287.RosserPaths.paths, mem_filter]
    rfl
  · have h : r = ∅ := not_nonempty_iff_eq_empty.mp hr
    unfold count
    rw [dif_neg hr,h]
    simp [Gap287.RosserPaths.upper, coeff, Gap287.RosserPaths.legal]


set_option maxHeartbeats 1800000 in
theorem conclusion : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1.H2 := by
  intro L hlong f D X k V v rough marks b legal upper g hmix
  let count (r : Finset ℝ) : ℕ := if h : r.Nonempty then
    let t := r.min' h
    ((r.erase t).powerset.filter fun u =>
      legal u ∧ Even u.card ∧ b ≤ (∑ x ∈ u, x) + 3*t).card
    else 1
  let r (m : ℕ) : ℝ := if rough m 0.00055 then (count (marks m) : ℝ) else 0
  have hk : 0 < k := mul_pos (by norm_num) (Nat.cast_pos.mpr hlong)
  obtain ⟨hV,s,w,T,c,hwnd,hw,hm,hT,hc,hf,hp,hg,hmixed,hrough⟩ := hmix
  have ht : 0 < T := by linarith only [hT]
  have ht' : 0 < T/k := div_pos ht hk
  have he : g = r := by
    funext m
    have eq : upper (marks m) = (count (marks m) : ℤ) := terminal b (marks m)
    simp only [g, r, eq, Int.cast_natCast]
  have hdg (i : Fin (145*L)) : (∑ n ∈ s, w n * g (f i n)^2) ≤ 9700*(T/k) := by
    have hgi := hg i
    rw [he] at hgi ⊢
    apply (square_transfer V hV s w (f i) (T/k) hw ht' (hf i) (hrough i) hgi).trans
    exact square_limit _ _ (integral 1000) ht'.le
  obtain ⟨hd',he'⟩ := scaled T k hT hk
  apply ArcBound L f D X
  refine ⟨s,w,1/T,fun n i => g (f i n)/T,c/T^2,9700*(T/k)/T^2,
    0.00000001*(T/k)^2/T^2,hwnd,hw,hm,one_div_pos.mpr ht,?_,?_,?_,div_nonneg hc (sq_nonneg T),
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _),?_,?_,hd',he'⟩
  · intro n hn i
    change (if (f i n).Prime then 1/T else 0) ≤ g (f i n)/T
    rw [he]
    split
    next h =>
      have hl : |v (f i n) - 1| ≤ 1/10^12 := (hf i n hn).2
      have ha : 0.182 ≤ v (f i n) := by linarith only [(abs_le.mp hl).1]
      have hb : rough (f i n) 0.00055 := by
        simp only [rough, h.primeFactors, mem_singleton, forall_eq]
        linarith only [ha]
      have h0 : marks (f i n) = ∅ := by
        simp [marks, h.primeFactors, ha]
      simp [r,hb,h0,count]
    next =>
      have hn0 (m : ℕ) : 0 ≤ r m := by unfold r; split; exact Nat.cast_nonneg _; exact le_rfl
      exact div_nonneg (hn0 _) ht.le
  · have hj := (le_div_iff₀ ht).mpr hp
    simpa only [sum_div, mul_div_assoc, div_ite, ite_div, zero_div] using hj
  · have htotal : (∑ n ∈ s, w n * ∑ i, g (f i n)) ≤ 3.664*T := by
      simp only [mul_sum]
      rw [sum_comm]
      apply (sum_le_sum (fun i (_ : i ∈ univ) => hg i)).trans_eq
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      have hkk : ((145*L:ℕ):ℝ) = k := by simp [k]
      rw [hkk]
      field_simp
    have hj := (div_le_iff₀ ht).mpr htotal
    simpa only [sum_div, mul_div_assoc, g, upper, legal, marks, rough, v, V, b] using hj
  · intro i
    have hj := div_le_div_of_nonneg_right (hdg i) (sq_nonneg T)
    simpa only [div_pow, sum_div, mul_div_assoc] using hj
  · intro i j hij
    have hj := div_le_div_of_nonneg_right (hmixed i j hij) (sq_nonneg T)
    simp only [div_mul_div_comm, ← sq]
    simp only [← mul_div_assoc, ← sum_div, div_sub_div_same,
      abs_div, abs_of_nonneg (sq_nonneg T)]
    exact hj

end Gap287.Finish

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1.H2 := Gap287.Finish.conclusion

end
