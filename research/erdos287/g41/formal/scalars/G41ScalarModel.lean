import G41Pairing
import G41SlotValues
import G41RoundReturn

/-! Normalisation of the local comparison. Each prime test contributes
one factor 1/(wV), each long component contributes J/(wV), and the
normalising product I^k is used exactly once in every entry. -/
noncomputable section
namespace Gap287.G41.Scalars
open Finset Univariate
open scoped Classical
set_option maxHeartbeats 2400000

/-- Error of the model relative to the enlarged product of slot masses. -/
def Compared (a : Main.Data) : Prop :=
  ∀ (E : Finset ℕ), E.card ≤ 2 → ∀ (l r : Option ℕ),
    |Local.model a.b.k a.v a.R E l r - Slots.base a E l r| ≤ 0.00000001*Slots.top a E l r

variable {a : Main.Data} {i j : ℕ}

private lemma normalize {x b t U c B T : ℝ} (h : |x-b| ≤ 0.00000001*t)
    (up : 0 < U) (cp : 0 ≤ c) (be : c*b = B*U) (te : c*t = T*U) :
    |c*(x/U)-B| ≤ 0.00000001*T := by
  have eq : (c*(x/U)-B)*U = c*(x-b) := by
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ up.ne',← be,mul_sub]
  have ab := congrArg abs eq
  rw [abs_mul,abs_of_pos up,abs_mul,abs_of_nonneg cp] at ab
  apply le_of_mul_le_mul_right _ up
  rw [ab, mul_assoc 0.00000001,← te,mul_left_comm 0.00000001]
  exact mul_le_mul_of_nonneg_left h cp

private lemma largeI (u : Estimates a) : 0 < a.I := zero_lt_one.trans_le u.IJ.1

private lemma largeW (u : Estimates a) : 0 < a.w*a.v := mul_pos u.h.wp u.h.vp

private lemma ppValue (u : Estimates a) (n : ℕ) (le : n ≤ a.b.k) :
    (1 / (a.w*a.v))^n * (a.I^(a.b.k-n) * a.J^(2*n)) = a.d^n * a.I^a.b.k := by
  have e : 1 / (a.w*a.v) * a.J^2 = a.d * a.I := by
    unfold Main.Data.d Rate.intensity
    have ip := largeI u
    have vp := u.h.vp
    have wp := u.h.wp
    field_simp
  rw [pow_mul,mul_left_comm,← mul_pow,e,mul_pow,mul_left_comm,← pow_add,Nat.sub_add_cancel le]

/-- Short polynomials on both sides. The exact power is the number
of distinct marked labels in the common list of tests. -/
theorem ppModel (u : Estimates a) (m : Compared a) {E : Finset ℕ}
    (sub : E ⊆ a.test.labels) (two : E.card ≤ 2) :
    |(1 / (a.w*a.v))^E.card * (Local.model a.b.k a.v a.R E none none / a.I^a.b.k) -
      a.d^E.card| ≤ 0.00000001*a.d^E.card := by
  have h := m E two none none
  obtain ⟨b,t⟩ := Slots.pp a sub
  rw [b,t] at h
  have e := ppValue u E.card (two.trans a.b.kLower)
  exact normalize h (pow_pos (largeI u) _) (pow_nonneg (one_div_nonneg.mpr (largeW u).le) _) e e

theorem pairModel (u : Estimates a) (m : Compared a)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j) :
    |(1 / (a.w*a.v))^2 * (Local.model a.b.k a.v a.R {i,j} none none / a.I^a.b.k) -
      a.d^2| ≤ 0.00000001*a.d^2 := by
  have sub : ({i,j} : Finset ℕ) ⊆ a.test.labels :=
    insert_subset hi (singleton_subset_iff.mpr hj)
  have two : ({i,j} : Finset ℕ).card = 2 := by simp [ne]
  simpa only [two] using ppModel u m sub two.le

theorem massModel (u : Estimates a) (m : Compared a) :
    |Rounding.unit a none none - 1| ≤ 0.00000001 := by
  unfold Rounding.unit
  simpa only [card_empty,pow_zero,one_mul,mul_one,Pairing.reduce] using
    ppModel u m (empty_subset _) (by simp)

theorem singleModel (u : Estimates a) (m : Compared a) (hi : i ∈ a.test.labels) :
    |(1 / (a.w*a.v)) * (Local.model a.b.k a.v a.R {i} none none / a.I^a.b.k) -
      a.d| ≤ 0.00000001*a.d := by
  simpa only [card_singleton,pow_one] using ppModel u m (singleton_subset_iff.mpr hi) (by simp)

theorem crossModel (u : Estimates a) (m : Compared a) (hi : i ∈ a.test.labels) :
    |Rounding.z a * Rounding.unit a none (some i)| ≤ 0.00000001*a.d := by
  have h := m ∅ (by simp) none (some i)
  obtain ⟨b,t⟩ := Slots.pq hi
  rw [Pairing.reduce,b,t] at h
  have z : Rounding.z a * (a.I^(a.b.k-1)*a.J) = a.d * a.I^a.b.k := by
    have e := ppValue u 1 (le_trans (by decide) a.b.kLower)
    rw [pow_one, pow_one, mul_one] at e
    rw [← e,Rounding.z]
    ring
  have e := normalize h (pow_pos (largeI u) a.b.k) (Rounding.zBounds u.h).1
      (show Rounding.z a * 0 = 0 * a.I^a.b.k by rw [mul_zero,zero_mul]) z
  rwa [sub_zero] at e

/-- Common centre for the double-long and once-tested mixed models. -/
def centre (a : Main.Data) (i j : ℕ) :=
  if i = j then a.d * (keptLong a / (a.w*a.v)) else 0

/-- The enlarged long range occurs on the diagonal. Two independent
ordinary replacements determine the error scale off the diagonal. -/
def cap (a : Main.Data) (i j : ℕ) :=
  if i = j then a.d * (totalLong a / (a.w*a.v)) else a.d^2

private lemma diagonal (u : Estimates a) (x : ℝ) :
    (Rounding.z a)^2 * (a.I^(a.b.k-1)*x) = (a.d*(x/(a.w*a.v))) * a.I^a.b.k := by
  have e := ppValue u 1 (le_trans (by decide) a.b.kLower)
  rw [pow_one,pow_one,mul_one] at e
  rw [mul_right_comm a.d,← e,Rounding.z]
  ring

private lemma qqValue (u : Estimates a) (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) :
    (Rounding.z a)^2 * Slots.base a ∅ (some i) (some j) = centre a i j * a.I^a.b.k ∧
    (Rounding.z a)^2 * Slots.top a ∅ (some i) (some j) = cap a i j * a.I^a.b.k := by
  obtain ⟨b,t⟩ := Slots.qq hi hj
  rw [b,t,centre,cap]
  by_cases ne : i = j
  · simp only [if_pos ne]
    exact ⟨diagonal u _,diagonal u _⟩
  simp only [if_neg ne,mul_zero,zero_mul,true_and]
  rw [← ppValue u 2 a.b.kLower,Rounding.z]
  ring

theorem extraModel (u : Estimates a) (m : Compared a)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) :
    |(Rounding.z a)^2 * Rounding.unit a (some i) (some j) - centre a i j| ≤
      0.00000001*cap a i j := by
  have h := m ∅ (by simp) (some i) (some j)
  rw [Pairing.reduce] at h
  obtain ⟨b,t⟩ := qqValue u hi hj
  exact normalize h (pow_pos (largeI u) _) (sq_nonneg _) b t

theorem mixedModel (u : Estimates a) (m : Compared a)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) :
    |Rounding.z a * ((1 / (a.w*a.v)) *
      (Local.model a.b.k a.v a.R {j} none (some i) / a.I^a.b.k)) - centre a i j| ≤
      0.00000001*cap a i j := by
  obtain ⟨b,t⟩ := qqValue u hi hj
  obtain ⟨b₀,t₀⟩ := Slots.qq hi hj
  obtain ⟨b₁,t₁⟩ := Slots.pqMarked hi hj
  rw [← mul_assoc]
  apply normalize (m {j} (by simp) none (some i)) (pow_pos (largeI u) _)
    (mul_nonneg (Rounding.zBounds u.h).1 (one_div_nonneg.mpr (largeW u).le))
  · rw [← b,b₀,b₁,Rounding.z]
    split_ifs <;> ring
  · rw [← t,t₀,t₁,Rounding.z]
    split_ifs <;> ring

#print axioms ppModel
#print axioms pairModel
#print axioms massModel
#print axioms singleModel
#print axioms crossModel
#print axioms extraModel
#print axioms mixedModel
end Gap287.G41.Scalars
