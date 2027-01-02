import G41Height

/-! Exact interval bounds in the original and transformed coordinates.
Everything before the congruence change follows already from Forms. -/
noncomputable section
namespace Gap287.G41.Setup
open Finset Real Length
set_option maxHeartbeats 1600000

variable (b : Forms) {i n m M : ℕ}

def A (b : Forms) (i : ℕ) := b.D / b.c i
def F (b : Forms) (i : ℕ) := A b i * b.W
def x (b : Forms) (M i : ℕ) (s : ℝ) :=
  (A b i:ℝ) * (s * X b M) + b.T i 0

theorem slopeRange (hi : i ∈ range b.k) : 0 < A b i ∧ A b i ≤ b.D :=
  ⟨Nat.div_pos (Nat.le_of_dvd (denominator b) (multiplier b hi)) (b.cp i hi),Nat.div_le_self ..⟩

theorem linear (hi : i ∈ range b.k) (n : ℕ) :
    b.T i n = A b i*n + b.T i 0 := by
  have h := b.eqn i hi 0
  rw [Nat.mul_zero,zero_add] at h
  apply Nat.eq_of_mul_eq_mul_left (b.cp i hi)
  rw [b.eqn i hi,Nat.mul_add,h,A,← Nat.mul_assoc,Nat.mul_div_cancel' (multiplier b hi)]

theorem increasing (hi : i ∈ range b.k) : StrictMono (b.T i) := by
  intro n m lt
  rw [linear b hi n,linear b hi m]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left lt (slopeRange b hi).1) _

theorem inClass (hi : i ∈ range b.k) :
    b.T i n ≡ b.T i b.r [MOD F b i] ↔ n ≡ b.r [MOD b.W] := by
  rw [linear b hi n,linear b hi b.r]
  exact ⟨fun h => Nat.ModEq.mul_left_cancel' (slopeRange b hi).1.ne'
      (Nat.ModEq.add_right_cancel' _ h),fun h => (h.mul_left' _).add_right _⟩

theorem progression :
    n ∈ b.sample M ↔ n % b.W = b.r ∧ 2.997*X b M < (n:ℝ) ∧ (n:ℝ) ≤ 2.999*X b M := by
  have d : (0:ℝ) < b.D := Nat.cast_pos.mpr (denominator b)
  rw [Forms.mem,X,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ d,le_div_iff₀ d]
  apply and_congr_right
  intro _
  have l : 2997*(b.S*M) < 1000*(b.D*n) ↔
      2997*((b.S:ℝ)*M) < 1000*(b.D*(n:ℝ)) := by norm_cast
  have u : 1000*(b.D*n) ≤ 2999*(b.S*M) ↔
      1000*(b.D*(n:ℝ)) ≤ 2999*((b.S:ℝ)*M) := by norm_cast
  rw [l,u]
  constructor <;> rintro ⟨a,c⟩ <;> constructor <;> linarith only [a,c]

theorem atCoordinate (hi : i ∈ range b.k) :
    x b M i 2.997 < (b.T i n:ℝ) ∧ (b.T i n:ℝ) ≤ x b M i 2.999 ↔
      2.997*X b M < (n:ℝ) ∧ (n:ℝ) ≤ 2.999*X b M := by
  have a : (0:ℝ) < A b i := Nat.cast_pos.mpr (slopeRange b hi).1
  rw [linear b hi n,Nat.cast_add,Nat.cast_mul,x,x,add_lt_add_iff_right,
    add_le_add_iff_right,mul_lt_mul_iff_right₀ a,mul_le_mul_iff_right₀ a]

theorem imageClass (hi : i ∈ range b.k) (proper : b.r < b.W) :
    m ∈ (b.sample M).image (b.T i) ↔
    m ≡ b.T i b.r [MOD F b i] ∧ x b M i 2.997 < (m:ℝ) ∧ (m:ℝ) ≤ x b M i 2.999 := by
  have equiv (n : ℕ) : b.T i n ≡ b.T i b.r [MOD F b i] ↔ n % b.W = b.r := by
    rw [inClass b hi,Nat.ModEq,Nat.mod_eq_of_lt proper]
  constructor
  · intro hit
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hit
    rw [equiv,atCoordinate b hi]
    exact (progression b).mp hn
  rintro ⟨eq,lo,top⟩
  have ge : b.T i 0 ≤ m := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact le_trans (le_add_of_nonneg_left (by unfold X;positivity)) lo.le
  have delta : b.T i 0 ≡ m [MOD A b i] := by
    have r := eq.symm.of_dvd (dvd_mul_right (A b i) b.W)
    rw [linear b hi b.r] at r
    have e : A b i * b.r ≡ 0 [MOD A b i] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
    exact (by simpa only [zero_add] using e.symm.add_right (b.T i 0) :
      b.T i 0 ≡ A b i*b.r + b.T i 0 [MOD A b i]).trans r
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' ge).mp delta
  have e : m = b.T i n := by rw [linear b hi n,← hn,Nat.sub_add_cancel ge]
  subst m
  rw [equiv] at eq
  exact mem_image.mpr ⟨n,(progression b).mpr ⟨eq,(atCoordinate b hi).mp ⟨lo,top⟩⟩,rfl⟩

theorem endpointBounds (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) {s : ℝ} (lo : 1 ≤ s) (top : s ≤ 3) :
    X b M ≤ x b M i s ∧ x b M i s ≤ 10*b.D*X b M := by
  have a : (1:ℝ) ≤ A b i := by exact_mod_cast (slopeRange b hi).1
  have up : (A b i:ℝ) ≤ b.D := by exact_mod_cast (slopeRange b hi).2
  have d : (0:ℝ) < b.D := Nat.cast_pos.mpr (denominator b)
  have xp := endpoint b (show 0 < M by have := Forms.large big;omega)
  have high : (b.T i 0:ℝ) ≤ (b.D:ℝ)*X b M := by
    rw [X,mul_div_cancel₀ _ d.ne']
    have e := b.eqn i hi 0
    rw [mul_zero,zero_add] at e
    have cmp := Nat.le_mul_of_pos_left (b.T i 0) (b.cp i hi)
    have z := b.offset big hi
    exact_mod_cast (show b.T i 0 ≤ b.S*M by omega)
  have step := mul_le_mul_of_nonneg_right (mul_le_mul lo a zero_le_one (by linarith)) xp.le
  have upper := mul_le_mul_of_nonneg_right
    (mul_le_mul top up (by positivity) (by norm_num)) xp.le
  unfold x
  constructor
  · linarith only [step,Nat.cast_nonneg (α := ℝ) (b.T i 0)]
  linarith only [high,upper,mul_pos d xp]

#print axioms slopeRange
#print axioms linear
#print axioms increasing
#print axioms inClass
#print axioms progression
#print axioms atCoordinate
#print axioms imageClass
#print axioms endpointBounds
end Gap287.G41.Setup
