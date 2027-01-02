import G41Wheel
import G41Tuple
import G41Forms

/-! Instantiate the G41 forms on one specific progression after any permitted
reservation. The shift, common modulus, coefficients and wheel are fixed by
the construction, while the prime counts are the actual counts of Forms. -/
noncomputable section
namespace Gap287.G41.Setup
open Finset
set_option maxHeartbeats 1500000

variable {k v p u r : ℕ} {h : ℕ → ℕ} {b : Forms}

def make (size : k = 11 * 2^4079) (ok : Partial k v k h)
    (a : Intercept k h u) (_q : Class k v h u r) : Forms where
  k := k
  S := S k
  D := D k h
  u := u
  W := W k v
  r := r
  g := group k
  h := h
  c := c k h u
  T := form k h u
  size := size
  sp := (sizeS (sizeFacts size).1).1
  dp := fits (sizeFacts size).1 (sizeFacts size).2.1 ok
  up := a.cap
  db := upperD (sizeFacts size).1 (sizeFacts size).2.1 ok
  rangeG := fun _ hi => groupLT (sizeFacts size).1 (sizeFacts size).2.1 (mem_range.mp hi)
  shift := fun _ hi => shift (sizeFacts size).1 (ok.slots _ (mem_range.mp hi))
  cp := fun _ _ => coeffPos ..
  cb := fun _ hi => coeffBound (sizeFacts size).1 (sizeFacts size).2.1 ok a (mem_range.mp hi)
  eqn := fun _ _ _ => coeffForm ..
  diff := by
    intro i _ j hj order
    have ij : i < j := lt_of_not_ge fun ji => order.not_ge (Nat.div_le_div_right ji)
    exact edgeBoth (sizeFacts size).1 (sizeFacts size).2.1 ok a
      ((memEdge (e := (i,j))).mpr ⟨ij,mem_range.mp hj⟩)

structure Genuine (b : Forms) (v : ℕ) : Prop where
  reserved : Reserved b.k v
  shifts : Partial b.k v b.k b.h
  initial : Intercept b.k b.h b.u
  avoid : Class b.k v b.h b.u b.r
  spacing : b.S = S b.k
  modulus : b.D = D b.k b.h
  wheel : b.W = W b.k v
  indices : b.g = group b.k
  factors : b.c = c b.k b.h b.u
  forms : b.T = form b.k b.h b.u

theorem setup (v : ℕ) (reserve : Reserved (11 * 2^4079) v) :
    ∃ b : Forms, Genuine b v := by
  have construct (k : ℕ) (size : k = 11 * 2^4079) (rv : Reserved k v) :
      ∃ b : Forms, Genuine b v := by
    obtain ⟨hk,div,_⟩ := sizeFacts size
    obtain ⟨h,ok⟩ := tuple hk div v
    obtain ⟨u,a⟩ := intercept ok
    obtain ⟨r,q⟩ := chooseClass hk div ok a
    exact ⟨make size ok a q,rv,ok,a,q,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact construct _ rfl reserve

def chosen (v : ℕ) (reserve : Reserved (11 * 2^4079) v) : Forms :=
  Classical.choose (setup v reserve)

theorem chosenSpec (v : ℕ) (reserve : Reserved (11 * 2^4079) v) :
    Genuine (chosen v reserve) v := Classical.choose_spec (setup v reserve)

theorem Genuine.equal (s : Genuine b v) :
    ∀ j ∈ range 11, 11*((range b.k).filter fun i => b.g i = j).card = b.k := by
  intro j hj
  obtain ⟨hk,div,_⟩ := sizeFacts b.size
  rw [s.indices,groups hk div (mem_range.mp hj),Nat.mul_div_cancel' div]

theorem Genuine.divisor (s : Genuine b v) : ∀ i ∈ range b.k, b.c i ∣ b.D := by
  intro i _
  rw [s.factors,s.modulus]
  exact Nat.gcd_dvd_left ..

theorem Genuine.interval (s : Genuine b v) : 0 < b.u ∧ b.r < b.W := by
  rw [s.wheel]
  exact ⟨s.initial.positive,s.avoid.lt⟩

theorem Genuine.strict (s : Genuine b v) {i j : ℕ} (hi : i ∈ range b.k)
    (hj : j ∈ range b.k) (lt : i < j) :
    b.h i < b.h j ∧ (b.h j-b.h i) ∣ b.c i ∧ (b.h j-b.h i) ∣ b.c j ∧
      b.h j-b.h i < b.c i ∧ b.h j-b.h i < b.c j := by
  obtain ⟨hk,div,_⟩ := sizeFacts b.size
  have he : (i,j) ∈ edges b.k := memEdge.mpr ⟨lt,mem_range.mp hj⟩
  obtain ⟨l,r⟩ := edgeBoth hk div s.shifts s.initial he
  rw [s.factors]
  exact ⟨(apart hk lt (s.shifts.slots _ (mem_range.mp hi))
    (s.shifts.slots _ (mem_range.mp hj))).1,l,r,
    coeffStrict (e := (i,j)) hk div s.shifts s.initial (mem_range.mp hi) (mem_filter.mpr ⟨he,Or.inl rfl⟩),
    coeffStrict (e := (i,j)) hk div s.shifts s.initial (mem_range.mp hj) (mem_filter.mpr ⟨he,Or.inr rfl⟩)⟩

theorem Genuine.fixed (s : Genuine b v) (pp : p.Prime) (d : p ∣ b.D) :
    p ∣ b.W ∧ ∀ i ∈ range b.k, p ∣ b.D/b.c i ∧ ¬p ∣ (b.u+b.h i)/b.c i := by
  rw [s.modulus] at d
  rw [s.wheel,s.modulus,s.factors]
  exact ⟨divisorWheel b.size s.reserved s.shifts pp d, fun _ hi =>
    slopePrime s.shifts s.initial (mem_range.mp hi) pp d⟩

theorem Genuine.reduced (s : Genuine b v) {i : ℕ} (hi : i ∈ range b.k) :
    (b.T i b.r).Coprime (b.D/b.c i * b.W) ∧
    (b.D/b.c i * b.W).totient = b.D/b.c i * b.W.totient := by
  rw [s.forms,s.wheel,s.modulus,s.factors]
  exact ⟨Setup.reduced s.avoid (mem_range.mp hi),
    totientFixed b.size s.reserved s.shifts b.u i⟩

theorem Genuine.roots (s : Genuine b v) (pp : p.Prime) (free : ¬p ∣ b.D)
    {i : ℕ} (hi : i ∈ range b.k) :
    ∃ r : ℕ → ℕ, Set.InjOn r (↑(range b.k)) ∧ r i = 0 ∧ ∀ j < b.k,
      r j < p ∧ (j ≠ i → r j ≠ 0) ∧
        b.c i*r j + b.h j ≡ b.h i [MOD p] ∧
          ∀ n, p ∣ b.T j n ↔ b.T i n ≡ r j [MOD p] := by
  obtain ⟨hk,div,_⟩ := sizeFacts b.size
  rw [s.modulus] at free
  rw [s.forms,s.factors]
  exact transformed hk div s.shifts s.initial pp free (mem_range.mp hi)

#print axioms setup
#print axioms chosenSpec
#print axioms Genuine.equal
#print axioms Genuine.divisor
#print axioms Genuine.interval
#print axioms Genuine.strict
#print axioms Genuine.fixed
#print axioms Genuine.reduced
#print axioms Genuine.roots
end Gap287.G41.Setup
