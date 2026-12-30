import G28Spacing

/-! Explicit locations relative to both remaining windows of G27.
The integer multiplier is exactly the literal in g24/contact/Triple.lean. -/
namespace Gap287.G28

set_option exponentiation.threshold 90000
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def mid : ℕ :=
  1 + 228443202688037824213343920989872020127050251200801625179898043606653898661589549791703687084071690787638670733424863651827077708479606178400000 * 2^17000

def limit (z : ℕ) : ℕ := 2^(2^(4096*(145*2^z)^10))
def seed : ℕ := 1181*4096*2^18000

private theorem envelope {d r : ℕ} (sz : r = 2^35) (lo : 1 ≤ d) (hi : d ≤ (4096*r)^r)
    {z : ℕ} (hz : 41 ≤ z) : 16*seed^d < limit z := by
  have pow : (2:ℕ)^41 ≤ 2^z := Nat.pow_le_pow_right (by decide) hz
  have huge : 15 + 47*r < 4096*(145*2^z)^10 := by
    have h₁ := Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) (145*2^z)
    have h₂ : 15 + 47*2^35 < (2:ℕ)^41 := by decide +kernel
    omega
  have size : d ≤ 2^(47*r) := by
    rw [pow_mul]
    exact le_trans hi (Nat.pow_le_pow_left (show 4096*r ≤ 2^47 by rw [sz]; decide +kernel) _)
  have stage : 4+18024*d < 2^(4096*(145*2^z)^10) := by
    apply lt_trans _ (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) huge)
    rw [pow_add]
    have step := Nat.mul_le_mul_left ((2:ℕ)^15) size
    omega
  calc
    _ ≤ 16*(2^18024)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide +kernel) _)
    _ = 2^(4+18024*d) := by rw [pow_add,pow_mul]; rfl
    _ < _ := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) stage

private theorem room (z : ℕ) : (2:ℕ)^34000 < limit z := by
  have h₁ : 0 < (145 * 2^z:ℕ)^10 := by positivity
  have h₂ : 16 ≤ 4096*(145 * 2^z:ℕ)^10 :=
    le_trans (by decide : 16 ≤ 4096*1) (Nat.mul_le_mul_left 4096 h₁)
  have h₃ : 34000 < 2^(4096*(145 * 2^z:ℕ)^10) :=
    lt_of_lt_of_le (by decide : 34000 < (2:ℕ)^16) (Nat.pow_le_pow_right (by decide) h₂)
  exact Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h₃

theorem windows :
    (∀ e : ℕ, (29*1066001^849-1 < 16*1181^e ∧ 16*1181^e < 12196*mid) ↔
        1666 ≤ e ∧ e ≤ 1713) ∧
    (∀ e : ℕ, (12220*mid < 16*1181^e ∧ 16*1181^e < 2^34000) ↔
        1714 ≤ e ∧ e ≤ 3331) ∧
    (∀ e : ℕ, (29*1066001^849-1 < 24*20107^e ∧ 24*20107^e < 12196*mid) ↔
        1190 ≤ e ∧ e ≤ 1223) ∧
    (∀ e : ℕ, (12220*mid < 24*20107^e ∧ 24*20107^e < 2^34000) ↔
        1224 ≤ e ∧ e ≤ 2378) ∧
    2^17000 < 29*1066001^849-1 ∧ 2^34000 < limit 400000000000 := by
  have bracket {L U K p a b : ℕ} (hp : 0 < p)
      (before : K*p^(a-1) ≤ L) (firstHit : L < K*p^a)
      (lastHit : K*p^b < U) (after : U ≤ K*p^(b+1)) :
      (∀ e : ℕ, (L < K*p^e ∧ K*p^e < U) ↔ a ≤ e ∧ e ≤ b) := by
    intro e
    constructor
    · rintro ⟨lo,hi⟩
      constructor
      · by_contra! h
        exact lo.not_ge ((Nat.mul_le_mul_left K
          (Nat.pow_le_pow_right hp (show e ≤ a-1 by omega))).trans before)
      · by_contra! h
        exact hi.not_ge (after.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right hp h)))
    · rintro ⟨lo,hi⟩
      exact ⟨firstHit.trans_le (Nat.mul_le_mul_left K (Nat.pow_le_pow_right hp lo)),
        lt_of_le_of_lt (Nat.mul_le_mul_left K (Nat.pow_le_pow_right hp hi)) lastHit⟩
  refine ⟨bracket ?_ ?_ ?_ ?_ ?_,bracket ?_ ?_ ?_ ?_ ?_,bracket ?_ ?_ ?_ ?_ ?_,
    bracket ?_ ?_ ?_ ?_ ?_,?_,room _⟩
  all_goals decide +kernel

private theorem late (r z : ℕ) (hr : r = 2^35) (hz : 41 ≤ z) :
    ∃ X : ℕ, 12220*mid < X ∧ 1180*X < limit z ∧
      ∀ M : ℕ, X ≤ M → M ≤ 1180*X → ¬ site M := by
  have base : 0 < seed := by decide +kernel
  obtain ⟨d,hd,hi,joint⟩ := synchronize base
    (show 0 < r by rw [hr]; decide) (by decide : 0 < (4096:ℕ))
  have env := envelope hr hd hi hz
  clear hi
  let Z := 2^18000*seed^(d-1)
  have size : seed^d = 1181*4096*Z := by
    clear env
    conv => lhs; rw [show d = d-1+1 by omega,pow_succ']
    unfold Z seed
    ring
  refine ⟨16*(4096+1)*Z,?_,?_,?_⟩
  · have high : 12220*mid < 2^18000 := by decide +kernel
    exact high.trans_le ((Nat.le_mul_of_pos_right _ (pow_pos base (d-1))).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  · apply lt_of_le_of_lt _ env
    clear env
    rw [size]
    omega
  · intro M le lt
    rw [hr] at joint
    exact empty_band (b := 1) (a := 1180) rfl (by decide) size joint M le (by simpa using lt)

/-- A factor-1180 closed band missed by the entire row test inside
the second open window. The endpoints are existential, with a height bound. -/
theorem second_void :
    ∃ X : ℕ, 12220*mid < X ∧ 1180*X < limit 400000000000 ∧
      ∀ M : ℕ, X ≤ M → M ≤ 1180*X → ¬ site M :=
  late (2^35) 400000000000 rfl (by decide)

#print axioms windows
#print axioms second_void
end Gap287.G28
