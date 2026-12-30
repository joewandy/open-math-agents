import G28Examples
import G28Sync

/-! The optimal uniform multiplicative factor for this family is 1181.
The lower result ranges over all primes, including unsurveyed ones. -/
namespace Gap287.G28
open G27 Finset

theorem every_scale (X : ℕ) (h : 16 < X) :
    ∃ e : ℕ, 0 < e ∧ X ≤ 16*1181^e ∧ 16*1181^e < 1181*X ∧ site (16*1181^e) := by
  have ok : ∃ i : ℕ, X ≤ 16*1181^i :=
    ⟨X,(Nat.lt_pow_self (by decide : 1 < (1181:ℕ))).le.trans (Nat.le_mul_of_pos_left _ (by decide))⟩
  let i := Nat.find ok
  have hi : X ≤ 16*1181^i := Nat.find_spec ok
  have pos : 0 < i := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,pow_zero,mul_one] at hi
    omega
  refine ⟨i,pos,hi,?_,16,1181,i,le_rfl,by decide,first,pos,rfl⟩
  have hprev : 16*1181^(i-1) < X := lt_of_not_ge
    (Nat.find_min ok (show i-1 < i by omega))
  calc
    _ = 1181*(16*1181^(i-1)) := by
      conv => lhs; rw [show i = i-1+1 by omega,pow_succ]
      ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hprev (by decide)

set_option exponentiation.threshold 20000 in
theorem scale_loss (X : ℕ) (big : 2^17000 ≤ X) :
    ∃ M, X ≤ M ∧ M < 1181*X ∧ (∃ S, fixedUnit M S) ∧
      ∀ (S : Finset ℕ) (m : ℕ), 0 < m → m ∈ S → M ∈ S →
        (∀ n ∈ S, m ≤ n ∧ n ≤ M) → mass S = 1 →
          1033*M < 100000 * #(holes S m M) := by
  have large : 16 < X := lt_of_lt_of_le
    (by decide : 16 < (2:ℕ)^5) ((Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 17000)).trans big)
  obtain ⟨e,pos,le,lt,h⟩ := every_scale X large
  exact ⟨_,le,lt,site_attained h (big.trans le),fun _ _ => eighth first pos (by decide)⟩

def near (B Y : ℕ) : Prop :=
  ∀ p : ℕ, 1 < p → p < 2^35 → ∃ a : ℕ, B*Y < (B+1)*p^a ∧ B*p^a < (B+1)*Y

theorem split_site {M B Y : ℕ} (h : site M) (joint : near B Y) :
    1181*B*M < 16*(B+1)*Y ∨ 16*B*Y < (B+1)*M := by
  obtain ⟨K,p,e,k16,k24,loss,_,rfl⟩ := h
  obtain ⟨a,lo,hi⟩ := joint p loss.prime.one_lt (upper_base k24 loss)
  rcases lt_or_ge e a with l|l
  · left
    calc
      _ = (1181*K)*(B*p^e) := by ring
      _ ≤ (16*p)*(B*p^e) := Nat.mul_le_mul_right _ (lower_base k16 k24 loss)
      _ = 16*(B*p^(e+1)) := by rw [pow_succ]; ring
      _ ≤ 16*(B*p^a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right loss.prime.pos l))
      _ < 16*((B+1)*Y) := Nat.mul_lt_mul_of_pos_left hi (by decide)
      _ = _ := by ring
  · right
    calc
      _ = 16*(B*Y) := by ring
      _ < 16*((B+1)*p^a) := Nat.mul_lt_mul_of_pos_left lo (by decide)
      _ ≤ K*((B+1)*p^e) := Nat.mul_le_mul k16 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right loss.prime.pos l))
      _ = _ := by ring

private theorem margin {a b : ℕ} (less : a < 1181*b) :
    a*(4096*b+1)^2 ≤ b*1181*(4096*b)^2 := by
  have x := Nat.mul_le_mul_right ((4096*b+1)^2) (show a+1 ≤ 1181*b from less)
  nlinarith only [x,Nat.zero_le b,Nat.zero_le (b*b)]

theorem empty_band {Z B Y a b : ℕ} (h : B = 4096*b) (less : a < 1181*b)
    (size : Y = 1181*B*Z) (joint : near B Y) :
    ∀ M : ℕ, 16*(B+1)*Z ≤ M → b*M ≤ a*(16*(B+1)*Z) → ¬site M := by
  intro M lo hi bad
  rcases split_site bad joint with small|large
  · apply small.not_ge
    rw [size]
    calc
      _ = 1181*B*(16*(B+1)*Z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ lo
  · apply large.not_ge
    have bp : 0 < b := by omega
    have mm : a*(B+1)^2 ≤ b*1181*B^2 := by rw [h]; exact margin less
    refine Nat.le_of_mul_le_mul_left ?_ bp
    calc
      b*((B+1)*M) = (B+1)*(b*M) := by ring
      _ ≤ (B+1)*(a*(16*(B+1)*Z)) := Nat.mul_le_mul_left _ hi
      _ = (a*(B+1)^2)*(16*Z) := by ring
      _ ≤ (b*1181*B^2)*(16*Z) := Nat.mul_le_mul_right _ mm
      _ = b*(16*B*Y) := by rw [size]; ring

/-- Arbitrarily late empty bands for every smaller rational factor. -/
theorem sharp (a b X₀ : ℕ) (less : a < 1181*b) :
    ∃ X : ℕ, X₀ < X ∧ ∀ M : ℕ, X ≤ M → b*M ≤ a*X → ¬site M := by
  let B := 4096*b
  let A := 1181*B*(X₀+1)
  have hb : 0 < B := by unfold B; omega
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨d,hd,_,joint⟩ := synchronize ha (by decide : 0 < (2:ℕ)^35) hb
  let Z := (X₀+1)*A^(d-1)
  have eq : A^d = 1181*B*Z := by
    unfold Z
    conv => lhs; rw [show d = d-1+1 by omega,pow_succ']
    unfold A
    ring
  refine ⟨16*(B+1)*Z,?_,empty_band rfl less eq joint⟩
  have ge : X₀+1 ≤ Z := Nat.le_mul_of_pos_right _ (pow_pos ha _)
  exact ge.trans (Nat.le_mul_of_pos_left _ (by positivity))

#print axioms every_scale
#print axioms scale_loss
#print axioms split_site
#print axioms empty_band
#print axioms sharp
end Gap287.G28
