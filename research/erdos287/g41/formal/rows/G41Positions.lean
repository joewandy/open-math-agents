import G41PrimeBudget

/-! Equal groups and separated label intervals, with the prescribed small digits.
The label i here is zero-based. -/
namespace Gap287.G41.Setup
open Finset
set_option maxHeartbeats 1400000

def S₀ (k : ℕ) := k^(900*k)
def S (k : ℕ) := 10^6*k*S₀ k
def group (k i : ℕ) := i/(k/11)
def localIndex (k i : ℕ) := i%(k/11)
def left (k i : ℕ) := (group k i*(10^6*k)+localIndex k i)*S₀ k
def Slot (k i a : ℕ) : Prop := left k i ≤ a ∧ 100*a ≤ 100*left k i + S₀ k
def valuation (p i : ℕ) := i/(p-1)
def digit (p i : ℕ) := i%(p-1)+1
def preferred (p i : ℕ) := p^(valuation p i)*digit p i
def Match (k i a : ℕ) : Prop :=
  ∀ p ∈ small k, a ≡ preferred p i [MOD p^(digits k p)]

variable {k i j a b p : ℕ}

theorem sizeS (hk : 10000 ≤ k) : 0 < S k ∧ 11*S k < k^(902*k) := by
  have hp : 0 < k := by omega
  have some : 11*10^6 < k^2 := lt_of_lt_of_le (by decide : 11*10^6 < 10000^2)
    (Nat.pow_le_pow_left hk _)
  refine ⟨by unfold S S₀; positivity,?_⟩
  unfold S S₀
  calc
    _ = 11*10^6*k*k^(900*k) := by ring
    _ < k^2*k*k^(900*k) := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right some hp) (by positivity)
    _ ≤ _ := by
      rw [← pow_succ,← pow_add]
      exact Nat.pow_le_pow_right hp (by omega)

theorem groupLT (hk : 10000 ≤ k) (div : 11 ∣ k) (hi : i < k) : group k i < 11 := by
  unfold group
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_div_cancel' div]
  exact hi

theorem groups (hk : 10000 ≤ k) (div : 11 ∣ k) (hj : j < 11) :
    ((range k).filter fun i => group k i = j).card = k/11 := by
  let m := k/11
  have mp : 0 < m := by unfold m; omega
  have eq : 11*m = k := Nat.mul_div_cancel' div
  rw [← card_range (k/11)]
  apply card_bij' (fun i _ => i%m) (fun a _ => a + m*j)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ mp)
  · intro a ha
    have low := mem_range.mp ha
    have cap := Nat.mul_le_mul_right m hj
    rw [Nat.succ_mul,eq,mul_comm j] at cap
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · change a < m at low
      omega
    · change (a+m*j)/m = j
      rw [Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt low,zero_add]
  · intro i hi
    have idx : i/m = j := (mem_filter.mp hi).2
    exact idx ▸ Nat.mod_add_div i m
  · intro a ha
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp ha)]

theorem shift (hk : 10000 ≤ k) (sl : Slot k i a) :
    group k i*S k ≤ a ∧ 10000*a < 10000*(group k i*S k) + S k := by
  have lo : left k i = group k i*S k + localIndex k i*S₀ k := by
    unfold S left
    ring
  obtain ⟨lb,ub⟩ := sl
  rw [lo] at lb ub
  have idx : localIndex k i < k := (Nat.mod_lt i (by omega : 0 < k/11)).trans_le (by omega)
  have sp : 0 < S₀ k := by unfold S₀; positivity
  have step := Nat.mul_le_mul_right (S₀ k) idx
  rw [Nat.succ_mul] at step
  have scale : S k = 1000000*(k*S₀ k) := by unfold S; ring
  omega

theorem cap (hk : 10000 ≤ k) (div : 11 ∣ k) (hi : i < k) (sl : Slot k i a) :
    a < 11*S k := by
  have g := groupLT hk div hi
  have u := Nat.mul_le_mul_right (S k) (show group k i ≤ 10 by omega)
  have w := (shift hk sl).2
  omega

theorem apart (hk : 10000 ≤ k) (lt : i < j) (si : Slot k i a) (sj : Slot k j b) :
    a < b ∧ S₀ k < 2*(b-a) := by
  have mono : group k i ≤ group k j := Nat.div_le_div_right lt.le
  have unit : group k i*(10^6*k)+localIndex k i <
      group k j*(10^6*k)+localIndex k j := by
    rcases eq_or_lt_of_le mono with same|less
    · have li : localIndex k i + (k/11)*group k i = i := Nat.mod_add_div ..
      have lj : localIndex k j + (k/11)*group k j = j := Nat.mod_add_div ..
      rw [same] at li ⊢
      omega
    · have inc := Nat.mul_le_mul_right (10^6*k) less
      rw [Nat.succ_mul] at inc
      have rem : localIndex k i < k/11 := Nat.mod_lt _ (by omega)
      norm_num at inc ⊢
      omega
  have l : left k i + S₀ k ≤ left k j := by
    unfold left
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ unit
  have sp : 0 < S₀ k := by unfold S₀; positivity
  obtain ⟨_,ub⟩ := si
  obtain ⟨lb,_⟩ := sj
  omega

theorem smallCRT (k i : ℕ) : ∃ t < B k, Match k i t := by
  let m := fun p => p^(digits k p)
  let r := fun p => preferred p i
  have nz : ∀ p ∈ small k, m p ≠ 0 := fun _ hp =>
    (pow_pos (smallSpec hp).1.pos _).ne'
  have pw : (↑(small k) : Set ℕ).Pairwise (Function.onFun Nat.Coprime m) :=
    fun p hp q hq ne => Nat.coprime_pow_primes _ _ (smallSpec hp).1 (smallSpec hq).1 ne
  exact ⟨(Nat.chineseRemainderOfFinset r m (small k) nz pw).val,
    Nat.chineseRemainderOfFinset_lt_prod r m nz pw,
    (Nat.chineseRemainderOfFinset r m (small k) nz pw).property⟩

theorem candidates (hk : 10000 ≤ k) (i : ℕ) : ∃ x : ℕ,
    ∀ j < k^(850*k), Slot k i (x+B k*j) ∧ Match k i (x+B k*j) := by
  obtain ⟨t,ht,all⟩ := smallCRT k i
  let q := left k i / B k
  let x := B k*(q+1) + t
  have bp := smallPos k
  have above : left k i < x := lt_of_lt_of_le
    (Nat.lt_mul_div_succ _ bp) (Nat.le_add_right _ _)
  have low : x < left k i + 2*B k := by
    have v : B k*q ≤ left k i := Nat.mul_div_le ..
    unfold x
    rw [Nat.mul_succ]
    omega
  refine ⟨x,?_⟩
  intro j hj
  constructor
  · refine ⟨by omega,?_⟩
    have y : 100*(B k*(j+2)) ≤ S₀ k := by
      have z : 100*(j+2) ≤ k * k^(850*k) := by
        have h := Nat.mul_le_mul_right (k^(850*k)) hk
        omega
      rw [Nat.mul_left_comm]
      refine (Nat.mul_le_mul (smallBound (by omega : 2 ≤ k)) z).trans ?_
      unfold S₀
      rw [← pow_succ', ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.mul_add,Nat.mul_two] at y
    omega
  · intro p hp
    have c : x + B k*j ≡ t [MOD B k] := by
      unfold x
      rw [Nat.add_comm (B k * (q+1))]
      simp only [Nat.ModEq,Nat.add_mul_mod_self_left]
    exact (c.of_dvd (dvd_prod_of_mem (fun p => p^(digits k p)) hp)).trans (all p hp)

#print axioms sizeS
#print axioms groupLT
#print axioms groups
#print axioms shift
#print axioms cap
#print axioms apart
#print axioms smallCRT
#print axioms candidates
end Gap287.G41.Setup
