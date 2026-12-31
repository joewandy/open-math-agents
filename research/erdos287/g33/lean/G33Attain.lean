import Exclusion
import Mathlib.Data.Finset.Sort

/-! An elementary supply of attainable maxima in every sufficiently large wide block. -/
namespace Gap287.G33
open Finset

/-- The maximum of a strictly increasing list of denominators above one with unit sum. -/
def Attainable (M : ℕ) : Prop :=
  ∃ (k : ℕ) (_hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s ∧
    1 < s ⟨0,by omega⟩ ∧ (∑ i, 1 / (s i : ℝ)) = 1 ∧ s ⟨k-1,by omega⟩ = M

private lemma scaleMass {A B : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (sep : Disjoint B (A.image (fun n => n*d))) :
    mass (B ∪ A.image (fun n => n*d)) = mass B + mass A / d := by
  have inj : Set.InjOn (fun n : ℕ => n*d) ↑A := by
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right hd he
  unfold mass
  rw [sum_union sep,sum_image inj,div_eq_mul_inv (∑ n ∈ A, 1 / (n : ℝ)),sum_mul]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [Nat.cast_mul,← div_eq_mul_inv,div_mul_eq_div_div]

/-- Tripling and inserting {2,7,42} preserves the unit sum. Avoiding 14
prevents a collision at 42 on the next step. -/
private lemma tripleFamily (b : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 2 (42*3^b) ∧ 2 ∈ A ∧ 14 ∉ A ∧ 42*3^b ∈ A ∧ mass A = 1 := by
  induction b with
  | zero =>
    refine ⟨{2,6,7,9,18,42},by decide,by decide,by decide,by decide,?_⟩
    norm_num [mass]
  | succ b ih =>
    obtain ⟨A,inside,_,avoid,last,unit⟩ := ih
    let B : Finset ℕ := {2,7,42}
    let F := A.image (fun n => n*3)
    have sep : Disjoint B F := by
      apply disjoint_left.mpr
      intro n hb hf
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
      simp only [B,mem_insert,mem_singleton] at hb
      exact avoid (by rwa [show 14 = i by omega])
    have pos : 0 < 3^b := pow_pos (by decide) _
    rw [pow_succ,← Nat.mul_assoc]
    refine ⟨B ∪ F,?_,mem_union_left _ (by decide : 2 ∈ B),?_,mem_union_right _ (mem_image.mpr ⟨_,last,rfl⟩),?_⟩
    · intro n hn
      apply mem_Icc.mpr
      rcases mem_union.mp hn with hb | hf
      · simp only [B,mem_insert,mem_singleton] at hb
        omega
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
        have bounds := mem_Icc.mp (inside hi)
        omega
    · intro hn
      rcases mem_union.mp hn with hb | hf
      · exact (by decide : 14 ∉ B) hb
      · obtain ⟨i,_,hi⟩ := mem_image.mp hf
        omega
    · rw [scaleMass (by decide : 0 < 3) sep,unit]
      norm_num [mass,B]

private lemma doubleFamily (a b : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 2 (42*2^a*3^b) ∧ 2 ∈ A ∧
      42*2^a*3^b ∈ A ∧ mass A = 1 := by
  induction a with
  | zero =>
    obtain ⟨A,inside,first,_,last,unit⟩ := tripleFamily b
    simp only [pow_zero,mul_one]
    exact ⟨A,inside,first,last,unit⟩
  | succ a ih =>
    obtain ⟨A,inside,_,last,unit⟩ := ih
    let B : Finset ℕ := {2}
    let F := A.image (fun n => n*2)
    have sep : Disjoint B F := by
      apply disjoint_left.mpr
      intro n hb hf
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
      have low := (mem_Icc.mp (inside hi)).1
      have heq : i*2 = 2 := mem_singleton.mp hb
      omega
    rw [show 42*2^(a+1)*3^b = 42*2^a*3^b*2 by ring]
    refine ⟨B ∪ F,?_,mem_union_left _ (mem_singleton_self _),
      mem_union_right _ (mem_image.mpr ⟨_,last,rfl⟩),?_⟩
    · intro n hn
      apply mem_Icc.mpr
      rcases mem_union.mp hn with hb | hf
      · have heq : n = 2 := mem_singleton.mp hb
        have low := (mem_Icc.mp (inside last)).1
        omega
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
        have bounds := mem_Icc.mp (inside hi)
        omega
    · rw [scaleMass (by decide : 0 < 2) sep,unit]
      norm_num [mass,B]

/-- Sorting the constructed finite set gives an increasing list with the prescribed maximum. -/
theorem attainableFamily (a b : ℕ) : Attainable (42*2^a*3^b) := by
  obtain ⟨A,inside,first,last,unit⟩ := doubleFamily a b
  let e := A.orderEmbOfFin rfl
  have pos : 0 < 2^a*3^b := by positivity
  have hk : 2 ≤ A.card := one_lt_card.mpr ⟨_,first,_,last,by
    rw [Nat.mul_assoc]
    omega⟩
  have bd (i : Fin A.card) : 2 ≤ e i ∧ e i ≤ 42*2^a*3^b :=
    mem_Icc.mp (inside (A.orderEmbOfFin_mem rfl i))
  have image : univ.image e = A := A.image_orderEmbOfFin_univ rfl
  refine ⟨A.card,hk,e,e.strictMono,(bd _).1,?_,?_⟩
  · have sum : mass (univ.image e) = 1 := by rw [image,unit]
    rwa [mass,sum_image e.injective.injOn] at sum
  · apply le_antisymm (bd _).2
    rw [← image] at last
    obtain ⟨i,_,hi⟩ := mem_image.mp last
    exact hi.ge.trans (e.monotone (Fin.le_def.mpr (by dsimp; omega)))

private lemma reserve : 26 ≤ (2 : ℕ)^1000 ∧ 42*524288^52 ≤ (2 : ℕ)^1000 := by
  decide +kernel

/-- Reserve 52 groups of 19 binary factors, then choose a dyadic starting point. -/
private lemma dyadicStart {l : ℕ} (hl : 2^1000 ≤ l) :
    ∃ a : ℕ, 42*2^a*524288^52 ≤ l ∧ l < 2*(42*2^a*524288^52) := by
  let Q : ℕ := 42*524288^52
  have hQ : Q ≤ l := reserve.2.trans hl
  have beyond : ∃ a : ℕ, l < Q*2^a := by
    refine ⟨l,lt_of_lt_of_le (Nat.lt_two_pow_self) ?_⟩
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < Q)
  have pos : Nat.find beyond ≠ 0 := by
    intro e
    have h := Nat.find_spec beyond
    rw [e,pow_zero,mul_one] at h
    exact h.not_ge hQ
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have lower : Q*2^a ≤ l := le_of_not_gt (Nat.find_min beyond (by omega : a < Nat.find beyond))
  have upper := Nat.find_spec beyond
  rw [ha,pow_succ,← mul_assoc,mul_comm _ 2] at upper
  refine ⟨a,?_⟩
  rw [show 42*2^a*524288^52 = Q*2^a by unfold Q; ac_rfl]
  exact ⟨lower,upper⟩

/-- Replace one group of 19 binary factors with 12 ternary factors per step.
The quotient between neighbors is 531441/524288. -/
private def stepMax (a k : ℕ) : ℕ := 42*2^a*524288^(52-k)*531441^k

private lemma stepAttainable (a k : ℕ) : Attainable (stepMax a k) := by
  unfold stepMax
  rw [show (524288 : ℕ) = 2^19 by decide, show (531441 : ℕ) = 3^12 by decide,
      ← pow_mul,← pow_mul, mul_assoc 42,← pow_add]
  exact attainableFamily _ _

private lemma stepRatio (a k : ℕ) (hk : k < 52) :
    stepMax a (k+1)*524288 = stepMax a k*531441 := by
  unfold stepMax
  rw [show 52-k = 52-(k+1)+1 by omega,pow_succ 524288,pow_succ 531441]
  ac_rfl

private lemma stepDouble (a : ℕ) : 2*stepMax a 0 ≤ stepMax a 52 := by
  have hd : 2*524288^52 ≤ (531441 : ℕ)^52 := by decide
  simp only [stepMax,tsub_zero,tsub_self,pow_zero,mul_one]
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ hd

private lemma firstReached {A B l r X : ℕ} (prev : A < l) (ord : l ≤ r)
    (stop : r ≤ 2*X) (size : 4*X ≤ 100*(r-l+1))
    (ratio : B*524288 = A*531441) : B ≤ r := by
  omega

/-- Every such block contains a maximum realized by an exact unit sum. -/
theorem inBlock {X l r : ℕ} (big : 2^1000 ≤ X) (start : X ≤ l) (stop : r ≤ 2*X)
    (size : 4*X ≤ 100*(r-l+1)) : ∃ m ∈ Icc l r, Attainable m := by
  have large : 26 ≤ X := reserve.1.trans big
  have lr : l ≤ r := by omega
  obtain ⟨a,hlo,hhi⟩ := dyadicStart (big.trans start)
  have lo : stepMax a 0 ≤ l := by simpa [stepMax] using hlo
  have hi : l < 2*stepMax a 0 := by simpa [stepMax] using hhi
  have endpt : l ≤ stepMax a 52 := hi.le.trans (stepDouble a)
  have reaches : ∃ k : ℕ, l ≤ stepMax a k := ⟨52,endpt⟩
  have hk := Nat.find_min' reaches endpt
  refine ⟨_,mem_Icc.mpr ⟨Nat.find_spec reaches,?_⟩,stepAttainable _ _⟩
  cases e : Nat.find reaches with
  | zero => exact lo.trans lr
  | succ k =>
    have prev : stepMax a k < l := lt_of_not_ge (Nat.find_min reaches (by omega : k < Nat.find reaches))
    exact firstReached prev lr stop size (stepRatio a k (by omega))

#print axioms attainableFamily
#print axioms inBlock
end Gap287.G33
