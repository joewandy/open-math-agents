import G41Residues

/-! An elementary finite sieve. Expand exclusions only up to d selected primes.
The rounding cost uses the number of residues and primes, regardless of prime size. -/
namespace Gap287.G41.Sieve
open Finset Real
open scoped Classical
set_option maxHeartbeats 600000

variable {F : ℕ → Finset ℕ} {A P : Finset ℕ} {H k p : ℕ}

noncomputable def allowed (H : ℕ) (F : ℕ → Finset ℕ) (A P : Finset ℕ) :=
  (range H).filter fun n => inside A F n ∧ ∀ p ∈ P, n % p ∉ F p

noncomputable def expected (H : ℕ) (F : ℕ → Finset ℕ) (A P : Finset ℕ) : ℝ :=
  H * (∏ p ∈ A, frac F p) * ∏ p ∈ P, (1 - frac F p)

noncomputable def error (H : ℕ) (F : ℕ → Finset ℕ) (A P : Finset ℕ) : ℝ :=
  ((allowed H F A P).card:ℝ) - expected H F A P

noncomputable def loss (x : ℝ) (d : ℕ) := x^d / d.factorial

noncomputable def branches (k : ℕ) (P : Finset ℕ) (d : ℕ) : ℝ :=
  (1+(k:ℝ)*P.card)^d

def Valid (P : Finset ℕ) (F : ℕ → Finset ℕ) (k : ℕ) : Prop :=
  ∀ p ∈ P, Nat.Prime p ∧ F p ⊆ range p ∧ (F p).card ≤ k

theorem stepPower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (d : ℕ) :
    x^(d+1) + (d+1:ℝ)*y*x^d ≤ (x+y)^(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    push_cast
    rw [pow_succ (x+y) (d+1)]
    apply le_trans _ h
    rw [pow_succ x (d+1),pow_succ x d]
    linarith only [show 0 ≤ (d+1:ℝ)*y^2*x^d by positivity]

theorem stepLoss {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (d : ℕ) :
    loss x (d+1) + y*loss x d ≤ loss (y+x) (d+1) := by
  unfold loss
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_comm y x]
  have hd := Nat.factorial_pos d
  field_simp
  linarith only [stepPower hx hy d]

theorem stepCost (fresh : p ∉ P) (cap : (F p).card ≤ k) (d : ℕ) :
    branches k P (d+1) + (F p).card * branches k P d ≤ branches k (insert p P) (d+1) := by
  unfold branches
  rw [card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,
    show 1+(k:ℝ)*(P.card+1) = 1+(k:ℝ)*P.card+k by ring]
  apply le_trans _ (stepPower (by positivity) (by positivity) d)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (show ((F p).card:ℝ) ≤ k by exact_mod_cast cap).trans
    (le_mul_of_one_le_left (by positivity) (by simp))

theorem fracRange (v : Valid P F k) (hp : p ∈ P) : 0 ≤ frac F p ∧ frac F p ≤ 1 := by
  obtain ⟨pr,s,_⟩ := v p hp
  have cap := card_le_card s
  rw [card_range] at cap
  exact ⟨by unfold frac; positivity, (div_le_one (by exact_mod_cast pr.pos)).mpr
    (by exact_mod_cast cap)⟩

theorem split (fresh : p ∉ P) (other : p ∉ A) (F : ℕ → Finset ℕ) (H : ℕ) :
    error H F A (insert p P) = error H F A P - error H F (insert p A) P := by
  let R := allowed H F A P
  have bad : R.filter (fun n => n % p ∈ F p) = allowed H F (insert p A) P := by
    ext n
    constructor
    · intro hn
      obtain ⟨r,s⟩ := mem_filter.mp hn
      obtain ⟨a,b,c⟩ := mem_filter.mp r
      refine mem_filter.mpr ⟨a,?_,c⟩
      intro q hq
      rcases mem_insert.mp hq with e|hq
      · exact e.symm ▸ s
      exact b q hq
    intro hn
    obtain ⟨a,b,c⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,fun q hq => b q (mem_insert_of_mem hq),c⟩,
      b p (mem_insert_self ..)⟩
  have good : R.filter (fun n => n % p ∉ F p) = allowed H F A (insert p P) := by
    ext n
    simp only [allowed,R,mem_filter,forall_mem_insert]
    tauto
  have h := card_filter_add_card_filter_not (s := R) (fun n => n % p ∈ F p)
  rw [bad,good] at h
  have eq : ((allowed H F (insert p A) P).card:ℝ) + (allowed H F A (insert p P)).card =
      (allowed H F A P).card := by exact_mod_cast h
  unfold error expected
  rw [prod_insert fresh,prod_insert other]
  linarith only [eq]

private lemma emptyError (va : Valid A F k) (H : ℕ) :
    |error H F A ∅| ≤ ∏ p ∈ A, ((F p).card:ℝ) := by
  simpa [error,expected,allowed] using
    countError (fun p hp => (va p hp).1) (fun p hp => (va p hp).2.1) H

private lemma trivialError (va : Valid A F k) (vp : Valid P F k) (H : ℕ) :
    |error H F A P| ≤ H * (∏ p ∈ A, frac F p) + ∏ p ∈ A, ((F p).card:ℝ) := by
  have top := (abs_le.mp (emptyError va H)).2
  simp only [error,expected,prod_empty,mul_one] at top
  have sub : allowed H F A P ⊆ allowed H F A ∅ :=
    fun _ hn => mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.1,by simp⟩
  have sub' : ((allowed H F A P).card:ℝ) ≤ (allowed H F A ∅).card :=
    by exact_mod_cast card_le_card sub
  have factors : 0 ≤ ∏ p ∈ P, (1-frac F p) :=
    prod_nonneg fun p hp => sub_nonneg.mpr (fracRange vp hp).2
  have unit : ∏ p ∈ P, (1-frac F p) ≤ 1 := by
    apply prod_le_one (fun p hp => sub_nonneg.mpr (fracRange vp hp).2)
    exact fun p hp => sub_le_self _ (fracRange vp hp).1
  have amount : 0 ≤ H * (∏ p ∈ A, frac F p) :=
    mul_nonneg (by positivity) (prod_nonneg fun p hp => (fracRange va hp).1)
  have extra : 0 ≤ ∏ p ∈ A, ((F p).card:ℝ) := by positivity
  rw [error,expected,abs_le]
  constructor
  · linarith only [extra, mul_le_of_le_one_right amount unit,
      Nat.cast_nonneg (α := ℝ) (allowed H F A P).card]
  · linarith only [top,sub',mul_nonneg amount factors]

theorem bound (va : Valid A F k) (vp : Valid P F k) (dis : Disjoint A P) (H d : ℕ) :
    |error H F A P| ≤ H * (∏ p ∈ A, frac F p) * loss (∑ p ∈ P, frac F p) d +
      (∏ p ∈ A, ((F p).card:ℝ)) * branches k P d := by
  induction P using Finset.induction_on generalizing A d with
  | empty =>
    have nonneg : 0 ≤ H * (∏ p ∈ A, frac F p) * loss (∑ p ∈ ∅, frac F p) d := by
      unfold loss
      simp only [sum_empty]
      exact mul_nonneg (mul_nonneg (by positivity)
        (prod_nonneg fun p hp => (fracRange va hp).1)) (by positivity)
    apply (emptyError va H).trans
    apply le_add_of_nonneg_of_le nonneg
    simp [branches]
  | @insert p P fresh ih =>
    cases d with
    | zero => simpa [loss,branches] using trivialError va vp H
    | succ d =>
      have other := (disjoint_insert_right.mp dis).1
      have rest := (disjoint_insert_right.mp dis).2
      have rv : Valid P F k := fun p hp => vp p (mem_insert_of_mem hp)
      have side : Valid (insert p A) F k := by
        intro q hq
        rcases mem_insert.mp hq with e|hq
        · exact vp q (e.symm ▸ mem_insert_self ..)
        exact va q hq
      have rec₁ := ih va rv rest (d+1)
      have rec₂ := ih side rv (disjoint_insert_left.mpr ⟨fresh,rest⟩) d
      rw [prod_insert other,prod_insert other] at rec₂
      rw [split fresh other, sum_insert fresh]
      apply (abs_sub _ _).trans
      apply (add_le_add rec₁ rec₂).trans
      have main := mul_le_mul_of_nonneg_left (stepLoss
        (show 0 ≤ ∑ p ∈ P, frac F p from sum_nonneg fun q hq => (fracRange rv hq).1)
        (fracRange vp (mem_insert_self ..)).1 d)
        (show 0 ≤ H * (∏ p ∈ A, frac F p) from mul_nonneg (by positivity)
          (prod_nonneg fun q hq => (fracRange va hq).1))
      have rnd := mul_le_mul_of_nonneg_left (stepCost (F := F) fresh (vp p (mem_insert_self ..)).2.2 d)
        (show 0 ≤ ∏ p ∈ A, ((F p).card:ℝ) from prod_nonneg fun _ _ => Nat.cast_nonneg _)
      linarith only [main,rnd]

#print axioms stepPower
#print axioms stepLoss
#print axioms stepCost
#print axioms fracRange
#print axioms split
#print axioms bound
end Gap287.G41.Sieve
