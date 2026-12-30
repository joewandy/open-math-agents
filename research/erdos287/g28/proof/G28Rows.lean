import G28Reflect
import G28Mass
import Exclusion
import G27LongMask

/-! Arithmetic and coverage use the same denominator list.
The endpoint is compulsory for every exponent, including exponent one. -/
namespace Gap287.G28
open Finset G27

variable {p e K m M D : ℕ} {J S : Finset ℕ}

def cutoff (K : ℕ) : ℕ := 13533*K/100000

def test (K p : ℕ) : Bool :=
  !rowExcluded p K.factorial 1 K K &&
    rowExcluded p K.factorial (cutoff K + 1) K K

structure RowLoss (K p : ℕ) : Prop where
  pos : 1 ≤ K
  cut : K < p
  prime : p.Prime
  passed : test K p = true

def site (M : ℕ) : Prop :=
  ∃ K p e : ℕ, 16 ≤ K ∧ K ≤ 24 ∧ RowLoss K p ∧ 0 < e ∧ M = K*p^e

theorem test_iff (hp : 0 < p) (k : 1 ≤ K) : test K p = true ↔
    (∃ J : Finset ℕ, J ⊆ Icc 1 K ∧ K ∈ J ∧ p ∣ ∑ j ∈ J, K.factorial/j) ∧
    ¬ (∃ J : Finset ℕ, J ⊆ Icc (cutoff K+1) K ∧ K ∈ J ∧ p ∣ ∑ j ∈ J, K.factorial/j) := by
  have l : cutoff K + 1 ≤ K := by unfold cutoff; omega
  rw [← anchored_iff hp k le_rfl, ← anchored_iff hp l le_rfl]
  unfold test
  cases rowExcluded p K.factorial 1 K K <;>
    cases rowExcluded p K.factorial (cutoff K + 1) K K <;> decide

/-- The reverse map realizes every supported full assignment, including zeros. -/
theorem exactMask (hp : p.Prime) (he : 0 < e) (lt : K < p)
    (big : 2^17000 ≤ K*p^e) (sub : J ⊆ Icc 1 K) (last : K ∈ J) :
    (∃ S, fixedUnit (K*p^e) S ∧ ∀ j : ℕ, (j*p^e ∈ S ↔ j ∈ J)) ↔
      p ∣ ∑ j ∈ J, K.factorial/j := by
  let _ : Fact p.Prime := ⟨hp⟩
  have nonzero : (K.factorial : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr ((hp.dvd_factorial).not.mpr (not_le.mpr lt))
  have scale : (∑ j ∈ J, (j : ZMod p)⁻¹) * K.factorial = ↑(∑ j ∈ J, K.factorial/j) := by
    rw [sum_mul, Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨lo,hi⟩ := mem_Icc.mp (sub hj)
    have nz := (ZMod.natCast_eq_zero_iff j p).not.mpr (Nat.not_dvd_of_pos_of_lt lo (hi.trans_lt lt))
    have eq : (K.factorial : ZMod p) = (j : ZMod p) * ↑(K.factorial/j) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_factorial lo hi)]
    rw [eq, inv_mul_cancel_left₀ nz]
  rw [longMask hp he lt big sub last, ← ZMod.natCast_eq_zero_iff, ← scale,
    mul_eq_zero, or_iff_left nonzero]

theorem attainable (loss : RowLoss K p) (he : 0 < e) (big : 2^17000 ≤ K*p^e) :
    ∃ S, fixedUnit (K*p^e) S := by
  obtain ⟨A,sub,last,legal⟩ := ((test_iff loss.prime.pos loss.pos).mp loss.passed).1
  obtain ⟨S,h,_⟩ := (exactMask loss.prime he loss.cut big sub last).mpr legal
  exact ⟨S,h⟩

/-- The actual cofactor set is common to every multiplier used in the test. -/
theorem realRow (hp : p.Prime) (he : 0 < e)
    (last : K*p^e ∈ S) (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ K*p^e) (one : mass S = 1) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 K ∧ K ∈ A ∧ (∀ j ∈ A, j*p^e ∈ S) ∧
      ∀ D : ℕ, (∀ j ∈ Icc 1 K, j ∣ D) → p ∣ ∑ j ∈ A, D/j := by
  let t := p^e
  have tp : 0 < t := pow_pos hp.pos _
  let F := S.filter (fun n => t ∣ n)
  let A := F.image (fun n => n/t)
  have cof (n : ℕ) (hn : n ∈ F) : n/t ∈ Icc 1 K := by
    obtain ⟨hnS,dv⟩ := mem_filter.mp hn
    obtain ⟨pos,le⟩ := bounds n hnS
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le tp).mpr (by
      rw [one_mul]; exact Nat.le_of_dvd pos dv), ?_⟩
    exact Nat.le_of_mul_le_mul_right (by rw [Nat.div_mul_cancel dv]; exact le) tp
  have inj : Set.InjOn (fun n => n/t) ↑F := by
    intro i hi j hj eq
    change i/t = j/t at eq
    rw [← Nat.div_mul_cancel (show t ∣ i from (mem_filter.mp hi).2),
        ← Nat.div_mul_cancel (show t ∣ j from (mem_filter.mp hj).2), eq]
  refine ⟨A,?_,mem_image.mpr ⟨K*t,mem_filter.mpr ⟨last,dvd_mul_left t K⟩,
    Nat.mul_div_cancel _ tp⟩,?_,?_⟩
  · intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    exact cof n hn
  · intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    obtain ⟨sel,dv⟩ := mem_filter.mp hn
    change n/t*t ∈ S
    rwa [Nat.div_mul_cancel dv]
  · intro d cap
    unfold A
    rw [sum_image inj]
    apply row_dvd one (fun n hn => (bounds n hn).1) hp he
    exact fun n hn dv => cap _ (cof n (mem_filter.mpr ⟨hn,dv⟩))

theorem forced (loss : RowLoss K p) (he : 0 < e)
    (last : K*p^e ∈ S) (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ K*p^e) (one : mass S = 1) :
    ∃ j ∈ Icc 1 (cutoff K), j*p^e ∈ S := by
  obtain ⟨A,sub,inc,onSite,legal⟩ := realRow loss.prime he last bounds one
  by_contra! h
  apply ((test_iff loss.prime.pos loss.pos).mp loss.passed).2
  refine ⟨A,?_,inc,legal K.factorial (fun j hj =>
    Nat.dvd_factorial (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)⟩
  intro j hj
  obtain ⟨lo,hi⟩ := mem_Icc.mp (sub hj)
  exact mem_Icc.mpr ⟨lt_of_not_ge (fun a => h j (mem_Icc.mpr ⟨lo,a⟩) (onSite j hj)),hi⟩

/-- Every such maximum costs a positive number of missed pairs. -/
theorem quantitative (loss : RowLoss K p) (he : 0 < e)
    (pos : 0 < m) (start : m ∈ S) (last : K*p^e ∈ S)
    (bounds : ∀ n ∈ S, m ≤ n ∧ n ≤ K*p^e) (one : mass S = 1) :
    m ≤ cutoff K*p^e ∧
    (13533*K-100000*cutoff K)*p^e < 100000 * #(holes S m (K*p^e)) := by
  obtain ⟨j,jb,hit⟩ := forced loss he last
    (fun n hn => ⟨pos.trans_le (bounds n hn).1, (bounds n hn).2⟩) one
  have bound := (bounds _ hit).1.trans (Nat.mul_le_mul_right (p^e) (mem_Icc.mp jb).2)
  refine ⟨bound,?_⟩
  have lower := span_loss pos start bounds one
  have low : 100000*cutoff K ≤ 13533*K := by unfold cutoff; omega
  have mul := Nat.mul_le_mul_right (p^e) low
  rw [Nat.mul_assoc,Nat.mul_assoc] at mul
  rw [Nat.sub_mul, Nat.mul_assoc, Nat.mul_assoc]
  omega

#print axioms test_iff
#print axioms exactMask
#print axioms attainable
#print axioms realRow
#print axioms forced
#print axioms quantitative
end Gap287.G28
