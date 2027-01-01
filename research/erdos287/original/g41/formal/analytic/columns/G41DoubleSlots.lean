import G41DoubleSlice
import G41DoubleRebuild

/-! Product data before opening the first square. Each copy is free to
group different slots into its chosen part. The complementary weight
can depend on the shared index and all the remaining factors. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open Gap287.G41.Projection
universe u v o₀ a₀ b₀ k₀
variable {I : Type u} {J : Type v} {O : Type o₀} {A₁ : Type a₀} {A₂ : Type b₀}
    {Label : Type k₀} {f : Family I J} {D N : ℕ} {W M : ℝ} {α : ℤ}
    {z : Allocation f D α} {β : ℕ → ℂ} {C : Finset ℕ}


universe r₁ r₂ u₁
variable {B₁ : Type r₁} {B₂ : Type r₂} {Bucket : Type u₁}
  {s : I → ℕ} {A : Type a₀} {B : Type b₀}

structure Recipe (f : Family I J) (α : ℤ) (s : I → ℕ)
    (A : Type a₀) (B : Type b₀) where
  selected : Finset A
  remaining : I → Finset B
  chosen : I → J → A
  fixed : I → J → B
  a : A → ℕ
  b : I → B → ℕ
  d : I → B → ℕ
  ρ : A → ℂ
  fixedWeight : I → B → ℂ
  positive : ∀ x ∈ selected, 0 < a x
  mem : ∀ i ∈ f.outside, ∀ j ∈ f.inside i,
    chosen i j ∈ selected ∧ fixed i j ∈ remaining i
  unique : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, ∀ k ∈ f.inside i,
    chosen i j = chosen i k → fixed i j = fixed i k → j = k
  replace : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, ∀ x ∈ selected,
    (a x).Coprime ((f.atom i j).s * (b i (fixed i j)*d i (fixed i j))) →
    ∃ k ∈ f.inside i, chosen i k = x ∧ fixed i k = fixed i j
  product : ∀ i ∈ f.outside, ∀ j ∈ f.inside i,
    (f.atom i j).r = a (chosen i j)*(b i (fixed i j)*d i (fixed i j))
  weight : ∀ i ∈ f.outside, ∀ j ∈ f.inside i,
    f.weight i j = fixedWeight i (fixed i j) * ρ (chosen i j)
  main : ∀ i ∈ f.outside, ∀ j ∈ f.inside i,
    ((f.atom i j).c:ℤ) ≡ α [ZMOD ((s i * b i (fixed i j) * a (chosen i j):ℕ):ℤ)]
  targets : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, ∀ k ∈ f.inside i,
    fixed i j = fixed i k → (f.atom i k).c ≡ (f.atom i j).c
      [MOD (f.atom i j).s * (b i (fixed i j)*d i (fixed i j))]

structure Plans (f : Family I J) (α : ℤ)
    (A₁ : Type a₀) (B₁ : Type r₁) (A₂ : Type b₀) (B₂ : Type r₂) where
  s : I → ℕ
  q : I → ℕ
  left : Recipe f α s A₁ B₁
  right : Recipe f α s A₂ B₂
  shared : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, (f.atom i j).s = s i * q i
  agree : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, ∀ k ∈ f.inside i,
    (f.atom i j).c ≡ (f.atom i k).c [MOD s i * q i]
  squarefree : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, Squarefree (f.atom i j).q

namespace Recipe
variable (r : Recipe f α s A B)
variable {i : I} {j k : J} {d : ℕ}

def key (i : I) (y : B) := r.b i y * r.d i y
def value (i : I) (j : J) := r.a (r.chosen i j)
def x (i : I) (j : J) (d : ℕ) := Slice.rest d (r.value i j)
def part (i : I) (j : J) (d : ℕ) := d.gcd (r.value i j)
def un (i : I) (y : B) (d : ℕ) := Slice.rest d (r.b i y)
def aux (i : I) (y : B) (d : ℕ) := Slice.rest d (r.d i y)
def core (i : I) (y : B) (d : ℕ) := r.un i y d * r.aux i y d

theorem positiveAt (hi : i ∈ f.outside) (hj : j ∈ f.inside i) :
    0 < r.value i j := r.positive _ (r.mem _ hi _ hj).1

theorem whole (hi : i ∈ f.outside) (hj : j ∈ f.inside i) :
    (f.atom i j).r = r.value i j * r.key i (r.fixed i j) := r.product i hi j hj

theorem separated (hi : i ∈ f.outside) (hj : j ∈ f.inside i)
    (sq : Squarefree (f.atom i j).q) :
    (r.value i j).Coprime ((f.atom i j).s * r.key i (r.fixed i j)) := by
  rw [Atom.q,r.whole hi hj,show ∀ x y z : ℕ, x*(y*z)=y*(x*z) by intros; ring] at sq
  exact Nat.coprime_of_squarefree_mul sq

theorem strip (hi : i ∈ f.outside) (hj : j ∈ f.inside i)
    (sq : Squarefree (f.atom i j).q) (hd : d ∣ (f.atom i j).r) :
    (f.atom i j).r = d*(r.x i j d * r.un i (r.fixed i j) d * r.aux i (r.fixed i j) d) := by
  rw [Atom.q,r.whole hi hj] at sq
  rw [r.whole hi hj] at hd ⊢
  exact Slice.triple (Nat.squarefree_mul_iff.mp sq).2.2 hd

theorem recover (hi : i ∈ f.outside) (hj : j ∈ f.inside i)
    (sq : Squarefree (f.atom i j).q) (hd : d ∣ (f.atom i j).r) :
    r.part i j d * r.key i (r.fixed i j) = d * r.core i (r.fixed i j) d := by
  rw [Atom.q,r.whole hi hj] at sq
  rw [r.whole hi hj] at hd
  exact Slice.recover (Nat.squarefree_mul_iff.mp sq).2.2 hd (r.positiveAt hi hj)

theorem target (hi : i ∈ f.outside) (hj : j ∈ f.inside i) (d : ℕ) :
    ((f.atom i j).c:ℤ) ≡ α [ZMOD ((s i * r.un i (r.fixed i j) d * r.x i j d:ℕ):ℤ)] :=
  (r.main _ hi _ hj).of_dvd (Int.natCast_dvd_natCast.mpr
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (Slice.dvd _ _)) (Slice.dvd _ _)))

theorem chosenTarget (hi : i ∈ f.outside) (hj : j ∈ f.inside i)
    (hd : d ∣ r.value i j) : ((f.atom i j).c:ℤ) ≡ α [ZMOD (d:ℤ)] :=
  (r.main _ hi _ hj).of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hd _))

theorem consistent (hi : i ∈ f.outside) (hj : j ∈ f.inside i) (hk : k ∈ f.inside i)
    (sq : Squarefree (f.atom i j).q) (hd : d ∣ (f.atom i j).r)
    (fixed : r.fixed i j = r.fixed i k) (same : r.part i j d ∣ r.value i k) :
    (f.atom i k).c ≡ (f.atom i j).c [MOD (f.atom i j).s * (d * r.core i (r.fixed i j) d)] := by
  have cp := (r.separated hi hj sq).of_dvd_left (Nat.gcd_dvd_right d (r.value i j))
  have t := (r.chosenTarget hi hk same).trans
    (r.chosenTarget hi hj (Nat.gcd_dvd_right d _)).symm
  rw [← r.recover hi hj sq hd,mul_left_comm]
  exact (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
    ⟨Int.natCast_modEq_iff.mp t,r.targets _ hi _ hj _ hk fixed⟩

#print axioms recover
#print axioms consistent
end Recipe
end Gap287.G41.Double
