import G41DoubleRanks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! A labelled factorisation is recoverable from a bounded list of
divisors and one short integer per prime of its product. The prime
support may vary with the product. -/
noncomputable section
namespace Gap287.G41.Double
open Finset Real
open scoped Classical
set_option maxHeartbeats 1800000

namespace LabelCount

variable {A I : Type*} {T : Finset A} {f : A → ℕ} {slots : Finset I} {k : ℕ} {v : ℝ}

/-- The prime labels only need to agree on the actual product. A slot
records its value, including the value one for an unused position. -/
structure Code (T : Finset A) (f : A → ℕ) (slots : Finset I) (k : ℕ) where
  slot : A → I → ℕ
  root : A → ℕ → ℕ
  pos : ∀ x ∈ T, 0 < f x
  divides : ∀ x ∈ T, ∀ i ∈ slots, slot x i ∣ f x
  range : ∀ x ∈ T, ∀ p ∈ (f x).primeFactors, root x p ≤ k
  unique : ∀ x ∈ T, ∀ y ∈ T, f x = f y →
    (∀ i ∈ slots, slot x i = slot y i) →
    (∀ p ∈ (f x).primeFactors, root x p = root y p) → x = y

namespace Code

variable (c : Code T f slots k)

abbrev Fibre (T : Finset A) (f : A → ℕ) (n : ℕ) := ↥(T.filter fun x => f x = n)

def pack (n : ℕ) (x : Fibre T f n) :
    (↥slots → ↥n.divisors) × (↥n.primeFactors → Fin (k+1)) := by
  obtain ⟨hx,e⟩ := mem_filter.mp x.property
  exact ⟨fun i => ⟨c.slot x i, Nat.mem_divisors.mpr
      ⟨(c.divides x hx i i.property).trans (dvd_of_eq e), ((c.pos x hx).trans_eq e).ne'⟩⟩,
    fun p => ⟨c.root x p, Nat.lt_succ_of_le (c.range x hx p (by rw [e]; exact p.property))⟩⟩

theorem injective (n : ℕ) : Function.Injective (c.pack n) := by
  intro x y eq
  obtain ⟨hx,a⟩ := mem_filter.mp x.property
  obtain ⟨hy,b⟩ := mem_filter.mp y.property
  apply Subtype.ext
  apply c.unique x hx y hy (a.trans b.symm)
  · intro i hi
    exact congrArg Subtype.val (congrFun (congrArg Prod.fst eq) ⟨i,hi⟩)
  intro p hp
  exact congrArg Fin.val (congrFun (congrArg Prod.snd eq) ⟨p,by rw [← a]; exact hp⟩)

include c in
theorem card (n : ℕ) :
    (T.filter (fun x => f x = n)).card ≤ n.divisors.card^slots.card *
      (k+1)^n.primeFactors.card := by
  have h := Fintype.card_le_of_injective _ (c.injective n)
  simpa only [Fibre,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe] using h

#print axioms injective
#print axioms card
end Code
end LabelCount
end Gap287.G41.Double
