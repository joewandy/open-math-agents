import G41RootLaw

/-! Evaluate the raw polynomial square in the selector law. Multiplying
the two local responses before averaging retains coincident owners. -/
noncomputable section
namespace Gap287.G41.Roots
open Finset Rounding Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 2800000

variable {k R p : ℕ} {V : ℝ} {E P : Finset ℕ} {m n : Fin k → ℕ}

private lemma atBlank (E : Finset ℕ) (p : ℕ) (a : Option (Fin k)) :
    Tilt.atRoot E p k a = Local.factor p a := by
  cases a with
  | none => rw [atNone]; rfl
  | some i => simp [atSome,Local.factor,i.isLt.ne]

private lemma pairLocal (se : E ⊆ range k) (ec : E.card = 2) (kp : k < p) (H : Finset ℕ)
    (a b : Option (Fin k)) :
    (∑ q ∈ choices k E, probability k H p q * (Tilt.atRoot E p q a * Tilt.atRoot E p q b)) =
      if p ∈ H then Local.factor p a * Local.factor p b else Local.joint E p a b := by
  rw [choices,sum_insert (blank k E),atBlank,atBlank]
  let g := fun q => Tilt.atRoot E p q a * Tilt.atRoot E p q b
  by_cases hit : p ∈ H
  · have z : (∑ q ∈ range k \ E, probability k H p q * g q) = 0 :=
      sum_eq_zero fun q hq => by simp [probability,hit,untested hq]
    unfold g at z
    rw [z]
    simp [probability,hit]
  have cost : (∑ q ∈ range k \ E, probability k H p q * g q) =
      1/((p:ℝ)-2) * ∑ q ∈ range k \ E, g q := by
    rw [mul_sum]
    exact sum_congr rfl fun q hq => by simp [probability,hit,untested hq]
  unfold g at cost
  rw [cost,probability,if_neg hit,if_pos rfl,if_neg hit]
  calc
    _ = (((p:ℝ)-k) * (Local.factor p a * Local.factor p b) +
        ∑ q ∈ range k \ E, Tilt.atRoot E p q a * Tilt.atRoot E p q b) / ((p:ℝ)-2) := by ring
    _ = _ := by rw [← Tilt.localSplit se ec kp,mul_div_cancel_left₀ _ (denominator se ec kp)]

private lemma together (sm : Squarefree (∏ i, m i)) (sn : Squarefree (∏ i, n i))
    (E : Finset ℕ) (f : ℕ → ℕ) :
    termAt E m f * termAt E n f =
      ∏ p ∈ support m ∪ support n,
        Tilt.atRoot E p (f p) (owner m p) * Tilt.atRoot E p (f p) (owner n p) := by
  rw [termAt,termAt,prod_mul_distrib]
  congr 1
  · apply prod_subset subset_union_left
    intro p hp miss
    have pp := Nat.prime_of_mem_primeFactors ((mem_union.mp hp).resolve_left miss)
    rw [(owner_none sm pp).mpr miss,atNone]
  apply prod_subset subset_union_right
  intro p hp miss
  have pp := Nat.prime_of_mem_primeFactors ((mem_union.mp hp).resolve_right miss)
  rw [(owner_none sn pp).mpr miss,atNone]

private lemma pairAverage (se : E ⊆ range k) (ec : E.card = 2)
    (rough : ∀ p ∈ P, k < p) (sub : support m ∪ support n ⊆ P)
    (sm : Squarefree (∏ i, m i)) (sn : Squarefree (∏ i, n i)) (H : Finset ℕ) :
    average k E H P (fun f => termAt E m f * termAt E n f) =
      ∏ p ∈ support m ∪ support n,
        if p ∈ H then Local.factor p (owner m p) * Local.factor p (owner n p)
        else Local.joint E p (owner m p) (owner n p) := by
  let g (p q) := Tilt.atRoot E p q (owner m p) * Tilt.atRoot E p q (owner n p)
  have e : (fun f => termAt E m f * termAt E n f) =
      fun f => ∏ p ∈ support m ∪ support n, g p (f p) := funext (together sm sn E)
  rw [e,averageProduct se ec rough sub]
  exact prod_congr rfl fun p hp => pairLocal se ec (rough p (sub hp)) H _ _

theorem modelAverage (se : E ⊆ range k) (ec : E.card = 2) (rough : ∀ p ∈ P, k < p)
    (ok : ∀ m ∈ rows k V R none, support m ⊆ P) (H : Finset ℕ) :
    average k E H P (fun f => (raw k V R E f)^2) = Tilt.hitModel k V R E H := by
  let X := rows k V R none
  let c := fun u : (Fin k → ℕ) × (Fin k → ℕ) => rowWeight V none u.1 * rowWeight V none u.2
  let F := fun (u : (Fin k → ℕ) × (Fin k → ℕ)) f => termAt E u.1 f * termAt E u.2 f
  have e : (fun f => (raw k V R E f)^2) = fun f => ∑ u ∈ X ×ˢ X, c u * F u f := by
    funext f
    rw [raw,sq,sum_product]
    simp only [sum_mul,mul_sum,c,F]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    ring
  rw [e,averageSum,sum_product,Tilt.hitModel]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  exact congrArg (c (m,n) * ·) (pairAverage se ec rough
    (union_subset (ok m hm) (ok n hn)) (rowSquarefree hm) (rowSquarefree hn) H)

#print axioms modelAverage
end Gap287.G41.Roots
