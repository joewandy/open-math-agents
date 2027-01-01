import G41RootRows

/-! At each prime a selector chooses one untested label or the blank
label k. This is a finite linear functional on functions of the complete
selector. No distributional assertion about sampled integers is used. -/
noncomputable section
namespace Gap287.G41.Roots
open Finset
open scoped Classical
set_option maxHeartbeats 2800000

variable {k p : ℕ} {E P D : Finset ℕ}

def choices (k : ℕ) (E : Finset ℕ) := insert k (range k \ E)

def probability (k : ℕ) (H : Finset ℕ) (p q : ℕ) : ℝ :=
  if p ∈ H then if q = k then 1 else 0
  else if q = k then ((p:ℝ)-k)/((p:ℝ)-2) else 1/((p:ℝ)-2)

private def view (P : Finset ℕ) (x : P → ℕ) (p : ℕ) : ℕ :=
  if h : p ∈ P then x ⟨p,h⟩ else 0

def average (k : ℕ) (E H P : Finset ℕ) (F : (ℕ → ℕ) → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : P => choices k E),
    (∏ p ∈ P, probability k H p (view P x p)) * F (view P x)

theorem averageSum {α : Type*} (k : ℕ) (E H P : Finset ℕ)
    (S : Finset α) (c : α → ℝ) (F : α → (ℕ → ℕ) → ℝ) :
    average k E H P (fun f => ∑ a ∈ S, c a * F a f) =
      ∑ a ∈ S, c a * average k E H P (F a) := by
  unfold average
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro x _
  exact mul_left_comm ..

theorem untested {q : ℕ} (hq : q ∈ range k \ E) : q ≠ k :=
  (mem_range.mp (mem_sdiff.mp hq).1).ne

theorem blank (k : ℕ) (E : Finset ℕ) : k ∉ range k \ E :=
  fun h => untested h rfl

theorem denominator (se : E ⊆ range k) (ec : E.card = 2) (kp : k < p) :
    (p:ℝ)-2 ≠ 0 := by
  have kl : 2 ≤ k := by simpa only [ec,card_range] using card_le_card se
  exact (sub_pos.mpr (show (2:ℝ) < p by exact_mod_cast kl.trans_lt kp)).ne'

private lemma unit (se : E ⊆ range k) (ec : E.card = 2) (kp : k < p) (H : Finset ℕ) :
    ∑ q ∈ choices k E, probability k H p q = 1 := by
  rw [choices,sum_insert (blank k E)]
  by_cases hit : p ∈ H
  · have z : ∑ q ∈ range k \ E, probability k H p q = 0 :=
      sum_eq_zero fun q hq => by simp [probability,hit,untested hq]
    rw [z]
    simp [probability,hit]
  have same : ∑ q ∈ range k \ E, probability k H p q =
      ∑ _q ∈ range k \ E, 1/((p:ℝ)-2) :=
    sum_congr rfl fun q hq => by simp [probability,hit,untested hq]
  have kl : 2 ≤ k := by simpa only [ec,card_range] using card_le_card se
  rw [same,sum_const,nsmul_eq_mul,card_sdiff_of_subset se,ec,card_range,Nat.cast_sub kl,
    Nat.cast_ofNat,probability,if_neg hit,if_pos rfl]
  have nz := denominator se ec kp
  field_simp
  ring

private lemma independent (k : ℕ) (E H P : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    average k E H P (fun f => ∏ p ∈ P, g p (f p)) =
      ∏ p ∈ P, ∑ q ∈ choices k E, probability k H p q * g p q := by
  rw [← prod_attach P (fun p => ∑ q ∈ choices k E, probability k H p q * g p q),
    attach_eq_univ,prod_univ_sum,average]
  apply sum_congr rfl
  intro x _
  rw [← prod_mul_distrib,← prod_attach,attach_eq_univ]
  apply prod_congr rfl
  intro p _
  simp only [view,dif_pos p.property]

theorem averageProduct (se : E ⊆ range k) (ec : E.card = 2)
    (rough : ∀ p ∈ P, k < p) (sub : D ⊆ P) (H : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    average k E H P (fun f => ∏ p ∈ D, g p (f p)) =
      ∏ p ∈ D, ∑ q ∈ choices k E, probability k H p q * g p q := by
  let z (p q : ℕ) := if p ∈ D then g p q else 1
  have e : (fun f : ℕ → ℕ => ∏ p ∈ D, g p (f p)) = fun f => ∏ p ∈ P, z p (f p) := by
    funext f
    exact prod_subset_one_on_sdiff sub (fun p hp => if_neg (mem_sdiff.mp hp).2)
      (fun p hp => (if_pos hp).symm)
  rw [e,independent]
  symm
  apply prod_subset_one_on_sdiff sub
  · intro p hp
    simp only [z,if_neg (mem_sdiff.mp hp).2,mul_one]
    exact unit se ec (rough p (mem_sdiff.mp hp).1) H
  intro p hp
  simp only [z,if_pos hp]

private lemma oneLabel {i : ℕ} (hi : i ∈ range k \ E) (H : Finset ℕ) (p : ℕ) :
    (∑ q ∈ choices k E, probability k H p q * (if i = q then (1:ℝ) else 0)) =
      if p ∈ H then (0:ℝ) else 1/((p:ℝ)-2) := by
  have member : i ∈ choices k E := mem_insert_of_mem hi
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,if_pos member]
  simp only [probability,if_neg (untested hi)]

theorem averageSignal (se : E ⊆ range k) (ec : E.card = 2) (rough : ∀ p ∈ P, k < p)
    {A : Assignment} (inj : Set.InjOn Prod.fst (↑A : Set (ℕ × ℕ)))
    (ok : ∀ x ∈ A, x.1 ∈ P ∧ x.2 ∈ range k \ E) (H : Finset ℕ) :
    average k E H P (signal A) = mean A H := by
  let D := A.image Prod.fst
  have incl : D ⊆ P := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (ok x hx).1
  have ex : ∀ p ∈ D, ∃ q, (p,q) ∈ A := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact ⟨x.2,hx⟩
  choose! label mem using ex
  let g (p q : ℕ) := if label p = q then (1:ℝ) else 0
  have e : signal A = fun f => ∏ p ∈ D, g p (f p) := by
    funext f
    rw [signal,show D = A.image Prod.fst from rfl,prod_image inj]
    apply prod_congr rfl
    intro x hx
    have t : (x.1,label x.1) = x := inj (mem x.1 (mem_image_of_mem _ hx)) hx rfl
    have l : label x.1 = x.2 := congrArg Prod.snd t
    simp only [g,l]
  rw [e,averageProduct se ec rough incl]
  have e' : mean A H = ∏ p ∈ D, if p ∈ H then (0:ℝ) else 1/((p:ℝ)-2) := by
    rw [mean,show D = A.image Prod.fst from rfl,prod_image inj]
  rw [e']
  exact prod_congr rfl fun p hp => oneLabel (ok _ (mem p hp)).2 H p

#print axioms averageSum
#print axioms untested
#print axioms blank
#print axioms denominator
#print axioms averageProduct
#print axioms averageSignal
end Gap287.G41.Roots
