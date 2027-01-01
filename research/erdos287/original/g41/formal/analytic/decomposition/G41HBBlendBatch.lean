import G41HBBlendBranch

/-! Partition a raw branch by the two short cardinalities and exact late
length. Empty fibres cost zero. The budget allows one code before splitting
the auxiliary modulus and one after splitting. -/
noncomputable section
namespace Gap287.G41.HB.Blend
open Finset Real
open scoped Classical
set_option maxHeartbeats 2900000

def Batch (T : Finset Raw) (n h l : ℕ) :=
  T.filter fun w => w.1.card = n ∧ w.2.1.length = h ∧ w.2.2.2.length = l

def InRange (x : ℝ) (w : Raw) :=
  w.1.card < lengths (log x) ∧ w.2.1.length < lengths (log x) ∧ w.2.2.2.length ≤ 10^12

def batchCost (v : ℝ) := (slots v)^2*box v

def headerSet (v : ℝ) := range (lengths v) ×ˢ range (lengths v) ×ˢ range (10^12+1)
def key (w : Raw) := (w.1.card,w.2.1.length,w.2.2.2.length)

variable {k n h l : ℕ} {x v : ℝ} {T : Finset Raw} {w : Raw}

theorem mem_batch :
    w ∈ Batch T n h l ↔ w ∈ T ∧ w.1.card = n ∧ w.2.1.length = h ∧ w.2.2.2.length = l :=
  mem_filter

theorem key_mem (e : InRange x w) : key w ∈ headerSet (log x) :=
  mem_product.mpr ⟨mem_range.mpr e.1,mem_product.mpr
    ⟨mem_range.mpr e.2.1,mem_range.mpr (Nat.lt_succ_of_le e.2.2)⟩⟩

theorem batch_sum (inside : ∀ w ∈ T, InRange x w) (G : Raw → ℂ) :
    (∑ w ∈ T, G w) =
      ∑ s ∈ headerSet (log x), ∑ w ∈ Batch T s.1 s.2.1 s.2.2, G w := by
  rw [← sum_fiberwise_of_maps_to (fun w hw => key_mem (inside w hw)) G]
  refine sum_congr rfl ?_
  rintro ⟨n,h,l⟩ _
  simp only [key,Prod.mk.injEq,Batch]

theorem slot_cap (e : Marked.Height k v) : slots v ≤ reserve v := by
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (bins_le e) (10^18+3:ℕ)).trans
  rw [← pow_mul,reserve]
  exact pow_le_pow_right₀ (base_one e) (by norm_num)

theorem header_card (v : ℝ) : ((headerSet v).card:ℝ) ≤ headers v := by
  simp only [headerSet,card_product,card_range,headers]
  push_cast
  nlinarith only [sq_nonneg (lengths v:ℝ)]

theorem batch_price (e : Marked.Height k v) :
    ((headerSet v).card:ℝ)*batchCost v ≤ budget v := by
  have cp := cost_pos e
  have a : batchCost v = slots v*codeCost v := by rw [batchCost,sq,mul_assoc,codeCost]
  rw [a,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (header_card v) (slot_cap e)
    (show 0 ≤ slots v from pow_nonneg (Nat.cast_nonneg _) _)
    ((Nat.cast_nonneg _).trans (header_card v))) cp.le).trans (cost_extra e)

theorem batch_nonneg (e : Marked.Height k v) : 0 ≤ batchCost v :=
  mul_nonneg (sq_nonneg _) (box_pos e).le

namespace Span
universe u
variable {P : Type u} {good : P → Prop} {f : P → ℕ → ℕ → ℂ} {matchOn : ℕ → ℕ → Prop}
    {a : Main.Data} {r i j : ℕ} {c : Roots.Assignment → ℝ}

theorem batchCodes (e : Marked.Height k v) (hm : n ≤ 5) (hl : l ≤ 10^12)
    (xp : 0 < x) (xu : x ≤ bound v) {G : (Slot.Pos n l → ℕ) → ℕ → ℂ}
    (s : ∀ y ∈ Slot.codes n l x, Span good f matchOn (G y) (codeCost v)) :
    Span good f matchOn (fun z => ∑ y ∈ Slot.codes n l x, G y z) (batchCost v) := by
  rw [batchCost,sq,mul_assoc]
  exact sumOfCard _ s (cost_pos e).le (codes_le hm hl xp xu)

theorem batches (e : Marked.Height k (log x)) (inside : ∀ w ∈ T, InRange x w)
    (part : ∀ n < lengths (log x), ∀ h < lengths (log x), ∀ l ≤ 10^12,
      (Batch T n h l).Nonempty →
      Span good f matchOn (fun z => ∑ w ∈ Batch T n h l, value a i j c w z) (batchCost (log x))) :
    Span good f matchOn (fun z => ∑ w ∈ T, value a i j c w z) (budget (log x)) := by
  let A := fun (s : ℕ × ℕ × ℕ) z => ∑ w ∈ Batch T s.1 s.2.1 s.2.2, value a i j c w z
  have b : ∀ u ∈ headerSet (log x), Span good f matchOn (A u) (batchCost (log x)) := by
    rintro ⟨n,h,l⟩ hu
    simp only [headerSet,mem_product,mem_range,Nat.lt_succ_iff] at hu
    obtain ⟨hn,hh,hl⟩ := hu
    change Span _ _ _ (fun z => ∑ w ∈ Batch T n h l, value a i j c w z) _
    by_cases h₀ : (Batch T n h l).Nonempty
    · exact part n hn h hh l hl h₀
    simp only [not_nonempty_iff_eq_empty.mp h₀,sum_empty]
    exact zero.mono (batch_nonneg e)
  exact ((sumBound _ b).mono (batch_price e)).congr
    (fun m n _ => batch_sum inside (fun w => value a i j c w (m*n)))

theorem branch {F : Finset Roots.Assignment} {J : Finset (List ℕ)} {b z : ℝ}
    {early u adapt neg : Bool} (e : Marked.Height k (log x))
    (inside : ∀ w ∈ pool a r i F J x b z early u adapt neg, InRange x w)
    (part : ∀ n < lengths (log x), ∀ h < lengths (log x), ∀ l ≤ 10^12,
      let B := Batch (pool a r i F J x b z early u adapt neg) n h l
      B.Nonempty → Span good f matchOn (fun y => ∑ w ∈ B, value a i j c w y) (batchCost (log x))) :
    Span good f matchOn (Blend.branch a r i j F c J x b z early u adapt neg) (budget (log x)) :=
  batches e inside part

#print axioms batchCodes
#print axioms batches
#print axioms branch
end Span

#print axioms mem_batch
#print axioms key_mem
#print axioms batch_sum
#print axioms slot_cap
#print axioms header_card
#print axioms batch_price
#print axioms batch_nonneg
end Gap287.G41.HB.Blend
end
