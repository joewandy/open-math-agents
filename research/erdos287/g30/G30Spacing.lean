import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A conditional statement about locations. The supply hypothesis is explicit.
The argument works for any property of the whole set of consecutive pairs.
The two-copy construction uses the translation in G22/windows/Extension. -/
namespace Gap287.G30
open Finset
set_option maxHeartbeats 4000000
noncomputable section

def r : ℝ := 2.715566
def t (i : ℕ) : ℝ := 1.0003*r^i

def Packed (F : ℝ → Prop) (s : Finset ℝ) (d : ℝ) : Prop :=
  (∀ x ∈ s, 0 ≤ x ∧ x ≤ d) ∧ ∀ x ∈ s, ∀ y ∈ s, x < y → F (y-x)

theorem twice {F : ℝ → Prop} {s : Finset ℝ} {a d : ℝ}
    (h : Packed F s d) (ha : 0 < a) (hd : 0 ≤ d) (hsmall : d ≤ 0.00025*a)
    (hband : ∀ v, a ≤ v → v ≤ 1.0005*a → F v) :
    ∃ v : Finset ℝ, v.card = 2*s.card ∧ Packed F v (1.0005*a) := by
  let f : ℝ → ℝ := fun x => d+a+x
  have sep (x) (hx : x ∈ s) (y) (hy : y ∈ s) : a ≤ f y-x := by
    unfold f
    linarith [(h.1 _ hx).2, (h.1 _ hy).1]
  have hdis : Disjoint s (s.image f) := by
    rw [disjoint_left]
    intro x hx hxx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hxx
    linarith [sep _ hx _ hy]
  have sp : ∀ x ∈ s ∪ s.image f, 0 ≤ x ∧ x ≤ 1.0005*a := by
    intro x hx
    rcases mem_union.mp hx with h₁ | h₂
    · exact ⟨(h.1 x h₁).1, by linarith [(h.1 x h₁).2]⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h₂
      obtain ⟨hl,hu⟩ := h.1 y hy
      unfold f
      constructor <;> linarith
  refine ⟨s ∪ s.image f, ?_, sp, ?_⟩
  · rw [card_union_of_disjoint hdis, card_image_of_injective, two_mul]
    intro x y hxy
    exact add_left_cancel hxy
  intro x hx y hy hxy
  have mx : y-x ≤ 1.0005*a := by linarith [(sp _ hy).2,(sp _ hx).1]
  rcases mem_union.mp hx with xs|xs <;> rcases mem_union.mp hy with ys|ys
  · exact h.2 _ xs _ ys hxy
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp ys
    exact hband _ (sep _ xs _ hv) mx
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp xs
    linarith [sep _ ys _ hv]
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp xs
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ys
    unfold f at hxy ⊢
    rw [add_sub_add_left_eq_sub]
    exact h.2 _ hv _ hw ((add_lt_add_iff_left _).mp hxy)

theorem stepNine {i j : ℕ} (h : i+9 ≤ j) : 4002*t i ≤ t j := by
  have hr : 1 ≤ r := by norm_num [r]
  have hs : (4002:ℝ) ≤ r^9 := by norm_num [r]
  have hx : r^(i+9) ≤ r^j := pow_le_pow_right₀ hr h
  have pos : 0 ≤ r^i := pow_nonneg (by linarith) _
  unfold t
  rw [pow_add] at hx
  linarith [mul_le_mul_of_nonneg_left hs pos]

theorem pack {F : ℝ → Prop} {s : Finset ℕ} (k : ℕ) (hs : 9*k < s.card)
    (hb : ∀ i ∈ s, ∀ d, t i ≤ d → d ≤ 1.0005*t i → F d) :
    ∃ i ∈ s, ∃ v : Finset ℝ, v.card = 2^(k+1) ∧ Packed F v (1.0005*t i) := by
  have ht (i : ℕ) : 0 < t i := by unfold t r; positivity
  induction k generalizing s with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    have h0 : Packed F {0} 0 := by simp [Packed]
    obtain ⟨v,hv,hp⟩ := twice h0 (ht i) le_rfl (by linarith [ht i]) (hb i hi)
    exact ⟨i,hi,v,by simpa using hv,hp⟩
  | succ k ih =>
    let i := s.max' (card_pos.mp (by omega))
    have hi : i ∈ s := max'_mem _ _
    let b := s.filter fun j => j+9 ≤ i
    have hsize : 9*k < b.card := by
      let rest := s.filter fun j => ¬j+9 ≤ i
      have he : b.card + rest.card = s.card := card_filter_add_card_filter_not ..
      have sub : rest ⊆ Icc (i-8) i := by
        intro j hj
        have hv : j ≤ i := le_max' _ _ (mem_filter.mp hj).1
        have := (mem_filter.mp hj).2
        exact mem_Icc.mpr ⟨by omega,hv⟩
      have hx := card_le_card sub
      rw [Nat.card_Icc] at hx
      omega
    obtain ⟨j,hj,u,eq,hu⟩ := ih hsize (fun j hj => hb j (mem_filter.mp hj).1)
    have ha := stepNine (mem_filter.mp hj).2
    obtain ⟨v,hv,hp⟩ := twice hu (ht i) (by linarith [ht j]) (by linarith) (hb i hi)
    exact ⟨i,hi,v,by rw [hv,eq,pow_succ _ (k+1),mul_comm],hp⟩

/-- The same finite set Z must satisfy property P and all placement inequalities. -/
def Supply (U D : ℝ) (P : Finset ℕ → Prop) : Prop :=
  ∀ v : Finset ℝ, 63 ≤ v.card →
    (∀ x ∈ v, ∀ y ∈ v, x < y → 1 ≤ y-x ∧ y-x ≤ 64*D) →
    ∃ x ∈ v, ∃ y ∈ v, x < y ∧ ∃ Z : Finset ℕ, P Z ∧
      ∀ z ∈ Z, 0.9999*U ≤ (y-x)*(z:ℝ) ∧ (y-x)*((z:ℝ)+1) ≤ 1.0003*U

def Near (U : ℝ) (i : ℕ) (Z : Finset ℕ) : Prop :=
  ∀ z ∈ Z, U ≤ 1.001*(r^i*(z:ℝ)) ∧ r^i*((z:ℝ)+1) ≤ U

theorem spacing {U D : ℝ} {P : Finset ℕ → Prop} (h : Supply U D P)
    {s : Finset ℕ} (hw : ∀ i ∈ s, r^i ≤ r*D)
    (bad : ∀ i ∈ s, ¬ ∃ Z : Finset ℕ, P Z ∧ Near U i Z) :
    s.card ≤ 45 := by
  let F : ℝ → Prop := fun d => ∃ i ∈ s, t i ≤ d ∧ d ≤ 1.0005*t i
  by_contra! hs
  obtain ⟨i,hi,v,hv,hp⟩ := pack (F := F) (s := s) 5 (by omega)
    (fun j hj d hd he => ⟨j,hj,hd,he⟩)
  have hr : 1 ≤ r := by norm_num [r]
  have hD : 0 ≤ D := by
    by_contra! neg
    linarith [hw i hi, one_le_pow₀ hr (n := i), mul_neg_of_pos_of_neg (show 0 < r by linarith) neg]
  have bound : ∀ x ∈ v, ∀ y ∈ v, x < y → 1 ≤ y-x ∧ y-x ≤ 64*D := by
    intro x hx y hy hxy
    obtain ⟨j,hj,lo,up⟩ := hp.2 x hx y hy hxy
    unfold t at lo up
    have ub := hw j hj
    have hl : 1 ≤ r^j := one_le_pow₀ hr
    have hrd : r*D = 2.715566*D := rfl
    constructor <;> linarith
  obtain ⟨x,hx,y,hy,lt,Z,hZ,hpos⟩ := h v (by rw [hv]; decide) bound
  obtain ⟨j,hj,lo,up⟩ := hp.2 x hx y hy lt
  refine bad j hj ⟨Z,hZ,?_⟩
  intro z hz
  obtain ⟨a,b⟩ := hpos z hz
  unfold t at lo up
  have hl : 0 ≤ (z:ℝ) := by positivity
  have hrj : 0 ≤ r^j := pow_nonneg (by linarith) _
  constructor
  · linarith only [a,mul_le_mul_of_nonneg_right up hl,mul_nonneg hrj hl]
  · linarith only [b,mul_le_mul_of_nonneg_right lo (show 0 ≤ (z:ℝ)+1 by positivity)]

#print axioms twice
#print axioms stepNine
#print axioms pack
#print axioms spacing
end
end Gap287.G30
