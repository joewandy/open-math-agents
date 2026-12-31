import G30Spacing
import Exclusion
import MassWindow

/-! One common selection. A charged exception can pay for at most one of the
claimed pairs. Exact sums can have no such exceptions. -/
namespace Gap287.G30
open Finset Real
set_option maxHeartbeats 3000000

def Cell (U : ℝ) (i M : ℕ) : Prop :=
  (M:ℝ) ≤ U ∧ U ≤ r^i * M ∧ r^i * M ≤ r*U

def Row (U : ℝ) (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ n ∧ ∃ k : ℕ, U < (p:ℝ)*((k:ℝ)+1) ∧ k*k.factorial < p

def Many (U : ℝ) (Q : ℕ) (Z : Finset ℕ) : Prop :=
  Q ≤ Z.card ∧ ∃ o : ℕ → Bool → ℕ,
    (∀ z ∈ Z, Row U (o z true) z ∧ Row U (o z false) (z+1)) ∧
    ∀ x ∈ Z, ∀ y ∈ Z, ∀ a b, o x a = o y b → x = y

def misses (A M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Ico A M).filter fun z => z ∉ S ∧ z+1 ∉ S

def Pays (U : ℝ) (S B : Finset ℕ) : Prop :=
  ∀ p, ∀ n ∈ S, Row U p n → p ∈ B

theorem noPayment {A M : ℕ} {S : Finset ℕ} {U : ℝ}
    (hm : (M:ℝ) ≤ U) (ha : 2 ≤ A) (sub : S ⊆ Icc A M)
    (one : mass S = 1) : Pays U S ∅ := by
  intro p n hn h
  obtain ⟨hp,hd,k,hr,hk⟩ := h
  have hi : M < p*(k+1) := by exact_mod_cast (hm.trans_lt hr)
  have out := absent one (fun n hn => show 0 < n by
    have := (mem_Icc.mp (sub hn)).1
    omega) hp (e:=1) (by decide) (K:=k) (by
      intro j hj
      simpa only [pow_one] using ((mem_Icc.mp (sub hj)).2.trans_lt hi)) hk
  exact (out n hn (by simpa only [pow_one] using hd)).elim

theorem inSpan {A M i : ℕ} {U : ℝ} {Z : Finset ℕ}
    (hu : 0 < U) (hc : Cell U i M) (near : Near U i Z)
    (full : 1 ≤ mass (Icc A M)) {z : ℕ} (hz : z ∈ Z) : z ∈ Ico A M := by
  have hr : 0 < r := by norm_num [r]
  have hrp : 0 < r^i := by positivity
  obtain ⟨_,hv,hm⟩ := hc
  obtain ⟨lo,up⟩ := near z hz
  have high : z+1 ≤ M := by
    have := le_of_mul_le_mul_left (up.trans hv) hrp
    exact_mod_cast this
  have pos : 0 < z := by
    by_contra! h
    rw [show z = 0 by omega, Nat.cast_zero,mul_zero,mul_zero] at lo
    exact hu.not_ge lo
  refine mem_Ico.mpr ⟨?_,by omega⟩
  by_contra! late
  have sub : Icc A M ⊆ Ioc z M := fun n hn =>
    mem_Ioc.mpr ⟨late.trans_le (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩
  have bound : (M:ℝ) ≤ r*1.001*z := by
    apply le_of_mul_le_mul_left _ hrp
    linarith only [hm,mul_le_mul_of_nonneg_left lo hr.le]
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n:ℝ))
    sub (fun _ _ _ => by positivity)
  have top : 1 ≤ log (M:ℝ) - log (z:ℝ) := full.trans (hsum.trans (window pos (by omega)))
  have hm' : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hz' : 0 < (z:ℝ) := by exact_mod_cast pos
  apply top.not_gt
  rw [← log_div hm'.ne' hz'.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hz']
  unfold r at bound
  linarith only [bound, hz', mul_lt_mul_of_pos_right exp_one_gt_d9 hz']

theorem charge {U : ℝ} {Q A M i : ℕ} {Z S B : Finset ℕ}
    (hu : 0 < U) (hc : Cell U i M) (many : Many U Q Z) (near : Near U i Z)
    (full : 1 ≤ mass (Icc A M)) (pay : Pays U S B) :
    Q ≤ (misses A M S).card + B.card := by
  obtain ⟨hQ,o,ho,hsep⟩ := many
  let h : ℕ → Prop := fun z => z ∉ S ∧ z+1 ∉ S
  let served := Z.filter (fun z => ¬ h z)
  let f : ℕ → ℕ := fun z => if z ∈ S then o z true else o z false
  have left : Z.filter h ⊆ misses A M S := by
    intro z hz
    obtain ⟨hin,hm⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨inSpan hu hc near full hin,hm⟩
  have right : (served.image f) ⊆ B := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨hin,hs⟩ := mem_filter.mp hz
    unfold f
    split
    · exact pay _ _ (by assumption) (ho z hin).1
    · rename_i he
      exact pay _ _ (by by_contra no; exact hs ⟨he,no⟩) (ho z hin).2
  have inj : Set.InjOn f ↑served := by
    intro x hx y hy he
    have dis := hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    unfold f at he
    split at he <;> split at he <;> exact dis _ _ he
  have he : (Z.filter h).card + served.card = Z.card := card_filter_add_card_filter_not ..
  have b := card_le_card right
  rw [card_image_iff.mpr inj] at b
  exact hQ.trans (he ▸ Nat.add_le_add (card_le_card left) b)

theorem exactCost {U : ℝ} {Q A M i : ℕ} {Z S : Finset ℕ}
    (hu : 0 < U) (hc : Cell U i M) (many : Many U Q Z) (near : Near U i Z)
    (ha : 2 ≤ A) (sub : S ⊆ Icc A M) (one : mass S = 1) :
    Q ≤ (misses A M S).card := by
  have full : 1 ≤ mass (Icc A M) := one.ge.trans
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  simpa using charge hu hc many near full (noPayment hc.1 ha sub one)

theorem atMost45 {U D : ℝ} {Q : ℕ} {s : Finset ℕ}
    (hu : 0 < U) (hs : Supply U D (Many U Q)) (hw : ∀ i ∈ s, r^i ≤ r*D)
    (few : ∀ i ∈ s, ∃ A M : ℕ, ∃ S : Finset ℕ, Cell U i M ∧ 2 ≤ A ∧
      S ⊆ Icc A M ∧ mass S = 1 ∧ (misses A M S).card < Q) : s.card ≤ 45 := by
  apply spacing hs hw
  intro i hi
  obtain ⟨A,M,S,hc,ha,sub,one,low⟩ := few i hi
  rintro ⟨Z,many,near⟩
  exact low.not_ge (exactCost hu hc many near ha sub one)

#print axioms noPayment
#print axioms inSpan
#print axioms charge
#print axioms exactCost
#print axioms atMost45
end Gap287.G30
