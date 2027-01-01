import G41HBBlendCount
import G41ClassicalEncode

/-! The actual code set and the outer finite sums. A uniform bound applies
to each code, whether or not its fibre contains any labels. -/
noncomputable section
namespace Gap287.G41.HB.Blend
open Finset Real
open scoped Classical
set_option maxHeartbeats 3000000

def slots (v : ℝ) := (bins v:ℝ)^(10^18+3:ℕ)
def headers (v : ℝ) := 3*((10:ℝ)^12+1)*(lengths v:ℝ)^2
def codeCost (v : ℝ) := slots v*box v

variable {v x : ℝ} {k m l : ℕ}

theorem codes_le (hm : m ≤ 5) (hl : l ≤ 10^12)
    (xp : 0 < x) (xu : x ≤ bound v) :
    ((Slot.codes m l x).card:ℝ) ≤ slots v := by
  have u := log_le_log xp xu
  rw [bound,log_exp] at u
  have b : ⌊log x*10^23⌋₊+1 ≤ bins v := Nat.succ_le_succ
    (Nat.floor_mono (mul_le_mul_of_nonneg_right u (by norm_num)))
  have l₀ : m+l+3 ≤ (10:ℕ)^18+3 := by omega
  rw [Slot.codes_card,Nat.cast_pow]
  have p : 1 ≤ (bins v:ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr b) _).trans
    (pow_le_pow_right₀ p l₀)

theorem cost_pos (h : Marked.Height k v) : 0 < codeCost v :=
  mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _) (box_pos h)

theorem cost_headers (h : Marked.Height k v) : headers v*codeCost v ≤ budget v := by
  rw [codeCost,← mul_assoc]
  exact pay_choices h

theorem cost_extra (h : Marked.Height k v) :
    (headers v*reserve v)*codeCost v ≤ budget v := by
  rw [codeCost,← mul_assoc,mul_right_comm (headers v)]
  exact pay_groups h (groups_extra h)

universe u w
namespace Span

variable {P : Type u} {I : Type w} {good : P → Prop}
    {f : P → ℕ → ℕ → ℂ} {matchOn : ℕ → ℕ → Prop} {C D : ℝ}
    {A : I → ℕ → ℂ}

theorem sumOfCard (S : Finset I) (h : ∀ i ∈ S, Span good f matchOn (A i) C)
    (cp : 0 ≤ C) (a : (S.card:ℝ) ≤ D) :
    Span good f matchOn (fun n => ∑ i ∈ S, A i n) (D*C) :=
  (sumBound S h).mono (mul_le_mul_of_nonneg_right a cp)

theorem codes (h : Marked.Height k v) (hm : m ≤ 5) (hl : l ≤ 10^12)
    (xp : 0 < x) (xu : x ≤ bound v) {G : (Slot.Pos m l → ℕ) → ℕ → ℂ}
    (e : ∀ i ∈ Slot.codes m l x, Span good f matchOn (G i) (box v)) :
    Span good f matchOn (fun n => ∑ i ∈ Slot.codes m l x, G i n) (codeCost v) :=
  sumOfCard _ e (box_pos h).le (codes_le hm hl xp xu)

theorem combine (h : Marked.Height k v) (S : Finset I)
    (e : ∀ i ∈ S, Span good f matchOn (A i) (codeCost v))
    (count : (S.card:ℝ) ≤ headers v) :
    Span good f matchOn (fun n => ∑ i ∈ S, A i n) (budget v) :=
  (sumOfCard S e (cost_pos h).le count).mono (cost_headers h)

theorem combineExtra (h : Marked.Height k v) (S : Finset I)
    (e : ∀ i ∈ S, Span good f matchOn (A i) (codeCost v))
    (count : (S.card:ℝ) ≤ headers v*reserve v) :
    Span good f matchOn (fun n => ∑ i ∈ S, A i n) (budget v) :=
  (sumOfCard S e (cost_pos h).le count).mono (cost_extra h)

theorem piece (h : Marked.Height k v) {K : ℕ → ℂ} (s : Span good f matchOn K C)
    {z : ℂ} (zp : ‖z‖ ≤ exp (v^(0.034:ℝ))) (c : C ≤ gateCost v) :
    Span good f matchOn (fun n => z*K n) (box v) :=
  (s.scale z).mono (gateCharge h zp c)

#print axioms sumOfCard
#print axioms codes
#print axioms combine
#print axioms combineExtra
#print axioms piece
end Span

#print axioms codes_le
#print axioms cost_pos
#print axioms cost_headers
#print axioms cost_extra
end Gap287.G41.HB.Blend
end
