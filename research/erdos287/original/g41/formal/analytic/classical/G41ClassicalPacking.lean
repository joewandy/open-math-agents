import G41ClassicalMasks
import G41Slots

/-! Recover labelled masks directly from the actual cell certificate.
The input lengths may decrease coordinate by coordinate. In the signed
case this simultaneously shrinks the two-copy inside and outside sums. -/
noncomputable section
namespace Gap287.G41.Slot
open Real
open scoped Classical
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type} {q : ι → ℕ} {xs : List ι} {w : ℝ} {f : ι → ℝ}

def pay (q : ι → ℕ) (xs : List ι) (g : ι → κ) (pick : κ → Bool) :=
  mass q (xs.filter (pick ∘ g))

theorem pay_step [DecidableEq ι] {i : ι} (hi : i ∉ xs) (q : ι → ℕ)
    (g : ι → κ) (k : κ) (pick : κ → Bool) :
    pay q (i::xs) (Function.update g i k) pick =
      (if pick k then Rosser.lg (q i) else 0) + pay q xs g pick := by
  have e : xs.filter (pick ∘ Function.update g i k) = xs.filter (pick ∘ g) := by
    apply List.filter_congr
    intro j hj
    have ne : j ≠ i := fun h => hi (h ▸ hj)
    simp only [Function.comp_apply,Function.update_of_ne ne]
  rw [pay,List.filter_cons,e,Function.comp_apply,Function.update_self]
  split
  · rw [mass_cons,pay]
  rw [zero_add,pay]

theorem ordinary [DecidableEq ι] (nd : xs.Nodup)
    (dom : ∀ i ∈ xs, Rosser.lg (q i) ≤ f i * w)
    {u z : ℝ} (hw : 0 ≤ w) (h : Cells.Split (xs.map f) u z) :
    ∃ g : ι → Bool, pay q xs g id ≤ u*w ∧ pay q xs g Bool.not ≤ z*w := by
  induction xs generalizing u z with
  | nil =>
    exact ⟨fun _ => false,by simpa [pay,mass] using mul_nonneg h.1 hw,
      by simpa [pay,mass] using mul_nonneg h.2 hw⟩
  | cons i xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨hi,hs⟩ := List.forall_mem_cons.mp dom
    rw [List.map_cons,Cells.Split] at h
    rcases h with h|h
    · obtain ⟨g,a,b⟩ := ih tail hs h
      refine ⟨Function.update g i true,?_⟩
      rw [pay_step fresh,pay_step fresh]
      exact ⟨by change Rosser.lg (q i) + _ ≤ _;linarith only [a,hi],
        by simpa only [Bool.not_true,Bool.false_eq_true,↓reduceIte,zero_add] using b⟩
    obtain ⟨g,a,b⟩ := ih tail hs h
    refine ⟨Function.update g i false,?_⟩
    rw [pay_step fresh,pay_step fresh]
    exact ⟨by simpa only [id_eq,Bool.false_eq_true,↓reduceIte,zero_add] using a,
      by change Rosser.lg (q i) + _ ≤ _;linarith only [b,hi]⟩

def charges (q : ι → ℕ) (xs : List ι) (g : ι → Role) (w s r d : ℝ) : Prop :=
  pay q xs g Role.common ≤ s*w ∧ pay q xs g Role.rest ≤ r*w ∧
  pay q xs g Role.left + pay q xs g Role.right ≤ d*w ∧
  2*pay q xs g Role.rest - (pay q xs g Role.left + pay q xs g Role.right) ≤ (2*r-d)*w

theorem signed [DecidableEq ι] (nd : xs.Nodup)
    (dom : ∀ i ∈ xs, Rosser.lg (q i) ≤ f i * w)
    {s r d : ℝ} (h : Cells.Totals (xs.map f) s r d) :
    ∃ g, charges q xs g w s r d := by
  induction xs generalizing s r d with
  | nil =>
    cases h
    exact ⟨fun _ => .outside,by simp [charges,pay,mass]⟩
  | cons i xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨hi,hs⟩ := List.forall_mem_cons.mp dom
    rw [List.map_cons] at h
    cases h with
    | share _ h =>
      obtain ⟨g,a,b,c,e⟩ := ih tail hs h
      refine ⟨Function.update g i .share,?_⟩
      rw [charges,pay_step fresh,pay_step fresh,pay_step fresh,pay_step fresh]
      change Rosser.lg (q i)+_ ≤ _ ∧ 0+_ ≤ _ ∧
        (0+_) + (0+_) ≤ _ ∧ 2*(0+_) - ((0+_) + (0+_)) ≤ _
      simp only [zero_add]
      exact ⟨by linarith only [a,hi],b,c,e⟩
    | twice _ h =>
      obtain ⟨g,a,b,c,e⟩ := ih tail hs h
      refine ⟨Function.update g i .both,?_⟩
      rw [charges,pay_step fresh,pay_step fresh,pay_step fresh,pay_step fresh]
      change 0+_ ≤ _ ∧ Rosser.lg (q i)+_ ≤ _ ∧
        (Rosser.lg (q i)+_) + (Rosser.lg (q i)+_) ≤ _ ∧
        2*(Rosser.lg (q i)+_) - ((Rosser.lg (q i)+_) + (Rosser.lg (q i)+_)) ≤ _
      exact ⟨by rwa [zero_add],by linarith only [b,hi],by linarith only [c,hi],
        by linarith only [e]⟩
    | once _ h =>
      obtain ⟨g,a,b,c,e⟩ := ih tail hs h
      refine ⟨Function.update g i .once,?_⟩
      rw [charges,pay_step fresh,pay_step fresh,pay_step fresh,pay_step fresh]
      change 0+_ ≤ _ ∧ Rosser.lg (q i)+_ ≤ _ ∧
        (Rosser.lg (q i)+_) + (0+_) ≤ _ ∧
        2*(Rosser.lg (q i)+_) - ((Rosser.lg (q i)+_) + (0+_)) ≤ _
      exact ⟨by rwa [zero_add],by linarith only [b,hi],by linarith only [c,hi],
        by linarith only [e,hi]⟩
    | outside _ h =>
      obtain ⟨g,a,b,c,e⟩ := ih tail hs h
      refine ⟨Function.update g i .outside,?_⟩
      rw [charges,pay_step fresh,pay_step fresh,pay_step fresh,pay_step fresh]
      change 0+_ ≤ _ ∧ Rosser.lg (q i)+_ ≤ _ ∧
        (0+_) + (0+_) ≤ _ ∧ 2*(Rosser.lg (q i)+_) - ((0+_) + (0+_)) ≤ _
      exact ⟨by rwa [zero_add],by linarith only [b,hi],by linarith only [c],
        by linarith only [e,hi]⟩

#print axioms ordinary
#print axioms signed
end Gap287.G41.Slot
end
