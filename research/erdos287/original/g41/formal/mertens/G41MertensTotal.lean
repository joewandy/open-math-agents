import G41MertensShift

/-! Join the wheel and the two prime blocks. A reserved prime can
remove one factor, regardless of which of the three sets contains it.
The open upper endpoint is squeezed between closed prime products. -/
noncomputable section
namespace Gap287.G41.Mertens
open Finset Real Wheel Rosser Setup
set_option maxHeartbeats 2400000

variable {k v : ℕ} {P H : Finset ℕ} {T V z : ℝ} {g : ℕ → ℝ}

private lemma removeOne (sz : k = 11*2^4079) (r : Reserved k v)
    (pr : valid P) (hv : v ∉ P) (ph : valid H)
    (sub : ∀ p ∈ H, p ≠ v → p ∈ P) :
    (1-η)*density P ≤ density H := by
  rcases r with rfl|⟨pp,large⟩
  · have s : H ⊆ P := fun p hp => sub p hp (ph p hp).ne_one
    exact (mul_le_of_le_one_left (between pr).1.le
      (sub_le_self _ etaPos.le)).trans (densityAnti pr s)
  · have a : valid (insert v P) := by
      intro p hp
      obtain rfl|m := mem_insert.mp hp
      · exact pp
      · exact pr _ m
    have s : H ⊆ insert v P := by
      intro p hp
      apply mem_insert.mpr
      exact or_iff_not_imp_left.mpr (sub p hp)
    have eq : density (insert v P) = (1-1/(v:ℝ))*density P := prod_insert hv
    apply le_trans _ (densityAnti a s)
    rw [eq]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (primeBudget sz (by omega : k < v)) _) (between pr).1.le

theorem openBounds (rs : Input) (sz : k = 11*2^4079) (r : Reserved k v)
    (large : 10^22 ≤ T/(1+η))
    (spec : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ v ∧ lg p < T) :
    1-η ≤ exp eulerMascheroniConstant*T*density P ∧
    (1-η)*(exp eulerMascheroniConstant*T*density P) ≤ (1+η)^2 := by
  let u := T/(1+η)
  have up : 0 < u := by change 10^22 ≤ u at large; linarith only [large]
  have eq : u*(1+η) = T := div_mul_cancel₀ _ rightPos.ne'
  have ut : u < T := by linarith only [eq,mul_pos up etaPos]
  have pr : valid P := fun p hp => ((spec p).mp hp).1
  have hv : v ∉ P := fun m => ((spec v).mp m).2.1 rfl
  have sub : P ⊆ closed T := fun p hp =>
    closedSpec.mpr ⟨pr p hp,((spec p).mp hp).2.2.le⟩
  have sup (p) (hp : p ∈ closed u) (ne : p ≠ v) : p ∈ P :=
    (spec p).mpr ⟨(closedSpec.mp hp).1,ne,(closedSpec.mp hp).2.trans_lt ut⟩
  have e := exp_pos eulerMascheroniConstant
  constructor
  · exact (closedBounds rs (large.trans ut.le)).1.trans
      (mul_le_mul_of_nonneg_left (densityAnti (closedPrimes T) sub)
        (mul_pos e (up.trans ut)).le)
  · calc
      (1-η)*(exp eulerMascheroniConstant*T*density P) =
          (1+η)*(exp eulerMascheroniConstant*u*((1-η)*density P)) := by
            rw [← eq]; ring
      _ ≤ (1+η)*(exp eulerMascheroniConstant*u*density (closed u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (removeOne sz r pr hv (closedPrimes u) sup) (mul_pos e up).le) rightPos.le
      _ ≤ (1+η)^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (closedBounds rs large).2 rightPos.le

private lemma normalized {a n : ℝ} (l : 1-η ≤ a) (r : (1-η)*a ≤ (1+η)^2)
    (lo : (1-η)*a ≤ n) (hi : n ≤ a) :
    |n - 1| ≤ 0.000000001 := by
  unfold η at *
  rw [abs_le]
  constructor <;> linarith only [l,r,lo,hi]

theorem pairTotal (rs : Input) (sz : k = 11*2^4079) (r : Reserved k v)
    (h : Partner k g) (top : lg (Z k) < z*V)
    (order : small V ≤ z*V) (large : 10^22 ≤ z*V/(1+η)) :
    |density (wheel k v)*V*survival (short (Z k) v V) g*
      survival (long (Z k) v V z) g*z*exp eulerMascheroniConstant - 1| ≤ 0.000000001 := by
  let S := short (Z k) v V
  let L := long (Z k) v V z
  let H := S ∪ L
  let W := wheel k v
  have blocks : Disjoint S L := disjoint_left.mpr fun _ a b =>
    (blockSpec.mp a).2.2.2.2.not_ge (blockSpec.mp b).2.2.2.1
  have spec (p) : p ∈ H ↔ p.Prime ∧ Z k < p ∧ p ≠ v ∧ lg p < z*V := by
    rw [show H = S ∪ L by rfl,mem_union]
    constructor
    · rintro (a|b)
      · obtain ⟨pr,cut,ne,_,lt⟩ := blockSpec.mp a
        exact ⟨pr,cut,ne,lt.trans_le order⟩
      · obtain ⟨pr,cut,ne,_,lt⟩ := blockSpec.mp b
        exact ⟨pr,cut,ne,lt⟩
    · rintro ⟨pr,cut,ne,lt⟩
      rcases lt_or_ge (lg p) (small V) with a|b
      · exact Or.inl (blockSpec.mpr ⟨pr,cut,ne,(lgPositive pr).le,a⟩)
      · exact Or.inr (blockSpec.mpr ⟨pr,cut,ne,b,lt⟩)
  have wh (p) : p ∈ W ↔ p.Prime ∧ p ≤ Z k ∧ p ≠ v := by
    rw [show W = wheel k v by rfl,wheel,mem_filter,mem_Icc]
    exact ⟨fun a => ⟨a.2.1,a.1.2,a.2.2⟩,fun a => ⟨⟨a.1.two_le,a.2.1⟩,a.1,a.2.2⟩⟩
  have disj : Disjoint W H := disjoint_left.mpr fun p a b =>
    ((spec p).mp b).2.1.not_ge ((wh p).mp a).2.1
  have joint (p) : p ∈ W ∪ H ↔ p.Prime ∧ p ≠ v ∧ lg p < z*V := by
    rw [mem_union,wh,spec]
    constructor
    · rintro (⟨pr,lp,ne⟩|⟨pr,_,ne,lt⟩)
      · have le : lg p ≤ lg (Z k) :=
          log_le_log (Nat.cast_pos.mpr pr.pos) (by exact_mod_cast lp)
        exact ⟨pr,ne,le.trans_lt top⟩
      · exact ⟨pr,ne,lt⟩
    · rintro ⟨pr,ne,lt⟩
      rcases le_or_gt p (Z k) with a|b
      · exact Or.inl ⟨pr,a,ne⟩
      · exact Or.inr ⟨pr,b,ne,lt⟩
  have wp : 0 < density W := (between (P := W) (fun p a => ((wh p).mp a).1)).1
  have tp : 0 < z*V := lt_trans (by linarith only [(cutoffHuge sz).2.2]) top
  have ep := mul_pos (mul_pos (exp_pos eulerMascheroniConstant) tp) wp
  have w : density (W ∪ H) = density W * density H := prod_union disj
  have a : survival H g = survival S g * survival L g := prod_union blocks
  obtain ⟨l,u⟩ := openBounds rs sz r large joint
  obtain ⟨d,e⟩ := shiftedProduct sz h (P := H) (fun p m => ((spec p).mp m).1)
    (fun p m => ((spec p).mp m).2.1)
  apply normalized l u
  · have b := mul_le_mul_of_nonneg_left d ep.le
    rw [a] at b
    rw [w]
    change (1-η)*(exp _*(z*V)*(density W*density H)) ≤
      density W*V*survival S g*survival L g*z*exp _
    linarith only [b]
  · have b := mul_le_mul_of_nonneg_left e ep.le
    rw [a] at b
    rw [w]
    change density W*V*survival S g*survival L g*z*exp _ ≤
      exp _*(z*V)*(density W*density H)
    linarith only [b]

#print axioms openBounds
#print axioms pairTotal
end Gap287.G41.Mertens
