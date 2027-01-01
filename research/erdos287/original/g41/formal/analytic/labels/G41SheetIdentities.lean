import G41SheetSupport

noncomputable section G41DetectProduct

/-! Reconstruct the four subproducts and the corresponding separated
weight from the independently chosen projections. -/
namespace Gap287.G41.Slot.Deal
open Finset Roster
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

variable {m l : ℕ} (D : Deal m l) (A : Finset (Record m l)) (q d : Roots.Assignment → ℕ)
  (w : Pos m l → ℕ → ℂ) (c : Roots.Assignment → ℂ) (base : Roots.Assignment → ℕ) (α : ℤ)
  (root : Coord m l → Coord m l → Coord m l → Coord m l → Roots.Assignment → ℕ)
  (u : Coord m l) (y : Section m l)

local notation "Z" => D.roster A q d w c base α root
local notation "T" => D.fill q d u y
def coreSize (p : Coord m l) := p .short * (late p).prod * (primes p).prod

theorem factor_eq {p r : Coord m l} {xs : List (Pos m l)}
    (h : ∀ i ∈ xs, p i = r i) : value p xs = value r xs :=
  congrArg List.prod (List.map_congr_left h)

theorem fee_eq {p r : Coord m l} {xs : List (Pos m l)}
    (h : ∀ i ∈ xs, p i = r i) : fee w xs p = fee w xs r :=
  congrArg List.prod (List.map_congr_left fun _ hi => congrArg _ (h _ hi))

theorem main_eq : (Z).main u y = coreSize T := by
  change value u D.common * (value y.1 D.right *
    (value y.2.1 D.once * value y.2.2.1 D.last)) = _
  rw [coreSize,← core D]
  rw [factor_eq (fun _ h => D.on_common q d u y h),
    factor_eq (fun _ h => D.on_right q d u y h),
    factor_eq (fun _ h => D.on_once q d u y h),
    factor_eq (fun _ h => D.on_last q d u y h)]

theorem first_eq : (Z).first (Roster.Data.pair y) = D.A₁ T := by
  change value y.1 D.right * value y.2.1 D.once = _
  rw [← chosen D,factor_eq (fun _ h => D.on_right q d u y h),
    factor_eq (fun _ h => D.on_once q d u y h)]

theorem second_eq : (Z).a.size y.1 = D.A₂ T :=
  (factor_eq (fun _ h => D.on_right q d u y h)).symm

theorem common_eq : (Z).common ((Z).group u y) = D.S T := by
  change value u D.common * q y.2.2.2 = _
  rw [← common_value D,factor_eq (fun _ h => D.on_common q d u y h),fill_q]

theorem rest_eq : (Z).rest y = D.R T := by
  change value y.1 D.right * (value y.2.1 D.once *
    (value y.2.2.1 D.last * d y.2.2.2)) = _
  rw [← rest_value D,factor_eq (fun _ h => D.on_right q d u y h),
    factor_eq (fun _ h => D.on_once q d u y h),factor_eq (fun _ h => D.on_last q d u y h),
    fill_d]

theorem price_eq : (Z).s.wt u * (Z).innerWeight y = (∏ i, w i (T i)) * c y.2.2.2 := by
  change fee w D.common u * (fee w D.right y.1 * (fee w D.once y.2.1 *
    (fee w D.last y.2.2.1 * (w .shared (q y.2.2.2) * w .extra (d y.2.2.2) * c y.2.2.2)))) = _
  rw [← fee_core D,
    fee_eq w (fun _ h => D.on_common q d u y h),fee_eq w (fun _ h => D.on_right q d u y h),
    fee_eq w (fun _ h => D.on_once q d u y h),fee_eq w (fun _ h => D.on_last q d u y h),
    fill_q,fill_d]
  ring

theorem eligible : (Z).eligible u y ↔ Squarefree (whole T) := by
  unfold Roster.Data.eligible
  rw [main_eq,whole_eq,coreSize,fill_q,fill_d]
  change Squarefree (_ * (q y.2.2.2*d y.2.2.2)) ↔ _
  apply iff_of_eq
  apply congrArg Squarefree
  ring

end Gap287.G41.Slot.Deal
end G41DetectProduct
