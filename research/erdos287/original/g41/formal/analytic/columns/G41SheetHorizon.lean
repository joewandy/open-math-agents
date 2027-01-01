import G41PanelReturn
import G41ClassicalScope
import G41CenterTest

/-! Transfer the fixed modulus bounds to either transformed endpoint.
The larger numerical threshold used by the classical mean theorem
comes directly from the original tower bound, before transforming. -/
noncomputable section
namespace Gap287.G41.Center
open Real
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace Scale
variable {k f t : ℕ} {V x : ℝ} (s : Scale k V x f t)
include s

theorem one : 1 ≤ x :=
  ((log_pos_iff s.pos.le).mp (zero_lt_one.trans_le s.last.vp)).le

theorem fixedLog : log f ≤ log x / 10^11 := by
  have z := (log_le_iff_le_exp (Nat.cast_pos.mpr s.fp)).mpr s.fs
  have p := zero_lt_one.trans_le s.height.vp
  have a := mul_le_mul_of_nonneg_right s.height.large.le
    (rpow_pos_of_pos p (0.005:ℝ)).le
  rw [← sq] at a
  linarith only [a,z,s.height.pay,s.height.small,s.lo,s.height.vp]

theorem fixedEdge : f ≤ Large.edge x := by
  apply Nat.le_floor
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr s.fp)).mp
  linarith only [s.fixedLog,s.last.small,s.last.vp]

theorem scopeBounds :
    f ≤ Large.edge x ∧ log f ≤ log x / 10^11 ∧ 1 ≤ x :=
  ⟨s.fixedEdge,s.fixedLog,s.one⟩

end Scale

variable {a : Main.Data} {i : ℕ} {t : ℝ}

/-- The tower exponent is unchanged throughout the transformed interval. -/
theorem invoiceInterval (big : Receipt.cut ≤ a.M) (hi : i ∈ a.test.labels)
    (lo : 1 ≤ t) (up : t ≤ 3) :
    Invoice.Scale a.b.k (Setup.x a.b a.M i t) :=
  ⟨by exact_mod_cast (Rate.logs a.b.size).2.2,
    (Length.tower a.b big).trans (Setup.endpointBounds a.b big hi lo up).1⟩

theorem invoiceScale (big : Receipt.cut ≤ a.M) (hi : i ∈ a.test.labels)
    (ht : t = 2.997 ∨ t = 2.999) :
    Invoice.Scale a.b.k (Setup.x a.b a.M i t) := by
  have h : 1 ≤ t ∧ t ≤ 3 := by rcases ht with rfl|rfl <;> norm_num
  exact invoiceInterval (a:=a) big hi h.1 h.2

#print axioms Scale.one
#print axioms Scale.fixedLog
#print axioms Scale.fixedEdge
#print axioms Scale.scopeBounds
#print axioms invoiceInterval
#print axioms invoiceScale
end Gap287.G41.Center
end
