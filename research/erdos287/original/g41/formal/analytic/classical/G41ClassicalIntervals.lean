import G41ClassicalScope
import G41ClassicalDimensions

/-! The exact nominal lengths and their supports. Products use the
lower coordinates prescribed by the independent bins. -/
noncomputable section
namespace Gap287.G41.Slot
open Real Finset
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {m l : ℕ} {p q : Pos m l → ℕ} {w : ℝ} {C : Cut m l} {D : Deal m l}

theorem pair_log {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    log ((a*b:ℕ):ℝ) = log a + log b := by
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hb.ne')]

theorem Cut.Placed.dimensions (h : C.Placed w q) (s : Scope w q) :
    Smooth.Dimensions w (auxiliary q) (C.i q) (C.c q) := by
  have ap := aux_positive s.pos
  have ip : 0 < C.i q := value_pos s.pos _
  have cp : 0 < C.c q := value_pos s.pos _
  have ord : mass q (slots m l) = mass q C.rows + mass q C.other := by
    have part : value q (slots m l) = value q C.rows * value q C.other :=
      (partition q _ _).symm
    rw [← value_log s.pos,part,pair_log (value_pos s.pos _) (value_pos s.pos _),
      value_log s.pos,value_log s.pos]
  have lrow : log (C.i q) = mass q C.rows := value_log s.pos _
  have lcol : log (C.c q) = log (q .short) + mass q C.other := by
    rw [Cut.c,value_log s.pos,Cut.cols,mass_cons]
    rfl
  have eq : log (whole q) = log (auxiliary q)+log (C.i q)+log (C.c q) := by
    rw [← C.total,← auxiliary,pair_log (Nat.mul_pos ap ip) cp,pair_log ap ip]
  refine ⟨ap,ip,cp,s.aux,?_,?_,?_,s.total.trans_eq eq⟩
  · linarith only [h.row,s.wp,lrow]
  · linarith only [s.short,h.column,s.wp,lcol]
  linarith only [s.short,h.total,s.wp,lrow,lcol,ord]

theorem Within.auxiliary_band (h : Within q p) :
    auxiliary p ∈ Ico (auxiliary q) (2*auxiliary q) := by
  have a := h.band (xs:=[Pos.shared,Pos.extra]) (by simp)
  simpa [auxiliary,value] using a

theorem Within.single (h : Within q p) (i : Pos m l) : p i ∈ Ico (q i) (2*q i) := by
  simpa [value] using h.band (xs:=[i]) (by simp)

theorem Within.ordinary (h : Within q p) (hm : m ≤ 5) (hl : l ≤ 10^12) (C : Cut m l) :
    C.i p ∈ Ico (C.i q) (2*C.i q) ∧ C.c p ∈ Ico (C.c q) (2*C.c q) := by
  have e := slots_length m l
  refine ⟨h.band (xs:=C.rows) ?_,h.band (xs:=C.cols) ?_⟩
  · exact (List.length_filter_le _ _).trans (by omega)
  rw [Cut.cols,List.length_cons]
  exact (Nat.succ_le_succ (List.length_filter_le _ _)).trans (by omega)

theorem Within.signed (h : Within q p) (hm : m ≤ 5) (hl : l ≤ 10^12) (D : Deal m l) :
    D.S p ∈ Ico (D.S q) (2*D.S q) ∧ D.R p ∈ Ico (D.R q) (2*D.R q) ∧
    D.A₁ p ∈ Ico (D.A₁ q) (2*D.A₁ q) ∧ D.A₂ p ∈ Ico (D.A₂ q) (2*D.A₂ q) := by
  have e := slots_length m l
  refine ⟨h.band (xs:=D.shared) ?_,h.band (xs:=D.rest) ?_,
    h.band (xs:=D.left) ?_,h.band (xs:=D.right) ?_⟩
  · rw [Deal.shared,List.length_cons]
    exact (Nat.succ_le_succ (List.length_filter_le _ _)).trans (by omega)
  · rw [Deal.rest,List.length_cons,List.length_cons]
    exact (Nat.succ_le_succ (Nat.succ_le_succ (List.length_filter_le _ _))).trans (by omega)
  · exact (List.length_filter_le _ _).trans (by omega)
  exact (List.length_filter_le _ _).trans (by omega)

#print axioms Cut.Placed.dimensions
#print axioms Within.auxiliary_band
#print axioms Within.ordinary
#print axioms Within.signed
end Gap287.G41.Slot
end
