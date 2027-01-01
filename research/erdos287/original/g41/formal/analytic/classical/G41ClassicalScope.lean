import G41ClassicalEnvelope
import G41ClassicalFrame

/-! The overlap interval supplies the required logarithmic lower
bound even after dropping the fixed modulus and rounding every slot. -/
noncomputable section
namespace Gap287.G41.Slot
open Real Finset Rosser Large
open scoped Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {m l i j v f : ℕ} {a : Main.Data} {x w b z ρ : ℝ} {early u adapt neg : Bool}
  {s : List ℕ} {p q : Pos m l → ℕ} {A : Roots.Assignment}

def auxiliary (p : Pos m l → ℕ) := p .shared * p .extra

structure Scope (w : ℝ) (q : Pos m l → ℕ) : Prop where
  wp : 0 < w
  pos : ∀ i, 0 < q i
  aux : log (auxiliary q) ≤ 0.025*w
  short : log (q .short) ≤ 0.000004*w
  total : 0.49999999995*w ≤ log (whole q)

structure Shifted (w ρ : ℝ) (q : Pos m l → ℕ) : Prop extends Scope w q where
  shared : log (q .shared) ≤ (0.025-ρ)*w
  extra : log (q .extra) ≤ (ρ+0.000000002)*w

theorem within_aux (h : Within q p) :
    auxiliary q ≤ auxiliary p := Nat.mul_le_mul (h _).le (h _).le

theorem aux_positive (h : ∀ i, 0 < q i) : 0 < auxiliary q :=
  Nat.mul_pos (h _) (h _)

theorem aux_log (h : ∀ i, 0 < q i) :
    log (auxiliary q) = log (q .shared) + log (q .extra) := by
  rw [auxiliary,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr (h _).ne')
    (Nat.cast_ne_zero.mpr (h _).ne')]

theorem fixed_below (room : Smooth.Room (log x)) (fp : 0 < f)
    (small : log f ≤ log x / 10^11) : f ≤ edge x := by
  apply Nat.le_floor
  rw [← log_le_iff_le_exp (Nat.cast_pos.mpr fp)]
  have z := room.sublinear (by norm_num : (0.1:ℝ) ≤ 0.1)
  unfold Smooth.tiny at z
  linarith only [small,z,room.pos]

theorem all_size (hm : m ≤ 5) (hl : l ≤ 10^12) : (all m l).length ≤ 10^18+3 := by
  simp only [all,List.length_append,List.length_cons,List.length_nil,slots_length]
  omega

theorem from_edge (room : Smooth.Room (log x)) (fp : 0 < f)
    (small : log f ≤ log x / 10^11) (hm : m ≤ 5) (hl : l ≤ 10^12)
    (h : Within q p) (high : edge x < f * whole p) :
    0.49999999995*log x ≤ log (whole q) := by
  have a : exp (log x/2 - (log x)^(0.1:ℝ)) < ((f*whole p:ℕ):ℝ) :=
    (Nat.floor_lt (exp_pos _).le).mp high
  have pp : (0:ℝ) < whole p := Nat.cast_pos.mpr (value_pos h.upper (all m l))
  rw [Nat.cast_mul,← lt_log_iff_exp_lt (mul_pos (Nat.cast_pos.mpr fp) pp),
    log_mul (Nat.cast_ne_zero.mpr fp.ne') pp.ne'] at a
  have ul : ((all m l).length:ℝ) ≤ 10^18+3 := by exact_mod_cast all_size hm hl
  have lim : log (whole p) ≤ log (whole q) + ((all m l).length:ℝ)/10^23 := by
    change log (value p _) ≤ log (value q _) + _
    rw [value_log h.lower,value_log h.upper]
    exact h.mass_upper _
  have sub := room.sublinear (by norm_num : (0.1:ℝ) ≤ 0.1)
  unfold Smooth.tiny at sub
  linarith only [room.huge,a,lim,ul,sub,small]

theorem scope (room : Smooth.Room (log x)) (fp : 0 < f)
    (small : log f ≤ log x / 10^11) (hm : m ≤ 5) (hl : l ≤ 10^12)
    (h : Within q p) (high : edge x < f * whole p)
    (aux : Aux (auxiliary p) (log x)) (sh : (p .short:ℝ) ≤ exp (0.000004*log x)) :
    Scope (log x) q := by
  refine ⟨zero_lt_one.trans_le room.pos,h.lower,?_,?_,from_edge room fp small hm hl h high⟩
  · exact (log_le_log (Nat.cast_pos.mpr (aux_positive h.lower))
      (Nat.cast_le.mpr (within_aux h))).trans aux.total
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr (h.lower _))).mpr
    ((Nat.cast_le.mpr (h _).le).trans sh)

theorem actual_scope (room : Smooth.Room (log x)) (fp : 0 < f)
    (small : log f ≤ log x / 10^11) (hm : m ≤ 5) (hl : l ≤ 10^12)
    (vp : 0 < a.v) (vw : a.v ≤ log x)
    (ok : Roots.Valid a v i j A) (aux : auxiliary p = Smooth.auxMod A)
    (sh : p .short = s.prod) (hs : s ∈ rules (Partner.S a v) early (shortLevel a.v))
    (h : Within q p) (g : Holds (gate m l f x a.v b u neg) p) :
    Scope (log x) q := by
  obtain ⟨_,_,_,_,lo,_⟩ := (gate_spec p h.upper fp vp).mp g
  apply scope room fp small hm hl h lo
  · rw [aux]
    exact of_root ok vw
  rw [sh]
  exact (Word.shortSize vp hs).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left vw
    (by norm_num)))

theorem Scope.shift (s : Scope w q) (h : Within q p) {Q : ℕ} (aux : Aux Q w)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 0.02499)
    (fr : p .shared = front Q (cap w ρ)) (bk : p .extra = back Q (cap w ρ)) :
    Shifted w ρ q := by
  obtain ⟨left,right,_⟩ := aux.split s.wp lo hi
  rw [← fr] at left
  rw [← bk] at right
  exact ⟨s,(log_le_log (Nat.cast_pos.mpr (s.pos _)) (Nat.cast_le.mpr (h _).le)).trans left,
    (log_le_log (Nat.cast_pos.mpr (s.pos _)) (Nat.cast_le.mpr (h _).le)).trans right⟩

#print axioms fixed_below
#print axioms from_edge
#print axioms actual_scope
#print axioms Scope.shift
end Gap287.G41.Slot
end
