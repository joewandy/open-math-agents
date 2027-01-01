import G41ClassicalEntry
import G41ClassicalAllowance

/-! Quantitative margins for the first smoothing and first Poisson sum.
All lengths are actual positive numbers. The logarithm of x is w. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset
open scoped Classical
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

abbrev margin (w : ℝ) := w / 10^8
abbrev tiny (w : ℝ) := w / 10^11

structure Room (w : ℝ) : Prop where
  pos : 1 ≤ w
  large : 10^60 ≤ log w

structure Frame (w m : ℝ) (D : ℕ) : Prop extends Room w where
  long : 0.465*w ≤ m
  top : m ≤ w
  dp : 0 < D
  low : exp (w-m-margin w) ≤ D
  high : (D:ℝ) ≤ exp (w-m+margin w)

structure Strip (w m : ℝ) (D : ℕ) (V : Finset ℕ) (ω : ℕ → ℂ) : Prop
    extends Frame w m D where
  sub : V ⊆ Icc D (4*D)
  bounded : ∀ n ∈ V, ‖ω n‖ ≤ loss w

variable {w m a b : ℝ} {D : ℕ} {V : Finset ℕ} {ω : ℕ → ℂ}

theorem exp_upper (x : ℝ) : Upper (exp x) x := ⟨(exp_pos _).le,le_rfl⟩

theorem cast_upper {n : ℕ} (h : 0 < n) : Upper (n:ℝ) (log (n:ℝ)) :=
  ⟨Nat.cast_nonneg _,le_of_eq (exp_log (Nat.cast_pos.mpr h)).symm⟩

theorem Room.huge (z : Room w) : 10^60 ≤ w :=
  z.large.trans (log_le_self (zero_le_one.trans z.pos))

theorem Room.small (z : Room w) : 10^12 + 1000*w ≤ exp (tiny w) := by
  have w₀ := zero_lt_one.trans_le z.pos
  have t : 0 < tiny w := by unfold tiny; positivity
  have l := Real.add_one_le_exp (tiny w / 2)
  have f : (tiny w / 2)^2 ≤ exp (tiny w) := by
    rw [← show exp (tiny w/2)^2 = exp (tiny w) from by
      rw [← Real.exp_nat_mul]; push_cast; ring]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [l]) 2
  unfold tiny at f ⊢
  nlinarith only [z.huge,f,mul_le_mul_of_nonneg_right z.huge w₀.le]

theorem Room.const (z : Room w) (ha : 0 ≤ a) (hb : a ≤ 10^12 + 1000*w) :
    Upper a (margin w) := by
  apply Upper.widen (x := tiny w) ⟨ha,hb.trans z.small⟩
  unfold tiny margin
  linarith only [z.pos]

theorem Room.two (z : Room w) : 2 ≤ exp (margin w) :=
  (z.const (by norm_num) (by linarith only [z.pos])).le

theorem Room.sublinear (z : Room w) (hb : b ≤ 0.1) : w^b ≤ tiny w := by
  have wp := zero_lt_one.trans_le z.pos
  rw [← log_le_log_iff (rpow_pos_of_pos wp _) (by unfold tiny; positivity),
    Real.log_rpow wp,tiny,log_div wp.ne' (by positivity),Real.log_pow]
  have g := mul_le_mul_of_nonneg_right hb
    ((by norm_num : (0:ℝ) ≤ 10^60).trans z.large)
  push_cast
  linarith only [g,z.large,log_le_self (by norm_num : (0:ℝ) ≤ 10)]

/-- Divisors use the same global height as the completed square. The
particular interior point below is only a witness for that uniform lemma. -/
theorem Room.divisor (z : Room w) (n : ℕ) (hn : (n:ℝ) ≤ exp (3*w)) :
    (n.divisors.card:ℝ) ≤ allowance w := by
  have g : Domain w 0 (0.15*w) (0.35*w) (0.465*w) := by
    refine ⟨z.pos,z.large,le_rfl,?_,?_,?_,le_rfl,?_,?_,?_⟩
    all_goals linarith only [z.pos]
  exact g.divisor n hn

theorem Strip.size (z : Strip w m D V ω) :
    Upper (V.card:ℝ) (w-m+2*margin w) := by
  have c : V.card ≤ 4*D := by
    apply (card_le_card z.sub).trans
    rw [Nat.card_Icc]
    have := z.dp
    omega
  have b : Upper (D:ℝ) (w-m+margin w) := ⟨Nat.cast_nonneg _,z.high⟩
  have r : Upper 4 (margin w) :=
    z.toRoom.const (by norm_num) (by linarith only [z.pos])
  refine ⟨Nat.cast_nonneg _,(show (V.card:ℝ) ≤ 4*D by exact_mod_cast c).trans ?_⟩
  exact ((r.mul b).widen (by linarith)).le

variable {ι : Type} {P : Block ι}

def Block.axis (P : Block ι) := log P.d + log P.r + log P.C
def Block.band (P : Block ι) (w m : ℝ) := exp (P.axis-m+50*margin w)
def width (w m : ℝ) := exp (m-20*margin w)

theorem Block.Valid.axis_top (u : P.Valid w) : P.axis ≤ 0.59952*w := by
  unfold Block.axis
  linarith only [u.qhi,u.upper]

theorem Block.Valid.axis_eq (u : P.Valid w) :
    exp P.axis = (P.d:ℝ)*P.r*P.C := by
  rw [Block.axis,exp_add,exp_add,exp_log (Nat.cast_pos.mpr u.dp),
    exp_log (Nat.cast_pos.mpr u.rp),exp_log (Nat.cast_pos.mpr u.cp)]

theorem Block.Valid.axis_lower (u : P.Valid w) {q i c : ℕ}
    (hq : P.d ≤ q) (hi : P.r ≤ i) (hc : P.C ≤ c) :
    exp P.axis ≤ ((q*(i*c):ℕ):ℝ) := by
  rw [u.axis_eq,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  gcongr

theorem Block.Valid.axis_upper (u : P.Valid w) (z : Room w) {q i c : ℕ}
    (hq : q < 2*P.d) (hi : i < 2*P.r) (hc : c < 2*P.C) :
    Upper ((q*(i*c):ℕ):ℝ) (P.axis+margin w) := by
  have b : Upper 8 (margin w) := z.const (by norm_num) (by linarith only [z.pos])
  have g : q*(i*c) ≤ P.d*P.r*P.C*8 := by
    apply (Nat.mul_le_mul hq.le (Nat.mul_le_mul hi.le hc.le)).trans
    exact le_of_eq (by ring)
  refine ⟨Nat.cast_nonneg _,le_trans ?_ ((exp_upper P.axis).mul b).le⟩
  rw [u.axis_eq]
  exact_mod_cast g

#print axioms Room.small
#print axioms Room.sublinear
#print axioms Room.divisor
#print axioms Block.Valid.axis_upper
end Gap287.G41.Smooth
end
