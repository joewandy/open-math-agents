import G41DoubleBinary
import G41DoubleFourier
import G41DoubleSequence

/-! Uniform separation of Φ̂(M h/L) into bounded functions of an outer
factor, an inner factor and a smooth h-only factor. The total charge is
at most 5 + 2048 d W Λ for d binary digits and M/L ≤ Λ. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

open Erdos287
open scoped SchwartzMap FourierTransform
namespace Stages
universe u
variable {T : Type u} {S : Finset T} {f g : T → ℕ} {A W U M Λ : ℝ}
  {d : ℕ} {z : T → ℂ} {h : T → ℤ} {r : ℕ}

def Uniform (S : Finset T) (f g : T → ℕ) (z : T → ℂ) (h : T → ℤ) (W U A : ℝ) :=
  ∀ F : ℤ → ℂ, SmoothFactor W U F → Masked S f g (fun i => z i * F (h i)) A

def charge (d : ℕ) (W Λ : ℝ) := 5 + 2048*d*W*Λ

structure Domain (S : Finset T) (f g : T → ℕ) (d : ℕ) (M W U Λ : ℝ) : Prop where
  mp : 0 < M
  wp : 0 < W
  up : 40 ≤ U
  lp : 0 ≤ Λ
  large : 40*Λ ≤ U/W
  fp : ∀ i ∈ S, 0 < f i
  gp : ∀ i ∈ S, 0 < g i
  max : ∀ i ∈ S, f i*g i+1 < 2^d
  range : ∀ i ∈ S, M/((f i*g i:ℕ):ℝ) ≤ Λ

def scales (S : Finset T) (f g : T → ℕ) (M : ℝ) :=
  S.image fun i => M/((f i*g i:ℕ):ℝ)

namespace Domain
variable (p : Domain S f g d M W U Λ)
include p

theorem pos (x : ℝ) (hx : x ∈ scales S f g M) : 0 < x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact div_pos p.mp (Nat.cast_pos.mpr (Nat.mul_pos (p.fp _ hi) (p.gp _ hi)))

theorem le (x : ℝ) (hx : x ∈ scales S f g M) : x ≤ Λ := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact p.range i hi

theorem digits (x : ℝ) (hx : x ∈ scales S f g M) : ⌊M/x⌋₊+1 < 2^d := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have mp := p.mp
  have e : (0:ℝ) < ((f i*g i:ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (p.fp _ hi) (p.gp _ hi))
  rw [show M/(M/((f i*g i:ℕ):ℝ)) = ((f i*g i:ℕ):ℝ) by field_simp,
    Nat.floor_natCast]
  exact p.max i hi

theorem base (m : Uniform S f g z h W U A) (ap : 0 ≤ A) (r : ℕ) :
    ‖∑ i ∈ S, z i*transform r 0 (h i)‖ ≤ 5*A := by
  have one : UnitMask (fun _ => (1:ℂ)) := fun _ => (norm_one (α:=ℂ)).le
  have u := m (fun _ => 1)
    (smoothConst (norm_one (α:=ℂ)).le p.wp (by linarith only [p.up])) _ _ one one
  simp only [one_mul,mul_one] at u
  simp only [transform,zero_mul,← sum_mul,norm_mul]
  rw [mul_comm (5:ℝ)]
  exact mul_le_mul u (zeroCost r) (norm_nonneg _) ap

theorem scaleTest {x : ℝ} (xp : 0 < x) {i : T} (hi : i ∈ S) :
    x ≤ M/((f i*g i:ℕ):ℝ) ↔ f i*g i ≤ ⌊M/x⌋₊ := by
  rw [Nat.le_floor_iff (div_nonneg p.mp.le xp.le),
    le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos (p.fp _ hi) (p.gp _ hi))),
    le_div_iff₀ xp,mul_comm x]


theorem step (m : Uniform S f g z h W U A) (r : ℕ)
    (x : ℝ) (hx : x ∈ scales S f g M) :
    let Y := scales S f g M
    ‖∑ i ∈ S, z i*(if x ≤ M/((f i*g i:ℕ):ℝ) then
      transform r x (h i)-transform r (previous Y x) (h i) else 0)‖ ≤
      2048*W*width Y x*(d*A) := by
  intro Y
  have xp := p.pos x hx
  have mp := p.wp
  have c : 0 < 2048*W*width Y x := mul_pos (by positivity) (widthPos Y xp)
  have b : 40*x ≤ U/W := (mul_le_mul_of_nonneg_left (p.le x hx) (by norm_num)).trans p.large
  have e := incrementSmooth r (prevNonneg Y x) (prevLt Y xp) p.wp p.up b
  have a := threshold (m _ e) p.gp (p.digits x hx)
  apply le_trans _ (mul_le_mul_of_nonneg_left a c.le)
  have ck : 2048*W*width Y x = ‖((2048*W*width Y x:ℝ):ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos c]
  conv_rhs => rw [ck,← norm_mul,mul_sum]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases y : x ≤ M/((f i*g i:ℕ):ℝ)
  · rw [ite_eq_left y,ite_eq_left ((p.scaleTest xp hi).mp y)]
    have nz : ((2048*W*width Y x:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ne'
    change z i * _ = _ * (z i * (_ / ((2048*W*width Y x:ℝ):ℂ)))
    rw [mul_left_comm, mul_div_cancel₀ _ nz]
  rw [ite_eq_right y,ite_eq_right (mt (p.scaleTest xp hi).mpr y),mul_zero,mul_zero]


theorem separate (m : Uniform S f g z h W U A) (ap : 0 ≤ A) (r : ℕ) :
    ‖∑ i ∈ S, z i * transform r (M/((f i*g i:ℕ):ℝ)) (h i)‖ ≤ charge d W Λ*A := by
  let Y := scales S f g M
  let v (i : T) := M/((f i*g i:ℕ):ℝ)
  let F (i : T) (x : ℝ) := transform r x (h i)
  let B (i : T) (x : ℝ) := z i*(if x ≤ v i then F i x - F i (previous Y x) else 0)
  have e (i : T) (hi : i ∈ S) :
      z i * transform r (M/((f i*g i:ℕ):ℝ)) (h i) =
        z i * transform r 0 (h i) + ∑ x ∈ Y, B i x := by
    have vi : v i ∈ Y := mem_image_of_mem v hi
    unfold B
    rw [← mul_sum,partialSum p.pos vi (F i)]
    change z i*F i (v i) = z i*F i 0 + z i*(F i (v i)-F i 0)
    ring
  rw [sum_congr rfl e,sum_add_distrib,sum_comm (s:=S) (t:=Y)]
  apply (norm_add_le _ _).trans
  apply (add_le_add (p.base m ap r) ((norm_sum_le _ _).trans (sum_le_sum (p.step m r)))).trans
  have wp := p.wp
  calc
    _ = 5*A + (∑ x ∈ Y, width Y x)*(2048*W*(d*A)) := by
      rw [sum_mul]
      congr 1
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ 5*A + Λ*(2048*W*(d*A)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (widthSum p.pos p.lp p.le) (by positivity))
    _ = _ := by unfold charge; ring

#print axioms step
#print axioms separate
end Domain
end Stages
end Gap287.G41.Double
