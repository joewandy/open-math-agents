import G41Stencil
import Mathlib.Topology.Instances.Real.Lemmas

/-! Transfer the checked integer enclosures to the two delayed curves. -/
noncomputable section
namespace Gap287.G41.Price
set_option maxHeartbeats 3000000

def knot (i : ℕ) := (i : ℝ) / H
def arg (t : ℕ) := (t : ℝ) / 8000000
def ε : ℝ := 2 / (3*(H:ℝ)^2)

def signN (pos : Bool) (n : ℕ) : ℝ := if pos then n else -(n:ℝ)

structure Curves where
  U : ℝ → ℝ
  L : ℝ → ℝ

def Curves.f (C : Curves) (pos : Bool) (x : ℝ) :=
  if pos then C.U x else - C.L x

def cutoff (pos : Bool) : ℝ := if pos then 1 else 2

def BelowChord (f : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∀ a x b, l ≤ a → a ≤ x → x ≤ b → b ≤ r →
    (b-a)*f x ≤ (b-x)*f a + (x-a)*f b

structure Regular (C : Curves) : Prop where
  cont : ∀ p, Continuous (C.f p)
  low : ∀ x, 1 ≤ x → x ≤ 10 → 0 ≤ C.L x
  anti : ∀ p x y, 1 ≤ x → x ≤ y → y ≤ 10 → C.f p y ≤ C.f p x
  bend : ∀ p, BelowChord (C.f p) (cutoff p) 10

/-- The trapezoid equations, before any rounding. -/
structure Panels (C : Curves) : Prop where
  seed : ∀ i : ℕ, H ≤ i → i ≤ 2*H →
    (i:ℝ)*C.U (knot i) = 2*(H:ℝ) ∧ C.L (knot i) = 0
  delayed : ∀ i : ℕ, 2*H < i → i ≤ 10*H →
    let j := i-H
    let u := 2*((i-1:ℕ):ℝ)*C.U (knot (i-1)) + C.L (knot (j-1)) + C.L (knot j)
    let l := 2*((i-1:ℕ):ℝ)*C.L (knot (i-1)) + C.U (knot (j-1)) + C.U (knot j)
    u ≤ 2*(i:ℝ)*C.U (knot i) ∧ 2*(i:ℝ)*C.U (knot i) ≤ u + ε ∧
    l - ε ≤ 2*(i:ℝ)*C.L (knot i) ∧ 2*(i:ℝ)*C.L (knot i) ≤ l

structure Enclosed (C : Curves) (S : Sheet) (i : ℕ) : Prop where
  uu : (P:ℝ)*C.U (knot i) ≤ S.upper i
  ul : (S.uLow i : ℝ) ≤ (P:ℝ)*C.U (knot i)
  lu : (P:ℝ)*C.L (knot i) ≤ S.lHigh i
  ll : (S.lower i : ℝ) ≤ (P:ℝ)*C.L (knot i)

variable {C : Curves} {S : Sheet}

theorem guardLe : (P:ℝ)*ε ≤ (guard:ℝ) := by
  have eg : guard = 6510417 := by decide
  norm_num [ε,H,P,eg]

theorem enclosed (c : Panels C) (s : S.ok = true) {i : ℕ}
    (g : H ≤ i) (h : i ≤ 10*H) : Enclosed C S i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hp : 0 < H := by decide
    have ip : 0 < (i:ℝ) := by exact_mod_cast hp.trans_le g
    have pp : 0 < (P:ℝ) := by norm_num [P]
    have ok : S.check i = true := by
      have m : i-H ∈ List.range (9*H+1) := List.mem_range.mpr (by omega)
      simpa only [Nat.sub_add_cancel g] using (List.all_eq_true.mp s (i-H) m)
    by_cases first : i ≤ 2*H
    · obtain ⟨u,l⟩ := c.seed i g first
      simp only [Sheet.check,first,if_true,decide_eq_true_eq] at ok
      obtain ⟨a,b,d,e⟩ := ok
      have a' := Nat.cast_le (α := ℝ) |>.mpr a
      have b' := Nat.cast_le (α := ℝ) |>.mpr b
      push_cast at a' b'
      have u' := congrArg (fun x => (P:ℝ)*x) u
      refine ⟨?_,?_,?_,?_⟩
      · apply le_of_mul_le_mul_left _ ip
        linarith only [a',u']
      · apply le_of_mul_le_mul_left _ ip
        linarith only [b',u']
      · simp [l,d]
      · simp [l,e]
    · let j := i-H
      have p := ih (i-1) (by omega) (by omega) (by omega)
      have q := ih (j-1) (by omega) (by omega) (by omega)
      have r := ih j (by omega) (by omega) (by omega)
      simp only [Sheet.check,first,if_false,decide_eq_true_eq] at ok
      obtain ⟨a,b,d,e⟩ := ok
      have a' := Nat.cast_le (α := ℝ) |>.mpr a
      have b' := Nat.cast_le (α := ℝ) |>.mpr b
      have d' := Nat.cast_le (α := ℝ) |>.mpr d
      have e' := Nat.cast_le (α := ℝ) |>.mpr e
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at a' b' d' e'
      obtain ⟨ul,uu,ll,lu⟩ := c.delayed i (by omega) h
      have kp : 0 ≤ (2:ℝ)*((i-1:ℕ):ℝ) := by positivity
      constructor <;> apply le_of_mul_le_mul_left _ (show 0 < 2*(i:ℝ) by positivity)
      · linarith only [a',mul_le_mul_of_nonneg_left uu pp.le,guardLe,
          mul_le_mul_of_nonneg_left p.uu kp,q.lu,r.lu]
      · linarith only [b',mul_le_mul_of_nonneg_left ul pp.le,
          mul_le_mul_of_nonneg_left p.ul kp,q.ll,r.ll]
      · linarith only [d',mul_le_mul_of_nonneg_left lu pp.le,
          mul_le_mul_of_nonneg_left p.lu kp,q.uu,r.uu]
      · linarith only [e',mul_le_mul_of_nonneg_left ll pp.le,guardLe,
          mul_le_mul_of_nonneg_left p.ll kp,q.ul,r.ul]

theorem quote (c : Panels C) (s : S.ok = true) (p : Bool) {i : ℕ}
    (g : H ≤ i) (h : i ≤ 10*H) :
    (P:ℝ)*C.f p (knot i) ≤ signN p ((if p then S.upper else S.lower) i) := by
  have e := enclosed c s g h
  cases p
  · simpa [Curves.f,signN] using e.ll
  · exact e.uu

theorem quoteAt (reg : Regular C) (c : Panels C) (s : S.ok = true) (p : Bool) {x : ℕ}
    (g : 8000000 ≤ x) (h : x < 80000000) (safe : p = false → 16000000 ≤ x) :
    (D:ℝ)*P*C.f p (arg x) ≤ signN p (S.atPoint p x) := by
  let i := x / D
  let r := x % D
  let f := if p then S.upper else S.lower
  have im : D*i+r = x := Nat.div_add_mod x D
  have rm : r < D := Nat.mod_lt _ (by decide)
  have hd : D = 25000 := rfl
  have hh : H = 320 := rfl
  have im' : 25000*i+r = x := im
  have il : H ≤ i := by omega
  have iu : i+1 ≤ 10*H := by omega
  have left : cutoff p ≤ knot i := by
    cases p
    · have hx := safe rfl
      have l : (640:ℝ) ≤ i := by exact_mod_cast (show 640 ≤ i by omega)
      norm_num [cutoff,knot,H]
      linarith
    · have l : (320:ℝ) ≤ i := by exact_mod_cast (show 320 ≤ i by omega)
      norm_num [cutoff,knot,H]
      linarith
  have right : knot (i+1) ≤ 10 := by
    have u : (i:ℝ)+1 ≤ 3200 := by exact_mod_cast (show i+1 ≤ 3200 by omega)
    norm_num [knot,H]
    linarith
  have ir : (D:ℝ)*i+r = x := by exact_mod_cast im
  have rr : (r:ℝ) ≤ D := by exact_mod_cast rm.le
  have rp : (0:ℝ) ≤ r := by positivity
  have h₁ : knot (i+1) - knot i = (D:ℝ)/8000000 := by
    norm_num [knot,D,H]
    ring
  have h₂ : knot (i+1) - arg x = ((D:ℝ)-r)/8000000 := by
    norm_num [knot,D,H,arg] at ir ⊢
    linarith
  have h₃ : arg x - knot i = (r:ℝ)/8000000 := by
    norm_num [knot,D,H,arg] at ir ⊢
    linarith
  have mid := reg.bend p _ (arg x) _ left (by linarith) (by linarith) right
  rw [h₁,h₂,h₃] at mid
  have q₁ := quote c s p il (by omega)
  have q₂ := quote c s p (show H ≤ i+1 by omega) iu
  have ip : 0 < (P:ℝ) := by norm_num [P]
  have eq : signN p (S.atPoint p x) =
      ((D:ℝ)-r)*signN p (f i) + (r:ℝ)*signN p (f (i+1)) := by
    change signN p ((D-r)*f i + r*f (i+1)) = _
    cases p <;> simp only [signN,Bool.false_eq_true,if_false,if_true,
      Nat.cast_add,Nat.cast_mul,Nat.cast_sub rm.le]
    ring
  rw [eq]
  dsimp only [f]
  linarith only [mul_le_mul_of_nonneg_left mid ip.le,
    mul_le_mul_of_nonneg_left q₁ (sub_nonneg.mpr rr),mul_le_mul_of_nonneg_left q₂ rp]

#print axioms guardLe
#print axioms enclosed
#print axioms quote
#print axioms quoteAt
end Gap287.G41.Price
