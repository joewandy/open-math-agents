import G41Digits
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Integer numerators for two directed curves. H is the number of panels
per unit of the sieve argument, D is one such panel in level ticks. -/
namespace Gap287.G41.Price
set_option maxHeartbeats 2200000

def H : ℕ := 320
def P : ℕ := 1000000000000
def W : ℕ := 10000000000
def D : ℕ := 25000
def B : ℕ := 2^192

structure Sheet where
  upper : ℕ → ℕ
  uLow : ℕ → ℕ
  lHigh : ℕ → ℕ
  lower : ℕ → ℕ

def guard : ℕ := (2*P + 3*H*H - 1) / (3*H*H)

def Sheet.check (S : Sheet) (i : ℕ) : Bool :=
  let j := i-H
  if i ≤ 2*H then
    decide (2*P*H ≤ i*S.upper i ∧ i*S.uLow i ≤ 2*P*H ∧ S.lHigh i = 0 ∧ S.lower i = 0)
  else decide (2*(i-1)*S.upper (i-1) + S.lHigh (j-1) + S.lHigh j + guard ≤ 2*i*S.upper i ∧
    2*i*S.uLow i ≤ 2*(i-1)*S.uLow (i-1) + S.lower (j-1) + S.lower j ∧
    2*(i-1)*S.lHigh (i-1) + S.upper (j-1) + S.upper j ≤ 2*i*S.lHigh i ∧
    2*i*S.lower i + guard ≤ 2*(i-1)*S.lower (i-1) + S.uLow (j-1) + S.uLow j)

def Sheet.ok (S : Sheet) : Bool :=
  (List.range (9*H+1)).all (fun i => S.check (i+H))

def Sheet.atPoint (S : Sheet) (pos : Bool) (x : ℕ) : ℕ :=
  let i := x / D
  let r := x % D
  let f := if pos then S.upper else S.lower
  (D-r)*f i + r*f (i+1)

/-- The negative term is set to zero whenever a box reaches below 2.
Otherwise, a single chord covers the entire range of the sum on the box. -/
def Sheet.chord (S : Sheet) (pos : Bool) (x w : ℕ) : ℕ :=
  if pos || decide (16000000 ≤ x) then S.atPoint pos x + S.atPoint pos (x+w) else 0

/-- Atanh series at 1/(2i+1) for log(1+1/i). Both scales use the same
mass denominator so the signed sum can be evaluated with integers. -/
def mass (pos : Bool) (i : ℕ) : ℕ :=
  let x := 2*i+1
  let a := W*(6*x*x+2)
  let b := 3*x^3
  let c := 5*x^3*(x*x-1)
  if pos then (a+b-1)/b + (2*W+c-1)/c else a/b

def boxMass (pos : Bool) (x : List ℕ) : ℕ := (x.map (mass pos)).prod

def boxCost (S : Sheet) (pos : Bool) (tick v : ℕ) (x : List ℕ) : ℕ :=
  boxMass pos x * S.chord pos (v - tick*(x.sum + x.length)) (tick*x.length)

/-- In label order. Offset 0 denotes the lowest twentieth. -/
def pieces : List ℕ → List (List ℕ)
  | [] => [[]]
  | b::xs => (List.range 20).flatMap fun j => (pieces xs).map (fun y => (20*b+j)::y)

def power (xs y : List ℕ) : ℕ := y.sum - 20*xs.sum

theorem pieceBounds {xs y : List ℕ} (h : y ∈ pieces xs) :
    y.length = xs.length ∧ 20*xs.sum ≤ y.sum ∧ y.sum ≤ 20*xs.sum + 19*xs.length := by
  induction xs generalizing y with
  | nil =>
    simp only [pieces,List.mem_singleton] at h
    subst y
    simp
  | cons b xs ih =>
    obtain ⟨j,hj,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨len,lo,hi⟩ := ih hz
    have bound := List.mem_range.mp hj
    simp only [List.length_cons,List.sum_cons]
    omega

def poly (base : ℕ) (pos : Bool) (b : ℕ) : ℕ :=
  weigh (List.range 20) (fun j => mass pos (20*b+j) * base^j)

def packed (base : ℕ) (pos : Bool) (xs : List ℕ) : ℕ :=
  (xs.map (poly base pos)).prod

def fixed (S : Sheet) (pos : Bool) (v : ℕ) (xs : List ℕ) : ℕ :=
  let k := xs.length
  let t := packed B pos xs
  weigh (List.range (19*k+1)) fun j =>
    (t / B^j % B) * S.chord pos (v-100000*(20*xs.sum+j+k)) (100000*k)

variable {α β : Type}

theorem weighFlat (s : List α) (g : α → List β) (w : β → ℕ) :
    weigh (s.flatMap g) w = weigh s (fun i => weigh (g i) w) := by
  induction s with
  | nil => simp [weigh]
  | cons x s ih =>
    simp only [weigh,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

theorem expand (base : ℕ) (pos : Bool) (xs : List ℕ) :
    packed base pos xs =
      weigh (pieces xs) (fun y => boxMass pos y * base^power xs y) := by
  induction xs with
  | nil => simp [packed,weigh,pieces,power,boxMass]
  | cons b xs ih =>
    change poly base pos b * packed base pos xs = _
    rw [pieces,weighFlat,ih,poly,← weighMul]
    apply weighCongr
    intro j _
    rw [mul_comm,← weighMul]
    simp only [weigh,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    have p : power (b::xs) ((20*b+j)::y) = j + power xs y := by
      have := (pieceBounds hy).2.1
      unfold power
      simp only [List.sum_cons]
      omega
    rw [p,pow_add]
    simp only [boxMass,List.map_cons,List.prod_cons]
    ring

theorem massSum (pos : Bool) (xs : List ℕ) :
    packed 1 pos xs = weigh (pieces xs) (boxMass pos) := by
  simp only [expand,one_pow,mul_one]

/-- The kernel computation equals a sum over *all* labelled refined boxes. -/
theorem fixedSound (S : Sheet) (pos : Bool) (v : ℕ) (xs : List ℕ)
    (size : packed 1 pos xs < B) :
    fixed S pos v xs = weigh (pieces xs) (boxCost S pos 100000 v) := by
  rw [massSum] at size
  have covers (y) (h : y ∈ pieces xs) : power xs y < 19*xs.length + 1 := by
    have := (pieceBounds h).2
    unfold power
    omega
  unfold fixed
  simp only [expand]
  rw [histogram _ _ _ size _ covers]
  apply weighCongr
  intro y hy
  obtain ⟨len,lo,_⟩ := pieceBounds hy
  unfold boxCost power
  rw [len,Nat.add_sub_of_le lo]

#print axioms pieceBounds
#print axioms weighFlat
#print axioms expand
#print axioms massSum
#print axioms fixedSound
end Gap287.G41.Price
