import G41DoubleCountLabels
import G41DoubleCountAux
import G41ClassicalTrim
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-! Ranks of genuine projected position lists. The short word uses a
single product coordinate. Each other coordinate remains distinct,
including repeated values at different marks. -/
noncomputable section
namespace Gap287.G41.Slot.Deal
open Finset Double Real Setup
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {m l k : ℕ} {V : ℝ}

namespace BlockRank

abbrev Vec (m l : ℕ) := Pos m l → ℕ
abbrev Triple (m l : ℕ) := Vec m l × Vec m l × Vec m l
abbrev Place (m l : ℕ) := Option (Pos m l ⊕ Pos m l ⊕ Pos m l)

def serial (x : Triple m l) (d : ℕ) : Place m l → ℕ
  | none => d
  | some (.inl i) => x.1 i
  | some (.inr (.inl i)) => x.2.1 i
  | some (.inr (.inr i)) => x.2.2 i

theorem small (hm : m ≤ 5) (hl : l ≤ 10^12) :
    (univ : Finset (Place m l)).card ≤ 10^18+3 := by
  simp only [card_univ,Place,Fintype.card_option,Fintype.card_sum,pos_card]
  omega

theorem recorded {x y : Triple m l} {d e : ℕ}
    (same : ∀ i ∈ univ, serial x d i = serial y e i) :
    x = y ∧ d = e := by
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_),same none (mem_univ _)⟩
  · exact funext fun i => same (some (.inl i)) (mem_univ _)
  · exact funext fun i => same (some (.inr (.inl i))) (mem_univ _)
  exact funext fun i => same (some (.inr (.inr i))) (mem_univ _)

def neutral : Vec m l := fun _ => 1

def Fits (x : Triple m l) (n : ℕ) :=
  (∀ i, x.1 i ∣ n) ∧ (∀ i, x.2.1 i ∣ n) ∧ (∀ i, x.2.2 i ∣ n)

theorem readDvd {x : Triple m l} {n d : ℕ} (f : Fits x n) (h : d ∣ n)
    (i : Place m l) : serial x d i ∣ n := by
  rcases i with _ | (i | (i | i))
  · exact h
  · exact f.1 _
  · exact f.2.1 _
  exact f.2.2 _

def Limit (V : ℝ) (n : ℕ) :=
  0 < n ∧ (n.divisors.card:ℝ) ≤ exp (V^(0.031:ℝ))

theorem Limit.ofDvd {n d : ℕ} (e : Limit V n) (hd : d ∣ n) : Limit V d :=
  ⟨Nat.pos_of_dvd_of_pos hd e.1,
    (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd e.1.ne' hd))).trans e.2⟩

theorem coordDvd {x : Vec m l} {xs : List (Pos m l)}
    {i : Pos m l} (hi : i ∈ xs) : x i ∣ value x xs := by
  induction xs with
  | nil => simp at hi
  | cons j ys ih =>
    rw [value_cons]
    rcases List.mem_cons.mp hi with rfl | e
    · exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right (ih e) _

theorem position {x : Vec m l} {xs : List (Pos m l)}
    {A : Finset (Roots.Assignment × Vec m l)}
    (hx : x ∈ project A xs) (i : Pos m l) : x i ∣ value x xs := by
  by_cases hi : i ∈ xs
  · exact coordDvd hi
  have e : x i = 1 := (congrFun (trim_fixed hx) i).symm.trans (trim_out _ hi)
  rw [e]
  exact one_dvd _

variable {X : Type*} {T : Finset X} {f : X → ℕ}

theorem counted (h : Marked.Height k V) (hm : m ≤ 5) (hl : l ≤ 10^12)
    (p : X → Triple m l) (d : X → ℕ) (tag : X → ℕ → ℕ)
    (fin : ∀ x ∈ T, Limit V (f x))
    (dvd : ∀ x ∈ T, Fits (p x) (f x) ∧ d x ∣ f x)
    (cap : ∀ x ∈ T, ∀ u, tag x u ≤ k)
    (uniq : ∀ x ∈ T, ∀ y ∈ T, f x = f y → p x = p y → d x = d y →
      (∀ u ∈ (f x).primeFactors, tag x u = tag y u) → x = y) :
    Multiplicity T f (LabelCount.m V) := by
  let c : LabelCount.Code T f (univ : Finset (Place m l)) k :=
    { slot := fun x => serial (p x) (d x)
      root := tag
      pos := fun x hx => (fin _ hx).1
      divides := fun x hx i _ => readDvd (dvd _ hx).1 (dvd _ hx).2 i
      range := fun x hx u _ => cap x hx u
      unique := fun x hx y hy e same =>
        uniq x hx y hy e (recorded same).1 (recorded same).2 }
  exact c.boundOfTau h (small hm hl) (fun _ hx => (fin _ hx).2)

theorem plain (h : Marked.Height k V) (hm : m ≤ 5) (hl : l ≤ 10^12)
    (p : X → Triple m l) (fin : ∀ x ∈ T, Limit V (f x))
    (dvd : ∀ x ∈ T, Fits (p x) (f x)) (uniq : Function.Injective p) :
    Multiplicity T f (LabelCount.m V) :=
  counted h hm hl p (fun _ => 1) (fun _ _ => 0) fin
    (fun _ hx => ⟨dvd _ hx,one_dvd _⟩) (fun _ _ _ => Nat.zero_le _)
    (fun _ _ _ _ _ same _ _ => uniq same)

#print axioms counted
#print axioms plain
end BlockRank

open BlockRank
variable {a : Main.Data} {r i j : ℕ}

theorem projectMultiplicity (A : Finset (Roots.Assignment × Vec m l))
    (xs : List (Pos m l)) (h : Marked.Height k V) (hm : m ≤ 5) (hl : l ≤ 10^12)
    (pos : ∀ p ∈ project A xs, 0 < value p xs)
    (tau : ∀ p ∈ project A xs, ((value p xs).divisors.card:ℝ) ≤ exp (V^(0.031:ℝ))) :
    Multiplicity (project A xs) (fun p => value p xs) (LabelCount.m V) := by
  refine plain h hm hl (fun p => (p,neutral,neutral))
    (fun p hp => ⟨pos p hp,tau p hp⟩) ?_ ?_
  · exact fun _ hx => ⟨position hx,fun _ => one_dvd _,fun _ => one_dvd _⟩
  exact fun _ _ eq => congrArg Prod.fst eq

theorem assignmentMultiplicity (S : Finset Roots.Assignment) (h : Marked.Height a.b.k V)
    (valid : ∀ E ∈ S, Roots.Valid a r i j E)
    (tau : ∀ E ∈ S, ((Smooth.auxMod E).divisors.card:ℝ) ≤ exp (V^(0.031:ℝ))) :
    Multiplicity S Smooth.auxMod (LabelCount.m V) := by
  let c : LabelCount.Code S Smooth.auxMod (∅ : Finset ℕ) a.b.k :=
    { slot := fun _ _ => 1
      root := LabelCount.index
      pos := fun _ hx => Nat.pos_of_ne_zero (LabelCount.free (valid _ hx)).ne_zero
      divides := fun _ _ _ _ => one_dvd _
      range := fun _ hx p _ => LabelCount.index_le (valid _ hx) p
      unique := by
        intro x hx y hy e _ agree
        have supp := congrArg Nat.primeFactors e
        ext ⟨p,t⟩
        rw [LabelCount.recorded (valid _ hx),LabelCount.recorded (valid _ hy),← supp]
        exact and_congr_right fun hp => by rw [agree _ hp] }
  exact c.boundOfTau h (by simp) tau

theorem auxMultiplicity (A : Finset (Roots.Assignment × Vec m l))
    (h : Marked.Height a.b.k V) (valid : ∀ E ∈ A.image Prod.fst, Roots.Valid a r i j E)
    (tau : ∀ E ∈ A.image Prod.fst,
      ((Smooth.auxMod E).divisors.card:ℝ) ≤ exp (V^(0.031:ℝ))) :
    Multiplicity (A.image Prod.fst) Smooth.auxMod (LabelCount.m V) :=
  assignmentMultiplicity _ h valid tau

#print axioms projectMultiplicity
#print axioms assignmentMultiplicity
#print axioms auxMultiplicity
end Gap287.G41.Slot.Deal
end
