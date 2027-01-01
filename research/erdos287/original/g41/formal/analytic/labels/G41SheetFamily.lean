import G41SheetModulus
import G41HBReady
import G41SheetRanks
import G41HBBlendLink

noncomputable section G41DetectFamily

/-! Recover the actual atom on every active label, with the strong
divisor bound. Only the final identity with the unscaled test needs
the fixed congruence for the product of the two summation variables. -/
namespace Gap287.G41.Slot.Deal
open Finset Real Roster HB HB.Dilated
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {m l : ℕ} {D : Deal m l} {A : Finset (Record m l)} {q d : Roots.Assignment → ℕ}
  {w : Pos m l → ℕ → ℂ} {c : Roots.Assignment → ℂ} {a : Main.Data}
  {i j : ℕ} {b : Roots.Assignment → ℕ} {v : ℕ} {x : ℝ}
  {u : Coord m l} {y : Section m l} {r : RowAt m l}

local notation "Z" => D.table A q d w c a i j b
local notation "J" => D.fill q d (Prod.fst r) y

theorem table_main (D : Deal m l) (A : Finset (Record m l)) (q d : Roots.Assignment → ℕ)
    (w : Pos m l → ℕ → ℂ) (c : Roots.Assignment → ℂ) (a : Main.Data)
    (i j : ℕ) (b : Roots.Assignment → ℕ) (u : Coord m l) (y : Section m l) :
    (D.table A q d w c a i j b).main u y = coreSize (D.fill q d u y) :=
  D.main_eq A q d w c _ _ _ u y

theorem table_whole (hy : y ∈ (Z).inside r) :
    (Z).common r * (Z).rest y = whole J := by
  rw [Roster.Data.product hy,whole_partner,auxiliary,fill_q,fill_d]
  rw [table_main,mul_comm]
  rfl

theorem table_aux (hy : y ∈ (Z).inside r) (g : Stage a v i j x A q d b) :
    (Z).auxMod y.2.2.2 = Smooth.auxMod y.2.2.2 :=
  g.split _ (Roster.Data.slots hy).2.2.2

variable (g : Stage a v i j x A q d b)
include g in
theorem on_table (hr : r ∈ (Z).outside) (hy : y ∈ (Z).inside r) :
    Qualified a i j x b y.2.2.2 J :=
  qualify g (D:=D) (u:=r.1) (y:=y) (Roster.Data.row hr) (mem_filter.mp hy).1
    (by rw [← table_whole hy];exact Roster.Data.sq hy)

variable (D w c)
include g in
theorem sound : (Z).Sound := by
  constructor
  · intro r hr y hy
    rw [table_whole hy]
    exact (on_table g hr hy).unit
  · intro r hr y hy
    rw [table_main]
    exact (on_table g hr hy).signed
  intro r hr y hy
  rw [table_aux hy g]
  exact (on_table g hr hy).aux

include g in
theorem charges (h : Marked.Height a.b.k (log x)) :
    ∀ r ∈ (Z).outside, ∀ y ∈ (Z).inside r,
      (((Z).common r * (Z).rest y).divisors.card:ℝ) ≤ exp ((log x)^(0.031:ℝ)) := by
  intro r hr y hy
  rw [table_whole hy]
  exact (lt_of_not_ge (on_table g hr hy).price).le.trans
    (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le h.vp (by norm_num)))

include g in
theorem selected (s : (Z).Sound) :
    Shifts.Selected a.b i (log x) ((Z).family s) := by
  intro r hr y hy
  rw [Roster.Data.value_eq s hr hy,table_whole hy,(Roster.Data.parts s hr hy).2.2]
  exact (on_table g hr hy).mod

include g in
theorem cop (s : (Z).Sound) :
    ∀ r ∈ (Z).outside, ∀ y ∈ (Z).inside r,
      (((Z).family s).atom r y).q.Coprime (Setup.F a.b i) := by
  intro r hr y hy
  rw [Roster.Data.value_eq s hr hy,table_whole hy]
  exact (on_table g hr hy).f

include g in
theorem scaled (s : (Z).Sound) {M N : ℕ}
    (fixed : M*N ≡ a.b.T i a.b.r [MOD Setup.F a.b i]) :
    ∀ r ∈ (Z).outside, ∀ y ∈ (Z).inside r,
      (Double.unitTest (((Z).family s).atom r y) (a.b.c i*M*N):ℂ) =
        (test a i j b (y.2.2.2,D.fill q d r.1 y) (M*N):ℂ) := by
  intro r hr y hy
  have k := on_table g hr hy
  have f := k.den
  have sf := k.mod.sq
  rw [k.eq] at f sf
  have aq := (Roster.Data.value_eq s hr hy).trans ((table_whole hy).trans k.eq)
  exact congrArg (fun n : ℝ => (n:ℂ)) (entry_eq _ aq (Roster.Data.parts s hr hy).2.2
    (Nat.coprime_of_squarefree_mul sf) f fixed).symm

end Gap287.G41.Slot.Deal
end G41DetectFamily
