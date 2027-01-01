import G41HBPacked
import G41HBSmooth

/-! Arithmetic input still needed for the actual two tests. The smooth
factor needs the Type I packed bound. The other direct boxes and every
reversed box need the indicated signed expansion into Type II pieces. -/
noncomputable section
namespace Gap287.G41.HB.Dilated
open Finset Real Setup Short Receipt Windows
open scoped Classical
set_option maxHeartbeats 3100000

def primeInput (w : Main.Data) (i j : ℕ) : Prop :=
  ∀ r ∈ Cells.signedRows, ∀ y ∈ Price.pieces r.bins, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    let z := Setup.x w.b w.M i t
    let G := Center.directKernel w 1 i j (supportSet w i j) (coefficient w i j) r y z
    Gap287.G41.Smooth.Packed z (256*Thin.Y z) G ∧
      Packed z (target w i) G (w.b.c i) 0.06499 0.33334

def reverseInput (w : Main.Data) (i j : ℕ) : Prop :=
  ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    let z := Setup.x w.b w.M i t
    Packed z (target w i)
      (Center.listKernel w 1 i j (supportSet w i j) (coefficient w i j) z)
      (w.b.c i) 0.0588 0.221

def required (M : ℕ) : Prop :=
  let w := PairReturn.sample M
  ∀ i ∈ w.test.labels, ∀ j ∈ w.test.labels, w.b.g i = w.b.g j → i ≠ j →
    primeInput w i j ∧ reverseInput w i j

variable {M : ℕ}

theorem windows (big : cut ≤ M) (r : required M) : Windows.remaining M := by
  let s := chosenSpec 1 (Or.inl rfl)
  let w := PairReturn.sample M
  intro i hi j hj hg ne
  obtain ⟨d,u⟩ := r i hi j hj hg ne
  have e := expansion s big hi hj ne
  have bp := w.b.cp i hi
  constructor
  · intro row hr y hy t ht
    have ctx := Center.context (a:=w) s big hi ht
    have htgt : IsUnit (target w i) := (ZMod.isUnit_iff_coprime _ _).mpr ctx.cop
    let _ : NeZero (Setup.F w.b i) := ⟨ctx.fp.ne'⟩
    obtain ⟨smooth,pack⟩ := d row hr y hy t ht
    exact ⟨smoothPiece big hi hj e ctx hr hy smooth,
      pack.estimate ctx.last ctx.pos bp (slope ctx.last hi) htgt _⟩
  intro t ht
  have ctx := Center.context (a:=w) s big hi ht
  have htgt : IsUnit (target w i) := (ZMod.isUnit_iff_coprime _ _).mpr ctx.cop
  let _ : NeZero (Setup.F w.b i) := ⟨ctx.fp.ne'⟩
  exact Packed.estimate (u t ht) ctx.last ctx.pos bp (slope ctx.last hi) htgt _

theorem boxes (big : cut ≤ M) (r : required M) : Boxes.required M :=
  Windows.boxes big (windows big r)

#print axioms windows
#print axioms boxes
end Gap287.G41.HB.Dilated
end
