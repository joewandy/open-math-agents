import G41HBBlendLengths
import G41HBActual
import G41HBReady

/-! From the actual signed requests to the two packing conditions.
The outer budget permits three full branch estimates. -/
noncomputable section
namespace Gap287.G41.HB.Blend
open Finset Real Rosser Receipt
open scoped Classical
set_option maxHeartbeats 3400000

variable {k i j M : ℕ} {x t : ℝ} {a : Main.Data} {ι : Type}
variable {v : ℝ}

theorem absorb_three (h : Marked.Height k v) : 3*budget v ≤ exp (v^(0.036:ℝ)) := by
  have vp := zero_lt_one.trans_le h.vp
  have u := productRoom h 0.034
  rw [show (0.002:ℝ)+0.034=0.036 by norm_num] at u
  have e : 0 < groups v := pow_pos (by positivity) _
  have p : 0 < gateCost v := pow_pos (gate_pos h) _
  have c : 0 < budget v := mul_pos e (box_pos h)
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_mul (by norm_num) c.ne',budget,
    log_mul e.ne' (box_pos h).ne',box,log_mul (exp_pos _).ne' p.ne',log_exp,
    gateCost,groups,log_pow,log_pow]
  push_cast
  linarith only [u,gateLog h,logRoom h,log_le_self (by norm_num : (0:ℝ) ≤ 3),
    rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.01:ℝ) ≤ 0.034),
    one_le_rpow h.vp (by norm_num : (0:ℝ) ≤ 0.034)]

theorem loss_three (h : Marked.Height k v) : 3*budget v ≤ Smooth.loss v := by
  apply (absorb_three h).trans
  apply exp_le_exp.mpr
  apply (rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.036:ℝ) ≤ 0.038)).trans
  linarith only [Double.Rates.smallPower (Dilated.basicHeight h),h.vp]

def atLengths (a : Main.Data) (i j : ℕ) (T : Finset Raw) (x : ℝ)
    (P : (ℕ → ℂ) → Prop) : Prop :=
  ∀ n < lengths (log x), ∀ h < lengths (log x), ∀ l ≤ 10^12,
    let B := Batch T n h l
    B.Nonempty → P (fun y => ∑ w ∈ B, value a i j (Short.coefficient a i j) w y)

def families (a : Main.Data) (i : ℕ) (x l u : ℝ) (G : ℕ → ℂ) : Prop :=
  ∀ M U N, Windows.Size x M U N → log N/log x ∈ Set.Icc l u →
    ∀ r : ZMod (Setup.F a.b i), IsUnit r →
      DilatedSpan x (a.b.c i) M U N (Windows.target a i) r G (batchCost (log x))

def directCase (ι : Type) (a : Main.Data) (i j : ℕ) (row : Cells.Row)
    (y : List ℕ) (x : ℝ) : Prop :=
  ∀ early u : Bool, (early = true ∨ u = true) →
    (Price.plus row = true → early = true ∧ u = true) →
    let T := pool a 1 i (Short.supportSet a i j) (LogSwap.lists a.v y) x
      (Cells.tick (Price.actual row y)) directEnd early u (Price.plus row) (!Price.plus row)
    atLengths a i j T x fun G =>
      SmoothSpan ι x (256*Thin.Y x) G (batchCost (log x)) ∧ families a i x 0.06499 0.33334 G

def reverseCase (a : Main.Data) (i j : ℕ) (x : ℝ) : Prop :=
  let T := pool a 1 i (Short.supportSet a i j) {[]} x reverseLevel reverseEnd true true false false
  atLengths a i j T x (families a i x 0.0588 0.221)

def required (ι : Type) (M : ℕ) : Prop :=
  let a := PairReturn.sample M
  ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels, a.b.g i = a.b.g j → i ≠ j →
    (∀ r ∈ Cells.signedRows, ∀ y ∈ Price.pieces r.bins, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
      directCase ι a i j r y (Setup.x a.b a.M i t)) ∧
    ∀ t : ℝ, t = 2.997 ∨ t = 2.999 → reverseCase a i j (Setup.x a.b a.M i t)

variable {row : Cells.Row} {y : List ℕ}
    (g : Setup.Genuine a.b 1) (hi : i ∈ a.test.labels)
    (e : Roots.Expansion a 1 i j (Short.supportSet a i j) (Short.coefficient a i j))
    (height : Marked.Height a.b.k (log x))

include g hi e height in
theorem directCase.packed (h : directCase ι a i j row y x)
    (big : cut ≤ a.M) (hr : row ∈ Cells.signedRows) (hy : y ∈ Price.pieces row.bins) :
    let K := Center.directKernel a 1 i j (Short.supportSet a i j)
      (Short.coefficient a i j) row y x
    Smooth.Packed x (256*Thin.Y x) K ∧
      Dilated.Packed x (Windows.target a i) K (a.b.c i) 0.06499 0.33334 := by
  constructor
  · apply smooth (ι:=ι) _ (loss_three height)
    apply Span.direct
    intro early u flags positive
    apply Span.branch height (direct_lengths g hi big e hr hy positive)
    intro n hn l hl r hr₀ _ full
    exact (h early u flags positive n hn l hl r hr₀ full).1
  apply dilated _ (absorb_three height)
  intro M U N size nu r hr₀
  apply Span.direct
  intro early u flags positive
  apply Span.branch height (direct_lengths g hi big e hr hy positive)
  intro n hn l hl d hd _ full
  exact (h early u flags positive n hn l hl d hd full).2 M U N size nu r hr₀

include g hi e height in
theorem reverseCase.packed (h : reverseCase a i j x) (vp : 0 < a.v) :
    Dilated.Packed x (Windows.target a i)
      (Center.listKernel a 1 i j (Short.supportSet a i j) (Short.coefficient a i j) x)
      (a.b.c i) 0.0588 0.221 := by
  apply dilated _ (absorb height)
  intro M U N size nu r hr
  apply Span.reverse
  apply Span.branch height (reverse_range g hi vp e)
  intro n hn l hl d hd _ full
  exact h n hn l hl d hd full M U N size nu r hr

theorem toPacked (big : cut ≤ M) (p : required ι M) : Dilated.required M := by
  let g := Setup.chosenSpec 1 (Or.inl rfl)
  let w := PairReturn.sample M
  intro i hi j hj same ne
  obtain ⟨d,r⟩ := p i hi j hj same ne
  have expn := Short.expansion g big hi hj ne
  constructor
  · intro row hr y hy t ht
    have ctx := Center.context (a:=w) g big hi ht
    exact (d row hr y hy t ht).packed g hi expn ctx.last big hr hy
  intro t ht
  have ctx := Center.context (a:=w) g big hi ht
  exact (r t ht).packed g hi expn ctx.last (zero_lt_one.trans_le ctx.height.vp)

theorem boxes (big : cut ≤ M) (p : required ι M) : Boxes.required M :=
  Dilated.boxes big (toPacked big p)

#print axioms absorb_three
#print axioms loss_three
#print axioms directCase.packed
#print axioms reverseCase.packed
#print axioms toPacked
#print axioms boxes
#print axioms Dilated.ready
end Gap287.G41.HB.Blend
end
