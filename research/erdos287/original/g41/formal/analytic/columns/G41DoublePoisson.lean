import G41DoubleKernel

/-! Exact first-square identity. Both columns are centered, and only the
actual-actual terms are retained at nonzero frequencies. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

variable (w : Window) (x y : Atom)

def ratioPoint (m n : ℕ) :=
  ratioError {m} {n} (coprimeCoefficient x.q (fun _ => 1))
    (coprimeCoefficient y.q (fun _ => 1)) (common x y) (ratio x y)

theorem ratioFold (N : ℕ) (β : ℕ → ℂ) :
    product N β (ratioPoint x y) = ratioError (Icc 1 N) (Icc 1 N)
      (coprimeCoefficient x.q β) (coprimeCoefficient y.q (fun n => star (β n)))
      (common x y) (ratio x y) := by
  simp only [product,ratioPoint,ratioError,ratioSum,coprimeMass,sum_singleton,
    mul_sub,sum_sub_distrib,sum_mul_sum,sum_div]
  congr 1
  · apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    simp only [coprimeCoefficient]
    split_ifs <;> simp
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  simp only [coprimeCoefficient]
  split_ifs <;> simp [div_eq_mul_inv,mul_assoc]

def pairPoint (m n : ℕ) :=
  ∑ u ∈ Icc 0 w.Y, w.ψ u * (unitShortColumn {m} (fun _ => 1) x.q x.c u *
    star (unitShortColumn {n} (fun _ => 1) y.q y.c u))

theorem pairFold (N : ℕ) (β : ℕ → ℂ) :
    pair w N β x y = product N β (pairPoint w x y) := by
  unfold pair column product pairPoint unitShortColumn
  simp only [star_sum,star_mul,sum_mul_sum,sum_singleton,one_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro u _
  ring

theorem pointIdentity (m n : ℕ) :
    pairPoint w x y m n = (period x y:ℂ)⁻¹ * w.vol * ratioPoint x y m n +
      actual w x y m n + rounding w x y m n := by
  let s := unitDoubleSchwartzFrequency w.ψ x.q y.q x.c y.c {m} {n} (fun _ => 1) (fun _ => 1)
  have hs := unitDoubleSchwartzFrequency_summable w.ψ x.q y.q x.c y.c x.unit y.unit
    {m} {n} (fun _ => 1) (fun _ => 1)
  have hF := fun b => pairDispersionFrequency_summable b w.ψ x.q y.q x.c y.c m n
  have he := nonzero_four_tsum s _ _ _ _ (hF (true,true)) (hF (true,false))
    (hF (false,true)) (hF (false,false))
    (unitDoubleSchwartzFrequency_four_terms w.ψ x.q y.q x.c y.c m n x.unit y.unit)
  have hz : s 0 = (period x y:ℂ)⁻¹ * w.vol * ratioPoint x y m n := by
    unfold s
    rw [unitDoubleSchwartzFrequency_zero_ratioError w.ψ x.q y.q x.c y.c x.unit y.unit]
    simp only [star_one]
    rfl
  have e : pairPoint w x y m n = ∑' h : ℤ, s h :=
    unitDoubleSchwartz_poisson w.ψ w.Y x.q y.q x.c y.c x.unit y.unit
      {m} {n} (fun _ => 1) (fun _ => 1) w.supp
  change Summable s at hs
  rw [e,hs.tsum_eq_add_tsum_ite 0,hz,he]
  unfold rounding actual omitted
  ring

theorem pairIdentity (N : ℕ) (β : ℕ → ℂ) :
    pair w N β x y = main w N β x y + product N β (actual w x y) +
      product N β (rounding w x y) := by
  rw [pairFold,main,← ratioFold]
  unfold product
  simp_rw [pointIdentity,mul_add,sum_add_distrib]
  congr 2
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  ring

theorem freqEq (m n : ℕ) (h : ℤ) :
    freq w x y m n h = (period x y:ℂ)⁻¹ * (𝓕 w.ψ) ((h:ℝ) / period x y) *
      pairedCRTPhase x.q y.q x.c y.c m n h :=
  pairSquareFrequency_eq_crt w.ψ x.q y.q x.c y.c m n x.unit y.unit h

theorem freqZero (m n : ℕ) (bad : ¬ Match x y m n) (h : ℤ) :
    freq w x y m n h = 0 := by
  rw [freqEq,pairedCRTPhase]
  split_ifs with a b
  · exact (bad ⟨a.1,a.2,(matchInverse a.1 a.2).mp b⟩).elim
  all_goals exact mul_zero _

theorem mainFreq (m n : ℕ) :
    freq w x y m n 0 = if Match x y m n then (period x y:ℂ)⁻¹ * w.vol else 0 := by
  by_cases h : Match x y m n
  · have u : m.Coprime x.q ∧ n.Coprime y.q := ⟨h.1,h.2.1⟩
    have c := (matchInverse (x:=x) (y:=y) u.1 u.2).mpr h.2.2
    unfold common at c
    rw [freqEq,Int.cast_zero,zero_div,Poisson.fourier_zero,pairedCRTPhase,ite_eq_left u,
      dite_eq_left c,Int.cast_zero,zero_mul,AddChar.map_zero_eq_one,mul_one,ite_eq_left h]
    rfl
  rw [freqZero w x y _ _ h,ite_eq_right h]

theorem countFreq (m n : ℕ) :
    actual w x y m n =
      (∑ u ∈ Icc 0 w.Y, if Hit x u m ∧ Hit y u n then w.ψ u else 0) -
        (if Match x y m n then (period x y:ℂ)⁻¹*w.vol else 0) := by
  rw [← mainFreq]
  apply (pairSquareNonzero_count_sub_zero w.ψ w.Y x.q y.q x.c y.c m n w.supp).trans
  congr 1
  apply sum_congr rfl
  intro u _
  have e (z : Atom) (t : ℕ) : ((u : ZMod z.q) * (t : ZMod z.q) = (z.c : ZMod z.q)) ↔
      Hit z u t := by rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]; rfl
  simp only [productResidueCount,e]
  split_ifs <;> simp_all

#print axioms ratioFold
#print axioms pairIdentity
#print axioms mainFreq
#print axioms countFreq
end Gap287.G41.Double
