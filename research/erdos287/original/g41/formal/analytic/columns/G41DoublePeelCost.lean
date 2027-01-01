import G41DoublePeel
import G41DoubleReturn

/-! Uniform payment for removing the first small phase. The long Fourier
factor is unaltered and no enumeration of the unknown possible factorizations
is charged. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

variable {W δ : ℝ} {α : ℤ} {g₀ l r : ℕ} {x y : Atom}

theorem erased (W : ℝ) (wp : 0 ≤ W) :
    (((DIPoisson.finiteFrequencies ⌊W⌋₊).erase 0).card:ℝ) ≤ 2*W := by
  have h : (0:ℤ) ∈ DIPoisson.finiteFrequencies ⌊W⌋₊ := by simp
  have card : ((DIPoisson.finiteFrequencies ⌊W⌋₊).erase 0).card = 2*⌊W⌋₊ := by
    rw [card_erase_of_mem h]
    simp only [DIPoisson.finiteFrequencies,Int.card_Icc]
    omega
  rw [card,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le wp) (by norm_num)

theorem summation (W : ℝ) (a b : ℤ → ℂ) (wp : 0 ≤ W) (p : 0 ≤ δ)
    (h : ∀ i : ℤ, |(i:ℝ)| ≤ W → ‖a i-b i‖ ≤ δ) :
    ‖(∑ i ∈ DIPoisson.finiteFrequencies ⌊W⌋₊, if i=0 then 0 else a i) -
      (∑ i ∈ DIPoisson.finiteFrequencies ⌊W⌋₊, if i=0 then 0 else b i)‖ ≤ 2*W*δ := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [← sum_erase_add _ _ (show (0:ℤ) ∈ DIPoisson.finiteFrequencies ⌊W⌋₊ by simp)]
  simp only [ite_true,sub_self,norm_zero,add_zero]
  apply sumCap (erased W wp) p
  intro i hi
  obtain ⟨ne,m⟩ := mem_erase.mp hi
  rw [ite_eq_right ne,ite_eq_right ne]
  apply h
  have t := (Nat.cast_le (α:=ℝ)).mpr ((DIPoisson.mem_finiteFrequencies _ _).mp m)
  simpa only [Nat.cast_natAbs,Int.cast_abs] using t.trans (Nat.floor_le wp)

theorem preNorm (w : Window) (x y : Atom) (h : ℤ) :
    ‖physicalScale w x y h‖ ≤ (period x y:ℝ)⁻¹ * (w.M*w.C) := by
  rw [physicalScale,norm_mul,norm_inv,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [SchwartzMap.fourier_coe]
  exact (Real.norm_fourier_le_integral_norm _ _).trans w.mass

theorem peelTermCost (w : Window) (a : Active D x y g₀ l r)
    (lp : 0 < l) (α h : ℤ) (hh : |(h:ℝ)| ≤ W) :
    ‖activeFrequency a w h - peeledTerm a w α h‖ ≤
      ((period x y:ℝ)⁻¹ * (w.M*w.C)) *
        (2 * Real.pi * (W * |(α:ℝ)| * (period x y:ℝ)⁻¹)) := by
  have b : ‖activeFrequency a w h‖ ≤ (period x y:ℝ)⁻¹ * (w.M*w.C) := by
    let : NeZero g₀ := ⟨a.gp.ne'⟩
    unfold activeFrequency
    rw [norm_mul,waveChar,waveNorm,mul_one]
    exact preNorm w x y h
  rw [peeledTerm,← mul_one_sub,norm_mul]
  exact mul_le_mul b ((waveDrop _).trans (mul_le_mul_of_nonneg_left
    (tinyBound _ (Nat.mul_pos a.gp lp) h α hh) (by positivity))) (norm_nonneg _)
    ((norm_nonneg _).trans b)

def fee (M P S R W : ℝ) (D : ℕ) (α : ℤ) : ℝ :=
  4*Real.pi * W^2 * (M*P) * |(α:ℝ)| * ((D:ℝ)/(S*R^2))^2

theorem fee0 {M : ℝ} (mp : 0 ≤ M) (pp : 0 ≤ P) (S R W : ℝ) (D : ℕ) (α : ℤ) :
    0 ≤ fee M P S R W D α := by unfold fee; positivity

theorem sumInvSq (D : ℕ) :
    (∑ i ∈ Icc 1 D, ((i:ℝ)^2)⁻¹) ≤ 2 := by
  by_cases d : 1 ≤ D
  · have eq : Icc 1 D = insert 1 (Ioc 1 D) := by
      ext i
      simp only [mem_insert,mem_Icc,mem_Ioc]
      omega
    rw [eq,sum_insert (by simp)]
    have b := reciprocal 1 D (by decide)
    norm_num at b ⊢
    linarith
  rw [Icc_eq_empty_of_lt (lt_of_not_ge d),sum_empty]
  norm_num

theorem shortIndex {n : ℕ} (pn : n ∈ Icc 1 (N/g₀)) (gp : 0 < g₀) : g₀*n ∈ Icc 1 N := by
  obtain ⟨l₀,u⟩ := mem_Icc.mp pn
  exact mem_Icc.mpr ⟨Nat.mul_pos gp l₀,by rw [mul_comm];exact (Nat.le_div_iff_mul_le gp).mp u⟩

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem lowerInv {i : Index I J} (hi : i ∈ f.indices)
    (d : delta (f.fst i) (f.snd i) ≤ D) :
    (period (f.fst i) (f.snd i):ℝ)⁻¹ ≤ (D:ℝ)/(S*R^2) := by
  have lp : 0 < (period (f.fst i) (f.snd i):ℝ) := by exact_mod_cast periodPos _ _
  have s := g.spos
  have r := g.rpos
  rw [← one_div,div_le_div_iff₀ lp (by positivity),one_mul,mul_comm (D:ℝ)]
  exact (g.lowerPeriod hi).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d) lp.le)

theorem peelOne (wp : 0 < W) {i : Index I J} (hi : i ∈ f.indices)
    (α : ℤ) (d : ℕ) (lp : 0 < l) (r : ℕ) :
    ‖signal w D W (f.fst i) (f.snd i) d l r -
      peeledSignal w D W α (f.fst i) (f.snd i) d l r‖ ≤ fee w.M P S R W D α := by
  have m := w.mp
  have c := w.c0
  have p := g.p0
  have s := g.spos
  have t := g.rpos
  unfold signal peeledSignal
  split_ifs with a
  · apply (summation W _ _ wp.le (by positivity) (peelTermCost w a lp α)).trans
    have k := g.lowerInv hi a.delt
    have v := g.cp
    calc
      _ ≤ 2*W * (((D:ℝ)/(S*R^2) * (w.M*P)) *
          (2*Real.pi*(W * |(α:ℝ)| * ((D:ℝ)/(S*R^2))))) := by gcongr
      _ = _ := by unfold fee; ring
  rw [sub_self,norm_zero]
  exact fee0 m.le p _ _ _ _ _

theorem peelMovingCost (wp : 0 < W) {i : Index I J} (hi : i ∈ f.indices)
    (α : ℤ) (bd : ∀ n ∈ Icc 1 N, ‖β n‖ ≤ B) :
    ‖moving w D N W β (f.fst i) (f.snd i) -
      peeledMoving w D N W α β (f.fst i) (f.snd i)‖ ≤
      2 * ((N:ℝ)^2 * B^2 * fee w.M P S R W D α) := by
  let C := fee w.M P S R W D α
  have cp : 0 ≤ C := fee0 w.mp.le g.p0 _ _ _ _ _
  have bn := sq_nonneg B
  unfold moving peeledMoving
  simp_rw [← sum_sub_distrib,← mul_sub]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (sumInvSq D)
    (by positivity : 0 ≤ (N:ℝ)^2*B^2*C))
  rw [sum_mul]
  apply sum_le_sum
  intro d hd
  have dp := (mem_Icc.mp hd).1
  have num : ((Icc 1 (N/d)).card:ℝ) ≤ (N:ℝ)/d := by
    simpa using (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=d))
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ (N:ℝ)/d * ((N:ℝ)/d * (B^2*C)) := by
      apply sumCap num (by positivity)
      intro u hu
      apply (norm_sum_le _ _).trans
      apply sumCap num (by positivity)
      intro v hv
      rw [norm_mul,norm_mul,norm_star,pow_two]
      have lu := bd _ (shortIndex hu dp)
      have rv := bd _ (shortIndex hv dp)
      exact mul_le_mul (mul_le_mul lu rv (norm_nonneg _) ((norm_nonneg _).trans lu))
        (g.peelOne wp hi α d (mem_Icc.mp hu).1 v) (norm_nonneg _) (mul_self_nonneg _)
    _ = _ := by
      simp only [div_eq_mul_inv,← inv_pow]
      ring

#print axioms peelOne
#print axioms peelMovingCost
end Layout
end Gap287.G41.Double
