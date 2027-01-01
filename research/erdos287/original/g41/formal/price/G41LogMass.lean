import G41Stencil
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact logarithmic masses and an integer enclosure. -/
noncomputable section
namespace Gap287.G41.Price
open Real Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def logRatio (i : ℕ) := log (((i:ℝ)+1)/i)
def logMass (xs : List ℕ) := (xs.map logRatio).prod

private def rem₃ (x : ℝ) :=
  log (1+x) - log (1-x) - 2*x - (2*x^3)/3

private def tail₃ (x : ℝ) :=
  (2*x^5)/(5*(1-x^2)) - rem₃ x

private lemma increasing {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → x < 1 → HasDerivAt f (g x) x ∧ 0 ≤ g x)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) : 0 ≤ f x := by
  have h : MonotoneOn f (Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ico _ _)
      (fun y hy => (hd y hy.1 hy.2).1.continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy).1 (interior_subset hy).2).1.hasDerivWithinAt)
      (fun y hy => (hd y (interior_subset hy).1 (interior_subset hy).2).2)
  rw [← hz]
  exact h ⟨le_rfl,zero_lt_one⟩ ⟨hx,hx'⟩ hx

private lemma remDeriv (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt rem₃ (2*x^4/(1-x^2)) x ∧ 0 ≤ 2*x^4/(1-x^2) := by
  have a : 0 < 1+x := by linarith
  have b : 0 < 1-x := by linarith
  have c : 0 < 1-x^2 := by nlinarith
  have d := hasDerivAt_id' x
  refine ⟨?_,by positivity⟩
  apply (((((d.const_add 1).log a.ne').sub ((d.const_sub 1).log b.ne')).sub
    (d.const_mul 2)).sub (((d.pow 3).const_mul 2).div_const 3)).congr_deriv
  norm_num
  field_simp
  ring

private lemma tailDeriv (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt tail₃ (4*x^6/(5*(1-x^2)^2)) x ∧ 0 ≤ 4*x^6/(5*(1-x^2)^2) := by
  have c : 0 < 1-x^2 := by nlinarith
  have d := hasDerivAt_id' x
  refine ⟨?_,by positivity⟩
  apply ((((d.pow 5).const_mul 2).div (((d.pow 2).const_sub 1).const_mul 5)
    (show 5*(1-x^2) ≠ 0 by positivity)).sub (remDeriv x hx hx').1).congr_deriv
  norm_num
  field_simp
  ring

private lemma logEstimate (i : ℕ) (hi : 0 < i) :
    let z := 2*(i:ℝ)+1
    let l := (6*z*z+2)/(3*z^3)
    l ≤ logRatio i ∧ logRatio i ≤ l + 2/(5*z^3*(z*z-1)) := by
  let z := 2*(i:ℝ)+1
  have ip : 0 < (i:ℝ) := by exact_mod_cast hi
  have hl : 1 < z := by unfold z; linarith
  have hp : 0 < z := by linarith
  have hq : 0 < z*z-1 := by nlinarith
  have hm : 0 < z-1 := by linarith
  have xp : 0 ≤ 1/z := by positivity
  have xu : 1/z < 1 := (div_lt_one hp).mpr hl
  have e : log (1+1/z) - log (1-1/z) = logRatio i := by
    rw [← log_div (by positivity) (by linarith)]
    unfold logRatio
    congr 1
    field_simp
    unfold z
    ring
  have k : 2*(1/z) + (2*(1/z)^3)/3 = (6*z*z+2)/(3*z^3) := by
    field_simp
    ring
  have t : 2*(1/z)^5/(5*(1-(1/z)^2)) = 2/(5*z^3*(z*z-1)) := by
    have hn : 0 < 1-(1/z)^2 := by nlinarith
    field_simp
  have a := increasing (f := rem₃) (g := fun x => 2*x^4/(1-x^2))
    (by simp [rem₃]) remDeriv _ xp xu
  have b := increasing (f := tail₃) (g := fun x => 4*x^6/(5*(1-x^2)^2))
    (by simp [tail₃,rem₃]) tailDeriv _ xp xu
  unfold tail₃ at b
  unfold rem₃ at a b
  rw [e] at a b
  rw [t] at b
  change (6*z*z+2)/(3*z^3) ≤ _ ∧ _ ≤ (6*z*z+2)/(3*z^3) + 2/(5*z^3*(z*z-1))
  constructor <;> linarith only [a,b,k]

theorem mean (i : ℕ) (hi : 0 < i) : 1 ≤ logRatio i * ((i:ℝ)+1/2) := by
  have h := (logEstimate i hi).1
  let z := 2*(i:ℝ)+1
  have hp : 0 < z := by unfold z; positivity
  have l : 2/z ≤ (6*z*z+2)/(3*z^3) := by
    field_simp
    linarith
  have g := (div_le_iff₀ hp).mp (l.trans h)
  unfold z at g
  linarith

private lemma floor (a b : ℕ) (hb : 0 < b) : ((a/b : ℕ):ℝ) ≤ (a:ℝ)/b := by
  exact (le_div_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))).mpr (by
    exact_mod_cast Nat.div_mul_le_self a b)

private lemma ceil (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ (( (a+b-1)/b : ℕ):ℝ) := by
  have l := Nat.lt_mul_div_succ (a+b-1) hb
  rw [Nat.mul_add,Nat.mul_one,mul_comm b] at l
  have h : a ≤ (a+b-1)/b * b := by omega
  exact (div_le_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))).mpr (by exact_mod_cast h)

private lemma roundGeneric (w i : ℕ) (hi : 0 < i) :
    let z := 2*i+1
    let a := w*(6*z*z+2)
    let b := 3*z^3
    let c := 5*z^3*(z*z-1)
    ((a/b:ℕ):ℝ) ≤ (w:ℝ)*logRatio i ∧
    (w:ℝ)*logRatio i ≤ (((a+b-1)/b + (2*w+c-1)/c : ℕ):ℝ) := by
  let z := 2*i+1
  let a := w*(6*z*z+2)
  let b := 3*z^3
  let c := 5*z^3*(z*z-1)
  have zp : 1 < z := by unfold z; omega
  have zz : 1 ≤ z*z := by nlinarith
  have bp : 0 < b := by unfold b; positivity
  have cp : 0 < c := by
    have hm : 1 < z*z := by nlinarith
    have : 0 < z*z-1 := by omega
    unfold c
    positivity
  have n : 0 ≤ (w:ℝ) := by positivity
  have lo := (floor a b bp)
  have up := add_le_add (ceil a b bp) (ceil (2*w) c cp)
  unfold a b at lo up
  unfold c at up
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub zz,Nat.cast_one,
    Nat.cast_ofNat] at lo up
  obtain ⟨l,u⟩ := logEstimate i hi
  have e : (z:ℝ) = 2*(i:ℝ)+1 := by unfold z; push_cast; rfl
  rw [← Nat.cast_add] at up
  refine ⟨lo.trans ?_,le_trans ?_ up⟩
  · rw [e]
    convert mul_le_mul_of_nonneg_left l n using 1
    ring
  · rw [e]
    convert mul_le_mul_of_nonneg_left u n using 1
    ring

theorem roundMass (i : ℕ) (hi : 0 < i) :
    (mass false i:ℝ) ≤ (W:ℝ)*logRatio i ∧ (W:ℝ)*logRatio i ≤ mass true i := by
  simp only [mass,Bool.false_eq_true,if_true,if_false]
  exact roundGeneric W i hi

theorem logNonneg (i : ℕ) (hi : 0 < i) : 0 ≤ logRatio i := by
  have ip : 0 < (i:ℝ) := by exact_mod_cast hi
  exact log_nonneg ((one_le_div ip).mpr (by linarith))

def Valid (xs : List ℕ) : Prop := ∀ i ∈ xs, 0 < i

theorem boxNonneg {xs : List ℕ} (h : Valid xs) : 0 ≤ logMass xs := by
  induction xs with
  | nil => simp [logMass]
  | cons i xs ih =>
    exact mul_nonneg (logNonneg i (h _ (.head _))) (ih (fun j hj => h j (.tail _ hj)))

theorem roundBox {xs : List ℕ} (h : Valid xs) :
    (boxMass false xs:ℝ) ≤ (W:ℝ)^xs.length*logMass xs ∧
    (W:ℝ)^xs.length*logMass xs ≤ boxMass true xs := by
  induction xs with
  | nil => simp [boxMass,logMass]
  | cons i xs ih =>
    have v : Valid xs := fun j hj => h j (.tail _ hj)
    obtain ⟨l,u⟩ := ih v
    obtain ⟨a,b⟩ := roundMass i (h _ (.head _))
    simp only [boxMass,logMass,List.length_cons,List.map_cons,List.prod_cons,pow_succ,
      Nat.cast_mul] at l u ⊢
    have n := boxNonneg v
    have q := logNonneg i (h _ (.head _))
    have p : 0 ≤ (W:ℝ) := by positivity
    unfold logMass at n
    rw [show (W:ℝ)^xs.length*W*(logRatio i * (xs.map logRatio).prod) =
        ((W:ℝ)*logRatio i)*((W:ℝ)^xs.length*(xs.map logRatio).prod) by ring]
    exact ⟨mul_le_mul a l (by positivity) (by positivity),
      mul_le_mul b u (by positivity) (by positivity)⟩

#print axioms mean
#print axioms roundMass
#print axioms logNonneg
#print axioms boxNonneg
#print axioms roundBox
end Gap287.G41.Price
