import G41Model
import G41Progression
import G41Chosen
import G41Independent

/-! One-coordinate laws for the marked and unmarked reference models.
The lower endpoint of the long interval is used only on the true support. -/
noncomputable section
namespace Gap287.G41.Univariate
open Finset Real Rate Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 2400000

inductive Kind
  | unit
  | ordinary
  | marked
  | long
  | mixed
  deriving DecidableEq

variable (a : Main.Data)

def tall := (Icc 1 ⌊exp (0.474*a.v)⌋₊).filter (fun m => m.Coprime a.R)
def long := (extended a.v).filter (fun m => m.Coprime a.R)
def totalLong := ∑ m ∈ tall a, 1/(m:ℝ)
def keptLong := ∑ m ∈ long a, 1/(m:ℝ)
def roof := height a.b.k a.v
def y₀ := y a.b.k a.v

def upper : Kind → Finset ℕ
  | .unit => {1}
  | .ordinary | .marked | .mixed => allowed a.v a.R
  | .long => tall a

def exactSet : Kind → Finset ℕ
  | .unit => {1}
  | .ordinary | .marked => allowed a.v a.R
  | .mixed => ∅
  | .long => long a

def num : Kind → ℕ → ℝ
  | .unit | .long => fun _ => 1
  | .ordinary => fun m => (y₀ a m)^2
  | .marked | .mixed => y₀ a

def wt (t : Kind) (m : ℕ) := num a t m / (m:ℝ)

def upperMass : Kind → ℝ
  | .unit => 1
  | .ordinary => a.I
  | .marked | .mixed => a.J
  | .long => totalLong a

def trueMass : Kind → ℝ
  | .unit => 1
  | .ordinary => a.I
  | .marked => a.J
  | .mixed => 0
  | .long => keptLong a

theorem truePrice (t : Kind) : ∑ m ∈ exactSet a t, wt a t m = trueMass a t := by
  cases t <;> simp [exactSet,wt,num,trueMass,Main.Data.I,Main.Data.J,I,J,y₀,keptLong]

theorem topPrice (t : Kind) : ∑ m ∈ upper a t, wt a t m = upperMass a t := by
  cases t <;> simp [upper,wt,num,upperMass,Main.Data.I,Main.Data.J,I,J,y₀,totalLong]

theorem subset (t : Kind) : exactSet a t ⊆ upper a t := by
  cases t
  · exact Subset.rfl
  · exact Subset.rfl
  · exact Subset.rfl
  · intro m hm
    obtain ⟨b,c⟩ := mem_filter.mp hm
    obtain ⟨low,high⟩ := mem_Ioc.mp b
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,high⟩,c⟩
  · exact empty_subset _

theorem spec {m : ℕ} {t : Kind} (h : m ∈ upper a t) : 0 < m ∧ m.Coprime a.R := by
  cases t
  · have v : m = 1 := mem_singleton.mp h
    simp [v]
  · exact ⟨(first h).1,(first h).2.2⟩
  · exact ⟨(first h).1,(first h).2.2⟩
  · exact ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  · exact ⟨(first h).1,(first h).2.2⟩

theorem divide {m d : ℕ} {t : Kind} (dpos : 0 < d) (h : d*m ∈ upper a t) :
    m ∈ upper a t := by
  obtain ⟨p,c⟩ := spec a h
  have mp : 0 < m := Nat.pos_of_mul_pos_left p
  have l := Nat.le_mul_of_pos_left m dpos
  have cp := (Nat.coprime_mul_iff_left.mp c).2
  have shrink (r : ℕ) (hr : d*m ∈ (Icc 1 r).filter (fun n => n.Coprime a.R)) :
      m ∈ (Icc 1 r).filter (fun n => n.Coprime a.R) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨mp,l.trans (mem_Icc.mp (mem_filter.mp hr).1).2⟩,cp⟩
  cases t
  · have w : d*m = 1 := mem_singleton.mp h
    exact mem_singleton.mpr (by omega)
  all_goals exact shrink _ h

theorem pos (ha : 0 < roof a) {m : ℕ} (hm : 0 < m) (t : Kind) :
    0 < num a t m := by
  have mp : (0:ℝ) ≤ log (m:ℝ) := log_nonneg (by exact_mod_cast hm)
  unfold roof at ha
  cases t <;> simp only [num,y₀,y] <;> positivity

theorem smaller (ha : 0 < roof a) {m d : ℕ} {t : Kind}
    (dp : 0 < d) (h : d*m ∈ upper a t) :
    (d:ℝ)*wt a t (d*m) ≤ wt a t m := by
  have mp := (spec a (divide a dp h)).1
  have cmp := log_le_log (Nat.cast_pos.mpr mp)
    (show (m:ℝ) ≤ (d*m:ℕ) by exact_mod_cast Nat.le_mul_of_pos_left m dp)
  have lp := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast mp)
  have ycmp : y₀ a (d*m) ≤ y₀ a m := Average.km ha lp cmp
  have n : num a t (d*m) ≤ num a t m := by
    cases t
    · exact le_rfl
    · exact pow_le_pow_left₀ (Average.kp ha (lp.trans cmp)) ycmp _
    · exact ycmp
    · exact le_rfl
    · exact ycmp
  unfold wt
  rw [Nat.cast_mul,← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]
  exact div_le_div_of_nonneg_right n (by positivity)

theorem dominant {ι : Type} (f : ι → Kind) (ha : 0 < roof a) :
    Truncation.Majorant (fun i => exactSet a (f i)) (fun i => upper a (f i))
      (fun i => wt a (f i)) (fun i => wt a (f i)) :=
  ⟨fun _ => subset a _,fun _ _ _ => le_rfl,
    fun _ _ hm => div_nonneg (pos a ha (spec a hm).1 _).le (Nat.cast_nonneg _),
    fun _ _ _ dp h => ⟨divide a dp h,smaller a ha dp h⟩⟩

theorem removed :
    totalLong a = (∑ m ∈ allowed a.v a.R, 1/(m:ℝ)) + keptLong a ∨ a.v < 0 := by
  rcases lt_or_ge a.v 0 with l|l
  · exact Or.inr l
  have h : ⌊exp (cut a.v)⌋₊ ≤ ⌊exp (0.474*a.v)⌋₊ :=
    Nat.floor_mono (exp_le_exp.mpr (by unfold cut;linarith))
  left
  have d : Disjoint (allowed a.v a.R) (long a) := by
    apply disjoint_left.mpr
    intro m x y
    exact (mem_Ioc.mp (mem_filter.mp y).1).1.not_ge (mem_Icc.mp (mem_filter.mp x).1).2
  have sub : allowed a.v a.R ∪ long a = tall a := by
    ext m
    simp only [allowed,ordinary,long,extended,tall,mem_union,mem_filter,mem_Icc,mem_Ioc]
    by_cases hc : m.Coprime a.R <;> omega
  unfold totalLong keptLong
  rw [← sum_union d,sub]

def log₁ := ∑ m ∈ allowed a.v a.R, wt a .ordinary m * log (m:ℝ)
def log₂ := ∑ m ∈ allowed a.v a.R, wt a .ordinary m * log (m:ℝ)^2

theorem firstMoment (ha : 0 < roof a) : log₁ a ≤ roof a * a.J := by
  unfold log₁ Main.Data.J J
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have lp := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast (first hm).1)
  have b : 0 < y₀ a m := pos a ha (first hm).1 .marked
  have z : y₀ a m * log (m:ℝ) ≤ roof a := by
    change Average.kernel (roof a) _ * _ ≤ _
    rw [Average.kr ha lp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (roof a)]
  change y₀ a m ^2 / (m:ℝ)*_ ≤ roof a * (y₀ a m/(m:ℝ))
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left z b.le]

def shortMass := ∑ m ∈ allowed a.v a.R, 1/(m:ℝ)

theorem secondMoment (ha : 0 < roof a) : log₂ a ≤ roof a ^ 2 * shortMass a := by
  unfold log₂ shortMass
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have lp := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast (first hm).1)
  have b : 0 < y₀ a m := pos a ha (first hm).1 .marked
  have z : y₀ a m * log (m:ℝ) ≤ roof a := by
    change Average.kernel (roof a) _ * _ ≤ _
    rw [Average.kr ha lp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (roof a)]
  change y₀ a m ^2 / (m:ℝ)*_ ≤ _
  rw [div_mul_eq_mul_div,← mul_div_assoc,mul_one,← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg b.le lp) z 2) (by positivity)

structure Estimates : Prop where
  h : Main.H a
  short : |shortMass a - a.w'*cut a.v| ≤ (a.b.k:ℝ)^4
  large : |totalLong a - a.w'*(0.474*a.v)| ≤ (a.b.k:ℝ)^4
  primes : ∀ p, Nat.Prime p → p ≤ Setup.Z a.b.k → p ∣ a.R

theorem data {b : Forms} {v M : ℕ} (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M) :
    Estimates (Progression.data M s) := by
  have h := Progression.harmonics s big
  have vp := h.vp
  have z (t : ℝ) (ht : 0 ≤ t) :
      |Wheel.H (Progression.extended b.k v) t - Wheel.density (Progression.extended b.k v)*t|
          ≤ (b.k:ℝ)^4 :=
    (Wheel.discrepancy (Progression.validE s.reserved) ht).trans
      (by linarith only [(Progression.estimates b.size s.reserved).1])
  refine ⟨h,z (cut (Progression.data M s).v) (by unfold cut;positivity),
    z (0.474*(Progression.data M s).v) (by positivity),?_⟩
  intro p pp hp
  rw [(Progression.actual s M).1]
  exact (s.primes pp).2.mpr (Or.inl ((Nat.le_floor_iff
    (show 0 ≤ Setup.bound b.k by unfold Setup.bound;positivity)).mp hp))

variable {a}
theorem Estimates.hp (u : Estimates a) : 0 < roof a := by
  obtain ⟨lo,_,l⟩ := logs a.b.size
  have vp := u.h.vp
  have lk : 0 < log (a.b.k:ℝ) - 19 := by linarith
  have kp : 0 < (a.b.k:ℝ) := by linarith
  unfold roof height
  positivity

theorem Estimates.IJ (u : Estimates a) : 1 ≤ a.I ∧ 1 ≤ a.J := by
  obtain ⟨lo,hi,l⟩ := logs a.b.size
  obtain ⟨i,_,j,_⟩ := ratios u.h l lo hi
  have p := mul_pos u.h.wp' u.hp
  unfold roof at p
  have q : 1 ≤ (a.b.k:ℝ)^4 := one_le_pow₀ (by linarith)
  have q' : 1 ≤ log (a.b.k:ℝ)-20.001 := by linarith
  exact ⟨by linarith only [(le_div_iff₀ p).mp i,u.h.error,q],
    by linarith only [(le_div_iff₀ p).mp (q'.trans j),u.h.error,q]⟩

theorem Estimates.length (u : Estimates a) :
    (a.b.k:ℝ)*roof a ≤ 0.000005*a.v := by
  obtain ⟨lo,_,l⟩ := logs a.b.size
  have lk : 0 < log (a.b.k:ℝ) - 19 := by linarith
  have kp : 0 < (a.b.k:ℝ) := by linarith
  unfold roof height
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left lo (mul_pos kp u.h.vp),mul_pos kp u.h.vp]

theorem Estimates.rangeShort (u : Estimates a) :
    shortMass a ≤ 1.00000001*a.w'*cut a.v := by
  have q := mul_le_mul_of_nonneg_left u.h.small u.h.wp'.le
  have p := mul_pos u.h.wp' u.hp
  unfold roof at p
  linarith only [(abs_le.mp u.short).2,q,u.h.error,p]

theorem Estimates.rangeLong (u : Estimates a) :
    0.473999999999 * (a.w*a.v) ≤ keptLong a ∧ keptLong a ≤ totalLong a ∧
    totalLong a ≤ 0.474000000001 * (a.w*a.v) := by
  have v := u.h.vp
  have w := u.h.wp
  have ks := (logs a.b.size).2.2
  have near : 1/(2*(a.b.k:ℝ)) ≤ 0.00000000000001 := by
    rw [div_le_iff₀ (by linarith only [ks])]
    linarith only [ks]
  have lo : 0.99999999999999 * a.w ≤ a.w' := le_trans
    (mul_le_mul_of_nonneg_right (by linarith only [near]) w.le) u.h.wheel
  have sp := u.rangeShort
  have lp := (removed a).resolve_right v.not_gt
  change totalLong a = shortMass a + keptLong a at lp
  have p : 0 ≤ shortMass a := sum_nonneg fun _ _ => by positivity
  have q := mul_le_mul_of_nonneg_left u.h.small u.h.wp'.le
  unfold cut at sp q
  obtain ⟨l,h⟩ := abs_le.mp u.large
  have lw := mul_le_mul_of_nonneg_right lo v.le
  have hw := mul_le_mul_of_nonneg_right u.h.subset v.le
  exact ⟨by linarith only [q,lw,hw,sp,l,lp,u.h.error],by linarith only [lp,p],
    by linarith only [q,hw,h,u.h.error,mul_pos w v]⟩

theorem Estimates.ave (u : Estimates a) :
    a.b.k*(log₁ a/a.I) ≤ 0.0124901*a.v := by
  obtain ⟨lo,hi,kp⟩ := logs a.b.size
  obtain ⟨ii,ij,jl,jh,ro,rh⟩ := ratios u.h kp lo hi
  have r := (numeric lo hi ii ij jl jh ro rh).2.2.1.le
  have ip : 0 < a.I := by linarith only [u.IJ.1]
  have v := u.h.vp
  have kp' : 0 < (a.b.k:ℝ) := by linarith only [kp]
  have l : 0 < log (a.b.k:ℝ) - 19 := by linarith only [lo]
  calc a.b.k*(log₁ a/a.I)
    _ ≤ a.b.k*(roof a*a.J/a.I) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (firstMoment a u.hp) ip.le) kp'.le
    _ = 0.01249*(a.J/(a.w'*roof a))/((log (a.b.k:ℝ)-19)*(a.I/(a.w'*roof a)))*a.v := by
      have wp' := u.h.wp'
      unfold roof height
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right r v.le

theorem Estimates.spr (u : Estimates a) :
    log₂ a ≤ a.I * (1.01*roof a*cut a.v) := by
  obtain ⟨lo,hi,l⟩ := logs a.b.size
  have p := mul_pos u.h.wp' u.hp
  have e := (le_div_iff₀ p).mp (ratios u.h l lo hi).1
  have v : 0 < cut a.v := by have := u.h.vp;unfold cut;positivity
  refine (secondMoment a u.hp).trans ?_
  have h := u.hp
  linarith only [mul_le_mul_of_nonneg_left e (mul_pos h v).le,
    mul_le_mul_of_nonneg_left u.rangeShort (sq_nonneg (roof a)),
    mul_pos p (mul_pos h v)]

variable {ι : Type}

theorem Estimates.support (u : Estimates a) (f : ι → Kind) :
    Truncation.Support (fun i => exactSet a (f i)) (fun i => wt a (f i)) a.R (Setup.Z a.b.k) := by
  have h (i : ι) {m : ℕ} (hm : m ∈ exactSet a (f i)) :=
    spec a (subset a (f i) hm)
  exact ⟨fun i _ hm => (h i hm).1,fun i _ hm => (h i hm).2,
    fun i _ hm => (dominant a f u.hp).nn i _ (subset a _ hm),
    (Progression.below a.b.size).1,u.primes⟩

theorem Estimates.control (u : Estimates a) (f : ι → Kind) (O : Finset ι)
    (c : O.card ≤ a.b.k) (typ : ∀ i ∈ O, f i = .ordinary) :
    Truncation.Moments (fun i => exactSet a (f i)) (fun i => wt a (f i))
      O a.b.k a.v (roof a) (fun _ => log₁ a/a.I) (fun _ => 1.01*roof a*cut a.v) := by
  have v := u.h.vp
  have h := u.hp
  have ip : 0 < a.I := by linarith only [u.IJ.1]
  have logp : 0 ≤ log₁ a := by
    apply sum_nonneg
    intro i hi
    exact mul_nonneg (div_nonneg (pos a h (first hi).1 _).le (Nat.cast_nonneg _))
      (log_nonneg (by exact_mod_cast (first hi).1))
  have cr : (O.card:ℝ) ≤ a.b.k := by exact_mod_cast c
  refine ⟨v,?_,?_,?_,?_,u.length⟩
  · intro i hi
    simp only [Truncation.mass,typ i hi,truePrice,trueMass,mul_div_cancel₀ _ ip.ne']
    rfl
  · intro i hi
    simp only [Truncation.mass,typ i hi,truePrice,trueMass]
    exact u.spr
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right cr (by positivity : 0 ≤ log₁ a/a.I)).trans u.ave
  · rw [sum_const,nsmul_eq_mul,cut]
    linarith only [mul_le_mul_of_nonneg_right cr (mul_pos h v).le]

#print axioms truePrice
#print axioms topPrice
#print axioms subset
#print axioms spec
#print axioms divide
#print axioms pos
#print axioms smaller
#print axioms dominant
#print axioms removed
#print axioms firstMoment
#print axioms secondMoment
#print axioms data
#print axioms Estimates.hp
#print axioms Estimates.IJ
#print axioms Estimates.length
#print axioms Estimates.rangeShort
#print axioms Estimates.rangeLong
#print axioms Estimates.ave
#print axioms Estimates.spr
#print axioms Estimates.support
#print axioms Estimates.control
end Gap287.G41.Univariate
