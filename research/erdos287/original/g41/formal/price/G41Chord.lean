import G41Knots
import G41Quadrature

/-! A single affine majorant for all true integrands in a grouped box.
The upper and lower mass rounds are applied only after pricing the chord. -/
noncomputable section
namespace Gap287.G41.Price
set_option maxHeartbeats 3500000

variable {C : Curves} {S : Sheet} {p : Bool}

def charge (C : Curves) (p : Bool) (v : ℕ) (z : ℝ) :=
  C.f p (arg v-z/80)

def payScale (k : ℕ) := (W:ℝ)^k * (2*D*P)

theorem payPos (k : ℕ) : 0 < payScale k := by
  have w : 0 < (W:ℝ) := by norm_num [W]
  have d : 0 < (D:ℝ) := by norm_num [D]
  have p : 0 < (P:ℝ) := by norm_num [P]
  unfold payScale
  positivity

private lemma secant (r : Regular C) (p : Bool) (s l h a b : ℝ)
    (lo : 1 ≤ l) (hi : h ≤ 10) (use : cutoff p ≤ l) (le : a ≤ b)
    (e₁ : s-b/80 = l) (e₂ : s-a/80 = h) :
    ∃ A B : ℝ, 0 ≤ B ∧ A+B*((a+b)/2) = (C.f p l+C.f p h)/2 ∧
      ∀ z, a ≤ z → z ≤ b → C.f p (s-z/80) ≤ A+B*z := by
  have gl : l ≤ h := by linarith
  have fh := r.anti p l h lo gl hi
  rcases le.eq_or_lt with e|e
  · have el : l = h := by linarith
    refine ⟨C.f p l,0,le_rfl,by rw [el]; ring,?_⟩
    intro z zl zu
    rw [show s-z/80 = l by linarith,zero_mul,add_zero]
  let B := (C.f p l-C.f p h)/(b-a)
  have bp : 0 ≤ B := div_nonneg (sub_nonneg.mpr fh) (by linarith)
  have be : B*(b-a) = C.f p l-C.f p h := div_mul_cancel₀ _ (by linarith)
  refine ⟨C.f p h-B*a,B,bp,by linarith only [be],?_⟩
  intro z zl zu
  have bd := r.bend p l (s-z/80) h use (by linarith) (by linarith) hi
  rw [show h-l=(b-a)/80 by linarith,show h-(s-z/80)=(z-a)/80 by linarith,
    show s-z/80-l=(b-z)/80 by linarith] at bd
  apply le_of_mul_le_mul_left _ (show 0 < b-a by linarith)
  linarith only [bd,congrArg (fun t => t*(z-a)) be]

private lemma knotPair (reg : Regular C) (c : Panels C) (s : S.ok = true)
    (p : Bool) {x w : ℕ} (xl : 8000000 ≤ x) (xh : x+w < 80000000)
    (safe : p = false → 16000000 ≤ x) :
    (2*(D:ℝ)*P)*((C.f p (arg x)+C.f p (arg (x+w)))/2) ≤ signN p (S.chord p x w) := by
  have hp : (p || decide (16000000 ≤ x)) = true := by
    cases p
    · simp [safe rfl]
    · rfl
  have eq : signN p (S.chord p x w) =
      signN p (S.atPoint p x) + signN p (S.atPoint p (x+w)) := by
    rw [Sheet.chord,if_pos hp]
    cases p <;> simp [signN,add_comm]
  rw [eq]
  linarith only [quoteAt reg c s p xl (by omega) safe,
    quoteAt reg c s p (x:=x+w) (by omega) xh (fun h => (safe h).trans (Nat.le_add_right _ _))]

private lemma affinePrice (reg : Regular C) (c : Panels C) (s : S.ok = true)
    (p : Bool) {v x w : ℕ} (xl : 8000000 ≤ x) (vh : v ≤ 77734880)
    (a b : ℝ) (an : 0 ≤ a) (le : a ≤ b)
    (e₁ : arg v-b/80 = arg x) (e₂ : arg v-a/80 = arg (x+w)) :
    ∃ A B : ℝ, 0 ≤ B ∧
      (2*(D:ℝ)*P)*(A+B*((a+b)/2)) ≤ signN p (S.chord p x w) ∧
      ∀ u : ℕ, v ≤ u → u ≤ 77734880 →
        ∀ z : ℝ, a ≤ z → z ≤ b → charge C p u z ≤ A+B*z := by
  have lo : 1 ≤ arg x := by
    unfold arg
    have : (8000000:ℝ) ≤ x := by exact_mod_cast xl
    linarith
  have xh : x+w < 80000000 := by
    have : (v:ℝ) ≤ 77734880 := by exact_mod_cast vh
    unfold arg at e₂
    have h : ((x+w:ℕ):ℝ) < 80000000 := by linarith
    exact_mod_cast h
  have hi : arg (x+w) ≤ 10 := by
    unfold arg
    have h : ((x+w:ℕ):ℝ) < 80000000 := by exact_mod_cast xh
    linarith
  have reach (u : ℕ) (vl : v ≤ u) (uh : u ≤ 77734880) (z : ℝ) (zl : a ≤ z)
      (zu : z ≤ b) :
      1 ≤ arg v-z/80 ∧ arg v-z/80 ≤ arg u-z/80 ∧ arg u-z/80 ≤ 10 := by
    have p₁ : (v:ℝ) ≤ u := by exact_mod_cast vl
    have p₂ : (u:ℝ) ≤ 77734880 := by exact_mod_cast uh
    unfold arg at lo e₁ ⊢
    constructor
    · linarith
    constructor <;> linarith
  by_cases safe : p = false → 16000000 ≤ x
  · have use : cutoff p ≤ arg x := by
      cases p
      · have : (16000000:ℝ) ≤ x := by exact_mod_cast (safe rfl)
        norm_num [cutoff,arg]
        linarith
      · exact lo
    obtain ⟨A,B,bp,eq,sec⟩ := secant reg p (arg v) (arg x) (arg (x+w)) a b
      lo hi use le e₁ e₂
    refine ⟨A,B,bp,by rw [eq]; exact knotPair reg c s p xl xh safe,?_⟩
    intro u vl uh z zl zu
    obtain ⟨l,m,h⟩ := reach u vl uh z zl zu
    exact (reg.anti p _ _ l m h).trans (sec z zl zu)
  · simp only [Classical.not_imp,not_le] at safe
    obtain ⟨rfl,lt⟩ := safe
    refine ⟨0,0,le_rfl,by simp [signN,Sheet.chord,not_le.mpr lt],?_⟩
    intro u vl uh z zl zu
    obtain ⟨l,m,h⟩ := reach u vl uh z zl zu
    simp only [charge,Curves.f,Bool.false_eq_true,if_false,zero_mul,add_zero]
    exact neg_nonpos.mpr (reg.low _ (l.trans m) h)

private lemma signedMass {xs : List ℕ} (v : Valid xs) (p : Bool) (n : ℕ) :
    (W:ℝ)^xs.length * logMass xs * signN p n ≤
      signN p (boxMass p xs * n) := by
  obtain ⟨l,u⟩ := roundBox v
  cases p
  · simp only [signN,Bool.false_eq_true,if_false,Nat.cast_mul,mul_neg,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _)
  · simp only [signN,if_true,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)

/-- Directed enclosure for the actual product integrals. The function
level can change on every refined subpiece of the box. -/
theorem directed (reg : Regular C) (c : Panels C) (s : S.ok = true)
    (p : Bool) {m v : ℕ} {xs : List ℕ} (hm : 0 < m) (good : Valid xs)
    (lo : 8000000+(100000*m)*(xs.sum + xs.length) ≤ v) (hi : v ≤ 77734880)
    (level : List ℕ → ℕ)
    (levels : ∀ y ∈ grid m xs, v ≤ level y ∧ level y ≤ 77734880) :
    payScale xs.length * sumR (grid m xs)
      (fun y => run y (charge C p (level y)) 0) ≤
      signN p (boxCost S p (100000*m) v xs) := by
  let x := v - (100000*m)*(xs.sum+xs.length)
  let w := (100000*m)*xs.length
  have xl : 8000000 ≤ x := by unfold x; omega
  have xy : x + (100000*m)*(xs.sum+xs.length) = v := Nat.sub_add_cancel (by omega)
  have xy' : (x:ℝ)+(100000*m)*((xs.sum:ℝ)+xs.length) = v := by exact_mod_cast xy
  let a := (m:ℝ)*xs.sum
  let b := (m:ℝ)*((xs.sum:ℝ)+xs.length)
  have an : 0 ≤ a := by unfold a; positivity
  have ord : a ≤ b := by unfold a b; gcongr; simp
  have e₁ : arg v-b/80 = arg x := by unfold arg b; linarith
  have e₂ : arg v-a/80 = arg (x+w) := by
    unfold arg a w
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  obtain ⟨A,B,bp,hc,major⟩ := affinePrice reg c s p xl hi a b an ord e₁ e₂
  have q (y) : Continuous (charge C p (level y)) :=
    (reg.cont p).comp (show Continuous (fun z : ℝ => arg (level y)-z/80) by fun_prop)
  have bound := affineUpper hm good _ q A B bp
    (fun y hy => major (level y) (levels y hy).1 (levels y hy).2)
  rw [show midpoint m xs = (a+b)/2 by unfold midpoint a b; ring] at bound
  let z := S.chord p x w
  have s₁ := mul_le_mul_of_nonneg_left bound (payPos xs.length).le
  have n : 0 ≤ (W:ℝ)^xs.length * logMass xs :=
    mul_nonneg (by positivity) (boxNonneg good)
  have s₂ := mul_le_mul_of_nonneg_left hc n
  apply s₁.trans
  apply le_trans _ (signedMass good p z)
  unfold payScale z
  linarith only [s₂]

#print axioms payPos
#print axioms directed
end Gap287.G41.Price
