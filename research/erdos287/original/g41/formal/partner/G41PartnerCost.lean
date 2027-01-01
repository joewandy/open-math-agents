import G41Odds
import G41Tilt
import G41RosserReturn
import G41RosserScale
import G41Scalars
import G41Canonical

/-! Values of the two short comparisons in the independent residue model.
Every hit set is charged against the same two-mark polynomial square. -/
noncomputable section
namespace Gap287.G41.Partner
open Finset Rosser Price
open scoped Classical
set_option maxHeartbeats 2200000

def S (a : Main.Data) (v : ℕ) := short (Setup.Z a.b.k) v a.v
def L (a : Main.Data) (v : ℕ) (z : ℝ) := long (Setup.Z a.b.k) v a.v z

def W (a : Main.Data) (i j : ℕ) (H : Finset ℕ) :=
  (1 / (a.w*a.v))^2 * (Tilt.hitModel a.b.k a.v a.R {i,j} H / a.I^a.b.k)

def top (a : Main.Data) (v i j : ℕ) :=
  Odds.cost (S a v) (W a i j) (Odds.U (S a v) (shortLevel a.v))
def difference (a : Main.Data) (v i j : ℕ) :=
  Odds.cost (S a v) (W a i j) (Odds.Δ (S a v) (shortLevel a.v))

variable {a : Main.Data} {v i j : ℕ} {C : Curves} {c z d : ℝ}

theorem control (u : Univariate.Estimates a)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j) :
    Odds.Control (S a v) a.b.k (W a i j) := by
  have kp := a.b.kLower
  have kp' : 1 ≤ a.b.k := le_trans (by decide) kp
  have large (p) (h : p ∈ S a v) : a.b.k < p := by
    apply lt_of_le_of_lt _ (blockSpec.mp h).2.1
    apply le_trans _ (Setup.belowZ a.b.size)
    simpa using Nat.pow_le_pow_right kp' (show 1 ≤ 902*a.b.k by omega)
  have ip' : 0 ≤ a.I^a.b.k := pow_nonneg (zero_le_one.trans u.IJ.1) _
  refine ⟨large,le_trans (by decide) kp,?_,?_⟩
  · intro H sub
    exact mul_nonneg (sq_nonneg _) (div_nonneg
      (Tilt.pair u hi hj ne (fun p hp => large p (sub hp))).1 ip')
  intro H sub
  have b := (Tilt.pair u hi hj ne (fun p hp => large p (sub hp))).2
  rw [W,W,Tilt.empty,mul_left_comm (Odds.factor _ _),← mul_div_assoc (Odds.factor _ _)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b ip') (sq_nonneg _)

structure Short (a : Main.Data) (v i j : ℕ) : Prop where
  main : 0.99999999*a.d^2 ≤ top a v i j
  cap : top a v i j ≤ 1.00000112*a.d^2
  pos : 0 ≤ difference a v i j
  cost : difference a v i j ≤ 0.00000111*a.d^2

theorem shortBounds (u : Univariate.Estimates a)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j)
    (e : Normalized C c)
    (h : Density (S a v) (Odds.after a.b.k) (small a.v)) :
    Short a v i j := by
  have dif := e.shortDifference u.h.vp h
  rw [ratio,ratio,← sub_div] at dif
  have cap := (div_le_iff₀ (blockPos h)).mp dif
  obtain ⟨m,t,r,x⟩ := Odds.transfer (control u hi hj ne) h.pr _ cap
  have w : |W a i j ∅-a.d^2| ≤ 0.00000001*a.d^2 := by
    rw [W,Tilt.empty]
    exact Scalars.pair u hi hj ne
  obtain ⟨l,b⟩ := abs_le.mp w
  unfold delta at t x
  refine ⟨?_,?_,r,?_⟩
  · exact le_trans (by linarith only [l]) m
  · exact t.trans (by linarith only [b,sq_nonneg a.d])
  · exact x.trans (by linarith only [b,sq_nonneg a.d])

/-- The outer coefficients include both short avoidance and one
conversion from ordinary prime density. The long weights are unnormalized. -/
def fixed (a : Main.Data) (v : ℕ) :=
  a.w*a.v * survival (S a v) Odds.prior

def upper (a : Main.Data) (v i j : ℕ) (z d : ℝ) :=
  fixed a v * top a v i j * weight (L a v z) true (d*a.v) Odds.prior

def lower (a : Main.Data) (v i j : ℕ) (z d : ℝ) :=
  fixed a v * top a v i j * weight (L a v z) false (d*a.v) Odds.prior -
    fixed a v * difference a v i j * weight (L a v z) true (d*a.v) Odds.prior

def scale (a : Main.Data) (v : ℕ) (z c : ℝ) :=
  fixed a v * survival (L a v z) Odds.prior * z * c

def curve (a : Main.Data) (v : ℕ) (up : Bool) (z d c : ℝ) :=
  ratio (L a v z) up (d*a.v) Odds.prior / c

structure Product (a : Main.Data) (v : ℕ) (c : ℝ) : Prop where
  short : Density (S a v) (Odds.after a.b.k) (small a.v)
  long : ∀ z, 1/34 ≤ z → z ≤ 1/4 → Density (L a v z) Odds.prior (z*a.v)
  close : ∀ z, 1/34 ≤ z → z ≤ 1/4 → |scale a v z c - 1| ≤ 0.000000001

structure Budget (a : Main.Data) (v i j : ℕ) (C : Curves) (c : ℝ) : Prop where
  law : Normalized C c
  vp : 0 < a.v
  size : Product a v c
  localCost : Short a v i j

theorem budget (u : Univariate.Estimates a)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j)
    (e : Normalized C c) (p : Product a v c) :
    Budget a v i j C c :=
  ⟨e,u.h.vp,p,shortBounds u hi hj ne e p.short⟩

theorem identity (h : Budget a v i j C c) (zl : 1/34 ≤ z) (zu : z ≤ 1/4)
    (b : Bool) (d : ℝ) :
    scale a v z c * curve a v b z d c =
    fixed a v * weight (L a v z) b (d*a.v) Odds.prior * z := by
  have pos : 0 < survival (L a v z) Odds.prior := blockPos (h.size.long _ zl zu)
  have cp := h.law.cp
  unfold scale curve ratio
  field_simp

theorem minScale (e : Normalized C c) : 0.5 ≤ c := by
  have y := e.flat (x := 1) le_rfl (by norm_num)
  rw [one_mul] at y
  have p := (e.balance e.cp e.limit (x := 1) le_rfl).2
  rw [y] at p
  linarith only [p]

theorem compareLong (h : Budget a v i j C c) (zl : 1/34 ≤ z) (zu : z ≤ 1/4)
    (dom : 2*z ≤ d) :
    curve a v true z d c ≤ C.U (d/z)+0.00000002 ∧
    C.L (d/z)-0.00000002 ≤ curve a v false z d c := by
  have zp : 0 < z := lt_of_lt_of_le (by norm_num) zl
  have r := h.size.long _ zl zu
  have up := h.law.longUpper h.vp r zp (by linarith : z ≤ d)
  have lo := h.law.longLower h.vp r zp dom
  unfold E at up lo
  unfold curve L
  rw [div_le_iff₀ h.law.cp,le_div_iff₀ h.law.cp]
  constructor <;> linarith only [minScale h.law,up,lo]

theorem range (e : Normalized C c) {x : ℝ} (l : 2 ≤ x) (r : x ≤ 10) :
    0 ≤ C.L x ∧ C.L x ≤ C.U x ∧ C.U x ≤ 1 := by
  have le : 1 ≤ x := by linarith
  have small : C.U x ≤ C.U 2 := e.anti true (by norm_num) l
  exact ⟨lowerNonneg e.chart x le r,e.gap le,
    by linarith only [small,e.flat (x := 2) (by norm_num) (by norm_num)]⟩

theorem scaled {T D s m : ℝ} (mp : 0 ≤ m) (l : 0.99999999*m ≤ T)
    (u : T ≤ 1.00000112*m) (dl : 0 ≤ D) (du : D ≤ 0.00000111*m)
    (r : |s-1| ≤ 0.000000001) :
    0.99999998*m ≤ s*T ∧ s*T ≤ 1.00000113*m ∧ 0 ≤ s*D ∧ s*D ≤ 0.00000112*m := by
  obtain ⟨a,b⟩ := abs_le.mp r
  have lo : 0.999999999 ≤ s := by linarith only [a]
  have hi : s ≤ 1.000000001 := by linarith only [b]
  have sp : 0 ≤ s := by linarith only [lo]
  have tp : 0 ≤ T := le_trans (by positivity) l
  refine ⟨?_,?_,mul_nonneg sp dl,?_⟩
  · exact le_trans (by linarith only [mp]) (mul_le_mul lo l (by positivity) sp)
  · exact le_trans (mul_le_mul hi u tp (by norm_num)) (by linarith only [mp])
  · exact le_trans (mul_le_mul hi du dl (by norm_num)) (by linarith only [mp])

theorem absorb {T D m F f U R : ℝ} (mp : 0 ≤ m) (l : 0.99999998*m ≤ T)
    (u : T ≤ 1.00000113*m) (dl : 0 ≤ D) (du : D ≤ 0.00000112*m)
    (fp : 0 ≤ f) (fl : f ≤ F) (Fq : F ≤ 1)
    (up : U ≤ F+0.00000002) (lo : f-0.00000002 ≤ R) :
    T*U ≤ (F+0.000004)*m ∧
      (f-0.000004)*m ≤ T*R-D*U := by
  have tp : 0 ≤ T := le_trans (by positivity) l
  have uh := mul_le_mul_of_nonneg_left up tp
  have ch := mul_le_mul_of_nonneg_right u (fp.trans fl)
  have cap := mul_le_mul_of_nonneg_right Fq mp
  have dh := mul_le_mul_of_nonneg_left up dl
  have dc := mul_le_mul_of_nonneg_right du (fp.trans fl)
  have low := mul_le_mul_of_nonneg_left lo tp
  have gain := mul_le_mul_of_nonneg_right l fp
  constructor
  · linarith only [mp,uh,ch,cap,u]
  · linarith only [mp,dh,dc,cap,du,u,low,gain,mul_le_mul_of_nonneg_right fl mp]

theorem bounds (h : Budget a v i j C c) (zl : 1/34 ≤ z) (zu : z ≤ 1/4)
    (dom : 2*z ≤ d) (late : d ≤ 10*z) :
    upper a v i j z d ≤ (C.U (d/z)/z + 0.00015)*a.d^2 ∧
    (C.L (d/z)/z - 0.00015)*a.d^2 ≤ lower a v i j z d := by
  have zp : 0 < z := lt_of_lt_of_le (by norm_num) zl
  obtain ⟨l,u,r,q⟩ := h.localCost
  obtain ⟨m,b,k,g⟩ := scaled (sq_nonneg _) l u r q (h.size.close _ zl zu)
  obtain ⟨f,jj,F⟩ := range h.law ((le_div_iff₀ zp).mpr dom) ((div_le_iff₀ zp).mpr late)
  obtain ⟨up,lo⟩ := compareLong h zl zu dom
  obtain ⟨e,n⟩ := absorb (sq_nonneg _) m b k g f jj F up lo
  rw [mul_right_comm _ (top a v i j),identity h zl zu] at e
  rw [mul_right_comm _ (top a v i j),mul_right_comm _ (difference a v i j),
    identity h zl zu,identity h zl zu] at n
  have err := mul_le_mul_of_nonneg_right zl (sq_nonneg a.d)
  rw [upper,lower]
  constructor
  · apply le_of_mul_le_mul_right _ zp
    rw [mul_right_comm (_+_),add_mul,div_mul_cancel₀ _ zp.ne']
    linarith only [e,err,sq_nonneg a.d]
  · apply le_of_mul_le_mul_right _ zp
    rw [mul_right_comm (_-_),sub_mul,div_mul_cancel₀ _ zp.ne']
    linarith only [n,err,sq_nonneg a.d]

#print axioms control
#print axioms shortBounds
#print axioms budget
#print axioms identity
#print axioms minScale
#print axioms compareLong
#print axioms range
#print axioms scaled
#print axioms absorb
#print axioms bounds
end Gap287.G41.Partner
