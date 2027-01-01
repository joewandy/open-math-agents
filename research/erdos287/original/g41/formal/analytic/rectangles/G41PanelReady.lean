import G41PanelBound
import G41PanelDials

noncomputable section G41DetectAccount

/-! Select a representative for each attained key. Its gcd estimates
and its log budget apply to the whole group, while coefficients,
multiplicities and phases are taken from the actual member. -/
namespace Gap287.G41.Detector.Sheet
open Double Invoice Chart Finset Real Slices
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

variable {A B K : Type} {X Q A₀ : ℝ} {k n : ℕ} {o : Bars (log X)}
    {grids : Finset (ℝ × ℝ)} {d : Panel A B} {u : Face} {f : Factors}

def factors (z : Cell d) : Factors :=
  let v := valid z
  ⟨d.one (i z),d.one (i' z),d.two (j z),d.two (j' z),
    d.onePos _ v.1,d.onePos _ v.2.2.1,d.twoPos _ v.2.1,d.twoPos _ v.2.2.2⟩

structure Account (o : Bars (log X)) (Q A₀ : ℝ) (grids : Finset (ℝ × ℝ))
    (d : Panel A B) where
  data : Face
  region : Region d data.δ data.α data.D data.C
  q : data.q = d.p.q.natAbs
  t : data.t = d.p.t.natAbs
  y : data.aux = aux d
  bounds : Extent X o Q grids data
  left : ∀ x ∈ d.left, |log (d.one x) - o.a| ≤ gap (log X)
  right : ∀ y ∈ d.right, |log (d.two y) - o.b| ≤ gap (log X)
  narrow : ∀ x ∈ d.left, ∀ y ∈ d.right, ∀ u ∈ d.left, ∀ v ∈ d.right, d.x x y ≤ 4 * d.x u v
  compare : ∀ x ∈ d.left, 2*data.C ≤ small X * d.one x * data.D
  cap : ∀ x ∈ d.left, ∀ y ∈ d.right, ‖d.weight x y‖*A₀ ≤ small X/2

namespace Account
variable (h : Account o Q A₀ grids d) (z : Cell d)

include h in
theorem size : (factors z).Sized o := by
  obtain ⟨x,y,v,w⟩ := valid z
  exact ⟨h.left _ x,h.left _ v,h.right _ y,h.right _ w,
    h.narrow _ x _ y _ v _ w,h.narrow _ v _ w _ x _ y⟩

theorem speed : h.data.scales (factors z) X := by
  let r := factors z
  have p : r.l ≤ r.u h.data.δ := Nat.le_of_dvd (r.up h.data.dp)
    (dvd_mul_of_dvd_right (Nat.dvd_lcm_left ..) _)
  have m : ((d.one (i z)):ℝ) ≤ 2*bin (r.u h.data.δ) := by
    change (r.l:ℝ) ≤ _
    exact_mod_cast p.trans (within (r.up h.data.dp)).2
  have v : 0 ≤ small X := (Nat.cast_nonneg _).trans h.bounds.fixed
  have y := h.data.positive
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  exact (h.compare _ (valid z).1).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m v) y.le).trans_eq
      (show small X*(2*bin (r.u h.data.δ))*h.data.D =
          2*(small X*bin (r.u h.data.δ)*h.data.D) by ring))

include h in
theorem paid_label (z₀ : 0 < A₀) (l : ℕ → ℂ) (hl : ∀ a, ‖l a‖ ≤ 1)
    {x : A} {y : B} (p : x ∈ d.left) (q : y ∈ d.right) :
    ‖scalar d (times A₀ l) x y‖ ≤ small X/2 := by
  rw [scalar,times,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos z₀]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right z₀.le (hl _)) (norm_nonneg _)).trans
    (h.cap _ p _ q)

def code := h.data.key (factors z)

def cert (t : Invoice.Scale k X)
    (s : log (Slices.size n) ≤ o.B+o.X-0.95*log X+Bars.margin (log X)) :=
  Face.certify t h.bounds (h.size z) (h.speed z) s

variable (t : Invoice.Scale k X)
    (s : log (Slices.size n) ≤ o.B+o.X-0.95*log X+Bars.margin (log X))

theorem assigned {d' : Panel A B} (h' : Account o Q A₀ grids d') (z' : Cell d')
    (eq : h'.code z' = h.code z) (z₀ : 0 < A₀)
    (l : ℕ → ℂ) (hl : ∀ a, ‖l a‖ ≤ 1) (G : ℤ → ℂ) (b : Bool) :
    let c := h.cert z t s
    ∃ p : Region d' c.Δ c.α c.height c.width,
      Chart.Aligned c n b G (row p z' n b (times A₀ l) G) := by
  intro c
  simp only [code,Face.key,Prod.mk.injEq] at eq
  obtain ⟨δ,α,⟨D,C⟩,Q',F',D',A',H',U',V'⟩ := eq
  have p : Region d' c.Δ c.α c.height c.width := by
    change Region d' h.data.δ h.data.α h.data.D h.data.C
    rw [← δ,← α,← D,← C]
    exact h'.region
  let a := factors z'
  obtain ⟨l₁,l₂,r₁,r₂⟩ := a.ratio o (h'.size z')
  obtain ⟨x,y,v,w⟩ := valid z'
  have m : c.A = bin a.top := A'.symm
  have g : c.G = bin a.g := H'.symm
  have j : c.U = (bin (a.u c.Δ):ℝ) := by
    change (bin ((factors z).u h.data.δ):ℝ) = (bin (a.u h.data.δ):ℝ)
    rw [δ] at U'
    exact congrArg Nat.cast U'.symm
  have j' : c.V = (bin a.v:ℝ) := congrArg Nat.cast V'.symm
  have u' : a.x.gcd a.y = a.g := pair_mod z'
  have h₀ : c.Q = bin d'.p.q.natAbs := by rw [← h'.q];exact Q'.symm
  have h₁ : c.F = bin d'.p.t.natAbs := by rw [← h'.t];exact F'.symm
  have h₂ : c.D = rootBin (aux d') := by rw [← h'.y];exact D'.symm
  refine ⟨p,rfl,?_,?_,?_,?_,?_,?_,rfl,?_,?_,primeTo p x y,primeTo p v w,
    _,_,rfl,h'.paid_label z₀ l hl x y,h'.paid_label z₀ l hl v w⟩
  · rw [m]
    exact ⟨l₁,l₂⟩
  · rw [m]
    exact ⟨r₁,r₂⟩
  · change c.G ≤ a.x.gcd a.y ∧ a.x.gcd a.y ≤ 4*c.G
    rw [u',g]
    have r := within a.gp
    omega
  · rw [h₀]
    exact mem_Icc.mpr (within (Int.natAbs_pos.mpr p.q.ne'))
  · rw [h₁]
    exact mem_Icc.mpr (within (Int.natAbs_pos.mpr p.t))
  · rw [h₂]
    exact mem_Icc.mpr (root_within (Int.natAbs_pos.mpr p.auxpos.ne'))
  · rw [j]
    exact level_hit (a.up c.delta)
  rw [j']
  exact level_hit a.vp

end Account
open Account

end Gap287.G41.Detector.Sheet
end G41DetectAccount

noncomputable section G41DetectPanelBound

/-! Uniform signed price. Pay the small keys, two Cauchy counts
and the full logarithmic rounding error. No gcd from the short
variables is assumed to be one. -/
namespace Gap287.G41.Detector.Sheet
open Double Invoice Chart Finset Real Slices
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {A B K : Type} {S : Finset K} {P : K → Panel A B}
    {X Q A₀ W R : ℝ} {k m n : ℕ} {o : Bars (log X)}
    {grids : Finset (ℝ × ℝ)} {G : ℤ → ℂ} {l : ℕ → ℂ}
    (t : Invoice.Scale k X)
    (q : 0 < Q) (u : 0 < A₀) (w : (grids.card:ℝ) ≤ small X^2)
    (z : ∀ i ∈ S, Account o Q A₀ grids (P i))
    (hl : ∀ a, ‖l a‖ ≤ 1)

def chosen (z : ∀ i ∈ S, Account o Q A₀ grids (P i)) (x : Item S P) :=
  (z x.1.val x.1.property).code (hereAt S P x)

include t q u w z hl in
theorem placed_all
    (s : log (size n) ≤ o.B+o.X-0.95*log X+Bars.margin (log X)) (b : Bool) (G : ℤ → ℂ) :
    Ready X (small X^12) (Face.fee o Q) n b (times A₀ l) G S P := by
  refine ⟨PanelKey,chosen z,?_,?_⟩
  · apply le_trans _ (reserve_count t w)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    let c := z x.1.val x.1.property
    let a := hereAt S P x
    exact Face.placed t c.bounds (c.size a) (c.speed a) s
  intro x
  let c := z x.1.val x.1.property
  let a := hereAt S P x
  refine ⟨c.cert a t s,Face.paid t c.bounds (c.size a) (c.speed a) s q,?_⟩
  intro y r
  exact c.assigned a t s (z y.1.val y.1.property) (hereAt S P y) r u l hl G b

def Allowed (o : Bars (log X)) (W : ℝ) :=
  log (2*W) ≤ o.B+o.X-0.95*log X+Bars.margin (log X)

theorem allowed {b : ℕ × Bool} (r : Allowed o W) (y : b ∈ bands W) :
    log (size b.1) ≤ o.B+o.X-0.95*log X+Bars.margin (log X) := by
  exact (Real.log_le_log (Nat.cast_pos.mpr (size_pos b.1))
    ((size_hi b.1).trans (mul_le_mul_of_nonneg_left (selected y) (by norm_num)))).trans r

include t in
theorem few (r : Allowed o W) :
    ((bands W).card:ℝ) ≤ small X := by
  by_cases v : 1 ≤ W
  · apply (nBands v).trans
    have p := zero_lt_one.trans_le v
    have a : log W ≤ log (2*W) := Real.log_le_log p (by linarith)
    unfold Allowed Bars.margin at r
    linarith only [t.logCost,t.huge,a,r,o.high,o.split]
  rw [bands,ite_eq_right v,card_empty,Nat.cast_zero]
  exact t.sp.le

def globalCost (o : Bars (log X)) (Q A₀ : ℝ) :=
  small X^14 * Face.fee o Q / A₀^2

include t q u w z hl in
theorem packet_bound (a : Allowed o W) (p : 0 ≤ R) (c : R ≤ small X^2)
    (g : SmoothFactor W R G) (r : Tickets S P m) (h : (m:ℝ) ≤ small X) :
    (∑ i ∈ S, ((P i).signed (3*W) l (fun d => omega W d * G d)).re) ≤
       globalCost o Q A₀ := by
  apply (signed_price t p c (show Soft W R G from g) r h (Face.fee_ge o q) u
    (fun b hb => placed_all t q u w z hl (allowed a hb) b.2 G)).trans
  have f := Face.fee_ge o q
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (few t a) 2) (by positivity)).trans_eq
      (by unfold globalCost;ring)

end Gap287.G41.Detector.Sheet
end G41DetectPanelBound
