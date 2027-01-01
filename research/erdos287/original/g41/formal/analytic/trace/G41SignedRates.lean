import G41SignedCost
import G41SignedLoss
import G41SignedChart

noncomputable section G41DetectWidth

/-! Derived input bounds on the actual signed frequency table.
Only the unavoidable positive windows are used here. The sign of
the removed frequency is stored in the common integer coefficient. -/
namespace Gap287.G41.Detector.Chart
open Finset Real Gap287.G41.Norm Spacing Invoice
open scoped Classical
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j : ℕ}
    {Z M N κ G X : ℝ}

def products {Δ : ℕ} (L : Chart Δ α) (j : ℕ) := (L.terms j).image Term.p

structure Width (s : Column.Sizes) (α : ℤ) (L : Chart s.Δ α) (X : ℝ) : Prop where
  a : (s.A:ℝ) ≤ X
  d : (s.D:ℝ) ≤ X
  f : (s.F:ℝ) ≤ X
  δ : (s.Δ:ℝ) ≤ X
  coeff : (s.α:ℝ) ≤ X
  j : (s.J:ℝ) ≤ X
  length : 16*(s.J:ℝ)*s.D^2 ≤ s.A
  lo : ∀ i ∈ L.set, s.A ≤ 8*(L.row i).x ∧ s.A ≤ 8*(L.row i).y
  zero : ∀ i ∈ L.set, (L.row i).f.f 0 = 0 ∧ (L.row i).f.g 0 = 0

theorem in_freq (Z : ℝ) (p : 0 ≤ Z) (h : ℤ) :
    h ∈ Spacing.freq Z ↔ 0 < |(h:ℝ)| ∧ |(h:ℝ)| ≤ Z := by
  rw [Spacing.freq,mem_erase,mem_Icc,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,
    Nat.cast_pos,Int.natAbs_pos,← Nat.le_floor_iff p]
  omega

variable (p : Params s α L Z M N κ) (w : Width s α L X)
include p w in
theorem ready_terms (j : ℕ) :
    Prepared s.Δ α (L.terms j) (L.products j) (2*s.J) (s.D^2) (2*s.F) 4 := by
  refine ⟨fun _ h => L.legitimate h,?_,?_,?_⟩
  · rintro _ hh
    refine ⟨mem_image_of_mem _ hh,?_⟩
    obtain ⟨a,h,rfl⟩ := mem_image.mp hh
    have d := (L.kept h).1
    have r := (mem_Icc.mp (p.ranges a.1 d).2.1).2
    rw [in_freq _ (by positivity)]
    change 0 < |(((L.row a.1).t:ℤ):ℝ)| ∧ |(((L.row a.1).t:ℤ):ℝ)| ≤ _
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact ⟨Nat.cast_pos.mpr (L.row a.1).tp,by exact_mod_cast r⟩
  · rintro b hb
    obtain ⟨a,h,rfl⟩ := mem_image.mp hb
    obtain ⟨v,q,r,_,_,nz⟩ := L.kept h
    have e := p.test a.1 v
    have t := w.zero a.1 v
    change (a.2.1,a.2.2) ∈ _
    rw [mem_product,in_freq _ (by positivity),in_freq _ (by positivity)]
    refine ⟨⟨abs_pos.mpr ?_,e.lo _ q⟩,⟨abs_pos.mpr ?_,e.hi _ r⟩⟩
    · exact Int.cast_ne_zero.mpr fun k => nz (by rw [coeffAt,k,t.1,zero_mul,zero_mul])
    · exact Int.cast_ne_zero.mpr fun k => nz (by rw [coeffAt,k,t.2,mul_zero,zero_mul])
  · rintro b hb
    obtain ⟨a,h,rfl⟩ := mem_image.mp hb
    obtain ⟨v,q,_⟩ := L.kept h
    have l := mem_Icc.mp (p.ranges a.1 v).2.2.1
    have r := mem_Icc.mp (p.ranges a.1 v).2.2.2
    refine ⟨(p.test a.1 v).lo _ q,?_⟩
    change (s.D:ℝ)^2 ≤ ↑((L.row a.1).d₁*(L.row a.1).d₂) ∧
      (((L.row a.1).d₁*(L.row a.1).d₂:ℕ):ℝ) ≤ (↑(4:ℕ):ℝ)*(s.D:ℝ)^2
    have c := Nat.mul_le_mul l.1 r.1
    have b := Nat.mul_le_mul l.2 r.2
    rw [mul_one] at b c
    exact_mod_cast And.intro c b

include p w in
theorem ready_products (g : ∀ i ∈ L.set, let a := L.row i
      G ≤ (a.x.gcd a.y:ℝ) ∧ (a.x.gcd a.y:ℝ) ≤ 4*G) (gp : 1 ≤ G)
    (x : Products) (hx : x ∈ L.products j) :
    Spacing.Block ((s.A:ℝ)/8) G 16 x := by
  obtain ⟨a,h,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  have d := (L.kept hb).1
  have lo := w.lo b.1 d
  have hi := p.geometry b.1 d
  have e := g b.1 d
  change (s.A:ℝ)/8 ≤ (L.row b.1).x ∧ ((L.row b.1).x:ℝ) ≤ 16*((s.A:ℝ)/8) ∧
    (s.A:ℝ)/8 ≤ (L.row b.1).y ∧ ((L.row b.1).y:ℝ) ≤ 16*((s.A:ℝ)/8) ∧ _
  have l₁ : (s.A:ℝ) ≤ 8*(L.row b.1).x := by exact_mod_cast lo.1
  have l₂ : (s.A:ℝ) ≤ 8*(L.row b.1).y := by exact_mod_cast lo.2
  have u₁ : ((L.row b.1).x:ℝ) ≤ 2*s.A := by exact_mod_cast hi.1
  have u₂ : ((L.row b.1).y:ℝ) ≤ 2*s.A := by exact_mod_cast hi.2.1
  exact ⟨by linarith only [l₁],by linarith only [u₁],by linarith only [l₂],
    by linarith only [u₂],e.1,e.2.trans (by linarith only [gp])⟩

end Gap287.G41.Detector.Chart
end G41DetectWidth

noncomputable section G41DetectFactor

/-! Charge all splittings, auxiliary rotators and labelled
factorisations to the one explicit divisor allowance. -/
namespace Gap287.G41.Detector.Chart
open Finset Real Gap287.G41.Norm Spacing Invoice
open scoped Classical
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j k : ℕ}
    {Z M N κ G X : ℝ}
    (p : Params s α L Z M N κ) (w : Width s α L X) (t : Invoice.Scale k X)

include t in
theorem charge_range {n : ℕ} (hn : n ≤ 100) :
    X^n ≤ X^(10*k) := by
  have m := t.kp
  exact pow_le_pow_right₀ t.x (by omega)

include p w t in
theorem supported (g : ∀ i ∈ L.set, let a := L.row i
      G ≤ (a.x.gcd a.y:ℝ) ∧ (a.x.gcd a.y:ℝ) ≤ 4*G) (gp : 1 ≤ G) (j : ℕ) :
    Paid s.Δ α (L.terms j) (L.products j) (2*s.J) (allowance X) := by
  have jp : 1 ≤ 2*(s.J:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast (show 1 ≤ s.J from s.jp))
  have x := t.pos
  have two (a : ℝ) (l : 0 ≤ a) (h : a ≤ X) : 2*a ≤ X^2 :=
    (mul_le_mul (t.long (by norm_num)) h l x.le).trans_eq (by ring)
  have aa : 16*((s.A:ℝ)/8) ≤ X^2 :=
    (show 16*((s.A:ℝ)/8) = 2*s.A by ring).le.trans (two _ (by positivity) w.a)
  have b := two _ (by positivity) w.j
  have e : 2*(16*((s.A:ℝ)/8))*(2*s.J) ≤ X^5 := by
    apply (mul_le_mul (mul_le_mul (t.long (by norm_num)) aa (by positivity) x.le) b
      (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  apply Norm.scale t.kp t.start (ready_terms p w j) (ready_products p w g gp) jp
    (by positivity)
  · exact aa.trans (charge_range t (by decide))
  · apply (mul_le_mul w.δ (pow_le_pow_left₀ (by positivity) aa 2)
      (by positivity) x.le).trans
    rw [← pow_mul,← pow_succ']
    exact charge_range t (by decide)
  · exact e.trans (charge_range t (by decide))
  · rw [p.abs]
    have z := two _ (by positivity) w.f
    apply (mul_le_mul (mul_le_mul w.coeff z (by positivity) x.le) e (by positivity)
      (by positivity)).trans
    exact (show X*X^2*X^5 = X^8 by ring).le.trans (charge_range t (by decide))

include t in
theorem absolute {n : ℕ} (h : (n:ℝ) ≤ X^8) : n.divisors.card ≤ allowance X := by
  apply Nat.le_floor
  simpa only [Real.one_rpow,mul_one] using Divisors.fourier (n:=n) t.kp t.start
    (le_refl (1:ℝ)) (by simpa only [one_pow,mul_one] using (h.trans (charge_range t (by decide))))

include t in
theorem allowance_cost : (allowance X:ℝ) ≤ small X :=
  (Nat.floor_le (Real.rpow_nonneg t.pos.le _)).trans
    (Real.rpow_le_rpow_of_exponent_le t.x (by norm_num [eta]))

include p w t in
theorem factors_paid : factors (s:=s) L (allowance X) := by
  intro i hi
  obtain ⟨l,r,_⟩ := p.geometry i hi
  have x := t.pos
  have z : ((2*s.A:ℕ):ℝ) ≤ X^2 := by
    push_cast
    exact (mul_le_mul (t.long (by norm_num)) w.a (by positivity) x.le).trans_eq (by ring)
  have a := (Nat.cast_le.mpr l).trans z
  have b := (Nat.cast_le.mpr r).trans z
  have c := pow_le_pow_right₀ t.x (by decide : 2 ≤ 8)
  refine ⟨absolute t (a.trans c),absolute t (b.trans c),absolute t ?_⟩
  push_cast
  apply (mul_le_mul (mul_le_mul w.δ a (by positivity) x.le) b (by positivity)
    (by positivity)).trans
  exact (show X*X^2*X^2 = X^5 by ring).le.trans (pow_le_pow_right₀ t.x (by decide))

end Gap287.G41.Detector.Chart
end G41DetectFactor

noncomputable section G41DetectNorm

/-! Common cost of the determinant energy, with the actual divisor
counts and all pointwise factors on the same row labels. -/
namespace Gap287.G41.Detector.Chart
open Finset Gap287.G41.Norm Spacing Invoice Gap287.Signed
open scoped Classical
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j k m : ℕ}
    {Z M N κ G X U V : ℝ}
    (p : Params s α L Z M N κ) (w : Width s α L X) (t : Invoice.Scale k X)

structure Family (s : Column.Sizes) (α : ℤ) (L : Chart s.Δ α) (G X : ℝ) (m : ℕ) : Prop where
  gp : 1 ≤ G
  sp : 1 ≤ s.G
  gc : ∀ i ∈ L.set, let a := L.row i
      G ≤ (a.x.gcd a.y:ℝ) ∧ (a.x.gcd a.y:ℝ) ≤ 4*G
  mult : L.Multiplicity m
  cap : (m:ℝ) ≤ small X
  left : ∀ i ∈ L.set, ∀ h ∈ (L.row i).f.I, ‖(L.row i).f.f h‖ ≤ small X
  right : ∀ i ∈ L.set, ∀ h ∈ (L.row i).f.K, ‖(L.row i).f.g h‖ ≤ small X

def baseline (s : Column.Sizes) (X : ℝ) : ℝ :=
  small X^48 * s.G * s.F * s.A^2 * s.J^2

theorem baseline_pos (s : Column.Sizes) (X : ℝ) : 0 ≤ baseline s X := by
  unfold baseline
  positivity

variable (h : Family s α L G X m)

include h t in
theorem coeff_cap {a : L.Address} (e : a ∈ L.live j) :
    ‖L.coeffAt j a‖ ≤ small X^3 := by
  obtain ⟨b,c,d,_⟩ := L.kept e
  have u := h.left _ b _ c
  have v := h.right _ b _ d
  have y : ‖(Slices.taper j ((L.value a:ℝ) / Slices.T j):ℂ)‖ ≤ small X := by
    have z := Slices.bound j 0 (by decide) ((L.value a:ℝ) / Slices.T j)
    rw [iteratedDeriv_zero,pow_zero,mul_one] at z
    exact z.trans (t.up (by norm_num))
  rw [coeffAt,norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul u v (norm_nonneg _) t.sp.le) y
    (norm_nonneg _) (by have := t.sp;positivity)).trans_eq (by ring)

def factor (X : ℝ) (m : ℕ) (J : ℕ) : ℝ :=
  16*(16:ℝ)^3*(1+2*4^2*16)*4*((m:ℝ)*small X^3)^2*
    (allowance X:ℝ)^16*2*(1+Real.log (2*J))

include t h w in
theorem fac :
    factor X m s.J ≤ small X^48 * s.G := by
  have x := t.pos
  have b := t.sp
  have jp : 0 < (s.J:ℝ) := Nat.cast_pos.mpr s.jp
  have hl : 1+Real.log (2*s.J) ≤ small X := by
    apply t.little_log (by positivity)
    exact (mul_le_mul (t.long (by norm_num)) w.j (by positivity) x.le).trans
      (by rw [← sq]; exact pow_le_pow_right₀ t.x (by decide))
  have pos := Real.log_nonneg (show 1 ≤ 2*(s.J:ℝ) from
    one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast (show 1 ≤ s.J from s.jp)))
  have z : 16*(16:ℝ)^3*(1+2*4^2*16)*4 ≤ small X := t.up (by norm_num)
  have v := h.cap
  have y := allowance_cost t
  have q := t.up (show (2:ℝ) ≤ 10^60 by norm_num)
  unfold factor
  calc
    _ ≤ small X*(small X*small X^3)^2*small X^16*small X*small X := by gcongr
    _ = small X^27 := by ring
    _ ≤ small X^48 := pow_le_pow_right₀ t.low (by decide)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (by exact_mod_cast h.sp)

include p w t h in
theorem cost (j : ℕ) (b : Bool) (U V : ℝ) :
    energy (Slices.T j) U V b (L.dictionary j) ≤ baseline s X := by
  have a : 0 < (s.A:ℝ) := Nat.cast_pos.mpr s.ap
  have d : 0 < (s.D:ℝ) := Nat.cast_pos.mpr s.dp
  have sp := t.sp
  have u : 1 ≤ 2*(s.J:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast (show 1 ≤ s.J from s.jp))
  have y := L.energy_paid (Slices.T j) U V j b (ready_terms p w j)
    (supported p w t h.gc h.gp j) h.mult (by positivity : 0 ≤ small X^3)
    (fun _ e => coeff_cap t h e) (by positivity : 0 < (s.A:ℝ)/8) h.gp
    (by norm_num : (0:ℝ) < 16) (ready_products p w h.gc h.gp) (by positivity)
    u (by positivity) (by decide) (by linarith only [w.length])
  apply y.trans
  have e := mul_le_mul_of_nonneg_right (fac w t h)
    (show 0 ≤ (s.F:ℝ)*(s.A:ℝ)^2*(s.J:ℝ)^2 by positivity)
  calc
    _ = factor X m s.J * ((s.F:ℝ)*(s.A:ℝ)^2*(s.J:ℝ)^2) /16 := by
      unfold factor
      push_cast
      ring
    _ ≤ (small X^48 * s.G) * ((s.F:ℝ)*(s.A:ℝ)^2*(s.J:ℝ)^2) /16 :=
      div_le_div_of_nonneg_right e (by norm_num)
    _ = baseline s X/16 := by unfold baseline;ring
    _ ≤ _ := div_le_self (baseline_pos ..) (by norm_num)

end Gap287.G41.Detector.Chart
end G41DetectNorm

noncomputable section G41DetectScale

/-! Choose the same overhead for every geometric annulus and
every dyadic output of this determinant group. -/
namespace Gap287.G41.Detector.Chart
open Finset Gap287.G41.Norm Invoice Gap287.Signed
open Gap287.G41.Detector.Chart.Place
open scoped Classical
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j k m : ℕ}
    {Z M N κ G X U V R : ℝ}
    (p : Params s α L Z M N κ) (w : Width s α L X) (t : Invoice.Scale k X)
    (h : Family s α L G X m)

structure Normal (s : Column.Sizes) (Z M N κ X : ℝ) : Prop where
  v : s.V = small X^30
  z : s.Z = small X
  t : s.T = small X
  α : (s.α:ℝ) ≤ small X
  δ : (s.Δ:ℝ) ≤ small X
  speed : Z ≤ small X^4
  left : M ≤ small X^2
  right : N ≤ small X^2
  k : κ ≤ small X

variable (y : Normal s Z M N κ X)

include p t w h y in
theorem fit : Fit s α L G M N κ (allowance X) m := by
  refine ⟨(t.up (by norm_num)).trans y.z.ge,factors_paid p w t,h.mult,h.gc,?_⟩
  have a := allowance_cost t
  have b := h.cap
  have x := t.sp
  have a₁ := p.mp
  have a₂ := p.np
  have a₃ := zero_le_one.trans p.kp
  have b₁ := y.left
  have b₂ := y.right
  have b₃ := y.k
  have z := t.up (show (1024:ℝ) ≤ 10^60 by norm_num)
  have u := t.up (show (10:ℝ)^21 ≤ 10^60 by norm_num)
  have v := t.up (show (32:ℝ) ≤ 10^60 by norm_num)
  rw [y.v,bill,limit]
  push_cast
  apply le_trans _ (pow_le_pow_right₀ t.low (by decide : 25 ≤ 30))
  let e := small X
  calc
    _ ≤ (e^4*e)^2 * (e * (e^2*e^2*e) * (e^2*e^2*e) * (e*e)^2) := by
        unfold e
        gcongr
    _ = _ := by unfold e; ring

def source (s : Column.Sizes) (X Z : ℝ) : ℝ :=
  20 * (2 * ((3584000 * s.V * s.α * s.G * s.T^5 * s.Δ * small X * s.Z^4 *
    s.F * s.A^2 * s.J^2) * Z^4 * Z^(67/32:ℝ)))

include t y in
theorem source_paid (z : 1 ≤ Z) : source s X Z ≤ common X * baseline s X := by
  have e := t.sp
  have f := zero_lt_one.trans_le z
  have q : Z^(67/32:ℝ) ≤ Z^3 :=
    (Real.rpow_le_rpow_of_exponent_le z
      (by norm_num : (67/32:ℝ) ≤ (↑(3:ℕ):ℝ))).trans_eq (Real.rpow_natCast _ 3)
  have a := y.α
  have d := y.δ
  have r := y.speed
  have u := t.up (show (3584000:ℝ) ≤ 10^60 by norm_num)
  have v := t.up (show (20:ℝ) ≤ 10^60 by norm_num)
  have w₁ := t.up (show (2:ℝ) ≤ 10^60 by norm_num)
  let b := small X
  unfold source
  rw [y.v,y.z,y.t]
  have h : Z^(67/32:ℝ) ≤ (small X^4)^3 := q.trans (pow_le_pow_left₀ f.le r 3)
  calc
    _ ≤ b * (b * ((b*b^30*b*s.G*b^5*b*b*b^4*s.F*s.A^2*s.J^2)*(b^4)^4*(b^4)^3)) := by
      unfold b
      gcongr
    _ = b^73 * ((s.G:ℝ)*s.F*s.A^2*s.J^2) := by ring
    _ ≤ b^176 * ((s.G:ℝ)*s.F*s.A^2*s.J^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t.low (by decide)) (by positivity)
    _ = _ := by unfold Invoice.common baseline b;ring

end Gap287.G41.Detector.Chart
end G41DetectScale

noncomputable section G41DetectCharge

/-! A geometric sum for each sign. The fixed-height case has no
exceptional trace condition. At larger height we pay the same
joint estimate for every nonempty frequency annulus. -/
namespace Gap287.G41.Detector.Chart
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI.CorrectedBound
open Erdos287.DIAverage Erdos287.DIMellin Finset
open Gap287.Signed ClassicalTransfer Invoice
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
attribute [local irreducible] DICutoff.order

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j k m : ℕ}
    {Z M N κ G X U V R D C W : ℝ}
    (p : Params s α L Z M N κ) (w : Width s α L X) (t : Invoice.Scale k X)
    (h : Family s α L G X m) (y : Normal s Z M N κ X)

def billAt (s : Column.Sizes) (X U V D C R : ℝ) :=
  common X^9 * Invoice.price U V D C (topWindow eta X V C D) R (baseline s X)

structure Service (s : Column.Sizes) (X U V D C R : ℝ) (j : ℕ) : Prop where
  ranges : Ranges eta X U V D C (Slices.T j)
  height : 100*Real.exp 6 ≤ Gap287.Signed.height U V C (topWindow eta X V C D) (Slices.T j)
  supply : Slices.T j ≤ U*V
  speed : C ≤ small X*U*D
  low : 1 ≤ R
  high : R ≤ X^3
  grow : 1 < R → dyad R 19 ≤ s.B ∧ (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ small X*s.J^2

include p w t h y in
theorem charge (j : ℕ) (b : Bool) (a : Service s X U V D C R j)
    (g : Radii s j G) (d : Lattice.Scale s k X) :
    ‖physical D C (Slices.T j) U V b (L.dictionary j)‖ ≤ billAt s X U V D C R := by
  have e := a.ranges
  have l := t.sp
  have z := p.z
  have v := s.vp
  have z₀ := zero_le_one.trans s.zp
  have z₁ := zero_le_one.trans z
  have z₂ := s.tp
  have u := zero_lt_one.trans e.u
  have v₁ := zero_lt_one.trans_le e.v
  have pay : 0 ≤ source s X Z := by unfold source;positivity
  have supply := (one_le_div (Slices.pos j)).mpr a.supply
  have bulk := t.tail e a.low a.high a.supply (baseline_pos s X) pay (source_paid t y z)
  apply le_trans _ (Invoice.cap e (t.base e a.speed) bulk (t.limits e) a.height)
  apply physical_block e a.height (one_le_mul_of_one_le_of_one_le supply a.low) t.low
    (t.levelDiv e) b _ (cost p w t h j b U V) pay
  intro h₀
  have hr : 1 < R := by
    by_contra! n
    exact h₀.not_ge ((mul_le_of_le_one_right (zero_le_one.trans supply) n).trans (le_max_right ..))
  obtain ⟨ha,hb⟩ := a.grow hr
  exact L.joint j _ _ _ _ b fun t' ω =>
    ⟨book p g (fit p w t h y) t.low hb d (zero_lt_one.trans hr) ha u v₁ t' ω⟩

end Gap287.G41.Detector.Chart
end G41DetectCharge
