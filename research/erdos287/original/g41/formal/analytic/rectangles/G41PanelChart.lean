import G41DoublePanelSigned
import G41DoubleSmooth
import G41FourierMask
import G41SignedClose

noncomputable section G41DetectCauchy

/-! Cauchy before opening the packet. There is a single common
frequency interval and a single common sign in each signed square. -/
namespace Gap287.G41.Detector.Sheet
open Double Slices Finset Erdos287
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

def bands (W : ℝ) : Finset (ℕ × Bool) :=
  if 1 ≤ W then layers W ×ˢ univ else ∅

def omega (W : ℝ) (h : ℤ) := if 1 ≤ W then mask W h else 0

theorem good (W : ℝ) : Taper W (omega W) := by
  constructor
  · intro h
    unfold omega
    split
    · exact mask_bound W h
    simp
  · intro h p a
    have l := (int_abs p).trans a
    rw [omega,ite_eq_left l,mask_one l h p a]
  intro h p
  unfold omega
  split
  · rename_i t
    exact mask_zero t h (by linarith)
  rfl

theorem nBands {W : ℝ} (h : 1 ≤ W) :
    ((bands W).card:ℝ) ≤ (1+3*Real.log W)*2 := by
  rw [bands,ite_eq_left h,card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (Slices.count h) (by norm_num)

theorem selected {W : ℝ} {b : ℕ × Bool} (h : b ∈ bands W) : T b.1 ≤ W := by
  unfold bands at h
  split at h
  · rename_i z
    exact scale_le z (mem_product.mp h).1
  simp at h

def part (G : ℤ → ℂ) (b : ℕ × Bool) := cut b.1 b.2 G

theorem on_band (W : ℝ) (G : ℤ → ℂ) (h : ℤ) :
    omega W h * G h = ∑ b ∈ bands W, part G b h := by
  unfold omega bands
  split
  · rw [mask_eq,sum_product,sum_mul]
    simp only [part,cut,sum_mul]
  simp

theorem simple {I : Type*} (S : Finset I) (v : I → ℂ) :
    ‖∑ i ∈ S, v i‖^2 ≤ (S.card:ℝ)*∑ i ∈ S, ‖v i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S v) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖v i‖)

variable {L : Type*} (d : Packet L) (W : ℝ) (l : ℕ → ℂ) (G : ℤ → ℂ)

theorem pieces (j c z : ℤ) :
    (d.twist l (fun h => omega W h * G h)).line j c z =
      ∑ b ∈ bands W, (d.twist l (part G b)).line j c z := by
  change (∑ i ∈ d.slots, (d.twist l (fun h => omega W h * G h)).term j c z i) = ∑ b ∈ bands W, ∑ i ∈ d.slots,
    (d.twist l (part G b)).term j c z i
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases t : j = d.rotation i
  · simp only [Packet.term,Packet.twist,t,ite_true,on_band,mul_sum,sum_mul]
  simp [Packet.term,Packet.twist,t]

theorem by_band (c z : ℤ) :
    (d.twist l (fun h => omega W h * G h)).value c z ≤
      ((bands W).card:ℝ)*∑ b ∈ bands W, (d.twist l (part G b)).value c z := by
  unfold Packet.value
  change (∑ j ∈ Ico 0 d.p.R, _) ≤ ((bands W).card:ℝ)*∑ b ∈ bands W,
    ∑ j ∈ Ico 0 d.p.R, ‖(d.twist l (part G b)).line j c z‖ ^ 2
  conv_rhs => rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [pieces]
  exact simple (bands W) (fun b => (d.twist l (part G b)).line j c z)

theorem packet_charge :
    (d.twist l (fun h => omega W h * G h)).cost ≤
      ((bands W).card:ℝ)*∑ b ∈ bands W, (d.twist l (part G b)).cost := by
  unfold Packet.cost
  change (∑ c ∈ d.C, ∑ z ∈ d.Z, _) ≤ ((bands W).card:ℝ)*∑ b ∈ bands W,
    ∑ c ∈ d.C, ∑ z ∈ d.Z, d.smooth c z * (d.twist l (part G b)).value c z
  conv_rhs => rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro c hc
  conv_rhs => rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro z hz
  simp only [← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by_band d W l G c z) (d.pos c hc z hz)

theorem panels {A B K : Type} (S : Finset K) (P : K → Panel A B) :
    (∑ i ∈ S, ((P i).signed (3*W) l (fun h => omega W h * G h)).re) ≤
      ((bands W).card:ℝ) * ∑ b ∈ bands W,
        (∑ i ∈ S, (P i).signed (3*W) l (part G b)).re := by
  simp only [Complex.re_sum]
  conv_rhs => rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  simp_rw [← Panel.signedEq,← Packet.costEq]
  exact packet_charge _ W l G

end Gap287.G41.Detector.Sheet
end G41DetectCauchy

noncomputable section G41DetectPanel

/-! Retain both labels and both unreduced product witnesses all the
way to the complete signed kernel. Coefficients and the order of the
two products may be asymmetric. -/
namespace Gap287.G41.Detector.Sheet
open Double Projection Chart Slices Finset Erdos287
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {A B : Type} {d : Panel A B}

structure Region (d : Panel A B) (Δ : ℕ) (α : ℤ) (D C : ℝ) : Prop where
  depth : 0 < Δ
  same : d.p.Δ = Δ
  q : 0 < d.p.q
  t : d.p.t ≠ 0
  orientation : d.p.α*d.p.t = α*(d.p.t.natAbs:ℤ)
  auxpos : 0 < d.p.d₁*d.p.d₂
  rows : d.C = axis C
  cols : d.Z = axis D
  cutoff : d.smooth = pad D C

abbrev slots (d : Panel A B) :=
  d.left ×ˢ d.right ×ˢ d.left ×ˢ d.right

abbrev Cell (d : Panel A B) := {z // z ∈ slots d}

variable {Δ : ℕ} {α : ℤ} {D C : ℝ}
    (r : Region d Δ α D C) (a : Cell d)

def i := a.val.1
def j := a.val.2.1
def i' := a.val.2.2.1
def j' := a.val.2.2.2

theorem valid : i a ∈ d.left ∧ j a ∈ d.right ∧ i' a ∈ d.left ∧ j' a ∈ d.right := by
  have h := a.property
  simp only [slots,mem_product] at h
  exact h

def aux (d : Panel A B) := (d.p.d₁*d.p.d₂).natAbs

include r in
theorem atR : d.p.R = ((Δ*d.p.q.natAbs*aux d*1:ℕ):ℤ) := by
  simp only [aux,Nat.cast_mul,Nat.cast_one,Int.natCast_natAbs,abs_of_pos r.q,abs_of_pos r.auxpos,
    Base.R,Base.P,r.same]
  ring

include r in
theorem primeTo {x : A} {y : B} (l : x ∈ d.left) (h : y ∈ d.right) :
    (Δ*d.p.q.natAbs*aux d*1).Coprime (d.x x y) := by
  have y₀ := d.unit l h
  rw [atR r,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast] at y₀
  exact y₀

theorem pair_mod :
    (d.x (i a) (j a)).gcd (d.x (i' a) (j' a)) =
      (d.one (i a)).gcd (d.one (i' a)) * (d.two (j a)).gcd (d.two (j' a)) := by
  obtain ⟨x,y,x',y'⟩ := valid a
  have h := d.common x y x' y'
  have e : (((d.one (i a)).gcd (d.one (i' a)):ℤ) * ((d.two (j a)).gcd (d.two (j' a)):ℤ)) =
      ((d.x (i a) (j a)).gcd (d.x (i' a) (j' a)):ℤ) := h
  exact_mod_cast e.symm

theorem product_rule (Δ : ℕ) :
    (d.x (i a) (j a)).gcd (d.x (i' a) (j' a)) *
      (Δ*(d.one (i a)).lcm (d.one (i' a)) * (d.two (j a)).lcm (d.two (j' a))) =
        Δ*d.x (i a) (j a)*d.x (i' a) (j' a) := by
  rw [pair_mod a]
  simp only [Panel.x]
  calc
    _ = Δ * ((d.one (i a)).gcd (d.one (i' a)) * (d.one (i a)).lcm (d.one (i' a))) *
      ((d.two (j a)).gcd (d.two (j' a)) * (d.two (j a)).lcm (d.two (j' a))) := by ring
    _ = _ := by rw [Nat.gcd_mul_lcm,Nat.gcd_mul_lcm]; ring

variable (n : ℕ) (b : Bool) (l : ℕ → ℂ) (H : ℤ → ℂ)

def scalar (d : Panel A B) (l : ℕ → ℂ) (x : A) (y : B) :=
  d.weight x y*l (d.x x y)

def row (r : Region d Δ α D C) (a : Cell d)
    (n : ℕ) (b : Bool) (l : ℕ → ℂ) (H : ℤ → ℂ) : Line Δ α :=
  let v := valid a
  let m := primeTo r v.1 v.2.1
  let x := d.x (i a) (j a)
  let y := d.x (i' a) (j' a)
  let h : d.p.q.natAbs.Coprime x := m.of_dvd_left (by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
  let z : (aux d*1).Coprime x := m.of_dvd_left (by rw [mul_one,mul_one]; exact dvd_mul_left ..)
  { x := x
    y := y
    u := Δ*(d.one (i a)).lcm (d.one (i' a))
    v := (d.two (j a)).lcm (d.two (j' a))
    q := d.p.q.natAbs
    d₁ := aux d
    d₂ := 1
    t := d.p.t.natAbs
    left := d.one (i a)
    right := d.one (i' a)
    ldiv := dvd_mul_right ..
    rdiv := dvd_mul_right ..
    qunit := h.of_dvd_right (Nat.gcd_dvd_left ..)
    f := doubleCut n b H H (scalar d l (i a) (j a)) (scalar d l (i' a) (j' a))
    xp := Nat.mul_pos (d.onePos _ v.1) (d.twoPos _ v.2.1)
    yp := Nat.mul_pos (d.onePos _ v.2.2.1) (d.twoPos _ v.2.2.2)
    up := Nat.mul_pos r.depth (Nat.lcm_pos (d.onePos _ v.1) (d.onePos _ v.2.2.1))
    vp := Nat.lcm_pos (d.twoPos _ v.2.1) (d.twoPos _ v.2.2.2)
    qp := Int.natAbs_pos.mpr r.q.ne'
    dp := Int.natAbs_pos.mpr r.auxpos.ne'
    ep := Nat.one_pos
    tp := Int.natAbs_pos.mpr r.t
    hp := r.depth
    unit := z.symm.of_dvd_left (Nat.gcd_dvd_left ..)
    eq := product_rule a Δ }

theorem used (h h' : ℤ) :
    ((row r a n b l H).atMod 1).active h h' ↔
    d.p.R ∣ d.diff (i a) (j a) (i' a) (j' a) h h' := by
  rw [atR r]
  change ((Δ*d.p.q.natAbs*(aux d*1):ℕ):ℤ) ∣ _ ↔ _
  rw [← mul_assoc]
  rfl

theorem output (h h' : ℤ) :
    ((row r a n b l H).atMod 1).output h h' =
      d.n (i a) (j a) (i' a) (j' a) h h' := by
  rw [Block.output,Panel.n,r.orientation,Panel.reduced,Panel.divBy]
  have e : ((aux d*1:ℕ):ℤ) = d.p.d₁*d.p.d₂ := by
    simp [aux,abs_of_pos r.auxpos]
  change α*(d.p.t.natAbs:ℤ)*
    (_/(((d.x (i a) (j a)).gcd (d.x (i' a) (j' a)):ℤ)*((aux d*1:ℕ):ℤ))) = _
  rw [e,mul_comm _ (d.p.d₁*d.p.d₂)]
  rfl

end Gap287.G41.Detector.Sheet
end G41DetectPanel

noncomputable section G41DetectPacket

/-! The original two integer frequencies and the order of the
opposite factors survive the physical expansion, including zero
determinants. -/
namespace Gap287.G41.Detector.Sheet
open Double Projection Chart Slices Finset Erdos287
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {A B : Type} {d : Panel A B}
    {Δ : ℕ} {α : ℤ} {D C : ℝ}
    (r : Region d Δ α D C) (a : Cell d)
    (n : ℕ) (b : Bool) (l : ℕ → ℂ) (H : ℤ → ℂ)

include r in
theorem complete {u v : ℕ+} (w : ℤ) (p : 0 < D) :
    d.complete u v w = kernel D C u v w := by
  let f := fun c z : ℤ =>
    if IsCoprime ((u:ℤ)*z) ((v:ℤ)*c) then
      rationalWave (w*chooseResidue ((u:ℤ)*z) ((v:ℤ)*c) 1) ((v:ℤ)*c) else 0
  have row (c z : ℤ) : Matches u v w f c z := by
    constructor
    · intro e
      exact ⟨_,chooseSpec e 1,ite_eq_left e⟩
    exact fun e => ite_eq_right e
  rw [on_grid D C p (fun c _ z _ => row c z),Panel.complete,r.rows,r.cols]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro z _
  simp only [Panel.kernel,r.cutoff,f,mul_ite,mul_zero,Double.wave,rationalWave]

def feeAt (Δ : ℕ) (α : ℤ) (D C : ℝ) (a : Line Δ α) (h h' : ℤ) :=
  if (a.atMod 1).active h h' then
    a.f.f h * a.f.g h' * kernel D C ⟨a.u,a.up⟩ ⟨a.v,a.vp⟩ ((a.atMod 1).output h h')
  else 0

theorem channel (p : 0 < D) (h h' : ℤ) :
    d.channel l (cut n b H) (i a) (j a) (i' a) (j' a) h h' =
      feeAt Δ α D C (row r a n b l H) h h' := by
  let z := row r a n b l H
  have u : d.u (i a) (i' a) = (z.u:ℤ) := by
    rw [Panel.u,r.same]
    exact (Nat.cast_mul ..).symm
  have v : d.v (j a) (j' a) = (z.v:ℤ) := rfl
  have g (w : ℤ) :
      d.complete (z.u:ℤ) (z.v:ℤ) w = kernel D C ⟨z.u,z.up⟩ ⟨z.v,z.vp⟩ w :=
    complete (u:=⟨z.u,z.up⟩) (v:=⟨z.v,z.vp⟩) r w p
  simp only [Panel.channel,feeAt,used,output,u,v,g]
  rfl

theorem supp {W : ℝ} (h : T n ≤ W) (i : ℤ) (p : i ∉ frequencies (3*W)) :
    cut n b H i = 0 := by
  by_cases e : i = 0
  · rw [e,cut_zero]
  have t := pos n
  have u : ⌊3*W⌋₊ < i.natAbs := lt_of_not_ge fun q =>
    p (mem_erase.mpr ⟨e,(DIPoisson.mem_finiteFrequencies ..).mpr q⟩)
  have m : 3*W < |(i:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.lt_of_floor_lt u
  by_contra ne
  have w : taper n (i * delta n b) ≠ 0 := by
    intro r; exact ne (by simp [Slices.cut,sample,profile,r])
  have x : (i:ℝ)*delta n b ∈ Set.Icc (1/2:ℝ) 2 := by
    apply tsupport_sub n
    apply subset_tsupport
    exact w
  have z : |(i:ℝ)| * (1/T n) ≤ 2 := by
    rw [← step_abs n b,← abs_mul,abs_of_nonneg (show 0 ≤ (i:ℝ)*delta n b by linarith [x.1])]
    exact x.2
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (pos n)] at z
  linarith only [h,t,z,m]

def opened (a : Line Δ α) (D C : ℝ) :=
  ∑ h ∈ a.f.I, ∑ h' ∈ a.f.K, feeAt Δ α D C a h h'

theorem move {S T : Finset ℤ} (f : ℤ → ℂ)
    (left : ∀ x ∉ S, f x = 0) (right : ∀ x ∉ T, f x = 0) :
    ∑ h ∈ S, f h = ∑ h ∈ T, f h :=
  (sum_subset (show S ⊆ S ∪ T from subset_union_left) fun x _ p => left x p).trans
    (sum_subset (show T ⊆ S ∪ T from subset_union_right) fun x _ p => right x p).symm

theorem opened_eq {W : ℝ} (y : T n ≤ W) (p : 0 < D) :
    (∑ h ∈ frequencies (3*W), ∑ h' ∈ frequencies (3*W),
      d.channel l (cut n b H) (i a) (j a) (i' a) (j' a) h h') =
      opened (row r a n b l H) D C := by
  simp_rw [channel r a n b l H p]
  let q := row r a n b l H
  let I := strip (size n) 0
  have first {h : ℤ} (g : cut n b H h = 0) (h' : ℤ) :
      feeAt Δ α D C q h h' = 0 := by
    have x : q.f.f h = 0 := by
      change unitCut n b false H _ h = _
      simp [unitCut,flip,g]
    simp [feeAt,x]
  have last {h' : ℤ} (g : cut n b H h' = 0) (h : ℤ) :
      feeAt Δ α D C q h h' = 0 := by
    have x : q.f.g h' = 0 := by
      change unitCut n b true H _ h' = _
      simp [unitCut,flip,g]
    simp [feeAt,x]
  have inside (h : ℤ) :
      ∑ h' ∈ frequencies (3*W), feeAt Δ α D C q h h' =
        ∑ h' ∈ I, feeAt Δ α D C q h h' :=
    move _ (fun h' u => last (supp n b H y h' u) h)
      (fun h' u => last (cut_strip n b H h' u) h)
  change (∑ h ∈ frequencies (3*W), ∑ h' ∈ frequencies (3*W), feeAt Δ α D C q h h') = _
  simp_rw [inside]
  exact move (fun h => ∑ h' ∈ I, feeAt Δ α D C q h h')
    (fun h u => sum_eq_zero fun h' _ => first (supp n b H y h u) h')
    (fun h u => sum_eq_zero fun h' _ => first (cut_strip n b H h u) h')

theorem from_panel {W : ℝ} (y : T n ≤ W) (p : 0 < D) :
    d.signed (3*W) l (cut n b H) =
      ∑ a ∈ (slots d).attach, opened (row r a n b l H) D C := by
  symm
  let f := fun x : A × B × A × B =>
    ∑ h ∈ frequencies (3*W), ∑ h' ∈ frequencies (3*W),
      d.channel l (cut n b H) x.1 x.2.1 x.2.2.1 x.2.2.2 h h'
  calc
    _ = ∑ a ∈ (slots d).attach, f a.val :=
      sum_congr rfl fun a _ => (opened_eq r a n b l H y p).symm
    _ = ∑ x ∈ slots d, f x := sum_attach _ _
    _ = _ := by simp only [slots,f,sum_product,Panel.signed]

end Gap287.G41.Detector.Sheet
end G41DetectPacket
