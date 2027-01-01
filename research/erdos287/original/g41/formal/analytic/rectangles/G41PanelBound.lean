import G41PanelChart

noncomputable section G41DetectBoard

/-! A family of rectangular sums with unrestricted reuse of
numerical labels. We retain every occurrence when passing to the
determinant bound. Scaling the common product mask charges the full
reciprocal-size factor on both sides of the square. -/
namespace Gap287.G41.Detector.Sheet
open Double Chart Slices Finset Erdos287
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

variable {A B K : Type} (S : Finset K) (P : K → Panel A B)
    (W : ℝ) (l : ℕ → ℂ) (G : ℤ → ℂ)

def times (u : ℝ) (l : ℕ → ℂ) (n : ℕ) := (u:ℂ)*l n

theorem amplify (d : Panel A B) (u : ℝ) :
    d.signed W (times u l) G = (u:ℂ)^2*d.signed W l G := by
  unfold Panel.signed
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun i' _ => sum_congr rfl fun j' _ =>
    sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
  unfold Panel.channel
  split
  · simp only [times,star_mul,Complex.star_def,Complex.conj_ofReal]
    ring
  rw [mul_zero]

def collected := ∑ k ∈ S, (P k).signed W l G

theorem normalized {u : ℝ} (p : 0 < u) {B₀ : ℝ}
    (h : ‖collected S P W (times u l) G‖ ≤ B₀) :
    (collected S P W l G).re ≤ B₀ / u^2 := by
  have q : collected S P W (times u l) G = (u:ℂ)^2*collected S P W l G := by
    simp only [collected,amplify,mul_sum]
  rw [q,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p] at h
  exact (Complex.re_le_norm _).trans ((le_div_iff₀' (by positivity)).mpr h)

abbrev Item := Σ k : {k // k ∈ S}, Cell (P k.val)
def items : Finset (Item S P) := S.attach.sigma fun k => (slots (P k.val)).attach

theorem full (w : Item S P) : w ∈ items S P :=
  mem_sigma.mpr ⟨mem_attach ..,mem_attach ..⟩

def dAt (w : Item S P) := P w.1.val
def hereAt (w : Item S P) : Cell (dAt S P w) := w.2

def costAt (w : Item S P) :=
  let a := hereAt S P w
  ∑ h ∈ frequencies W, ∑ h' ∈ frequencies W,
    (dAt S P w).channel l G (i a) (j a) (i' a) (j' a) h h'

theorem sum_cells : collected S P W l G =
    ∑ w ∈ items S P, costAt S P W l G w := by
  rw [items,sum_sigma]
  unfold collected
  rw [← sum_attach]
  apply sum_congr rfl
  intro k _
  let d := P k.val
  let f := fun x : A × B × A × B =>
    ∑ h ∈ frequencies W, ∑ h' ∈ frequencies W,
      d.channel l G x.1 x.2.1 x.2.2.1 x.2.2.2 h h'
  change d.signed W l G = ∑ w ∈ (slots d).attach, f w.val
  rw [sum_attach]
  simp only [slots,f,sum_product,Panel.signed]

/-- All arithmetic columns retained by the multiplicity argument. -/
def names (w : Item S P) :=
  let d := dAt S P w
  let a := hereAt S P w
  (d.p.q.natAbs, d.p.t.natAbs, aux d,
   d.one (i a), d.two (j a), d.one (i' a), d.two (j' a))

def Tickets (m : ℕ) :=
  ∃ rank : Item S P → Fin m, ∀ x y, names S P x = names S P y → rank x = rank y → x = y

variable {Δ : ℕ} {α : ℤ} {D C : ℝ} {n : ℕ} {b : Bool}

theorem same_names {u v : Item S P} (x : Region (dAt S P u) Δ α D C)
    (y : Region (dAt S P v) Δ α D C)
    (e : (row x (hereAt S P u) n b l G).raw 0 0 = (row y (hereAt S P v) n b l G).raw 0 0) :
    names S P u = names S P v := by
  let x₁ := dAt S P u
  let x₂ := dAt S P v
  let a := hereAt S P u
  let z := hereAt S P v
  have q : x₁.p.q.natAbs = x₂.p.q.natAbs := congrArg Norm.Term.q e
  have t : x₁.p.t.natAbs = x₂.p.t.natAbs :=
    Int.ofNat_inj.mp (congrArg Norm.Term.t e)
  have d : aux x₁ = aux x₂ := congrArg Norm.Term.d₁ e
  have i₁ : x₁.one (i a) = x₂.one (i z) := congrArg Norm.Term.left e
  have i₂ : x₁.one (i' a) = x₂.one (i' z) := congrArg Norm.Term.right e
  have y₁ : x₁.one (i a)*x₁.two (j a) = x₂.one (i z)*x₂.two (j z) :=
    congrArg (fun t : Norm.Term => t.p.1) e
  have y₂ : x₁.one (i' a)*x₁.two (j' a) = x₂.one (i' z)*x₂.two (j' z) :=
    congrArg (fun t : Norm.Term => t.p.2) e
  rw [← i₁] at y₁
  rw [← i₂] at y₂
  have j₁ := Nat.eq_of_mul_eq_mul_left (x₁.onePos _ (valid a).1) y₁
  have j₂ := Nat.eq_of_mul_eq_mul_left (x₁.onePos _ (valid a).2.2.1) y₂
  exact Prod.ext q (Prod.ext t (Prod.ext d (Prod.ext i₁ (Prod.ext j₁ (Prod.ext i₂ j₂)))))

end Gap287.G41.Detector.Sheet
end G41DetectBoard

noncomputable section G41DetectStrata

/-! Each arithmetic stratum contributes a single signed sum.
The cardinal paid below is that of the key space. In particular
the endpoint masks and the coefficients are not first made positive. -/
namespace Gap287.G41.Detector.Sheet
open Double Chart Slices Finset Erdos287 Gap287.Signed Invoice
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

variable {A B K : Type} {S : Finset K} {P : K → Panel A B}
    {W X U : ℝ} {k n m : ℕ} {b : Bool} {s : Specification X}
    {T₀ : Finset (Item S P)} {l : ℕ → ℂ} {G : ℤ → ℂ}

def Local (s : Specification X) (z : Item S P) :=
  Region (dAt S P z) s.Δ s.α s.height s.width

def atRows (s : Specification X) (n : ℕ) (b : Bool) (l : ℕ → ℂ) (G : ℤ → ℂ)
    (T₀ : Finset (Item S P)) (r : ∀ x ∈ T₀, Local s x) : Chart s.Δ s.α where
  ι := {x // x ∈ T₀}
  set := T₀.attach
  row x := row (r x.val x.property) (hereAt S P x.val) n b l G

theorem same_total (r : ∀ x ∈ T₀, Local s x) (a : T n ≤ W)
    (b : Bool) (l : ℕ → ℂ) (G : ℤ → ℂ) :
    (∑ z ∈ T₀, costAt S P (3*W) l (cut n b G) z) =
      (atRows s n b l G T₀ r).allFees s.height s.width := by
  rw [Chart.rows_eq,← sum_attach]
  apply sum_congr rfl
  intro z _
  exact opened_eq (r z.val z.property) (hereAt S P z.val) n b l G a s.hp

theorem tickets_rows (r : ∀ x ∈ T₀, Local s x) (h : Tickets S P m)
    (n : ℕ) (b : Bool) (l : ℕ → ℂ) (G : ℤ → ℂ) :
    (atRows s n b l G T₀ r).Multiplicity m := by
  obtain ⟨rank,p⟩ := h
  refine ⟨fun z => rank z.val,?_⟩
  intro z _ w _ e f
  refine Subtype.ext (p _ _ ?_ f)
  exact same_names S P l G (n:=n) (b:=b) (r z.val z.property) (r w.val w.property) e

def PackedAt (s : Specification X) (n : ℕ) (b : Bool) (l : ℕ → ℂ) (G : ℤ → ℂ)
    (z : Item S P) : Prop :=
  ∃ r : Local s z, Chart.Aligned s n b G (row r (hereAt S P z) n b l G)

variable (t : Invoice.Scale k X) (a : T n ≤ W) (u : 0 ≤ U) (e : U ≤ small X^2)
    (p : Soft W U G) (h : Tickets S P m) (w : (m:ℝ) ≤ small X)

include t a u e p h w in
theorem one_price (r : ∀ x ∈ T₀, PackedAt s n b l G x) :
    ‖∑ z ∈ T₀, costAt S P (3*W) l (cut n b G) z‖ ≤ Chart.maximumCost s := by
  have j (x : Item S P) (hx : x ∈ T₀) := (r x hx).choose_spec
  let r' := fun x hx => (r x hx).choose
  rw [same_total (s:=s) (T₀:=T₀) r' a b l G]
  exact Chart.signed_rows t (fun z _ => j z.val z.property) a u e p
    (tickets_rows r' h n b l G) w

/-- Require a specification only for keys attained by actual cells. -/
def Ready (X M R : ℝ) (n : ℕ) (b : Bool) (l : ℕ → ℂ) (G : ℤ → ℂ)
    (S : Finset K) (P : K → Panel A B) :=
  ∃ (J : Type) (key : Item S P → J),
    (((items S P).image key).card:ℝ) ≤ M ∧
    ∀ z : Item S P, ∃ s : Specification X, Chart.maximumCost s ≤ R ∧
      ∀ w : Item S P, key w = key z → PackedAt s n b l G w

include t a u e p h w in
theorem stratified {M R : ℝ} (f : 0 ≤ R) (q : Ready X M R n b l G S P) :
    ‖collected S P (3*W) l (cut n b G)‖ ≤ M*R := by
  obtain ⟨J,g,z,y⟩ := q
  rw [sum_cells,← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem g hx :
    ∀ x ∈ items S P, g x ∈ (items S P).image g)]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right z f)
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi
  obtain ⟨v,_,rfl⟩ := mem_image.mp hi
  obtain ⟨s₀,c,q₁⟩ := y v
  exact (one_price t a u e p h w (s:=s₀) (fun x hx => q₁ x (mem_filter.mp hx).2)).trans c

include t u e p h w in
theorem signed_price {M R A₀ : ℝ} (f : 0 ≤ R) (z : 0 < A₀)
    (q : ∀ j ∈ bands W, Ready X M R j.1 j.2 (times A₀ l) G S P) :
    (∑ i ∈ S, ((P i).signed (3*W) l (fun h => omega W h * G h)).re) ≤
      ((bands W).card:ℝ)^2*(M*R/A₀^2) := by
  apply (panels W l G S P).trans
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro j hj
  exact normalized S P (3*W) l (part G j) z
    (stratified t (selected hj) u e p h w f (q j hj))

end Gap287.G41.Detector.Sheet
end G41DetectStrata
