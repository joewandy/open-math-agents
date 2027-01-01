import Erdos287.RootDistributionReduction.TypeIFactors
import Erdos287.RootDistributionReduction.HBEnvelope

/-! Group the dyadic factors at the actual lower product of each box.
The selected side is always the outer variable. -/
noncomputable section
namespace Gap287.G41.HB
open Finset Real Erdos287 Erdos287.PairPrimeMoment
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2300000

variable {r : ℕ}

/-- At most two coordinates can have exponent strictly above a third. -/
private theorem two (w : Fin r → ℝ) (p : ∀ i, 0 ≤ w i) (s : ∑ i, w i = 1) :
    (univ.filter fun i => 1/3 < w i).card ≤ 2 := by
  let A := univ.filter fun i => 1/3 < w i
  change A.card ≤ 2
  by_contra h
  have non : A.Nonempty := card_pos.mp (by omega)
  have l : (A.card:ℝ) * (1/3) < ∑ i ∈ A, w i := by
    simpa only [sum_const,nsmul_eq_mul] using sum_lt_sum_of_nonempty non
      (fun i hi => (mem_filter.mp hi).2 : ∀ i ∈ A, 1/3 < w i)
  have u : ∑ i ∈ A, w i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => p i)).trans s.le
  have c : (3:ℝ) ≤ A.card := by exact_mod_cast (show 3 ≤ A.card by omega)
  linarith only [l,u,c]

/-- The G39 alternative. The bound on the first j coordinates only
prevents a Möbius factor being chosen for Type I. -/
theorem grouping (w : Fin r → ℝ) (j : ℕ) (p : ∀ i, 0 ≤ w i)
    (s : ∑ i, w i = 1) (m : ∀ i, i.val < j → w i < 0.465) :
    (∃ i, j ≤ i.val ∧ 0.465 ≤ w i) ∨
      ∃ t : Finset (Fin r), 0.065 ≤ ∑ i ∈ t, w i ∧ (∑ i ∈ t, w i) ≤ 1/3 := by
  by_cases h : ∃ i, 0.465 ≤ w i
  · obtain ⟨i,hi⟩ := h
    exact Or.inl ⟨i,le_of_not_gt (fun c => hi.not_gt (m i c)),hi⟩
  right
  let A := univ.filter fun i => w i ≤ 1/3
  let B := univ.filter fun i => 1/3 < w i
  have card : B.card ≤ 2 := two w p s
  have ub : ∑ i ∈ B, w i ≤ 2 * 0.465 := by
    apply (sum_le_sum (fun i _ => (lt_of_not_ge (fun l => h ⟨i,l⟩)).le :
      ∀ i ∈ B, w i ≤ 0.465)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by norm_num)
  have total : (∑ i ∈ A, w i) + (∑ i ∈ B, w i) = 1 := by
    simpa only [A,B,not_le,s] using sum_filter_add_sum_filter_not univ (fun i => w i ≤ 1/3) w
  by_cases f : ∃ i ∈ A, 0.065 ≤ w i
  · obtain ⟨i,hi,e⟩ := f
    exact ⟨{i},by simpa only [sum_singleton] using e,
      by simpa only [sum_singleton] using (mem_filter.mp hi).2⟩
  obtain ⟨t,_,l,u⟩ := HeathBrown.exists_subset_sum_interval A w
    (by norm_num : (0:ℝ) < 0.065)
    (fun i hi => (lt_of_not_ge fun z => f ⟨i,hi,z⟩ : w i < 0.065))
    (by linarith only [ub,total])
  exact ⟨t,l,by linarith only [u]⟩

def exponent (b : Fin r → ℕ) := boxFactorExponent (factorBoxLower b) b

def Split (j : ℕ) (b : Fin r → ℕ) (s : Finset (Fin r)) : Prop :=
  (∃ i, s = {i} ∧ j ≤ i.val ∧ 0.465 ≤ exponent b i) ∨
    (0.065 ≤ ∑ i ∈ sᶜ, exponent b i ∧ (∑ i ∈ sᶜ, exponent b i) ≤ 1/3)

/-- The selection is fixed before any test weight, modulus or product
is supplied. Its fallback is used only for boxes outside the size proof. -/
def outer (j : ℕ) (b : Fin r → ℕ) : Finset (Fin r) :=
  if h : ∃ s, Split j b s then Classical.choose h else ∅

theorem splitOuter {j : ℕ} {b : Fin r → ℕ} (l : (1:ℝ) < factorBoxLower b)
    (h : ∀ i : Fin r, i.val < j → exponent b i < 0.465) :
    Split j b (outer j b) := by
  have s : ∑ i, exponent b i = 1 := by
    rw [exponent,boxFactorExponent_sum,div_self (log_pos l).ne']
  have p (i) : 0 ≤ exponent b i :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))) (log_pos l).le
  have existsSplit : ∃ t, Split j b t := by
    rcases grouping _ j p s h with ⟨i,u,v⟩|⟨t,u,v⟩
    · exact ⟨{i},Or.inl ⟨i,rfl,u,v⟩⟩
    exact ⟨tᶜ,Or.inr (by rw [compl_compl]; exact ⟨u,v⟩)⟩
  rw [outer,dite_eq_left existsSplit]
  exact Classical.choose_spec existsSplit

theorem longSlot {b : Fin r → ℕ} (hr : r ≤ 8) {t : Finset (Fin r)}
    (h : 0.065 ≤ ∑ i ∈ t, exponent b i) :
    ∃ i ∈ t, 0.065 / 8 ≤ exponent b i := by
  by_contra! c
  have non : t.Nonempty := by
    by_contra z
    rw [not_nonempty_iff_eq_empty.mp z,sum_empty] at h
    norm_num at h
  have card : (t.card:ℝ) ≤ 8 := by
    exact_mod_cast (card_le_univ t).trans ((Fintype.card_fin r).le.trans hr)
  have up := sum_lt_sum_of_nonempty non c
  rw [sum_const,nsmul_eq_mul] at up
  linarith only [h,up,card]

#print axioms grouping
#print axioms splitOuter
#print axioms longSlot
end Gap287.G41.HB
end

/-! Exact real-valued test of the von Mangoldt weight. The intervals
below depend on the factor box alone. The test K has no regularity,
sign, congruence or separability hypotheses. -/
noncomputable section
namespace Gap287.G41.HB
open Finset Real Erdos287 Erdos287.PairPrimeMoment
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 3200000

variable {r : ℕ}

def side (b : Fin r → ℕ) (t : Finset (Fin r)) :=
  Icc (boxSelectedLower b t) (∏ i ∈ t, (2^(b i + 1) - 1 : ℕ))

theorem positive {b : Fin r → ℕ} {t : Finset (Fin r)} {u : ℕ} (h : u ∈ side b t) :
    0 < u := (show 0 < boxSelectedLower b t from
      prod_pos (fun i _ => Nat.two_pow_pos (b i))).trans_le (mem_Icc.mp h).1

theorem inSide {b : Fin r → ℕ} {t : Finset (Fin r)} {u : ℕ} (h : u ∈ side b t) :
    boxSelectedLower b t ≤ u ∧ u ≤ boxSelectedLower b t * 2^t.card := by
  refine ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans ?_⟩
  have e : (∏ i ∈ t, (2^(b i + 1) : ℕ)) = boxSelectedLower b t * 2^t.card := by
    simp only [pow_succ,prod_mul_distrib,prod_const,boxSelectedLower]
  rw [← e]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ _ => Nat.sub_le _ _

theorem supported (f : Fin r → ArithmeticFunction ℝ) (b : Fin r → ℕ)
    (t : Finset (Fin r)) {n : ℕ} (hn : (∏ i ∈ t, dyadicArithmeticFactor (f i) (b i)) n ≠ 0) :
    n ∈ side b t := by
  apply mem_Icc.mpr
  refine arithmetic_prod_support_bounds t (fun i => dyadicArithmeticFactor (f i) (b i))
    (fun i => 2^b i) (fun i => 2^(b i + 1) - 1) ?_ n hn
  intro i _ m hm
  obtain ⟨p,q⟩ := dyadicArithmeticFactor_nezero_bounds _ _ _ hm
  exact ⟨p,by omega⟩

def test (S : Finset ℕ) (K : ℕ → ℝ) (n : ℕ) : ℝ := if n ∈ S then K n else 0

/-- Swap the positive convolution and test sums and retain the exact
membership condition on the product, even for boxes straddling an end. -/
theorem rectangular (S P Q : Finset ℕ) (K : ℕ → ℝ) (f g : ArithmeticFunction ℝ)
    (hf : ∀ u, f u ≠ 0 → u ∈ P) (hg : ∀ v, g v ≠ 0 → v ∈ Q) :
    (∑ n ∈ S, (f*g) n * K n) =
      ∑ u ∈ P, ∑ v ∈ Q, f u * g v * test S K (u*v) := by
  have swap : (∑ n ∈ S, (f*g) n * K n) =
      ∑ p ∈ productPairDomain S, f p.1 * g p.2 * K (p.1*p.2) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_mul]
    exact convolution_weighted_sum_eq_pairs f g S (fun n => (K n : ℂ))
  rw [swap,← sum_product']
  apply sum_congr_of_eq_on_inter
  · intro p _ h
    by_cases a : f p.1 = 0
    · rw [a,zero_mul,zero_mul]
    by_cases d : g p.2 = 0
    · rw [d,mul_zero,zero_mul]
    exact (h (mem_product.mpr ⟨hf _ a,hg _ d⟩)).elim
  · intro p _ h
    by_cases z : p.1*p.2 ∈ S
    · by_cases a : p.1 = 0
      · rw [a,ArithmeticFunction.map_zero,zero_mul,zero_mul]
      by_cases d : p.2 = 0
      · rw [d,ArithmeticFunction.map_zero,mul_zero,zero_mul]
      exact (h (mem_productPairDomain.mpr ⟨Nat.pos_of_ne_zero a,Nat.pos_of_ne_zero d,z⟩)).elim
    rw [test,ite_eq_right z,mul_zero]
  · intro p hp _
    rw [test,ite_eq_left (mem_productPairDomain.mp hp).2.2]

def cutoff (x : ℝ) := ⌈x^(1/4:ℝ)⌉₊
abbrev Slot (x : ℝ) (j : ℕ) := Fin (HeathBrown.factors (cutoff x) j).length
abbrev Box (x : ℝ) (j : ℕ) := Slot x j → ℕ

def span (x Y : ℝ) := (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 256*Y < (n:ℝ))

def active (x Y : ℝ) (j : ℕ) : Finset (Box x j) :=
  (factorBoxVectors (HeathBrown.factors (cutoff x) j).length ⌊x⌋₊).filter fun b =>
    ∃ m ∈ span x Y, (∏ i, dyadicArithmeticFactor
      (HeathBrown.factors (cutoff x) j)[i.val] (b i)) m ≠ 0

def left (x : ℝ) (j : ℕ) (b : Box x j) :=
  hbBoxLeft (cutoff x) j b (outer j b)
def right (x : ℝ) (j : ℕ) (b : Box x j) :=
  hbBoxRight (cutoff x) j b (outer j b)

def term (x Y : ℝ) (j : ℕ) (b : Box x j) (K : ℕ → ℝ) :=
  ∑ u ∈ side b (outer j b), ∑ v ∈ side b (outer j b)ᶜ,
    left x j b u * right x j b v * test (span x Y) K (u*v)

def block (x Y : ℝ) (j : ℕ) (K : ℕ → ℝ) :=
  ∑ b ∈ active x Y j, term x Y j b K

theorem single (x Y : ℝ) (j : ℕ) (b : Box x j) (K : ℕ → ℝ) :
    (∑ n ∈ span x Y, (left x j b * right x j b) n * K n) = term x Y j b K :=
  rectangular _ _ _ _ _ _
    (fun _ h => supported (fun i => (HeathBrown.factors (cutoff x) j)[i.val]) b _ h)
    (fun _ h => supported (fun i => (HeathBrown.factors (cutoff x) j)[i.val]) b _ h)

theorem grouped (x Y : ℝ) (j : ℕ) (hj : 1 ≤ j) (K : ℕ → ℝ) :
    (∑ n ∈ span x Y, HeathBrown.factorSum (cutoff x) j n * K n) = block x Y j K := by
  let A := factorBoxVectors (HeathBrown.factors (cutoff x) j).length ⌊x⌋₊
  calc
    _ = ∑ n ∈ span x Y, ∑ b ∈ A, (left x j b * right x j b) n * K n := by
      refine sum_congr rfl fun n hn => ?_
      rw [hbFactorSum_eq_separated_boxes _ j hj (mem_Icc.mp (mem_filter.mp hn).1).2 (outer j),
        sum_mul]
      rfl
    _ = ∑ b ∈ A, ∑ n ∈ span x Y, (left x j b * right x j b) n * K n := sum_comm
    _ = ∑ b ∈ active x Y j, ∑ n ∈ span x Y, (left x j b * right x j b) n * K n := by
      symm
      apply sum_subset (filter_subset _ _)
      intro b hb inactive
      apply sum_eq_zero
      intro m hm
      suffices h : (left x j b * right x j b) m = 0 by rw [h,zero_mul]
      by_contra h
      apply inactive
      refine mem_filter.mpr ⟨hb,m,hm,?_⟩
      rw [hb_box_product_split _ _ b (outer j b)]
      exact h
    _ = _ := sum_congr rfl fun b _ => single x Y j b K

def signed (x Y : ℝ) (K : ℕ → ℝ) :=
  4 * block x Y 1 K - 6 * block x Y 2 K + 4 * block x Y 3 K - block x Y 4 K

theorem above (x Y : ℝ) (K : ℕ → ℝ) :
    (∑ n ∈ span x Y, Λ n * K n) = signed x Y K := by
  by_cases xp : 0 ≤ x
  · have step (n) (hn : n ∈ span x Y) : Λ n =
        4 * HeathBrown.factorSum (cutoff x) 1 n - 6 * HeathBrown.factorSum (cutoff x) 2 n +
        4 * HeathBrown.factorSum (cutoff x) 3 n - HeathBrown.factorSum (cutoff x) 4 n :=
      HeathBrown.identity_factorSum (HeathBrown.ceil_cutoff_covers xp
        ((Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).2).trans (Nat.floor_le xp)))
    unfold signed
    rw [← grouped x Y 1 (by decide),← grouped x Y 2 (by decide),← grouped x Y 3 (by decide),
      ← grouped x Y 4 (by decide),mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun n hn => by rw [step n hn];ring
  have e : span x Y = ∅ := by
    simp [span,Nat.floor_of_nonpos (le_of_not_ge xp)]
  simp [e,signed,block,active]

theorem weighted (x : ℝ) (K : ℕ → ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * K n) = signed x 0 K := by
  have h : span x 0 = Icc 1 ⌊x⌋₊ := by
    apply filter_true_of_mem
    intro n hn
    rw [mul_zero]
    exact Nat.cast_pos.mpr (mem_Icc.mp hn).1
  simpa only [h] using above x 0 K

theorem count (x Y : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4) :
    (active x Y j).card ≤ (Nat.log 2 ⌊x⌋₊ + 1)^8 := by
  apply (card_filter_le _ _).trans
  rw [factorBoxVectors_card,HeathBrown.factors_length _ hj]
  exact Nat.pow_le_pow_right (by omega) (by omega : 2*j ≤ 8)

#print axioms supported
#print axioms rectangular
#print axioms single
#print axioms grouped
#print axioms above
#print axioms weighted
#print axioms count
end Gap287.G41.HB
end

/-! Bounds on each entire rectangle at the single endpoint scale. -/
noncomputable section
namespace Gap287.G41.HB
open Finset Real Erdos287 Erdos287.PairPrimeMoment
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2600000

variable {r j : ℕ} {x Y : ℝ}

theorem slots (x : ℝ) (hj : 1 ≤ j) (hj4 : j ≤ 4) :
    (HeathBrown.factors (cutoff x) j).length ≤ 8 := by
  rw [HeathBrown.factors_length _ hj]
  omega

theorem bounds (hx : 0 ≤ x) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    {b : Box x j} (hb : b ∈ active x Y j) :
    Y < (factorBoxLower b:ℝ) ∧ (factorBoxLower b:ℝ) ≤ x := by
  obtain ⟨m,hm,hm'⟩ := (mem_filter.mp hb).2
  obtain ⟨hm₁,hm₂⟩ := mem_filter.mp hm
  obtain ⟨l,u⟩ := dyadic_product_support
    (fun i => (HeathBrown.factors (cutoff x) j)[i.val]) b hm'
  have high : m ≤ factorBoxLower b * 256 := u.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (slots x hj hj4)))
  have highR : (m:ℝ) ≤ (factorBoxLower b:ℝ) * 256 := by exact_mod_cast high
  exact ⟨by linarith only [hm₂,highR],
    (Nat.cast_le.mpr (l.trans (mem_Icc.mp hm₁).2)).trans (Nat.floor_le hx)⟩

theorem sizes {b : Fin r → ℕ} (hr : r ≤ 8) (t : Finset (Fin r))
    {u v : ℕ} (hu : u ∈ side b t) (hv : v ∈ side b tᶜ) :
    factorBoxLower b ≤ u*v ∧ u*v ≤ factorBoxLower b * 256 := by
  have prod : boxSelectedLower b t * boxSelectedLower b tᶜ = factorBoxLower b :=
    prod_mul_prod_compl _ _
  have card : t.card + tᶜ.card = r := by rw [card_add_card_compl,Fintype.card_fin]
  refine ⟨prod.ge.trans (Nat.mul_le_mul (inSide hu).1 (inSide hv).1),?_⟩
  apply (Nat.mul_le_mul (inSide hu).2 (inSide hv).2).trans
  rw [mul_mul_mul_comm,prod,← pow_add,card]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr)

theorem sidePower {b : Fin r → ℕ} (hL : (1:ℝ) < factorBoxLower b)
    {t : Finset (Fin r)} {u : ℕ} (hu : u ∈ side b t) :
    (factorBoxLower b:ℝ) ^ (∑ i ∈ t, exponent b i) ≤ u ∧
      (u:ℝ) ≤ (factorBoxLower b:ℝ) ^ (∑ i ∈ t, exponent b i) * (2:ℝ)^t.card := by
  rw [exponent,boxSelectedLower_eq_rpow hL]
  exact ⟨by exact_mod_cast (inSide hu).1,by exact_mod_cast (inSide hu).2⟩

def envelope (x : ℝ) (u : ℕ) :=
  (1 + Real.log (2 * (⌊x⌋₊:ℝ))) ^ 8 * (u.divisors.card:ℝ)^8

theorem coefficients (hj : 1 ≤ j) (hj4 : j ≤ 4) {b : Box x j}
    (hb : b ∈ active x Y j) (u : ℕ) :
    |left x j b u| ≤ envelope x u ∧ |right x j b u| ≤ envelope x u := by
  obtain ⟨m,hm,_⟩ := (mem_filter.mp hb).2
  have hB : 0 < ⌊x⌋₊ :=
    (mem_Icc.mp (mem_filter.mp hm).1).1.trans (mem_Icc.mp (mem_filter.mp hm).1).2
  have e := hb_box_convolution_abs_bound (cutoff x) j ⌊x⌋₊ hB hj hj4 b (mem_filter.mp hb).1
  exact ⟨e (outer j b) u,e (outer j b)ᶜ u⟩

theorem moebius (hx : 1 < x) (hlog : 1000 ≤ log x) {b : Box x j}
    (hb : b ∈ active x Y j) (hl : 0.99 * log x < log (factorBoxLower b))
    (i : Slot x j) (hi : i.val < j) : exponent b i < 0.465 := by
  obtain ⟨_,_,m⟩ := (mem_filter.mp hb).2
  have short := dyadic_product_short_lower
    (fun a => (HeathBrown.factors (cutoff x) j)[a.val]) b m (U := cutoff x) i
    (fun n hn => by
      have eq : (HeathBrown.factors (cutoff x) j)[i.val] = HeathBrown.moebiusTrunc (cutoff x) := by
        simp [HeathBrown.factors,hi]
      rw [eq,HeathBrown.moebiusTrunc_apply,ite_eq_right (not_le_of_gt hn)])
  have shortR : (2:ℝ) ^ b i ≤ (cutoff x:ℝ) := by exact_mod_cast short
  have z := log_le_log (by positivity : (0:ℝ) < 2 ^ b i) shortR
  rw [log_pow] at z
  have c : log (cutoff x) ≤ (1/4 + HeathBrown.dyadicError x) * log x :=
    (div_le_iff₀ (log_pos hx)).mp (HeathBrown.ceil_cutoff_log_bound hx)
  rw [HeathBrown.dyadicError,add_mul,div_mul_cancel₀ _ (log_pos hx).ne'] at c
  apply (div_lt_iff₀ (by linarith only [hl,hlog] : 0 < log (factorBoxLower b))).mpr
  linarith only [c,z,hl,hlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

def TypeI (x : ℝ) (j : ℕ) (b : Box x j) : Prop :=
  ∃ i, outer j b = {i} ∧ j ≤ i.val ∧ 0.465 ≤ exponent b i ∧
      ∀ u ∈ side b (outer j b), (factorBoxLower b:ℝ) ^ (0.465:ℝ) ≤ u ∧
        left x j b u = if i.val = j + (j-1) then log u else 1

def TypeII (x : ℝ) (j : ℕ) (b : Box x j) : Prop :=
  ∃ ν : ℝ, ν = (∑ i ∈ (outer j b)ᶜ, exponent b i) ∧ 0.065 ≤ ν ∧ ν ≤ 1/3 ∧
    (∀ v ∈ side b (outer j b)ᶜ, (factorBoxLower b:ℝ) ^ ν ≤ v ∧
      (v:ℝ) ≤ (factorBoxLower b:ℝ) ^ ν * 2^((outer j b)ᶜ.card)) ∧
    ∃ i ∈ (outer j b)ᶜ, (∀ k ∈ (outer j b)ᶜ, exponent b k ≤ exponent b i) ∧
      0.065/8 ≤ exponent b i ∧ x ^ (1/128:ℝ) < (2:ℝ) ^ b i

theorem types (hx : 1 < x) (hlog : 1000 ≤ log x) (hY : x ^ (0.99:ℝ) ≤ Y)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) {b : Box x j} (hb : b ∈ active x Y j) :
    TypeI x j b ∨ TypeII x j b := by
  have xp : 0 < x := zero_lt_one.trans hx
  have base := hY.trans_lt (bounds xp.le hj hj4 hb).1
  have hL : (1:ℝ) < factorBoxLower b := (one_le_rpow hx.le (by norm_num)).trans_lt base
  have hl := log_lt_log (rpow_pos_of_pos xp _) base
  rw [log_rpow xp] at hl
  rcases splitOuter hL (moebius hx hlog hb hl) with ⟨i,oi,ji,e⟩|⟨l,u⟩
  · left
    refine ⟨i,oi,ji,e,?_⟩
    intro a ha
    have p := positive ha
    have g := (sidePower hL ha).1
    rw [oi,sum_singleton] at g
    have mem : a ∈ Ico (2^b i) (2^(b i+1)) := by
      rw [oi,side,mem_Icc,boxSelectedLower,prod_singleton,prod_singleton] at ha
      have pos := Nat.two_pow_pos (b i+1)
      exact mem_Ico.mpr ⟨ha.1,by omega⟩
    refine ⟨(rpow_le_rpow_of_exponent_le hL.le e).trans g,?_⟩
    rw [left,oi,hb_singleton_left_factor,hb_typeI_factor_apply hj i ji _ _ p,ite_eq_left mem]
  right
  refine ⟨_,rfl,l,u,fun _ h => sidePower hL h,?_⟩
  obtain ⟨k,hk,ek⟩ := longSlot (slots x hj hj4) l
  obtain ⟨i,hi,mi⟩ := exists_max_image _ (exponent b) ⟨k,hk⟩
  have e := ek.trans (mi k hk)
  refine ⟨i,hi,mi,e,?_⟩
  have c := (le_div_iff₀ (log_pos hL)).mp e
  rw [← log_lt_log_iff (rpow_pos_of_pos xp _) (by positivity),log_rpow xp,log_pow]
  linarith only [c,hlog,hl]

#print axioms bounds
#print axioms sizes
#print axioms sidePower
#print axioms coefficients
#print axioms moebius
#print axioms types
end Gap287.G41.HB
end

/-! A genuine cutoff and its cost for arbitrary test functions. -/
noncomputable section
namespace Gap287.G41.HB
open Finset Real Erdos287 Erdos287.PairPrimeMoment
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2500000

variable {x Y A : ℝ}

/-- The chosen lower product. The threshold on the tested integer
is 256 times this number. -/
def near (x : ℝ) := x / exp ((log x) ^ (0.01:ℝ))

theorem near_large (hx : 1 < x) (hlog : 10000 ≤ log x) :
    x ^ (0.99:ℝ) ≤ near x := by
  have xp := zero_lt_one.trans hx
  have p := log_pos hx
  have top : (log x) ^ (0.01:ℝ) ≤ 0.01 * log x := by
    apply (rpow_le_rpow_of_exponent_le (by linarith only [hlog] : 1 ≤ log x)
      (by norm_num : (0.01:ℝ) ≤ 1/2)).trans
    rw [← sqrt_eq_rpow,sqrt_le_left (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hlog p.le]
  unfold near
  rw [← log_le_log_iff (rpow_pos_of_pos xp _) (by positivity),log_rpow xp,
      log_div xp.ne' (exp_pos _).ne',log_exp]
  linarith only [top]

def low (x Y : ℝ) := (Icc 1 ⌊x⌋₊).filter fun n : ℕ => ¬256*Y < (n:ℝ)

theorem decomposition (x Y : ℝ) (K : ℕ → ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * K n) =
      (∑ n ∈ low x Y, Λ n * K n) + signed x Y K := by
  rw [← above,add_comm]
  exact (sum_filter_add_sum_filter_not _ (fun n : ℕ => 256*Y < (n:ℝ))
    (fun n => Λ n * K n)).symm

theorem lowSubset (x Y : ℝ) : low x Y ⊆ Icc 1 ⌊256*Y⌋₊ := by
  intro n hn
  obtain ⟨h,g⟩ := mem_filter.mp hn
  exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,Nat.le_floor (le_of_not_gt g)⟩

theorem lowCard (x : ℝ) (hY : 0 ≤ Y) : ((low x Y).card:ℝ) ≤ 256 * Y := by
  have h := card_le_card (lowSubset x Y)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem small (hx : 1 ≤ x) (hY : 0 ≤ Y) (K : ℕ → ℝ) :
    |∑ n ∈ low x Y, Λ n * K n| ≤
      log x * √(256*Y * ∑ n ∈ Icc 1 ⌊x⌋₊, K n ^ 2) := by
  have xp := zero_le_one.trans hx
  have lhs : (∑ n ∈ low x Y, Λ n ^ 2) ≤ 256*Y * log x ^ 2 := by
    calc
      _ ≤ ∑ _n ∈ low x Y, log x ^ 2 := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp hn).1
        have le : Λ n ≤ log x := ArithmeticFunction.vonMangoldt_le_log.trans
          (log_le_log (Nat.cast_pos.mpr l) ((Nat.cast_le.mpr u).trans (Nat.floor_le xp)))
        exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg le _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (lowCard x hY) (sq_nonneg _)
  have rhs : (∑ n ∈ low x Y, K n ^ 2) ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, K n ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have cs := sum_mul_sq_le_sq_mul_sq (low x Y) (fun n => Λ n) K
  have e := abs_le_sqrt (cs.trans (mul_le_mul lhs rhs
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
  rw [mul_comm (256*Y),mul_assoc,sqrt_mul (sq_nonneg _),sqrt_sq (log_nonneg hx)] at e
  exact e

theorem smallL1 (hx : 1 ≤ x) (Y : ℝ) (K : ℕ → ℝ) :
    |∑ n ∈ low x Y, Λ n * K n| ≤ log x * ∑ n ∈ Icc 1 ⌊256*Y⌋₊, |K n| := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ low x Y, log x * |K n| := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp hn).1
      have le : Λ n ≤ log x := ArithmeticFunction.vonMangoldt_le_log.trans
        (log_le_log (Nat.cast_pos.mpr l)
          ((Nat.cast_le.mpr u).trans (Nat.floor_le (zero_le_one.trans hx))))
      rw [abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_right le (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (lowSubset x Y) (fun _ _ _ => abs_nonneg _)) (log_nonneg hx)

def scaleCount (x : ℝ) : ℝ := ((Nat.log 2 ⌊x⌋₊ + 1 : ℕ):ℝ)^8

theorem combine (K : ℕ → ℝ) (ha : 0 ≤ A)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ b ∈ active x Y j, |term x Y j b K| ≤ A) :
    |signed x Y K| ≤ 15 * scaleCount x * A := by
  have one (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) :
      |block x Y j K| ≤ scaleCount x * A := by
    unfold block
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (h j hj hj4)).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ ha
    unfold scaleCount
    exact_mod_cast count x Y hj hj4
  obtain ⟨l₁,u₁⟩ := abs_le.mp (one 1 (by decide) (by decide))
  obtain ⟨l₂,u₂⟩ := abs_le.mp (one 2 (by decide) (by decide))
  obtain ⟨l₃,u₃⟩ := abs_le.mp (one 3 (by decide) (by decide))
  obtain ⟨l₄,u₄⟩ := abs_le.mp (one 4 (by decide) (by decide))
  unfold signed
  rw [abs_le]
  constructor <;> linarith only [l₁,u₁,l₂,u₂,l₃,u₃,l₄,u₄]

/-- Separate Type I and Type II hypotheses. Both deal with single
rectangles. Their test function retains the exact product endpoints. -/
theorem reduction (hx : 1 < x) (hlog : 1000 ≤ log x) (hY : x^(0.99:ℝ) ≤ Y)
    (K : ℕ → ℝ) (ha : 0 ≤ A)
    (hI : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ b ∈ active x Y j, TypeI x j b → |term x Y j b K| ≤ A)
    (hII : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ b ∈ active x Y j, TypeII x j b → |term x Y j b K| ≤ A) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * K n| ≤
      log x * √(256*Y * ∑ n ∈ Icc 1 ⌊x⌋₊, K n ^ 2) + 15 * scaleCount x * A := by
  rw [decomposition x Y]
  apply (abs_add_le _ _).trans
  refine add_le_add (small hx.le ((rpow_nonneg (zero_le_one.trans hx.le) _).trans hY) K)
    (combine K ha ?_)
  intro j hj hj4 b hb
  exact (types hx hlog hY hj hj4 hb).elim (hI j hj hj4 b hb) (hII j hj hj4 b hb)

theorem reductionL1 (hx : 1 < x) (hlog : 1000 ≤ log x) (hY : x^(0.99:ℝ) ≤ Y)
    (K : ℕ → ℝ) (ha : 0 ≤ A)
    (hI : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ b ∈ active x Y j, TypeI x j b → |term x Y j b K| ≤ A)
    (hII : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ b ∈ active x Y j, TypeII x j b → |term x Y j b K| ≤ A) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * K n| ≤
      log x * (∑ n ∈ Icc 1 ⌊256*Y⌋₊, |K n|) + 15 * scaleCount x * A := by
  rw [decomposition x Y]
  apply (abs_add_le _ _).trans
  refine add_le_add (smallL1 hx.le Y K)
    (combine K ha ?_)
  intro j hj hj4 b hb
  exact (types hx hlog hY hj hj4 hb).elim (hI j hj hj4 b hb) (hII j hj hj4 b hb)

#print axioms smallL1
#print axioms reductionL1
#print axioms near_large
#print axioms decomposition
#print axioms small
#print axioms combine
#print axioms reduction
end Gap287.G41.HB
end

/-! Transfer the box exponents and elementary losses to endpoint units. -/
noncomputable section
namespace Gap287.G41.HB
open Finset Real Erdos287 Erdos287.PairPrimeMoment
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2600000

variable {x Y H : ℝ} {j r : ℕ}

theorem mass {b : Fin r → ℕ} (hL : (1:ℝ) < factorBoxLower b) (t : Finset (Fin r)) :
    (∑ i ∈ t, exponent b i) ∈ Set.Icc (0:ℝ) 1 := by
  have p (i) : 0 ≤ exponent b i :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))) (log_pos hL).le
  have s : ∑ i, exponent b i = 1 := by
    rw [exponent,boxFactorExponent_sum,div_self (log_pos hL).ne']
  exact ⟨sum_nonneg (fun i _ => p i),
    (sum_le_sum_of_subset_of_nonneg (subset_univ t) (fun i _ _ => p i)).trans s.le⟩

/-- Every partial product has the size predicted by its normalized
exponent, with the stated lower and upper losses. -/
theorem normalize (hx : 1 < x) (hH : 1 ≤ H) (hY : x/H ≤ Y) (hl : 1 ≤ Y)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) {b : Box x j} (hb : b ∈ active x Y j)
    {t : Finset (Slot x j)} {u : ℕ} (hu : u ∈ side b t) :
    x ^ (∑ i ∈ t, exponent b i) / H ≤ (u:ℝ) ∧
      (u:ℝ) ≤ x ^ (∑ i ∈ t, exponent b i) * (2:ℝ)^t.card := by
  have xp := zero_lt_one.trans hx
  have hHp := zero_lt_one.trans_le hH
  obtain ⟨lowL,highL⟩ := bounds xp.le hj hj4 hb
  have hL := hl.trans_lt lowL
  have hLp := zero_lt_one.trans hL
  obtain ⟨p,q⟩ := mass hL t
  obtain ⟨l,u'⟩ := sidePower hL hu
  constructor
  · apply (div_le_iff₀ hHp).mpr
    have z := rpow_le_rpow xp.le ((div_le_iff₀ hHp).mp (hY.trans lowL.le)) p
    rw [mul_rpow hLp.le hHp.le] at z
    have a := rpow_le_rpow_of_exponent_le hH q
    rw [rpow_one] at a
    exact z.trans (mul_le_mul l a (rpow_nonneg hHp.le _) (Nat.cast_nonneg _))
  exact u'.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow hLp.le highL p) (by positivity))

theorem envelope_le (hx : 1 ≤ x) (n : ℕ) :
    envelope x n ≤ (2 + log x)^8 * (n.divisors.card:ℝ)^8 := by
  have xp := zero_lt_one.trans_le hx
  have p : (0:ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)
  have q : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
  have l : 0 ≤ log (2 * (⌊x⌋₊:ℝ)) := log_nonneg (by linarith only [q])
  unfold envelope
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) p.ne']
  linarith only [log_le_log p (Nat.floor_le xp.le),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem count_le (hx : 1 ≤ x) : scaleCount x ≤ (1 + 2 * log x)^8 := by
  have xp := zero_lt_one.trans_le hx
  let n := Nat.log 2 ⌊x⌋₊
  have e : (2:ℝ)^n ≤ x := by
    apply le_trans _ (Nat.floor_le xp.le)
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hx).ne'
  have l := log_le_log (by positivity) e
  rw [log_pow] at l
  have g := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2))
    (Nat.cast_nonneg n)
  unfold scaleCount
  apply pow_le_pow_left₀ (by positivity)
  change ((n+1:ℕ):ℝ) ≤ _
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [g,l]

#print axioms normalize
#print axioms envelope_le
#print axioms count_le
end Gap287.G41.HB
end
