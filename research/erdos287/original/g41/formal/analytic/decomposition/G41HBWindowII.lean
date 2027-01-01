import G41HBWindowI

/-! Exact Type II intervals and opening one selected entry in the
short convolution at arbitrary integer hyperbola endpoints. -/
noncomputable section
namespace Gap287.G41.HB.WindowII
open Finset Real Erdos287 Erdos287.PairPrimeMoment Overlap WindowI
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2600000

variable {x Y δ t : ℝ} {j : ℕ} {b : Box x j}

theorem formula (hx : 0 < x) (hy : 0 < Y) (j : ℕ) (b : Box x j)
    (δ t : ℝ) (K : ℕ → ℝ) :
    rectangle x Y δ j b K t =
      ∑ u ∈ Icc (loU x j b δ t) (hiU x j b t), left x j b u *
        ∑ v ∈ Icc (loV x j b Y δ t) (hiV x j b t), coeff x j b v * K (u*v) := by
  rw [rectangle,piece,longEq,shortEq x j b hx hy]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ => mul_assoc _ _ _

theorem geometry (hx : 1 ≤ x) (hy : 1 ≤ Y) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (hb : b ∈ active x Y j) (hII : TypeII x j b) :
    Y < (M x j b:ℝ)*N x j b ∧ (M x j b:ℝ)*N x j b ≤ x ∧
      ∃ ν : ℝ, 0.065 ≤ ν ∧ ν ≤ 1/3 ∧
        (N x j b:ℝ) = (factorBoxLower b:ℝ)^ν ∧
        (M x j b:ℝ) = (factorBoxLower b:ℝ)^(1-ν) ∧
        Y^ν ≤ (N x j b:ℝ) ∧ (N x j b:ℝ) ≤ x^ν := by
  obtain ⟨ν,rfl,p,q,_,_⟩ := hII
  obtain ⟨l,u⟩ := bounds (zero_le_one.trans hx) hj hj4 hb
  have hL := hy.trans_lt l
  have prod : (M x j b:ℝ)*N x j b = (factorBoxLower b:ℝ) := by
    exact_mod_cast WindowI.product x j b
  have n : (N x j b:ℝ) = (factorBoxLower b:ℝ)^(∑ i ∈ (outer j b)ᶜ, exponent b i) :=
    (boxSelectedLower_eq_rpow hL b (outer j b)ᶜ).symm
  rw [prod]
  refine ⟨l,u,_,p,q,n,?_,?_,?_⟩
  · apply mul_right_cancel₀ (Nat.cast_pos.mpr (positiveN x j b) : (0:ℝ) < N x j b).ne'
    rw [prod,n,← rpow_add (zero_lt_one.trans hL),sub_add_cancel,rpow_one]
  · rw [n]
    exact rpow_le_rpow (zero_le_one.trans hy) l.le (by linarith only [p])
  rw [n]
  exact rpow_le_rpow (zero_le_one.trans hL.le) u (by linarith only [p])

theorem topScale {r : ℕ} (z : Fin r → ℕ) (s : Finset (Fin r)) (hr : r ≤ 8) :
    WindowI.top z s ≤ 256 * boxSelectedLower z s := by
  have card := (card_le_univ s).trans ((Fintype.card_fin r).le.trans hr)
  have h : WindowI.top z s ∈ side z s := by
    refine mem_Icc.mpr ⟨?_,le_rfl⟩
    unfold boxSelectedLower WindowI.top
    apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro i _
    rw [pow_succ]
    have := Nat.two_pow_pos (z i)
    omega
  rw [Nat.mul_comm 256]
  exact (inSide h).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) card))

theorem ranges (x Y : ℝ) (hj : 1 ≤ j) (hj4 : j ≤ 4) (b : Box x j) (δ t : ℝ) :
    M x j b ≤ loU x j b δ t ∧ hiU x j b t ≤ 256 * M x j b ∧
      N x j b ≤ loV x j b Y δ t ∧ hiV x j b t ≤ 256 * N x j b :=
  ⟨le_max_left _ _,(min_le_left _ _).trans (topScale _ _ (slots x hj hj4)),
    le_max_left _ _,(min_le_left _ _).trans (topScale _ _ (slots x hj hj4))⟩

theorem lower_le (hx : 1 ≤ x) (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x Y j) :
    (N x j b:ℝ) ≤ x := by
  have m : (1:ℝ) ≤ M x j b := by exact_mod_cast positiveM x j b
  have p : (M x j b:ℝ) * N x j b = (factorBoxLower b:ℝ) := by
    exact_mod_cast WindowI.product x j b
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) m).trans
    (p.le.trans (bounds (zero_le_one.trans hx) hj hj4 hb).2)

theorem divisorMoment (hx : 1 ≤ x) {f : ℕ → ℝ} {S : Finset ℕ} {B : ℕ}
    (sub : S ⊆ Icc 1 B) (hi : (B:ℝ) ≤ 256*x)
    (h : ∀ v : ℕ, |f v| ≤ (2+log x)^8 * (v.divisors.card:ℝ)^8) (p : ℕ) :
    (∑ v ∈ S, |f v|^p) ≤ (2+log x)^(8*p) * ((B:ℝ) * (1+log (256*x))^(2^(8*p):ℕ)) := by
  have h0 := log_nonneg hx
  have d := Erdos287.AffineDivisorMean.sum_divisor_pow_log_scale (8*p) B
    (by linarith only [hx] : 1 ≤ 256*x) hi
  calc
    _ ≤ ∑ v ∈ Icc 1 B, |f v|^p :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ v ∈ Icc 1 B, (2+log x)^(8*p) * (v.divisors.card:ℝ)^(8*p) := by
      refine sum_le_sum fun v _ => ?_
      have z := pow_le_pow_left₀ (abs_nonneg _) (h v) p
      rw [mul_pow,← pow_mul,← pow_mul] at z
      exact z
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left d (by positivity)

theorem moment (hx : 1 ≤ x) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (hb : b ∈ active x Y j) (δ t : ℝ) (p : ℕ) :
    (∑ v ∈ Icc (loV x j b Y δ t) (hiV x j b t), |coeff x j b v|^p) ≤
      (2+log x)^(8*p) * ((hiV x j b t:ℝ) * (1+log (256*x))^(2^(8*p):ℕ)) := by
  obtain ⟨_,_,lv,hv⟩ := ranges x Y hj hj4 b δ t
  have hi : (hiV x j b t:ℝ) ≤ 256*x :=
    (show (hiV x j b t:ℝ) ≤ 256*(N x j b:ℝ) by exact_mod_cast hv).trans
      (mul_le_mul_of_nonneg_left (lower_le hx hj hj4 hb) (by norm_num))
  exact divisorMoment hx (Icc_subset_Icc ((positiveN x j b).trans_le lv) le_rfl) hi
    (WindowI.pointwise hx hj hj4 hb) p

section SlotDefs
variable (x : ℝ) (j : ℕ) (b : Box x j) (i : Slot x j)

def T := (2:ℕ)^b i
def tail := (outer j b)ᶜ.erase i
def H := boxSelectedLower b (tail x j b i)
def rest := ∏ k ∈ tail x j b i, dyadicArithmeticFactor
  (HeathBrown.factors (cutoff x) j)[k.val] (b k)
def single := dyadicArithmeticFactor (HeathBrown.factors (cutoff x) j)[i.val] (b i)
def cap := if i.val < j then min (2*T x j b i-1) (cutoff x) else 2*T x j b i-1
def rowLo (L a : ℕ) := max (T x j b i) ((L-1)/a+1)
def rowHi (U a : ℕ) := min (cap x j b i) (U/a)

theorem posT : 0 < T x j b i := Nat.two_pow_pos _
theorem posH : 0 < H x j b i := prod_pos (fun k _ => Nat.two_pow_pos (b k))

theorem factorSize (hi : i ∈ (outer j b)ᶜ) : H x j b i * T x j b i = N x j b :=
  prod_erase_mul _ _ hi
theorem factorization (hi : i ∈ (outer j b)ᶜ) :
    right x j b = rest x j b i * single x j b i :=
  (prod_erase_mul (outer j b)ᶜ (fun k => dyadicArithmeticFactor
    (HeathBrown.factors (cutoff x) j)[k.val] (b k)) hi).symm

theorem rowSize (L U a : ℕ) :
    T x j b i ≤ rowLo x j b i L a ∧ rowHi x j b i U a < 2*T x j b i := by
  have := posT x j b i
  unfold rowLo rowHi cap
  split <;> omega
end SlotDefs

def atom (j k m : ℕ) : ℝ :=
  if k < j then (ArithmeticFunction.moebius m : ℝ)
  else if k = j+(j-1) then log m else 1

theorem slotValue (hj : 1 ≤ j) (b : Box x j) (i : Slot x j) (m : ℕ) :
    single x j b i m =
      if m ∈ Icc (T x j b i) (cap x j b i) then atom j i.val m else 0 := by
  have p := posT x j b i
  have eq : m ∈ Ico (2^b i) (2^(b i+1)) ↔ m ∈ Icc (T x j b i) (2*T x j b i - 1) := by
    rw [mem_Ico,mem_Icc,pow_succ]
    unfold T at *
    omega
  by_cases h : i.val < j
  · have z : (HeathBrown.factors (cutoff x) j)[i.val] = HeathBrown.moebiusTrunc (cutoff x) := by
      simp [HeathBrown.factors,h]
    rw [single,z]
    change (if m ∈ Ico (2^b i) (2^(b i+1)) then HeathBrown.moebiusTrunc (cutoff x) m else 0) = _
    simp only [eq,cap,h,ite_true,HeathBrown.moebiusTrunc_apply,atom,mem_Icc,le_min_iff]
    split_ifs <;> first | omega | rfl
  by_cases m0 : m = 0
  · subst m
    rw [ArithmeticFunction.map_zero,ite_eq_right (fun g => p.not_ge (mem_Icc.mp g).1)]
  rw [single,hb_typeI_factor_apply hj i (le_of_not_gt h) _ _ (Nat.pos_of_ne_zero m0)]
  simp only [eq,cap,atom,h,ite_false]

theorem slot (hII : TypeII x j b) :
    ∃ i ∈ (outer j b)ᶜ, x^(1/128:ℝ) < (T x j b i:ℝ) ∧
      H x j b i * T x j b i = N x j b ∧
      right x j b = rest x j b i * single x j b i := by
  obtain ⟨_,_,_,_,_,i,hi,_,_,l⟩ := hII
  refine ⟨i,hi,?_,factorSize x j b i hi,factorization x j b i hi⟩
  simpa only [T,Nat.cast_pow,Nat.cast_ofNat] using l

private theorem rowSet (T c L U a : ℕ) (hp : 0 < T) (ha : 0 < a) :
    Icc (max T ((L-1)/a+1)) (min c (U/a)) =
      (Icc T c).filter (fun m => a*m ∈ Icc L U) := by
  ext m
  rw [mem_Icc,mem_filter,mem_Icc,mem_Icc,max_le_iff,le_min_iff,Nat.add_one_le_iff,
    Nat.div_lt_iff_lt_mul ha,Nat.le_div_iff_mul_le ha,Nat.mul_comm m a]
  by_cases h : T ≤ m
  · have := Nat.mul_pos ha (hp.trans_le h)
    omega
  simp [h]

/-- An arbitrary product interval becomes one exact integer interval
on the chosen slot for every complementary product. -/
theorem hyperbola (hj : 1 ≤ j) {i : Slot x j} (hi : i ∈ (outer j b)ᶜ)
    (L U : ℕ) (F : ℕ → ℂ) :
    (∑ v ∈ Icc L U, (coeff x j b v : ℂ) * F v) =
    ∑ a ∈ side b (tail x j b i), (rest x j b i a : ℂ) *
      ∑ m ∈ Icc (rowLo x j b i L a) (rowHi x j b i U a), (atom j i.val m : ℂ) * F (a*m) := by
  let P := side b (tail x j b i)
  let Q := Icc (T x j b i) (cap x j b i)
  let S := Icc L U
  simp only [coeff,factorization x j b i hi]
  rw [convolution_weighted_sum_eq_pairs]
  calc
    _ = ∑ a ∈ P, ∑ m ∈ Q, if a*m ∈ S then
          (rest x j b i a:ℂ) * (atom j i.val m:ℂ) * F (a*m) else 0 := by
      rw [← sum_product']
      apply sum_congr_of_eq_on_inter
      · intro z _ h
        by_cases e : rest x j b i z.1 = 0
        · rw [e,Complex.ofReal_zero,zero_mul,zero_mul]
        have a : z.1 ∈ P := supported
          (fun k => (HeathBrown.factors (cutoff x) j)[k.val]) b (tail x j b i) e
        have n : z.2 ∉ Q := fun c => h (mem_product.mpr ⟨a,c⟩)
        rw [slotValue hj,ite_eq_right n,Complex.ofReal_zero,mul_zero,zero_mul]
      · intro z hz h
        obtain ⟨a,m⟩ := mem_product.mp hz
        have mp := (posT x j b i).trans_le (mem_Icc.mp m).1
        exact ite_eq_right fun c => h (mem_productPairDomain.mpr ⟨positive a,mp,c⟩)
      intro z hz hp
      rw [slotValue hj,ite_eq_left (mem_product.mp hp).2,ite_eq_left (mem_productPairDomain.mp hz).2.2]
    _ = _ := by
      refine sum_congr rfl fun a ha => ?_
      rw [rowLo,rowHi,rowSet _ _ _ _ _ (posT x j b i) (positive ha),sum_filter,mul_sum]
      refine sum_congr rfl fun m _ => ?_
      simp only [S,mul_ite,mul_zero,mul_assoc]

def loss (x : ℝ) := (2+log x)^8 * (256 * (1+log (256*x))^256)

theorem restMass (hx : 1 ≤ x) (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x Y j)
    {i : Slot x j} (hi : i ∈ (outer j b)ᶜ) :
    (∑ a ∈ side b (tail x j b i), |rest x j b i a|) ≤ loss x * H x j b i := by
  have sub : side b (tail x j b i) ⊆ Icc 1 (256 * H x j b i) :=
    Icc_subset_Icc (posH x j b i) (topScale b _ (slots x hj hj4))
  have hH : H x j b i ≤ N x j b :=
    (Nat.le_mul_of_pos_right _ (posT x j b i)).trans_eq (factorSize x j b i hi)
  have upper : ((256 * H x j b i:ℕ):ℝ) ≤ 256*x := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr hH).trans (lower_le hx hj hj4 hb)) (by norm_num)
  have h (a : ℕ) : |rest x j b i a| ≤ (2+log x)^8 * (a.divisors.card:ℝ)^8 :=
    (hb_box_convolution_abs_bound (cutoff x) j ⌊x⌋₊ (Nat.floor_pos.mpr hx) hj hj4 b
      (mem_filter.mp hb).1 (tail x j b i) a).trans (envelope_le hx a)
  have p := divisorMoment hx sub upper h 1
  simp only [pow_one,mul_one,Nat.cast_mul,Nat.cast_ofNat] at p
  have hmul (A B C : ℝ) : A * (256 * B * C) = A * (256 * C) * B := by ring
  exact p.trans_eq (hmul _ _ _)

#print axioms formula
#print axioms geometry
#print axioms ranges
#print axioms moment
#print axioms slot
#print axioms slotValue
#print axioms hyperbola
#print axioms restMass
end Gap287.G41.HB.WindowII
end
