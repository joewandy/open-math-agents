import G41HBWindow

/-! A common product taper as an exact finite positive mixture of
rectangles. No sign or phase masks on either convolution are needed. -/
noncomputable section
namespace Gap287.G41.HB
open Finset Real Erdos287.PairPrimeMoment
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2400000

namespace Overlap

variable {s : Finset ℝ} {l C : ℝ}

/-- Prescribe cumulative masses on a finite linearly ordered support. -/
private theorem cumulative (g : ℝ → ℝ) (hg : Monotone g) (gp : ∀ t, 0 ≤ g t)
    (s : Finset ℝ) :
    ∃ w : ℝ → ℝ, (∀ t ∈ s, 0 ≤ w t) ∧
      (∀ z ∈ s, (∑ t ∈ s, if t ≤ z then w t else 0) = g z) ∧
      ∀ z, (∀ t ∈ s, t ≤ z) → (∑ t ∈ s, w t) ≤ g z := by
  induction s using Finset.induction_on_max with
  | empty =>
    exact ⟨fun _ => 0,by simp,by simp,fun z _ => by simpa only [sum_empty] using gp z⟩
  | insert a s ha ih =>
    obtain ⟨w,hw,hwg,hwz⟩ := ih
    have an : a ∉ s := fun h => lt_irrefl a (ha a h)
    let f (t : ℝ) := if t = a then g a - ∑ r ∈ s, w r else w t
    have fa : f a = g a - ∑ r ∈ s, w r := ite_eq_left rfl
    have fe (t : ℝ) (ht : t ∈ s) : f t = w t := ite_eq_right (ha t ht).ne
    have total : ∑ t ∈ insert a s, f t = g a := by
      rw [sum_insert an,fa,sum_congr rfl fe,sub_add_cancel]
    refine ⟨f,?_,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|h
      · rw [fa]
        exact sub_nonneg.mpr (hwz _ (fun i hi => (ha i hi).le))
      rw [fe _ h]
      exact hw _ h
    · intro z hz
      rcases mem_insert.mp hz with rfl|h
      · apply Eq.trans _ total
        apply sum_congr rfl
        intro t ht
        rcases mem_insert.mp ht with rfl|h
        · exact ite_eq_left le_rfl
        exact ite_eq_left (ha _ h).le
      rw [sum_insert an,ite_eq_right (ha z h).not_ge,zero_add]
      apply Eq.trans _ (hwg z h)
      exact sum_congr rfl fun t ht => by rw [fe t ht]
    intro z hz
    rw [total]
    exact hg (hz _ (mem_insert_self _ _))

/-- Finite quadrature for every interval whose endpoints are in s.
The integration range is [l,l+C]. -/
theorem quadrature (s : Finset ℝ) (l : ℝ) (hc : 0 ≤ C) :
    ∃ w : ℝ → ℝ, (∀ t ∈ s, 0 ≤ w t) ∧ (∑ t ∈ s, w t) ≤ C ∧
      ∀ a ∈ s, ∀ b ∈ s, l ≤ a → b ≤ l+C →
        (∑ t ∈ s, if a < t ∧ t ≤ b then w t else 0) = max 0 (b-a) := by
  let g := fun t : ℝ => max 0 (min C (t-l))
  have mono : Monotone g := fun _ _ h =>
    max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right h _))
  obtain ⟨w,hw,hg,hz⟩ := cumulative g mono (fun t => le_max_left _ _) s
  have lin (a : ℝ) (p : l ≤ a) (q : a ≤ l+C) : g a = a-l := by
    rw [show g a = max 0 (min C (a-l)) from rfl,min_eq_right (by linarith only [q]),
      max_eq_right (sub_nonneg.mpr p)]
  refine ⟨w,hw,?_,?_⟩
  · by_cases h : s.Nonempty
    · exact (hz (s.max' h) (fun _ h' => le_max' s _ h')).trans
        (max_le hc (min_le_left _ _))
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    exact hc
  intro a ha b hb p q
  by_cases h : a ≤ b
  · have eq : (∑ t ∈ s, if a < t ∧ t ≤ b then w t else 0) =
        (∑ t ∈ s, if t ≤ b then w t else 0) - (∑ t ∈ s, if t ≤ a then w t else 0) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      by_cases z : t ≤ a
      · simp [not_lt.mpr z,z,z.trans h]
      simp [lt_of_not_ge z,z]
    rw [eq,hg a ha,hg b hb,lin a p (h.trans q),lin b (p.trans h) q,
      max_eq_right (sub_nonneg.mpr h)]
    ring
  rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
  exact sum_eq_zero fun t _ => ite_eq_right (fun z => h (z.1.trans_le z.2).le)

variable {P Q : Finset ℕ} {x Y δ : ℝ}

/-- Endpoints for the two sets of logarithmic windows. -/
def nodes (P Q : Finset ℕ) (x Y δ : ℝ) : Finset ℝ :=
  ((P.image (fun u : ℕ => log u)) ∪ (P.image (fun u : ℕ => log u + δ))) ∪
    ((Q.image (fun v : ℕ => log (256*Y) + δ - log v)) ∪ (Q.image (fun v : ℕ => log x - log v)))

theorem nodeCount (P Q : Finset ℕ) (x Y δ : ℝ) :
    (nodes P Q x Y δ).card ≤ 2*(P.card + Q.card) := by
  unfold nodes
  apply (card_union_le _ _).trans
  have p (R : Finset ℕ) (f g : ℕ → ℝ) :
      (R.image f ∪ R.image g).card ≤ R.card + R.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  apply (Nat.add_le_add (p P (fun u => log u) (fun u => log u + δ))
    (p Q (fun v => log (256*Y) + δ - log v) (fun v => log x - log v))).trans
  omega

def first (Y δ : ℝ) (u v : ℕ) := max (log u) (log (256*Y) + δ - log v)
def last (x δ : ℝ) (u v : ℕ) := min (log u + δ) (log x - log v)

theorem edges {u v : ℕ} (hu : u ∈ P) (hv : v ∈ Q) (x Y δ : ℝ) :
    first Y δ u v ∈ nodes P Q x Y δ ∧ last x δ u v ∈ nodes P Q x Y δ := by
  unfold first last nodes
  constructor
  · rcases max_choice (log u) (log (256*Y) + δ - log v) with e|e
    · rw [e]
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hu))
    rw [e]
    exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hv))
  rcases min_choice (log u + δ) (log x - log v) with e|e
  · rw [e]
    exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu))
  rw [e]
  exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hv))

def weight (x Y δ : ℝ) (n : ℕ) :=
  max 0 (min δ (log x - log n) - max 0 (log (256*Y) + δ - log n)) / δ

theorem translate {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (x Y δ : ℝ) :
    max 0 (last x δ u v - first Y δ u v) / δ = weight x Y δ (u*v) := by
  have xu : (0:ℝ) < u := Nat.cast_pos.mpr hu
  have xv : (0:ℝ) < v := Nat.cast_pos.mpr hv
  unfold weight
  rw [Nat.cast_mul,log_mul xu.ne' xv.ne']
  have a : first Y δ u v = log u + max 0 (log (256*Y)+δ-(log u+log v)) := by
    unfold first
    rw [max_def,max_def]
    split_ifs <;> linarith
  have b : last x δ u v = log u + min δ (log x-(log u+log v)) := by
    unfold last
    rw [min_def,min_def]
    split_ifs <;> linarith
  rw [a,b,add_sub_add_left_eq_sub]

def long (P : Finset ℕ) (δ t : ℝ) :=
  P.filter fun u : ℕ => log u < t ∧ t ≤ log u + δ

def short (Q : Finset ℕ) (x Y δ t : ℝ) :=
  Q.filter fun v : ℕ => log (256*Y) + δ - log v < t ∧ t ≤ log x - log v

theorem memLong {u : ℕ} (hu : 0 < u) (P : Finset ℕ) (δ t : ℝ) :
    u ∈ long P δ t ↔ u ∈ P ∧ exp (t-δ) ≤ u ∧ (u:ℝ) < exp t := by
  have p : (0:ℝ) < u := Nat.cast_pos.mpr hu
  rw [long,mem_filter,← le_log_iff_exp_le p,← log_lt_iff_lt_exp p,sub_le_iff_le_add]
  tauto

theorem memShort {v : ℕ} (hv : 0 < v) (Q : Finset ℕ) (hx : 0 < x) (hy : 0 < Y) (δ t : ℝ) :
    v ∈ short Q x Y δ t ↔
      v ∈ Q ∧ 256*Y * exp δ / exp t < (v:ℝ) ∧ (v:ℝ) ≤ x / exp t := by
  have p : (0:ℝ) < v := Nat.cast_pos.mpr hv
  have h1 : log (256*Y) + δ - log v < t ↔ 256*Y * exp δ / exp t < (v:ℝ) := by
    rw [show 256*Y * exp δ / exp t = exp (log (256*Y)+δ-t) by
      rw [exp_sub,exp_add,exp_log (by positivity)],← lt_log_iff_exp_lt p]
    constructor <;> intro h <;> linarith
  have h2 : t ≤ log x - log v ↔ (v:ℝ) ≤ x / exp t := by
    rw [show x / exp t = exp (log x - t) by rw [exp_sub,exp_log hx],← log_le_iff_le_exp p]
    constructor <;> intro h <;> linarith
  rw [short,mem_filter,h1,h2]

/-- The window is an ordinary integer interval, including when empty. -/
theorem longIcc {a b : ℕ} (ha : 0 < a) (δ t : ℝ) :
    long (Icc a b) δ t =
      Icc (max a ⌈exp (t-δ)⌉₊) (min b (⌈exp t⌉₊-1)) := by
  ext u
  by_cases p : 0 < u
  · rw [memLong p,mem_Icc,mem_Icc,← Nat.ceil_le,← Nat.lt_ceil]
    have e := Nat.ceil_pos.mpr (exp_pos t)
    omega
  rw [long,mem_filter,mem_Icc,mem_Icc]
  omega

theorem shortIcc {a b : ℕ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < Y) (δ t : ℝ) :
    short (Icc a b) x Y δ t =
      Icc (max a (⌊256*Y * exp δ / exp t⌋₊+1)) (min b ⌊x / exp t⌋₊) := by
  ext v
  by_cases p : 0 < v
  · rw [memShort p _ hx hy,mem_Icc,mem_Icc,← Nat.floor_lt (by positivity),
      ← Nat.le_floor_iff (by positivity)]
    omega
  rw [short,mem_filter,mem_Icc,mem_Icc]
  omega

def piece (P Q : Finset ℕ) (x Y δ t : ℝ) (F : ℕ → ℕ → ℝ) :=
  ∑ u ∈ long P δ t, ∑ v ∈ short Q x Y δ t, F u v

private theorem openPiece (P Q : Finset ℕ) (x Y δ t c : ℝ) (F : ℕ → ℕ → ℝ) :
    c * piece P Q x Y δ t F =
      ∑ u ∈ P, ∑ v ∈ Q,
        (if first Y δ u v < t ∧ t ≤ last x δ u v then c else 0) * F u v := by
  unfold piece long short
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : log u < t ∧ t ≤ log u + δ
  · rw [ite_eq_left h,sum_filter,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [first,last,max_lt_iff,le_min_iff,h.1,h.2,true_and,mul_ite,ite_mul,mul_zero,zero_mul]
  rw [ite_eq_right h,mul_zero]
  symm
  refine sum_eq_zero fun v _ => ?_
  have n : ¬(first Y δ u v < t ∧ t ≤ last x δ u v) :=
    fun z => h ⟨(max_lt_iff.mp z.1).1,(le_min_iff.mp z.2).1⟩
  rw [ite_eq_right n,zero_mul]

/-- A kernel-independent positive mixture. Only the logarithmic length
of the long interval is charged, irrespective of the number of nodes. -/
theorem mixture (hp : ∀ u ∈ P, 0 < u) (hq : ∀ v ∈ Q, 0 < v)
    (x Y : ℝ) (hd : 0 < δ) (hc : 0 ≤ C)
    (hs : ∀ u ∈ P, l ≤ log u ∧ log u ≤ l+C) :
    ∃ w : ℝ → ℝ, (∀ t ∈ nodes P Q x Y δ, 0 ≤ w t) ∧
      (∑ t ∈ nodes P Q x Y δ, w t) ≤ 1+C/δ ∧
      ∀ F : ℕ → ℕ → ℝ,
        (∑ u ∈ P, ∑ v ∈ Q, weight x Y δ (u*v) * F u v) =
          ∑ t ∈ nodes P Q x Y δ, w t * piece P Q x Y δ t F := by
  let s := nodes P Q x Y δ
  obtain ⟨w,hw,sw,measure⟩ := quadrature s l (add_nonneg hc hd.le)
  refine ⟨fun t => w t/δ,fun t ht => div_nonneg (hw t ht) hd.le,?_,?_⟩
  · rw [← sum_div]
    apply (div_le_div_of_nonneg_right sw hd.le).trans_eq
    rw [add_div,div_self hd.ne',add_comm]
  intro F
  simp_rw [openPiece]
  rw [sum_comm (s := nodes P Q x Y δ)]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm (s := nodes P Q x Y δ)]
  refine sum_congr rfl fun v hv => ?_
  rw [← sum_mul,← translate (hp u hu) (hq v hv)]
  obtain ⟨a,b⟩ := edges hu hv x Y δ
  have le : l ≤ first Y δ u v := (hs u hu).1.trans (le_max_left _ _)
  have ge : last x δ u v ≤ l+(C+δ) := by
    apply (min_le_left _ _).trans
    linarith only [(hs u hu).2]
  rw [← measure _ a _ b le ge,sum_div]
  simp only [ite_div,zero_div,s]

theorem unitWeight (x Y : ℝ) (hd : 0 < δ) (n : ℕ) :
    weight x Y δ n ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (le_max_left _ _) hd.le,(div_le_one hd).mpr ?_⟩
  exact max_le hd.le ((sub_le_self _ (le_max_left _ _)).trans (min_le_left _ _))

theorem zeroWeight (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    (h : n ∉ span x Y) (δ : ℝ) : weight x Y δ n = 0 := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  unfold weight
  suffices z : min δ (log x - log n) - max 0 (log (256*Y) + δ - log n) ≤ 0 from by
    rw [max_eq_left z,zero_div]
  by_cases l : 256*Y < (n:ℝ)
  · have z : ⌊x⌋₊ < n := lt_of_not_ge (fun a => h (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,a⟩,l⟩))
    have g := log_lt_log hx ((Nat.floor_lt hx.le).mp z)
    exact sub_nonpos.mpr ((min_le_right _ _).trans ((sub_nonpos.mpr g.le).trans (le_max_left _ _)))
  have g := log_le_log np (le_of_not_gt l)
  exact sub_nonpos.mpr ((min_le_left _ _).trans
    ((show δ ≤ log (256*Y)+δ-log n by linarith only [g]).trans (le_max_right _ _)))

def band (x Y δ : ℝ) := (span x Y).filter fun n : ℕ =>
  (n:ℝ) < 256*Y * exp δ ∨ x / exp δ < (n:ℝ)

theorem oneWeight (hx : 0 < x) (hy : 0 < Y) (hd : 0 < δ) {n : ℕ}
    (hn : n ∈ span x Y) (h : n ∉ band x Y δ) : weight x Y δ n = 1 := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hn).1).1
  have a : 256*Y * exp δ ≤ (n:ℝ) := le_of_not_gt fun z => h (mem_filter.mpr ⟨hn,Or.inl z⟩)
  have b : (n:ℝ) ≤ x / exp δ := le_of_not_gt fun z => h (mem_filter.mpr ⟨hn,Or.inr z⟩)
  have g := log_le_log (by positivity) a
  have f := log_le_log p b
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at g
  rw [log_div hx.ne' (exp_pos _).ne',log_exp] at f
  unfold weight
  rw [min_eq_left (by linarith only [f]),max_eq_left (sub_nonpos.mpr g),sub_zero,
      max_eq_right hd.le,div_self hd.ne']

variable {j : ℕ}

def cuts (x Y δ : ℝ) (j : ℕ) (b : Box x j) :=
  nodes (side b (outer j b)) (side b (outer j b)ᶜ) x Y δ

def rectangle (x Y δ : ℝ) (j : ℕ) (b : Box x j) (K : ℕ → ℝ) (t : ℝ) :=
  piece (side b (outer j b)) (side b (outer j b)ᶜ) x Y δ t
    (fun u v => left x j b u * right x j b v * K (u*v))

theorem logWidth (hj : 1 ≤ j) (hj4 : j ≤ 4) {b : Box x j} {u : ℕ}
    (hu : u ∈ side b (outer j b)) :
    log (boxSelectedLower b (outer j b)) ≤ log u ∧
      log u ≤ log (boxSelectedLower b (outer j b)) + 8 * log 2 := by
  let t := outer j b
  have p : (0:ℝ) < boxSelectedLower b t :=
    Nat.cast_pos.mpr (prod_pos (fun i _ => Nat.two_pow_pos (b i)))
  have r : (t.card:ℝ) ≤ 8 := by
    exact_mod_cast (card_le_univ t).trans ((Fintype.card_fin _).le.trans (slots x hj hj4))
  obtain ⟨lo,hi⟩ := inSide hu
  refine ⟨log_le_log p (by exact_mod_cast lo),?_⟩
  have c : (u:ℝ) ≤ (boxSelectedLower b t:ℝ) * (2:ℝ)^t.card := by exact_mod_cast hi
  have d := log_le_log (Nat.cast_pos.mpr (positive hu)) c
  rw [log_mul p.ne' (by positivity),log_pow] at d
  exact d.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right r (log_nonneg (by norm_num))))

/-- Every box can use its own measure on rectangles. The resulting
pointwise multiplier is the same function of the product in every box. -/
theorem boxMixture (hx : 0 < x) (Y : ℝ) (hd : 0 < δ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (b : Box x j) :
    ∃ w : ℝ → ℝ, (∀ t ∈ cuts x Y δ j b, 0 ≤ w t) ∧
      (∑ t ∈ cuts x Y δ j b, w t) ≤ 1 + 8*log 2/δ ∧
      ∀ K : ℕ → ℝ,
        term x Y j b (fun n => weight x Y δ n * K n) =
          ∑ t ∈ cuts x Y δ j b, w t * rectangle x Y δ j b K t := by
  obtain ⟨w,p,r,e⟩ := mixture (P := side b (outer j b)) (Q := side b (outer j b)ᶜ)
    (fun _ h => positive h) (fun _ h => positive h) x Y hd
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    (fun _ h => logWidth hj hj4 h)
  refine ⟨w,p,r,fun K => ?_⟩
  apply Eq.trans _ (e (fun u v => left x j b u * right x j b v * K (u*v)))
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  by_cases z : u*v ∈ span x Y
  · rw [test,ite_eq_left z]
    ring
  rw [test,ite_eq_right z,zeroWeight hx (Nat.mul_pos (positive hu) (positive hv)) z δ,
    zero_mul,mul_zero]

theorem boxBound (hx : 0 < x) (hd : 0 < δ) (hj : 1 ≤ j) (hj4 : j ≤ 4) (b : Box x j)
    (K : ℕ → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ t ∈ cuts x Y δ j b, |rectangle x Y δ j b K t| ≤ A) :
    |term x Y j b (fun n => weight x Y δ n * K n)| ≤ (1 + 8*log 2/δ)*A := by
  obtain ⟨w,p,r,e⟩ := boxMixture hx Y hd hj hj4 b
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ t ∈ cuts x Y δ j b, w t * A := by
      refine sum_le_sum fun t ht => ?_
      rw [abs_mul,abs_of_nonneg (p t ht)]
      exact mul_le_mul_of_nonneg_left (h t ht) (p t ht)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right r ha

/-- The low part and two boundary strips are paid on Λ itself. Only
the remaining rectangle bound is multiplied by the number of HB boxes
and the total mass of the grid. -/
theorem reduction (hx : 1 < x) (hlog : 1000 ≤ log x) (hY : x^(0.99:ℝ) ≤ Y)
    (hd : 0 < δ) (K : ℕ → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ b ∈ active x Y j, (TypeI x j b ∨ TypeII x j b) →
      ∀ t ∈ cuts x Y δ j b, |rectangle x Y δ j b K t| ≤ A) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * K n| ≤
      log x * ((∑ n ∈ Icc 1 ⌊256*Y⌋₊, |K n|) + ∑ n ∈ band x Y δ, |K n|) +
        15 * scaleCount x * ((1 + 8*log 2/δ)*A) := by
  have xp := zero_lt_one.trans hx
  have hy := (rpow_pos_of_pos xp _).trans_le hY
  have z : 0 ≤ log 2 := log_nonneg (by norm_num)
  apply (tapered hx.le Y K (weight x Y δ) (band x Y δ)
    (fun n _ => unitWeight x Y hd n) (fun _ hn h' => oneWeight xp hy hd hn h')).trans
  refine add_le_add le_rfl (combine _ (by positivity) ?_)
  intro j hj hj4 b hb
  exact boxBound xp hd hj hj4 b K ha (h j hj hj4 b hb (types hx hlog hY hj hj4 hb))

#print axioms quadrature
#print axioms nodeCount
#print axioms memLong
#print axioms memShort
#print axioms longIcc
#print axioms shortIcc
#print axioms mixture
#print axioms unitWeight
#print axioms zeroWeight
#print axioms oneWeight
#print axioms boxMixture
#print axioms boxBound
#print axioms reduction
end Overlap
end Gap287.G41.HB
end
