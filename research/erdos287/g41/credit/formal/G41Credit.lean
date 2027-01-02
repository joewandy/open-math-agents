import Bridge

/-! A one-prime certificate for separation. The numerical lower bound on the
weighted credit is an explicit hypothesis. No estimate on pairs is used. -/
noncomputable section
namespace Gap287.G41.Credit
open Finset Moment
open scoped Classical
set_option maxHeartbeats 3000000

variable (b : Sample)

/-- A payment q i n is earned only if label i is prime at n. -/
def earned (q : ℕ → ℕ → ℝ) (n j : ℕ) :=
  ∑ i ∈ labelSet b j, one b i n * q i n

def income (q : ℕ → ℕ → ℝ) :=
  ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11, earned b q n j

def primeMass := ∑ n ∈ b.nodes, short b n * total b n

/-- Each group has a budget of one at each point. Negative lower
approximations to the payment are permitted. -/
def Capacity (q : ℕ → ℕ → ℝ) : Prop :=
  ∀ n ∈ b.nodes, ∀ j ∈ range 11, earned b q n j ≤ 1

def Wins : Prop :=
  ∃ q, Capacity b q ∧ 0.086 * primeMass b ≤ income b q

theorem byLabel (q : ℕ → ℕ → ℝ) :
    income b q = ∑ i ∈ b.labels, ∑ n ∈ b.nodes,
      short b n * (one b i n * q i n) := by
  unfold income earned labelSet
  rw [sum_comm (s := b.labels)]
  apply sum_congr rfl
  intro n _
  rw [sum_fiberwise_of_maps_to b.group, mul_sum]

theorem empty (q : ℕ → ℕ → ℝ) {n j : ℕ} (zero : Moment.count b n j = 0) :
    earned b q n j = 0 := by
  rw [countCard] at zero
  have none : (b.labels.filter (fun i => b.g i = j ∧ (b.T i n).Prime)) = ∅ :=
    card_eq_zero.mp (Nat.cast_eq_zero.mp zero)
  apply sum_eq_zero
  intro i hi
  obtain ⟨label, group⟩ := mem_filter.mp hi
  have excluded : ¬(b.T i n).Prime := by
    intro p
    have mem : i ∈ b.labels.filter (fun i => b.g i = j ∧ (b.T i n).Prime) :=
      mem_filter.mpr ⟨label,group,p⟩
    rw [none] at mem
    exact notMem_empty _ mem
  simp [one, excluded]

theorem atMostThree {q : ℕ → ℕ → ℝ} (cap : Capacity b q) {n : ℕ} (hn : n ∈ b.nodes)
    (bad : ∀ i ∈ range 11, Moment.count b n i ≠ 0 →
      ∀ j ∈ range 11, Moment.count b n j ≠ 0 → i + 3 ≤ j → i + 8 < j) :
    ∑ j ∈ range 11, earned b q n j ≤ 3 := by
  obtain ⟨r, arc⟩ := Arc.cover _ bad
  have eq : ∑ j ∈ range 3, Arc.shift (earned b q n) r j =
      ∑ j ∈ range 11, Arc.shift (earned b q n) r j := by
    apply sum_subset (range_mono (by decide))
    intro j hj out
    apply empty
    by_contra hit
    have lim := arc j hj hit
    exact out (mem_range.mpr (by omega))
  rw [← Arc.shifted (earned b q n) r, ← eq]
  have bound (j : ℕ) (_ : j ∈ range 3) : Arc.shift (earned b q n) r j ≤ 1 :=
    cap n hn _ (mem_range.mpr (Nat.mod_lt _ (by decide)))
  exact (sum_le_sum bound).trans_eq (by norm_num)

/-- The direct quantitative criterion also permits use at rates other than 35. -/
theorem surplus {q : ℕ → ℕ → ℝ} (cap : Capacity b q)
    (gain : 3 * (∑ n ∈ b.nodes, short b n) < income b q) :
    ∃ n ∈ b.nodes, ∃ i ∈ range 11, Moment.count b n i ≠ 0 ∧
      ∃ j ∈ range 11, Moment.count b n j ≠ 0 ∧ i + 3 ≤ j ∧ j ≤ i + 8 := by
  by_contra! bad
  apply gain.not_ge
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  rw [mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (atMostThree b cap hn (bad n hn))
    (mul_nonneg b.wp (sq_nonneg _))

theorem separated {d : ℝ} (l : Moment.Local b d) (low : 35 ≤ Moment.rate b d)
    (w : Wins b) :
    ∃ n ∈ b.nodes, ∃ i ∈ range 11, Moment.count b n i ≠ 0 ∧
      ∃ j ∈ range 11, Moment.count b n j ≠ 0 ∧ i + 3 ≤ j ∧ j ≤ i + 8 := by
  obtain ⟨q,cap,gain⟩ := w
  apply surplus b cap
  unfold primeMass at gain
  linarith only [gain, l.mass, low, Moment.prime l low]

/-! Split one unit among the surviving labels, paying only the prime ones.
The candidates may depend on the argument and on the entire assignment. -/

def pool (keep : ℕ → ℕ → Prop) (n j : ℕ) :=
  (labelSet b j).filter (fun i => keep i n)

def equalShare (keep : ℕ → ℕ → Prop) (i n : ℕ) : ℝ :=
  1 / ((pool b keep n (b.g i)).card : ℝ)

theorem ratio (keep : ℕ → ℕ → Prop) (n j : ℕ) :
    earned b (equalShare b keep) n j =
      Moment.count b n j / ((pool b keep n j).card : ℝ) := by
  unfold earned Moment.count
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [equalShare,(mem_filter.mp hi).2,div_eq_mul_inv,one_mul]

theorem splitCap (keep : ℕ → ℕ → Prop)
    (covers : ∀ n ∈ b.nodes, ∀ i ∈ b.labels, (b.T i n).Prime → keep i n) :
    Capacity b (equalShare b keep) := by
  intro n hn j _
  rw [ratio,countCard]
  have sub : b.labels.filter (fun i => b.g i = j ∧ (b.T i n).Prime) ⊆ pool b keep n j := by
    intro i hi
    obtain ⟨label,group,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨label,group⟩,covers n hn i label hp⟩
  by_cases zero : (pool b keep n j).card = 0
  · simp [zero]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero) : (0:ℝ) < _)).mpr
  rw [one_mul]
  exact Nat.cast_le.mpr (card_le_card sub)

/-- The lower payment can be a function of short divisor tests. The pointwise
comparison need only hold at hits. No assumption on independence is used. -/
theorem fromMinorant (keep : ℕ → ℕ → Prop)
    (covers : ∀ n ∈ b.nodes, ∀ i ∈ b.labels, (b.T i n).Prime → keep i n)
    (q : ℕ → ℕ → ℝ)
    (minor : ∀ n ∈ b.nodes, ∀ i ∈ b.labels,
      (b.T i n).Prime → q i n ≤ equalShare b keep i n)
    (gain : 0.086 * primeMass b ≤ income b q) : Wins b := by
  refine ⟨q, ?_, gain⟩
  intro n hn j hj
  apply le_trans _ (splitCap b keep covers n hn j hj)
  apply sum_le_sum
  intro i hi
  by_cases hp : (b.T i n).Prime
  · simpa [one, hp] using minor n hn i (mem_filter.mp hi).1 hp
  · simp [one, hp]

variable {a : Main.Data}

/-- A concrete candidate choice on the arithmetic progression. -/
def sift (a : Main.Data) (i n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ a.b.T i n → 0.34*a.v < Real.log (p:ℝ)

theorem covers (big : Receipt.cut ≤ a.M) (n : ℕ) (hn : n ∈ a.test.nodes)
    (i : ℕ) (hi : i ∈ a.test.labels) (hp : (a.test.T i n).Prime) :
    sift a i n := by
  intro p pp dv
  change (a.b.T i n).Prime at hp
  rw [(Nat.prime_dvd_prime_iff_eq pp hp).mp dv]
  have pos : 0 < a.v := Length.logPower a.b big
  have size : a.v ≤ Real.log (a.b.T i n:ℝ) := (Length.forms a.b big hi hn).1
  linarith only [size,pos]

/-- Even a repeated prime is counted with its full multiplicity here. -/
theorem noTriple (big : Receipt.cut ≤ a.M) {n i : ℕ} (hn : n ∈ a.test.nodes)
    (hi : i ∈ a.test.labels) (keep : sift a i n) {p q r : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) :
    ¬ p*q*r ∣ a.b.T i n := by
  intro dv
  have lp := keep p pp ((dvd_mul_of_dvd_left (dvd_mul_right p q) r).trans dv)
  have lq := keep q pq ((dvd_mul_of_dvd_left (dvd_mul_left q p) r).trans dv)
  have lr := keep r pr ((dvd_mul_left r (p*q)).trans dv)
  have vp : 0 < a.v := Length.logPower a.b big
  have lo : a.v ≤ Real.log (a.b.T i n:ℝ) := (Length.forms a.b big hi hn).1
  have tp : 0 < a.b.T i n := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, Nat.cast_zero, Real.log_zero] at lo
    exact vp.not_ge lo
  have bound : (p:ℝ)*q*r ≤ (a.b.T i n:ℝ) := by exact_mod_cast Nat.le_of_dvd tp dv
  have oneK : (1:ℝ) ≤ a.b.k := by
    exact_mod_cast (show 1 ≤ a.b.k by have := a.b.kLower; omega)
  have up : Real.log (a.b.T i n:ℝ) / a.v ≤ 1+0.000001 :=
    (Length.forms a.b big hi hn).2.trans
      (add_le_add_right (div_le_self (by norm_num) oneK) 1)
  have pp' : (0:ℝ) < p := Nat.cast_pos.mpr pp.pos
  have pq' : (0:ℝ) < q := Nat.cast_pos.mpr pq.pos
  have pr' : (0:ℝ) < r := Nat.cast_pos.mpr pr.pos
  have s := Real.log_le_log (by positivity) bound
  rw [Real.log_mul (by positivity) pr'.ne', Real.log_mul pp'.ne' pq'.ne'] at s
  linarith only [lp,lq,lr,s, (div_le_iff₀ vp).mp up, vp]

theorem actual (big : Receipt.cut ≤ a.M) (h : Main.H a) (s : Main.Single a)
    (w : Wins a.test) :
    ∃ n ∈ a.b.sample a.M, ∃ i ∈ range a.b.k, ∃ j ∈ range a.b.k,
      (a.b.T i n).Prime ∧ (a.b.T j n).Prime ∧
      ∃ z, 29970*a.M < 80001*z ∧ z+1 ≤ a.M ∧ a.b.T i n ∣ z ∧ a.b.T j n ∣ z+1 := by
  have l : Moment.Local a.test a.d :=
    ⟨s.mass,a.primeWeight, Main.logBound big,s.single,s.cross,s.extra,s.mixed⟩
  have hr : 35 < Moment.rate a.test a.d ∧ Moment.rate a.test a.d < 36 := by
    have eq : a.test.labels.card = a.b.k := card_range _
    rw [Moment.rate,eq]
    exact Rate.fromHarmonics a.b.size h
  apply Grouped.extractPair big
  have sep := separated a.test l hr.1.le w
  have ex (n j : ℕ) : Moment.count a.test n j = a.b.count n j :=
    Moment.countCard a.test n j
  simp only [ex] at sep
  exact sep

theorem gap (big : Receipt.cut ≤ a.M) (h : Main.H a) (s : Main.Single a)
    (w : Wins a.test) :
    (∃ z, 29970*a.M < 80001*z ∧ z+1 ≤ a.M ∧ G33.Omitted a.M z) ∧ G33.Safe a.M := by
  obtain ⟨n,hn,_,hi,_,hj,pi,pj,z,lo,top,left,right⟩ := actual big h s w
  have missing : G33.Omitted a.M z := fun _ sub one =>
    ⟨G32.excluded (a.b.hit big hi hn pi).1 sub one left,
     G32.excluded (a.b.hit big hj hn pj).1 sub one right⟩
  exact ⟨⟨z,lo,top,missing⟩,G33.saved missing (by omega : z ≤ a.M) le_rfl (by omega)⟩

def Ticket (m : ℕ) : Prop :=
  ∃ a : Main.Data, a.M = m ∧ Main.H a ∧ Main.Single a ∧ Wins a.test

theorem h2 (r : Grouped.Sampled Ticket) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Receipt.Below Receipt.cut := by
  apply Grouped.reduce
  intro m hm big upper
  obtain ⟨a, eq, h, s, w⟩ := r m hm big upper
  subst m
  obtain ⟨n,hn,_,hi,_,hj,pi,pj,z,lo,up,d,e⟩ := actual big h s w
  exact ⟨z,_,_,lo,up,d,e,fun _ l u =>
    ⟨Grouped.durable _ big hi hn pi l u, Grouped.durable _ big hj hn pj l u⟩⟩

#print axioms byLabel
#print axioms ratio
#print axioms fromMinorant
#print axioms surplus
#print axioms covers
#print axioms noTriple
#print axioms gap
#print axioms h2
end Gap287.G41.Credit
