import G41Raw
import G41Rows
import G41Compare

/-! Compare G40's two actual extrema. The result is simultaneous for all choices
of extra ordinary rows and does not use a lift, a pre-existing gap, or a fill. -/
namespace Gap287.G41.Grid
open Finset G40.Starts
open scoped Classical

set_option maxHeartbeats 2500000

variable {M r i n : ℕ} {b : Forms} {R Q : ℕ → ℝ} {w t : ℝ}

theorem wide (big : Family.threshold (Family.exponent 4083 4079) ≤ M) : 16 ≤ u M := by
  have step {v : ℕ} (h : Family.threshold v ≤ M) : v ≤ u M :=
    Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide) h)
  exact (by decide +kernel : 16 ≤ Family.exponent 4083 4079).trans (step big)

theorem shortPrime (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) (hn : n ∈ b.sample M) (prime : (b.T i n).Prime) :
    G32.GoodPrime M (b.T i n) ∧ h M < b.T i n ∧ M / b.T i n < K M := by
  obtain ⟨gp,large⟩ := b.hit big hi hn prime
  have mp : 0 < M := lt_trans (by decide) (Forms.large big)
  refine ⟨gp,?_,?_⟩
  · rw [h, Nat.floor_lt (by positivity)]
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ M from mp)) (by norm_num : (0.501:ℝ) ≤ 0.99)) large
  · have bin := binary mp
    have cl : (b.c i:ℝ) < (s M:ℝ)+1 := by
      linarith only [bin,(b.tiny big hi).1,Nat.cast_nonneg (α := ℝ) (b.c i)]
    have cs : b.c i < s M+1 := by exact_mod_cast cl
    have q := (Nat.div_lt_iff_lt_mul prime.pos).mpr (b.over hi hn)
    exact q.trans_le ((Nat.le_of_lt_succ cs).trans (retain (wide big)))

theorem shortHits (b : Forms) (big : Family.threshold (Family.exponent 4083 4079) ≤ M) :
    Compare.ShortHits M b.D b.u (h M) (K M) (b.sample M) b.count b.a b.factor := by
  intro n hn j _ e
  obtain ⟨ix,_,hp⟩ := b.selected e
  obtain ⟨gp,above,small⟩ := shortPrime big ix hn hp
  exact ⟨_,gp,above,small,(b.eqn _ ix n).symm⟩

theorem rows (hr : 3 ≤ r) (E : Finset ℕ) :
    Compare.Rows (problem hr E) (P (42*30^r)) (h (42*30^r)) (K (42*30^r)) := by
  have l := (position hr).1
  have pos := lt_of_lt_of_le (by decide : 0 < 2) l
  exact ⟨l,Nat.lcmUpto_pos _,support _, fun _ hy => maskGrid pos hy,
    fun _ hp a s _ hn hd => required E hp a s pos hn hd⟩

theorem available (hr : 3 ≤ r) : (massStarts (42*30^r) (P (42*30^r))).Nonempty :=
  Compare.candidate (by
    have : 0 < 30^r := by positivity
    omega) (endpoint hr)

/-- Equation (17) with exactly G40's T and U. -/
theorem sign (hr : 3 ≤ r) (big : Family.threshold (Family.exponent 4083 4079) ≤ 42*30^r)
    (m : b.Inputs (42*30^r) R Q w t) (E : Finset ℕ) :
    10000 * U (available hr) + 65*(42*30^r) < 10000 * T (problem hr E) :=
  Compare.fromMoments (w := fun _ => w) (b.geometry big) (shortHits b big) (rows hr E)
    (position hr).2 (lt_trans (by decide) (Forms.large big)) (endpoint hr)
    (fun _ _ => m.weight) m.rate m.mass m.hit m.sq m.cross m.extra m.mixed

/-- A single pair is dead in every legal mask, including every enlargement. -/
theorem simultaneous (hr : 3 ≤ r)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ 42*30^r)
    (m : b.Inputs (42*30^r) R Q w t) :
    ∃ z, 29970*(42*30^r) < 80001*z ∧ z+1 ≤ 42*30^r ∧
      ∀ E : Finset ℕ, z ∈ (problem hr E).H ∧ z+1 ∈ (problem hr E).H ∧
        ∀ Y ∈ (problem hr E).masks, z ∉ Y ∧ z+1 ∉ Y := by
  obtain ⟨n,hn,_,hi,_,hj,pi,pj,z,lo,top,left,right⟩ := Forms.witness big m
  obtain ⟨gp,ap,sp⟩ := shortPrime big hi hn pi
  obtain ⟨gq,aq,sq⟩ := shortPrime big hj hn pj
  have early := (position hr).2
  refine ⟨z,lo,top,?_⟩
  intro E
  obtain ⟨x,hx⟩ := Compare.dead (rows hr E) gp ap sp (mem_Icc.mpr (by omega)) left
  obtain ⟨y,hy⟩ := Compare.dead (rows hr E) gq aq sq (mem_Icc.mpr (by omega)) right
  exact ⟨x,y,fun Y hY => ⟨hx Y hY,hy Y hY⟩⟩

private lemma early {l z : ℕ} (large : 1 < M)
    (lo : 29970*M < 80001*z) (top : z+1 ≤ M) (off : G33.Omitted M z)
    (ref : 100*l ≤ 37*M) : ∀ m, ExactCover m M → l ≤ m := by
  rintro m ⟨mp,X,hx,one⟩
  have two : 2 ≤ m := by
    by_contra! bad
    have e : m = 1 := by omega
    have sub : ({1,M}:Finset ℕ) ⊆ X := by
      simpa [insert_subset_iff,singleton_subset_iff] using
        (show 1 ∈ X ∧ M ∈ X from ⟨e ▸ hx.first,hx.last⟩)
    have u := G40.massDiff sub
    have e' : G40.mass {1,M} = 1 + 1/(M:ℝ) := by
      rw [G40.mass,sum_insert (by simp; omega),sum_singleton,Nat.cast_one,div_one]
    rw [one,e'] at u
    have pos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    linarith only [u,G40.nonnegative (X \ {1,M}),one_div_pos.mpr pos]
  have inside : X ⊆ Icc 2 M := by
    intro n hn
    obtain ⟨low,high⟩ := mem_Icc.mp (hx.span hn)
    exact mem_Icc.mpr ⟨two.trans low,high⟩
  obtain ⟨left,right⟩ := off X inside one
  by_contra! bad
  exact (hx.hits z (by omega) (by omega)).elim left right

/-- This route uses the actual G40 projection and cutoff, with the same G41
pair discharging the earlier exclusion of starts below the reference endpoint. -/
theorem gapViaGrid (hr : 3 ≤ r)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ 42*30^r)
    (m : b.Inputs (42*30^r) R Q w t) (E : Finset ℕ)
    {v : ℕ} {A : Finset ℕ} (pos : 0 < v) (sub : A ⊆ Icc v (42*30^r))
    (first : v ∈ A) (last : 42*30^r ∈ A) (one : G40.mass A = 1) :
    ∃ i, v < i ∧ i+1 < 42*30^r ∧ i ∉ A ∧ i+1 ∉ A := by
  obtain ⟨_,lo,top,off⟩ := (Forms.allStarts big m).1
  have step := sign hr big m E
  exact gapOfUpper (restricts hr E)
    (early (lt_trans (by decide) (Forms.large big)) lo top off (position hr).2)
    (available hr) (by omega) pos sub first last one

theorem towerHeight {a : ℕ} (ha : 8191 ≤ a) : 3 ≤ 2^(2^a : ℕ) := by
  have h := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show 1 ≤ a by omega)
  exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) h)

def Verdict (a : ℕ) (ha : 8191 ≤ a) : Prop :=
  G33.Safe (Family.maximum a) ∧
    ∀ E : Finset ℕ, 10000 * U (available (towerHeight ha)) + 65*Family.maximum a <
      10000 * T (problem (towerHeight ha) E)

theorem family {a : ℕ} (ha : 8191 ≤ a) (m : b.Inputs (Family.maximum a) R Q w t) :
    Verdict a ha := by
  have ok := (Family.current a).mpr ha
  exact ⟨Forms.assigned ha m, sign (towerHeight ha) ok m⟩

/-- No numerical, retention, hit-size or earlier-exclusion premise remains here. -/
theorem assigned8200 (m : b.Inputs (Family.maximum 8200) R Q w t) :
    Verdict 8200 (by decide) := family (a := 8200) (by decide) m

#print axioms wide
#print axioms shortPrime
#print axioms shortHits
#print axioms rows
#print axioms available
#print axioms sign
#print axioms simultaneous
#print axioms gapViaGrid
#print axioms towerHeight
#print axioms family
#print axioms assigned8200
end Gap287.G41.Grid
