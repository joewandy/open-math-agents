import G40Pools

open Finset
namespace Gap287.G40
set_option maxHeartbeats 1800000

/-- Preparation data, before filling or making any deletions. Both the
    protected pattern and the word on the auxiliary grid are explicit. -/
structure Prepared (m N P : ℕ) (T Y : Finset ℕ) where
  Q : ℕ
  S : Finset ℕ
  V : ℕ → Finset ℕ
  U : Finset ℕ
  divides : Q ∣ P
  usable : Reserves Q S V
  word : Word m N U
  pattern : U ∩ T = Y
  onGrid : grid (denom Q S) U
  fixed : ∀ n ∈ T, ¬n ∣ denom Q S
  interior : ∀ n ∈ S.biUnion V, m < n ∧ n < N ∧ Even n
  neighbors : ∀ n ∈ S.biUnion V, ∀ j, n+1 = j ∨ j+1 = n → ¬j ∣ denom Q S → j ∈ U

variable {m N P D : ℕ} {T Y U F K : Finset ℕ}

def Prepared.exceptions (a : Prepared m N P T Y) :=
  (Icc m N \ T).filter fun n => ¬n ∣ denom a.Q a.S

def Prepared.cost (a : Prepared m N P T Y) : ℕ :=
  a.exceptions.card + (a.S.biUnion a.V).card

theorem extendWord (w : Word m N U) (s : U ⊆ F) (i : F ⊆ Icc m N) : Word m N F :=
  ⟨i, s w.first, s w.last, fun n a b => (w.hits n a b).imp (fun h => s h) (fun h => s h)⟩

theorem fillGrid (hm : 0 < m) (g : grid D U) :
    grid D (U ∪ (Icc m N).filter (fun n => n ∣ D)) := by
  let A := (Icc m N).filter (fun n => n ∣ D)
  have add : grid D (A \ U) := by
    refine ⟨_, codeMass ?_ ?_⟩
    · intro n hn
      exact hm.trans_le (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hn).1).1).1
    · intro n hn
      exact (mem_filter.mp (mem_sdiff.mp hn).1).2
  have same : U ∪ (A \ U) = U ∪ A := by
    ext n
    simp only [mem_union, mem_sdiff]
    by_cases h : n ∈ U <;> simp [h]
  rw [← same]
  exact gridUnion (disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h) g add

/-- Removing a subset of the interior even reserves preserves the path constraints. -/
theorem deleteWord (w : Word m N F)
    (geo : ∀ n ∈ K, m < n ∧ n < N ∧ Even n)
    (safe : ∀ n ∈ K, ∀ j, n+1 = j ∨ j+1 = n → j ∈ F) :
    Word m N (F \ K) := by
  refine ⟨fun _ h => w.span (mem_sdiff.mp h).1,
    mem_sdiff.mpr ⟨w.first, fun h => lt_irrefl _ (geo _ h).1⟩,
    mem_sdiff.mpr ⟨w.last, fun h => lt_irrefl _ (geo _ h).2.1⟩, ?_⟩
  intro n lo hi
  have avoid (a : n ∈ K) (b : n+1 ∈ K) : False := by
    have x := Nat.even_iff.mp (geo _ a).2.2
    have y := Nat.even_iff.mp (geo _ b).2.2
    omega
  by_cases a : n ∈ K
  · exact Or.inr (mem_sdiff.mpr ⟨safe _ a _ (Or.inl rfl), avoid a⟩)
  by_cases b : n+1 ∈ K
  · exact Or.inl (mem_sdiff.mpr ⟨safe _ b _ (Or.inr rfl), a⟩)
  exact (w.hits n lo hi).imp (fun h => mem_sdiff.mpr ⟨h,a⟩) (fun h => mem_sdiff.mpr ⟨h,b⟩)

/-- The dense representative has the same prescribed zeros and ones. The
    conclusion controls its grid and omissions, without fixing its mass. -/
theorem refill (hm : 0 < m) (a : Prepared m N P T Y) :
    ∃ X, Word m N X ∧ X ∩ T = Y ∧ grid P X ∧ ((Icc m N \ T) \ X).card ≤ a.cost := by
  let D := denom a.Q a.S
  let A := (Icc m N).filter fun n => n ∣ D
  let G := a.U ∪ A
  have w : Word m N G := extendWord a.word subset_union_left
    (union_subset a.word.span (filter_subset ..))
  have pool : a.S.biUnion a.V ⊆ A := by
    intro n hn
    obtain ⟨lo,hi,_⟩ := a.interior n hn
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo.le,hi.le⟩,poolDiv a.usable hp h⟩
  have full : grid D G := fillGrid hm a.onGrid
  obtain ⟨R,sub,g⟩ := cancelPools a.usable
    (fun n h => hm.trans_le (mem_Icc.mp (w.span h)).1) (pool.trans subset_union_right) full
  have valid : Word m N (G \ R) := by
    apply deleteWord w (fun n h => a.interior n (sub h))
    intro n hn j adj
    by_cases h : j ∣ D
    · obtain ⟨lo,hi,_⟩ := a.interior n (sub hn)
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr (by omega), h⟩))
    exact mem_union.mpr (Or.inl (a.neighbors n (sub hn) j adj h))
  refine ⟨G \ R, valid, ?_, gridMul a.divides g, ?_⟩
  · rw [← a.pattern]
    ext n
    simp only [G, mem_inter, mem_sdiff, mem_union]
    have avoid (h : n ∈ T) (k : n ∈ A) := a.fixed n h (mem_filter.mp k).2
    exact ⟨fun ⟨⟨inside,_⟩,ht⟩ => ⟨inside.resolve_right (avoid ht),ht⟩,
      fun ⟨h,ht⟩ => ⟨⟨Or.inl h,fun u => avoid ht (pool (sub u))⟩,ht⟩⟩
  · apply le_trans _ (card_union_le a.exceptions (a.S.biUnion a.V))
    apply card_le_card
    intro n hn
    obtain ⟨h,miss⟩ := mem_sdiff.mp hn
    by_cases k : n ∈ R
    · exact mem_union.mpr (Or.inr (sub k))
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨h,fun div => miss ?_⟩))
    exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inr (mem_filter.mpr ⟨(mem_sdiff.mp h).1,div⟩)),k⟩

/-- The paper's explicit two budgets imply the sparsity threshold. -/
theorem refillCost (a : Prepared m N P T Y) {L ε : ℝ} (big : 10^6 ≤ L)
    (margin : 5000 / L^11 < ε)
    (ex : (a.exceptions.card : ℝ) < 201 * N / L^14)
    (pool : ((a.S.biUnion a.V).card : ℝ) ≤ N / L^11) :
    (a.cost : ℝ) ≤ ε * N := by
  have pos : 0 < L := by linarith
  have bound : (201 : ℝ) ≤ L^3 := by
    have b : (10 : ℝ) ≤ L := by linarith
    exact le_trans (by norm_num : (201 : ℝ) ≤ 10^3) (pow_le_pow_left₀ (by norm_num) b 3)
  have v : (201 : ℝ) * N / L^14 ≤ N / L^11 := by
    rw [show (14 : ℕ) = 3 + 11 by rfl, pow_add, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity), mul_comm (N : ℝ)]
    exact mul_le_mul_of_nonneg_right bound (by positivity)
  have u := mul_le_mul_of_nonneg_right margin.le (Nat.cast_nonneg (α := ℝ) N)
  rw [div_mul_eq_mul_div] at u
  have h : (2 : ℝ) * N / L^11 ≤ 5000 * N / L^11 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  rw [Prepared.cost, Nat.cast_add]
  calc
    _ ≤ (N : ℝ) / L^11 + N / L^11 := add_le_add (ex.le.trans v) pool
    _ = 2 * N / L^11 := by rw [← add_div, two_mul]
    _ ≤ _ := h.trans u

#print axioms extendWord
#print axioms fillGrid
#print axioms deleteWord
#print axioms refill
#print axioms refillCost
end Gap287.G40
