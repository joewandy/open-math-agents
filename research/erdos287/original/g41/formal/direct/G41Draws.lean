import G41Price
import G41Transfer
import G41Coverage

/-! Link labelled marked terms in the direct estimate to the subset
score at a specific integer. Each prime dividing the integer is available
once, including on nonsquarefree inputs. -/
noncomputable section
namespace Gap287.G41.Draws
open Finset Real Price Cells
open scoped Classical
set_option maxHeartbeats 2500000

def choices (V : ℝ) (s : Finset ℕ) (j : ℕ) := s.filter fun p => Test.bin V p = j

def profile (V : ℝ) (s : Finset ℕ) := s.toList.map (Test.bin V)

def draw (V : ℝ) : List ℕ → Finset ℕ → Finset (List ℕ)
  | [],_ => {[]}
  | i::xs,s => (choices V s i).biUnion fun p => (draw V xs (s.erase p)).image (List.cons p)

variable {s : Finset ℕ} {p i : ℕ} {xs t : List ℕ} {V : ℝ}

theorem multiplicity (V : ℝ) (s : Finset ℕ) (i : ℕ) :
    (profile V s).count i = (choices V s i).card := by
  induction s using Finset.induction_on with
  | empty => simp [profile,choices]
  | @insert p s hs ih =>
    unfold profile at ih ⊢
    rw [((toList_insert hs).map _).count_eq, List.map_cons]
    by_cases h : Test.bin V p = i
    · rw [h,List.count_cons_self,ih]
      simp [choices,filter_insert,h,hs]
    · rw [List.count_cons_of_ne h,ih]
      simp [choices,filter_insert,h]

theorem distinct (h : t ∈ draw V xs s) :
    t.Nodup ∧ (∀ p ∈ t, p ∈ s) ∧ t.map (Test.bin V) = xs := by
  induction xs generalizing t s with
  | nil => simp [draw] at h;subst t;simp
  | cons i xs ih =>
    obtain ⟨p,hp,val⟩ := mem_biUnion.mp h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp val
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,d,e⟩ := ih ht
    refine ⟨List.nodup_cons.mpr ⟨fun l => (mem_erase.mp (d p l)).1 rfl,c⟩,?_,
      by simp [b,e]⟩
    intro j hj
    obtain rfl|h := List.mem_cons.mp hj
    · exact a
    · exact (mem_erase.mp (d _ h)).2

def count (V : ℝ) (s : Finset ℕ) (xs : List ℕ) :=
  ∏ j ∈ xs.toFinset, (choices V s j).card.descFactorial (xs.count j)

theorem factorials (V : ℝ) (s : Finset ℕ) (xs : List ℕ) :
    count V s xs = reps xs * selections (profile V s) xs := by
  rw [repetitions xs xs.toFinset (fun _ h => List.mem_toFinset.mpr h),selections,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [multiplicity,Nat.descFactorial_eq_factorial_mul_choose]

theorem head (V : ℝ) (s : Finset ℕ) (i : ℕ) (xs : List ℕ) :
    count V s (i::xs) = (choices V s i).card.descFactorial (xs.count i+1) *
      ∏ j ∈ xs.toFinset.erase i, (choices V s j).card.descFactorial (xs.count j) := by
  rw [count,List.toFinset_cons,← mul_prod_erase _ _ (mem_insert_self i xs.toFinset),
    List.count_cons_self,erase_insert_eq_erase]
  congr 1
  exact prod_congr rfl fun _ h => by rw [List.count_cons_of_ne (mem_erase.mp h).1.symm]

theorem debit (hp : p ∈ choices V s i) (xs : List ℕ) :
    count V s (i::xs) = (choices V s i).card * count V (s.erase p) xs := by
  have ins : count V (s.erase p) xs =
      ∏ j ∈ insert i xs.toFinset, (choices V (s.erase p) j).card.descFactorial (xs.count j) := by
    apply prod_subset (subset_insert _ _)
    intro j _ hj
    simp [List.count_eq_zero_of_not_mem (fun q => hj (List.mem_toFinset.mpr q))]
  have same (j : ℕ) (ne : j ≠ i) : choices V (s.erase p) j = choices V s j := by
    ext r
    simp only [choices,mem_filter,mem_erase]
    by_cases eq : r = p
    · subst r;simp [(mem_filter.mp hp).2,Ne.symm ne]
    · simp [eq]
  have eq : choices V (s.erase p) i = (choices V s i).erase p := by
    ext t;simp [choices,and_assoc]
  have c : (choices V (s.erase p) i).card + 1 = (choices V s i).card := by
    rw [eq,card_erase_add_one hp]
  rw [head,ins,← mul_prod_erase _ _ (mem_insert_self i xs.toFinset),erase_insert_eq_erase,
    ← mul_assoc]
  congr 1
  · rw [← c,Nat.succ_descFactorial_succ]
  · exact prod_congr rfl fun _ h => by rw [same _ (mem_erase.mp h).1]

theorem size (V : ℝ) (s : Finset ℕ) (xs : List ℕ) :
    (draw V xs s).card = count V s xs := by
  induction xs generalizing s with
  | nil => simp [draw,count]
  | cons i xs ih =>
    have sep : (↑(choices V s i) : Set ℕ).PairwiseDisjoint
        (fun p => (draw V xs (s.erase p)).image (List.cons p)) := by
      intro a _ b _ ne
      apply disjoint_left.mpr
      intro y hy hy'
      obtain ⟨u,_,hu⟩ := mem_image.mp hy
      obtain ⟨v,_,hv⟩ := mem_image.mp hy'
      exact ne (List.cons.inj (hu.trans hv.symm)).1
    rw [draw,card_biUnion sep]
    by_cases e : choices V s i = ∅
    · simp [head,e]
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      apply Nat.eq_of_mul_eq_mul_left pos
      rw [mul_sum]
      calc
        _ = ∑ _ ∈ choices V s i, count V s (i::xs) := by
          apply sum_congr rfl
          intro p hp
          have inj : Function.Injective (List.cons p : List ℕ → List ℕ) :=
            fun _ _ q => (List.cons.inj q).2
          rw [card_image_of_injective _ inj,ih,debit hp]
        _ = _ := by simp [sum_const]

def fine (V : ℝ) (p : ℕ) := ⌊1360*log (p:ℝ)/V⌋₊
def logs (V : ℝ) (t : List ℕ) := t.map fun p => log (p:ℝ)/V

theorem smallGrid (vp : 0 < V) (p : ℕ) :
    20 * Test.bin V p ≤ fine V p ∧ fine V p < 20 * Test.bin V p+20 ∧
    (fine V p:ℝ)/1360 ≤ log (p:ℝ)/V ∧ log (p:ℝ)/V < ((fine V p:ℝ)+1)/1360 := by
  have lp : 0 ≤ log (p:ℝ) := by
    by_cases e : p = 0
    · simp [e]
    · exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e)
  have l : (Test.bin V p:ℝ) ≤ 68*log (p:ℝ)/V := Nat.floor_le (by positivity)
  have h : 68*log (p:ℝ)/V < (Test.bin V p:ℝ)+1 := Nat.lt_floor_add_one _
  have a : (fine V p:ℝ) ≤ 1360*log (p:ℝ)/V := Nat.floor_le (by positivity)
  have b : 1360*log (p:ℝ)/V < (fine V p:ℝ)+1 := Nat.lt_floor_add_one _
  have eq (c : ℝ) : c*log (p:ℝ)/V = c*(log (p:ℝ)/V) := mul_div_assoc _ _ _
  rw [eq] at l h a b
  refine ⟨Nat.le_floor ?_,Nat.lt_of_not_ge ?_,by linarith,by linarith⟩
  · rw [eq]
    push_cast
    linarith
  · intro e
    have g : (20:ℝ)*Test.bin V p+20 ≤ fine V p := by exact_mod_cast e
    linarith

theorem placement (vp : 0 < V) (h : t ∈ draw V xs s) :
    t.map (fine V) ∈ pieces xs ∧ Inside (logs V t) (t.map (fine V)) := by
  rw [← gridPieces,← (distinct h).2.2]
  clear h
  induction t with
  | nil => exact ⟨by simp [grid],.nil⟩
  | cons p ps ih =>
    obtain ⟨lo,hi,l,u⟩ := smallGrid vp p
    have bound : fine V p-20*Test.bin V p < 20 := by omega
    refine ⟨List.mem_flatMap.mpr ⟨_,List.mem_range.mpr bound,List.mem_map.mpr
      ⟨_,ih.1,?_⟩⟩,.cons ⟨l,u.le⟩ ih.2⟩
    simp only [List.map_cons,Nat.add_sub_of_le lo]

def marks (V : ℝ) (n : ℕ) (xs y : List ℕ) :=
  (draw V xs n.primeFactors).filter fun t => t.map (fine V) = y

theorem occurrence {a : Row} {n : ℕ} {y : List ℕ} (vp : 0 < V)
    (h : t ∈ marks V n a.bins y) :
    t.Nodup ∧ (∀ p ∈ t, p.Prime ∧ p ∣ n) ∧ t.map (Test.bin V) = a.bins ∧
      y ∈ pieces a.bins ∧ Inside (logs V t) y := by
  obtain ⟨m,rfl⟩ := mem_filter.mp h
  obtain ⟨f,g,j⟩ := distinct m
  exact ⟨f,fun p hp => ⟨Nat.prime_of_mem_primeFactors (g p hp),
    Nat.dvd_of_mem_primeFactors (g p hp)⟩,j,placement vp m⟩

theorem gridSum (xs y : List ℕ) (hy : y ∈ grid 20 xs) :
    sumR (grid 20 xs) (fun u => if y=u then 1 else 0) = 1 := by
  induction xs generalizing y with
  | nil => simp only [grid,List.mem_singleton] at hy; simp [gridEmpty,hy]
  | cons j xs ih =>
    obtain ⟨k,hk,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    rw [byLabel]
    have single : sumR (List.range 20) (fun i => if k=i then 1 else 0) = 1 := by
      rw [sumR,← List.sum_toFinset _ List.nodup_range]
      simp [hk]
    refine Eq.trans ?_ single
    apply sumCongr
    intro i _
    by_cases h : i = k
    · subst i
      simp only [List.cons.injEq,true_and,ite_true]
      exact ih z hz
    · simp [Ne.symm h,sumConst]

theorem swap {α β : Type} (s : List α) (f : α → β → ℝ) (u : Finset β) :
    sumR s (fun i => ∑ j ∈ u, f i j) = ∑ j ∈ u, sumR s (fun i => f i j) := by
  induction s with
  | nil => simp [sumR]
  | cons a s ih =>
    simp only [sumR,List.map_cons,List.sum_cons,sum_add_distrib] at ih ⊢
    rw [ih]

theorem total (vp : 0 < V) (n : ℕ) (xs : List ℕ) :
    sumR (pieces xs) (fun y => ((marks V n xs y).card:ℝ)) =
      (reps xs:ℝ) * (selections (Test.profile V n) xs:ℝ) := by
  let s := draw V xs n.primeFactors
  have eq (y : List ℕ) :
      ((marks V n xs y).card:ℝ) = ∑ t ∈ s, if t.map (fine V) = y then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [marks,s]
  simp_rw [eq]
  rw [swap]
  have one (t : List ℕ) (h : t ∈ s) :
      sumR (pieces xs) (fun y => if t.map (fine V) = y then 1 else 0) = 1 := by
    rw [← gridPieces]
    apply gridSum
    rw [gridPieces]
    exact (placement vp h).1
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul,mul_one]
  unfold s
  rw [size,factorials,Nat.cast_mul]
  rfl

def sign (a : Row) : ℝ := if plus a then 1 else -1

theorem signRate (a : Row) :
    rate a * sign a * (reps a.bins:ℝ) = (a.numerator:ℝ)/100000000 := by
  have pos : 0 < (reps a.bins:ℝ) := by
    rw [repetitions a.bins a.bins.toFinset (fun _ h => List.mem_toFinset.mpr h)]
    exact_mod_cast Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
  unfold rate sign plus
  rw [Nat.cast_natAbs,Int.cast_abs]
  by_cases h : 0 < a.numerator
  · have p : 0 < (a.numerator:ℝ) := by exact_mod_cast h
    rw [if_pos (decide_eq_true h),abs_of_pos p]
    field_simp
  · have p : (a.numerator:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt h
    rw [if_neg (by simpa only [decide_eq_true_eq] using h),abs_of_nonpos p]
    field_simp

def charged (V : ℝ) (n : ℕ) (a : Row) (y : List ℕ) :=
  sign a * Test.rough V n * ((marks V n a.bins y).card:ℝ)

theorem point (vp : 0 < V) (n : ℕ) :
    Test.direct V n =
      sumR signedRows (fun a => rate a * sumR (pieces a.bins) (charged V n a)) := by
  suffices ∀ rows : List Row,
      Test.rough V n * (((rows.map fun a => contribution (Test.profile V n)
        (a.bins,a.numerator)).sum:ℤ):ℝ)/100000000 =
      sumR rows (fun a => rate a * sumR (pieces a.bins) (charged V n a)) by
    rw [Test.direct,score,table,List.map_map]
    exact this _
  intro rows
  induction rows with
  | nil => simp [sumR]
  | cons a rows ih =>
    rw [List.map_cons,List.sum_cons,Int.cast_add,mul_add,add_div,ih]
    apply congrArg (· + sumR rows (fun a => rate a * sumR (pieces a.bins) (charged V n a)))
    unfold charged contribution
    dsimp only
    rw [sumLeft,total vp,Int.cast_mul,Int.cast_natCast]
    have e := signRate a
    linear_combination - Test.rough V n * (selections (Test.profile V n) a.bins:ℝ) * e

open Moment
variable (b : Sample) (V : ℝ) (P : ℕ → ℝ) (i j : ℕ)
def weighted (a : Row) (y : List ℕ) :=
  ∑ n ∈ b.nodes, Test.base b V P i n * charged V (b.T j n) a y

theorem direct (vp : 0 < V) : Test.upper b V P i j Test.direct =
    sumR signedRows (fun a => rate a * sumR (pieces a.bins) (weighted b V P i j a)) := by
  unfold Test.upper weighted
  simp_rw [point vp,swap,Finset.mul_sum]
  rw [swap]
  apply sum_congr rfl
  intro n _
  rw [← sumLeft]
  apply sumCongr
  intro a _
  rw [mul_left_comm,← sumLeft]

#print axioms multiplicity
#print axioms distinct
#print axioms factorials
#print axioms head
#print axioms debit
#print axioms size
#print axioms smallGrid
#print axioms placement
#print axioms occurrence
#print axioms gridSum
#print axioms swap
#print axioms total
#print axioms signRate
#print axioms point
#print axioms direct
end Gap287.G41.Draws
