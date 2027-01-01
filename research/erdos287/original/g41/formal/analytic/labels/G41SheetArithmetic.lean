import G41SheetIdentities

noncomputable section G41DetectTau

/-! Arithmetic conditions on tuples created by independent projections.
The size test and the word order may fail before summing the Fourier
expansion. The tests needed for each individual estimate still hold.
In particular a squarefree recombination has exactly the same count
of divisors as any original tuple with those two word lengths. -/
namespace Gap287.G41.Slot.Deal
open Finset Real Roster
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {m l : ℕ} {p : Coord m l} {a b f n h : ℕ} {α : ℤ} {x : ℝ}

theorem list_tau (L : List ℕ) (pr : ∀ p ∈ L, Nat.Prime p) (sf : Squarefree L.prod) :
    L.prod.divisors.card = 2^L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.prod_cons] at sf
    have t := Nat.squarefree_mul_iff.mp sf
    have r := pr p List.mem_cons_self
    have c : p.divisors.card = 2 := by simp [r.divisors,r.ne_one.symm]
    rw [List.length_cons,List.prod_cons,t.1.card_divisors_mul,c,
      ih (fun q h => pr q (List.mem_cons_of_mem p h)) t.2.2,pow_succ']

theorem whole_partner (p : Coord m l) : whole p = auxiliary p * coreSize p := by
  rw [whole_eq,auxiliary,coreSize]
  ring

theorem whole_slots (p : Coord m l) :
    whole p = auxiliary p * (p .short * value p (slots m l)) := by
  simp only [whole_eq,auxiliary,value,slots,List.map_append,List.prod_append,primes,late]
  ring

theorem whole_tau (sf : Squarefree (whole p))
    (pr : ∀ i ∈ slots m l, (p i).Prime)
    (hs : (p .short).divisors.card = 2^h)
    (ha : (auxiliary p).divisors.card = 2^n) :
    (whole p).divisors.card = 2^n * 2^h * 2^l * 2^m := by
  rw [whole_slots] at sf ⊢
  have c := Nat.squarefree_mul_iff.mp sf
  have d := Nat.squarefree_mul_iff.mp c.2.2
  rw [c.1.card_divisors_mul,d.1.card_divisors_mul,hs,ha]
  have e : ∀ k ∈ (slots m l).map p, Nat.Prime k := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact pr i hi
  rw [value,list_tau _ e d.2.2,List.length_map,slots_length,pow_add]
  ring

theorem core_mem {i : Pos m l} (hi : i = .short ∨ i ∈ slots m l) :
    p i ∣ coreSize p := by
  have eq : coreSize p = p .short * value p (slots m l) := by
    simp only [coreSize,value,slots,List.map_append,List.prod_append,primes,late]
    ring
  rw [eq]
  rcases hi with rfl|hi
  · exact dvd_mul_right _ _
  exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem hi)) _

theorem core_unit (t : ∀ i, (i = .short ∨ i ∈ slots m l) → f.Coprime (p i)) :
    f.Coprime (coreSize p) := by
  have h : ∀ L : List (Pos m l), (∀ i ∈ L, f.Coprime (p i)) → f.Coprime (value p L) := by
    intro L
    induction L with
    | nil => simp [value]
    | cons i L ih =>
      intro c
      rw [value_cons,Nat.coprime_mul_iff_right]
      exact ⟨c _ List.mem_cons_self,ih fun _ e => c _ (List.mem_cons_of_mem _ e)⟩
  have eq : coreSize p = p .short * value p (slots m l) := by
    simp only [coreSize,value,slots,List.map_append,List.prod_append,primes,late]
    ring
  rw [eq,Nat.coprime_mul_iff_right]
  exact ⟨t _ (Or.inl rfl),h _ fun _ e => t _ (Or.inr e)⟩

variable {D : Deal m l} {A : Finset (Record m l)}
  {q d : Roots.Assignment → ℕ} {u : Coord m l} {y : Section m l}

structure Original (x : ℝ) (f B : ℕ) (α : ℤ) (n h : ℕ) (A : Finset (Record m l)) : Prop where
  cheap : Slot.cheap x f n h m l
  short : ∀ t ∈ A, (t.2 .short).divisors.card = 2^h
  first : ∀ t ∈ A, (auxiliary t.2).divisors.card = 2^n
  pr : ∀ t ∈ A, ∀ i ∈ slots m l, Nat.Prime (t.2 i)
  free : ∀ t ∈ A, (f*B*α.natAbs).Coprime (coreSize t.2)

variable {B : ℕ} (r : Original x f B α n h A) (al : Aligned A q d)
    (hu : u ∈ D.rows A) (hy : y ∈ D.cols A)
local notation "P" => D.fill q d u y

include r al hu hy in
theorem free : (f*B*α.natAbs).Coprime (coreSize P) := by
  refine core_unit fun i hi => ?_
  obtain ⟨t,ht,k⟩ := origin al hu hy i
  rw [k]
  exact (r.free t ht).of_dvd_right (core_mem hi)

include r al hu hy in
theorem small (fp : 0 < f) (sf : Squarefree (whole P)) :
    ¬ Large.exceptional (log x) (whole P) := by
  obtain ⟨t,ht,e⟩ := origin al hu hy .short
  have a : (P .short).divisors.card = 2^h := by rw [e,r.short t ht]
  have b : (auxiliary P).divisors.card = 2^n := by
    obtain ⟨s,hs,k⟩ := mem_image.mp (mem_product.mp (mem_product.mp (mem_product.mp hy).2).2).2
    have c : auxiliary P = auxiliary s.2 := by
      rw [auxiliary,auxiliary,fill_q,fill_d,← k,(al _ hs).1,(al _ hs).2]
    rw [c,r.first s hs]
  have pr (i) (hi : i ∈ slots m l) : Nat.Prime (P i) := by
    obtain ⟨t,ht,k⟩ := origin al hu hy i
    rw [k]
    exact r.pr t ht i hi
  unfold Large.exceptional
  rw [whole_tau sf pr a b]
  apply not_le_of_gt
  refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) r.cheap
  unfold count
  exact Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr fp.ne'⟩)

end Gap287.G41.Slot.Deal
end G41DetectTau
