import G41Edges
import G41Supply

/-! Construct the tuple one label at a time. Exclude the primes of the previous
differences at the same step as the medium primes and the single reservation. -/
namespace Gap287.G41.Setup
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

def bad (k m x : ℕ) (h : ℕ → ℕ) (p : ℕ) :=
  (range p).filter fun r => (x+B k*r)%p ∈ (range m).image (fun a => h a % p)

variable {k m v p x : ℕ} {h : ℕ → ℕ}

theorem away (hp : p.Prime) (big : 2*k < p) : Nat.Coprime p (B k) := by
  unfold B
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨pq,lo⟩ := smallSpec hq
  exact ((Nat.coprime_primes hp pq).mpr (by omega)).pow_right _

theorem badSize (hp : p.Prime) (big : 2*k < p) : (bad k m x h p).card ≤ m := by
  let target := (range m).image fun a => h a % p
  have scale : target.card ≤ m := card_image_le.trans (card_range _).le
  apply le_trans _ scale
  apply card_le_card_of_injOn (fun r => (x+B k*r)%p)
  · exact fun _ hr => (mem_filter.mp hr).2
  intro r hr s hs e
  have eq : x+B k*r ≡ x+B k*s [MOD p] := e
  have same := Nat.ModEq.cancel_left_of_coprime (away hp big).gcd_eq_one
    (Nat.ModEq.add_left_cancel' x eq)
  exact same.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hr).1)
    (mem_range.mp (mem_filter.mp hs).1)

theorem chooseNext (hk : 10000 ≤ k) (div : 11 ∣ k) (lt : m < k)
    (ok : Partial k v m h) : ∃ y : ℕ, Slot k m y ∧ Match k m y ∧
      ∀ p ∈ forbid k (book m h) v, ∀ i < m, ¬ h i ≡ y [MOD p] := by
  obtain ⟨x,c⟩ := candidates hk m
  obtain ⟨pos,top⟩ := bookBudget hk div lt.le ok
  have cap : book m h ≤ k^(902*k^3) :=
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans top
  obtain ⟨count,recip⟩ := limits hk pos cap v
  have valid : Sieve.Valid (forbid k (book m h) v) (bad k m x h) k := by
    intro p hp
    obtain ⟨pr,above⟩ := forbidSpec hk hp
    exact ⟨pr,filter_subset ..,(badSize pr above).trans lt.le⟩
  obtain ⟨j,jl,pass⟩ := Sieve.supply (by omega : 2 ≤ k) count valid
    (fun _ hp => (forbidSpec hk hp).2.le) recip
  refine ⟨x+B k*j,(c j jl).1,(c j jl).2,?_⟩
  intro p hp i il eq
  have pj : j%p ≡ j [MOD p] := Nat.mod_mod j p
  have hmod := ((pj.mul_left (B k)).add_left x).trans eq.symm
  exact pass p hp (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (forbidSpec hk hp).1.pos),
    mem_image.mpr ⟨i,mem_range.mpr il,Eq.symm hmod⟩⟩)

theorem extend (hk : 10000 ≤ k) (div : 11 ∣ k) (lt : m < k)
    (ok : Partial k v m h) : ∃ h', Partial k v (m+1) h' := by
  obtain ⟨y,sl,mt,avoid⟩ := chooseNext hk div lt ok
  let h' := Function.update h m y
  have old (i : ℕ) (il : i < m) : h' i = h i := Function.update_of_ne il.ne y h
  have last : h' m = y := Function.update_self ..
  have pos := (bookBudget hk div lt.le ok).1
  refine ⟨h',?_,?_,?_⟩
  · intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · rwa [e,last]
    rw [old i e]; exact ok.slots i e
  · intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · rwa [e,last]
    rw [old i e]; exact ok.congruences i e
  intro p pr above
  have kind (e : ℕ × ℕ) (he : e ∈ edges (m+1)) (d : p ∣ diff h' e) :
      (e ∈ edges m ∧ p ∣ diff h e) ∨
      (e.2 = m ∧ e.1 < m ∧ h e.1 ≡ y [MOD p] ∧ k^5 < p ∧ p ≠ v ∧ ¬ p ∣ book m h) := by
    obtain ⟨a,b⟩ := memEdge.mp he
    have il : e.1 < m := by omega
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ b) with new|prev
    · right
      rw [diff,new,last,old _ il] at d
      have cmp := (apart hk il (ok.slots _ il) sl).1
      have eq : h e.1 ≡ y [MOD p] := (Nat.modEq_iff_dvd' cmp.le).mpr d
      have no : ¬(p ≤ k^5 ∨ p = v ∨ p ∈ (book m h).primeFactors) :=
        fun test => avoid p (inForbid pr above test) _ il eq
      push Not at no
      exact ⟨new,il,eq,no.1,no.2.1,fun hd =>
        no.2.2 (Nat.mem_primeFactors.mpr ⟨pr,hd,pos.ne'⟩)⟩
    left
    rw [diff,old _ prev,old _ il] at d
    exact ⟨memEdge.mpr ⟨a,prev⟩,d⟩
  intro e he de
  rcases kind e he de with ⟨u,d⟩|⟨u,a,t,s,ne,no⟩
  · obtain ⟨s,ne,un⟩ := ok.separated p pr above e u d
    refine ⟨s,ne,?_⟩
    intro f hf df
    rcases kind f hf df with ⟨w,g⟩|⟨_,_,_,_,_,no⟩
    · exact un f w g
    exact (no (dividesBook u d)).elim
  refine ⟨s,ne,?_⟩
  intro f hf df
  rcases kind f hf df with ⟨w,g⟩|⟨w,b,z,_⟩
  · exact (no (dividesBook w g)).elim
  exact Prod.ext (by
    by_contra diff'
    exact no (shared b a diff' (z.trans t.symm))) (w.trans u.symm)

theorem tuple (hk : 10000 ≤ k) (div : 11 ∣ k) (v : ℕ) :
    ∃ h, Partial k v k h := by
  have make (m : ℕ) (cap : m ≤ k) : ∃ h, Partial k v m h := by
    induction m with
    | zero =>
      refine ⟨fun _ => 0,fun _ hi => (Nat.not_lt_zero _ hi).elim,
        fun _ hi => (Nat.not_lt_zero _ hi).elim,?_⟩
      intro p _ _ e he
      exact (Nat.not_lt_zero _ (memEdge.mp he).2).elim
    | succ m ih =>
      obtain ⟨h,ok⟩ := ih (by omega)
      exact extend hk div cap ok
  exact make k le_rfl

#print axioms away
#print axioms badSize
#print axioms chooseNext
#print axioms extend
#print axioms tuple
end Gap287.G41.Setup
