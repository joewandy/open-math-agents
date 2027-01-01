import G41ClassicalRequest
import G41ClassicalPacking
import G41Reverse

/-! Actual Rosser lists give cell allocations at the residual level.
The bounds on both word lengths are derived from the same certificate. -/
noncomputable section
namespace Gap287.G41.Slot
open Real Finset Rosser
open scoped Classical
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false

variable {m l i v : ℕ} {a : Main.Data} {V b z d x : ℝ} {early u adapt neg : Bool}
  {s t y : List ℕ} {p : Pos m l → ℕ} {A : Roots.Assignment}

def index (V : ℝ) (p : Pos m l → ℕ) (i : Pos m l) := lg (p i)/V
def costs (V : ℝ) (p : Pos m l → ℕ) := (slots m l).map (index V p)

theorem logs_map (V : ℝ) (p : Pos m l → ℕ) (xs : List (Pos m l)) :
    Draws.logs V (xs.map p) = xs.map (index V p) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (index V p i :: Draws.logs V (xs.map p)) = index V p i :: xs.map (index V p)
    rw [ih]

theorem log_entry (h : z ∈ Draws.logs V t) : ∃ q ∈ t, z = lg q/V := by
  induction t with
  | nil => simp [Draws.logs] at h
  | cons q t ih =>
    change z ∈ lg q/V :: Draws.logs V t at h
    rcases List.mem_cons.mp h with e|e
    · exact ⟨q,List.mem_cons_self,e⟩
    obtain ⟨r,hr,eq⟩ := ih e
    exact ⟨r,List.mem_cons_of_mem _ hr,eq⟩

theorem costs_eq (V : ℝ) (p : Pos m l → ℕ) :
    costs V p = Draws.logs V (primes p) ++ Draws.logs V (late p) := by
  rw [costs,slots,List.map_append,primes,late,logs_map,logs_map]

theorem normalized (vp : 0 < V) (pr : ∀ q ∈ t, q.Prime)
    (ord : t.Pairwise (· > ·)) (leg : legal u (d*V) t) :
    Cells.Cubic u (Draws.logs V t) d := by
  induction t generalizing u d with
  | nil => exact trivial
  | cons q t ih =>
    rw [legal] at leg
    rw [List.pairwise_cons] at ord
    obtain ⟨_,pt⟩ := List.forall_mem_cons.mp pr
    rw [show Draws.logs V (q::t) = lg q / V :: Draws.logs V t by rfl,Cells.Cubic]
    refine ⟨div_nonneg (log_natCast_nonneg _) vp.le,?_,?_,ih pt ord.2 ?_⟩
    · intro z hz
      obtain ⟨r,hr,rfl⟩ := log_entry hz
      exact div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr (pt _ hr).pos)
        (Nat.cast_le.mpr (ord.1 r hr).le)) vp.le
    · intro h
      rw [← mul_div_assoc,div_le_iff₀ vp]
      exact (leg.1.resolve_left (by simp [h])).le
    rw [sub_mul,div_mul_cancel₀ _ vp.ne']
    exact leg.2

theorem terminal (vp : 0 < a.v) (h : ∀ q ∈ t, q ∈ Partner.L a v z) :
    (t.length:ℝ)*0.000000000001 ≤ (Draws.logs a.v t).sum ∧
    ∀ q ∈ Draws.logs a.v t, q ≤ z := by
  induction t with
  | nil => simp [Draws.logs]
  | cons q t ih =>
    obtain ⟨hq,ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨lo,hi⟩ := (blockSpec.mp hq).2.2.2
    obtain ⟨a₁,a₂⟩ := ih ht
    have e : 0.000000000001 ≤ lg q / a.v := (le_div_iff₀ vp).mpr lo
    rw [show Draws.logs a.v (q::t) = lg q / a.v :: Draws.logs a.v t by rfl,
      List.length_cons,Nat.cast_add,Nat.cast_one,List.sum_cons,List.forall_mem_cons]
    exact ⟨by linarith only [a₁,e],(div_le_iff₀ vp).mpr hi.le,a₂⟩

def Fits (V b ν : ℝ) (p : Pos m l → ℕ) :=
  ∃ ρ s r d, Cells.Fits (costs V p) (ν-0.025-0.000002) b ρ s r d

structure Budget (V b : ℝ) (p : Pos m l → ℕ) : Prop where
  vp : 0 < V
  level : 0.45 ≤ b ∧ b ≤ 0.57158
  marked : m ≤ 5
  long : l ≤ 10^12
  total : (costs V p).sum ≤ b

theorem budget (vp : 0 < a.v) (hb : 0.45 ≤ b ∧ b ≤ 0.57158)
    (hm : m ≤ 5) (sub : ∀ q ∈ late p, q ∈ Partner.L a v z)
    {ν : ℝ} (fit : Fits a.v b ν p) : Budget a.v b p := by
  obtain ⟨ρ,s,r,d,h⟩ := fit
  have hi : (costs a.v p).sum ≤ b := by
    rw [← Cells.totalSum h.assignment]
    linarith only [h.shared,h.rest]
  refine ⟨vp,hb,hm,?_,hi⟩
  have e := (terminal vp sub).1
  rw [costs_eq,List.sum_append] at hi
  have lo : 0 ≤ (Draws.logs a.v (primes p)).sum := by
    apply List.sum_nonneg
    intro t ht
    obtain ⟨q,_,rfl⟩ := log_entry ht
    exact div_nonneg (log_natCast_nonneg _) vp.le
  have len : (late p).length = l := by rw [late,List.length_map,longs_length]
  rw [len] at e
  have le : (l:ℝ) ≤ 10^12 := by linarith only [e,hi,lo,hb.2]
  exact_mod_cast le

theorem direct {r : Cells.Row} (vp : 0 < a.v) (hr : r ∈ Cells.signedRows)
    (hy : y ∈ Price.pieces r.bins) (ht : primes p ∈ LogSwap.lists a.v y)
    (off : u = false → neg = true)
    (h : accepted a v i A s x (Cells.tick (Price.actual r y)) directEnd early u adapt neg p) :
    let B := Cells.tick (Price.actual r y)
    Budget a.v B p ∧ Cells.Split (costs a.v p) 0.185 0.405 ∧
      ∀ ν : ℝ, 0.065 ≤ ν → ν ≤ 1/3 → Fits a.v B ν p := by
  intro B
  have sm := (LogSwap.cellRange hr hy).2.1
  obtain ⟨_,sy,_⟩ := DirectTerms.slots vp ht hy
  have hm : m ≤ 5 := by
    rwa [← sy,List.length_map,primes,List.length_map,marks_length] at sm
  have ready := (DirectTerms.certified vp hr hy ht).1
  have hl : late p ∈ rules (Partner.L a v (top directEnd (level a.v B p) adapt)) u
      (level a.v B p*a.v) := (mem_product.mp h.2.2.1).2
  have sub := large_end vp hl
  obtain ⟨_,ord,leg⟩ := ruleSpec.mp hl
  have c := normalized vp (fun q hq => (blockSpec.mp (sub q hq)).1) ord leg
  have eq : level a.v B p = B-(Draws.logs a.v (primes p)).sum := by
    rw [logs_sum]
    rfl
  have g : u = false → 2*directEnd ≤ level a.v B p := fun he => h.2.1 (off he)
  rw [eq] at g c
  have lim := (terminal vp sub).2
  have aux (ν : ℝ) (lo : 0.065 ≤ ν) (hi : ν ≤ 1/3) :
      Cells.Split (costs a.v p) 0.185 0.405 ∧ Fits a.v B ν p := by
    rw [Fits,costs_eq]
    exact Cells.directCubic ready lo hi c g lim
  have e := aux 0.065 le_rfl (by norm_num)
  exact ⟨budget vp ready.budget hm sub e.2,e.1,fun ν lo hi => (aux ν lo hi).2⟩

theorem reverse {p : Pos 0 l → ℕ} (vp : 0 < a.v)
    (h : accepted a v i A s x reverseLevel reverseEnd true true false false p) :
    Budget a.v reverseLevel p ∧ ∀ ν : ℝ, 0.0588 ≤ ν → ν ≤ 0.221 →
      Fits a.v reverseLevel ν p := by
  have h₁ := h.2.2.1
  rw [(switched a p).1] at h₁
  have hl : late p ∈ rules (Partner.L a v reverseEnd) true (reverseLevel*a.v) :=
    (mem_product.mp h₁).2
  obtain ⟨sub,ord,leg⟩ := ruleSpec.mp hl
  have c := normalized vp (fun q hq => (blockSpec.mp (sub q hq)).1) ord leg
  have aux (ν : ℝ) (lo : 0.0588 ≤ ν) (hi : ν ≤ 0.221) :
      Fits a.v reverseLevel ν p := by
    rw [Fits,costs_eq,(switched a p).2]
    exact Cells.reversedPrime c lo hi
  exact ⟨budget vp (by norm_num [reverseLevel]) (by decide) sub
    (aux _ le_rfl (by norm_num)),aux⟩

#print axioms normalized
#print axioms budget
#print axioms direct
#print axioms reverse
end Gap287.G41.Slot
end
