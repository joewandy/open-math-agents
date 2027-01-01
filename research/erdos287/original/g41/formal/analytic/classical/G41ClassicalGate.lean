import G41ClassicalLegal
import G41Divide

/-! A fixed list of detectors including both endpoints, the non-strict
negative-term guard, and the alternating tests at the unspent level.
The divisor-count exception is handled separately. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset Real Large
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

def ceiling (x : ℝ) := ⌊x^(0.596585:ℝ)⌋₊

def gate (m l f : ℕ) (x V b : ℝ) (u neg : Bool) : List (Test (Pos m l)) :=
  apart (marks m l) ++ chain (longs m l) ++ cubic (b*V) u (marks m l) (longs m l) ++
    (if neg then [tag (marks m l) (guard V b Rosser.directEnd) true] else []) ++
    [tag (all m l) (threshold f (edge x)) false,tag (all m l) (threshold f (ceiling x)) true]

variable {m l f : ℕ} {x V b : ℝ} {u neg : Bool}

def primes (p : Pos m l → ℕ) := (marks m l).map p
def late (p : Pos m l → ℕ) := (longs m l).map p
def whole (p : Pos m l → ℕ) := ((all m l).map p).prod
def level (V b : ℝ) (p : Pos m l → ℕ) := b - mass p (marks m l) / V

theorem whole_eq (p : Pos m l → ℕ) :
    whole p = p .shared*p .extra*p .short*(late p).prod*(primes p).prod := by
  simp only [whole,all,slots,List.map_append,List.map_cons,List.map_nil,List.prod_append,
    List.prod_cons,List.prod_nil,primes,late]
  ring

theorem gate_spec (p : Pos m l → ℕ) (hp : ∀ i, 0 < p i) (hf : 0 < f) (hv : 0 < V) :
    Holds (gate m l f x V b u neg) p ↔
      (primes p).Nodup ∧ (late p).Pairwise (· > ·) ∧
      Rosser.legal u (level V b p * V) (late p) ∧
      (neg = true → 2*Rosser.directEnd ≤ level V b p) ∧
      edge x < f * whole p ∧ f * whole p ≤ ceiling x := by
  have g : Holds (if neg then [tag (marks m l) (guard V b Rosser.directEnd) true] else []) p ↔
      (neg = true → 2*Rosser.directEnd ≤ level V b p) := by
    cases neg <;> simp [Holds,guard_spec p hp _ hv,level]
  have e : level V b p * V = b*V-mass p (marks m l) := by
    rw [level,sub_mul,div_mul_cancel₀ _ hv.ne']
  have t : Holds [tag (all m l) (threshold f (edge x)) false,
      tag (all m l) (threshold f (ceiling x)) true] p ↔
      edge x < f*whole p ∧ f*whole p ≤ ceiling x := by
    rw [holds_cons,threshold_no _ _ hf]
    simp only [Holds,List.forall_mem_singleton,threshold_yes _ _ hf,whole]
  rw [gate,holds_append,t,holds_append,g,holds_append,cubic_spec p hp,holds_append,
    apart_spec,chain_spec,e]
  simp only [primes,late,and_assoc]

theorem edge_ceiling (xo : 1 ≤ x) : edge x ≤ ceiling x ∧ (ceiling x:ℝ) ≤ x := by
  have xp := zero_lt_one.trans_le xo
  have v := log_nonneg xo
  have b := rpow_le_self_of_one_le xo (by norm_num : (0.596585:ℝ) ≤ 1)
  refine ⟨Nat.floor_mono ?_,(Nat.floor_le (rpow_pos_of_pos xp _).le).trans b⟩
  rw [rpow_def_of_pos xp]
  exact exp_le_exp.mpr (by linarith only [v,rpow_nonneg v (0.1:ℝ)])

theorem bound_threshold (f e : ℕ) (fp : 0 < f) (low : f ≤ e) (hi : (e:ℝ) ≤ x) :
    1 < threshold f e ∧ threshold f e ≤ x+1 := by
  have p : (1:ℝ) ≤ f := by exact_mod_cast fp
  rw [threshold]
  refine ⟨(one_lt_div (zero_lt_one.trans_le p)).mpr (by exact_mod_cast Nat.lt_succ_of_le low),?_⟩
  exact (div_le_self (by positivity) p).trans (by push_cast;linarith only [hi])

theorem gate_bounded (hm : m ≤ 5) (hl : l ≤ 10^12) (hf : 0 < f) (he : f ≤ edge x)
    (hv : 0 < V) (hx : V ≤ log x) (xp : 0 < x) (hb : 0.45 ≤ b ∧ b ≤ 0.57158)
    (u neg : Bool) : Bounded (gate m l f x V b u neg) (x+1) := by
  have xo := (one_le_exp_iff.mpr (hv.le.trans hx)).trans_eq (exp_log xp)
  have ec := edge_ceiling xo
  have a := bound_threshold _ _ hf he ((Nat.cast_le.mpr ec.1).trans ec.2)
  have d := bound_threshold _ _ hf (he.trans ec.1) ec.2
  have bl : 1 < exp (b*V) := one_lt_exp_iff.mpr (mul_pos (by linarith only [hb.1]) hv)
  have bh : exp (b*V) ≤ x := (exp_le_exp.mpr
    ((mul_le_of_le_one_left hv.le (by linarith only [hb.2] : b ≤ 1)).trans hx)).trans_eq
      (exp_log xp)
  have gl : 1 ≤ exp ((b-2*Rosser.directEnd)*V) :=
    one_le_exp_iff.mpr (mul_nonneg (by unfold Rosser.directEnd;linarith only [hb.1]) hv.le)
  have gh : exp ((b-2*Rosser.directEnd)*V) ≤ x :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold Rosser.directEnd;linarith) hv.le)).trans bh
  have g : 1 < guard V b Rosser.directEnd ∧ guard V b Rosser.directEnd ≤ x+1 := by
    unfold guard
    have fl := (Nat.one_le_floor_iff _).mpr gl
    have fu := (Nat.floor_le (zero_le_one.trans gl)).trans gh
    push_cast
    have fp : (1:ℝ) ≤ ⌊exp ((b-2*Rosser.directEnd)*V)⌋₊ := by exact_mod_cast fl
    exact ⟨by linarith only [fp],by linarith only [fu]⟩
  have sz : (all m l).length ≤ 10^18 + 2 := by
    simp only [all,List.length_append,List.length_cons,List.length_nil,slots_length]
    omega
  have e : (marks m l).length ≤ 5 := (marks_length m l).le.trans hm
  have z : (longs m l).length ≤ 10^12 := (longs_length m l).le.trans hl
  rw [Bounded,gate]
  constructor
  · have A := (apart_length (marks m l)).trans (Nat.pow_le_pow_left e 2)
    have B := (chain_length (longs m l)).trans z
    have C := (cubic_length (b*V) u (marks m l) (longs m l)).trans z
    split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
  simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  refine ⟨⟨⟨⟨apart_valid _ _,chain_valid _ _⟩,cubic_valid bl (by linarith only [bh]) _ _ _
    (by omega)⟩,?_⟩,tag_valid a.1 a.2 sz _,tag_valid d.1 d.2 sz _⟩
  split
  · rw [List.forall_mem_singleton]
    exact tag_valid g.1 g.2 (by omega) _
  simp

#print axioms gate_spec
#print axioms gate_bounded
end Gap287.G41.Slot
end
