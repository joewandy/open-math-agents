import G41ClassicalAtoms
import G41Rosser

/-! The marks consume the level once, before checking the alternating
cubic inequalities. Each active inequality has one fixed threshold. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset Real
open scoped Classical
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {w B z : ℝ} {f : ℕ}

def cubic (B : ℝ) : Bool → List ι → List ι → List (Test ι)
  | _, _, [] => []
  | u, s, i::t => (if u then [tag (i::i::i::s) (exp B) true] else []) ++
      cubic B (!u) (i::s) t

theorem cubic_length (B : ℝ) (u : Bool) (s t : List ι) :
    (cubic B u s t).length ≤ t.length := by
  induction t generalizing s u with
  | nil => simp [cubic]
  | cons i t ih =>
    have e := ih (!u) (i::s)
    rw [cubic,List.length_append,List.length_cons]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

def mass (p : ι → ℕ) (s : List ι) := ((s.map p).map Rosser.lg).sum

theorem mass_cons (p : ι → ℕ) (i : ι) (s : List ι) :
    mass p (i::s) = Rosser.lg (p i) + mass p s := by simp [mass]

theorem mass_prod (p : ι → ℕ) (hp : ∀ i, 0 < p i) (s : List ι) :
    0 < ((s.map p).prod:ℝ) ∧ log ((s.map p).prod:ℝ) = mass p s := by
  induction s with
  | nil => simp [mass]
  | cons i s ih =>
    have q : (0:ℝ) < p i := Nat.cast_pos.mpr (hp i)
    rw [List.map_cons,List.prod_cons,Nat.cast_mul,log_mul q.ne' ih.1.ne',ih.2,mass_cons]
    exact ⟨mul_pos q ih.1,rfl⟩

def guard (w b z : ℝ) := ((⌊exp ((b-2*z)*w)⌋₊+1:ℕ):ℝ)
def threshold (f e : ℕ) := ((e+1:ℕ):ℝ) / f

variable [Fintype ι]

theorem cubic_spec (p : ι → ℕ) (hp : ∀ i, 0 < p i)
    (B : ℝ) (u : Bool) (s t : List ι) :
    Holds (cubic B u s t) p ↔ Rosser.legal u (B-mass p s) (t.map p) := by
  induction t generalizing s u with
  | nil => simp [cubic,Holds,Rosser.legal]
  | cons i t ih =>
    rw [cubic,holds_append,ih,List.map_cons,Rosser.legal,mass_cons,
      show B-(Rosser.lg (p i)+mass p s) = B-mass p s-Rosser.lg (p i) by ring]
    refine and_congr_left fun _ => ?_
    cases u with
    | false => simp [Holds]
    | true =>
      have a := mass_prod p hp (i::i::i::s)
      simp only [↓reduceIte,Bool.true_eq_false,false_or,Holds,
        List.forall_mem_singleton,tag_yes]
      rw [← log_lt_iff_lt_exp a.1,a.2,mass_cons,mass_cons,mass_cons]
      constructor <;> intro h <;> linarith

theorem cubic_valid (d : 1 < exp B) {N : ℝ} (b : exp B ≤ N)
    (u : Bool) (s t : List ι) (sz : s.length+t.length ≤ 10^18) :
    ∀ v ∈ cubic B u s t, v.bounded N := by
  induction t generalizing s u with
  | nil => simp [cubic]
  | cons i t ih =>
    rw [cubic,List.forall_mem_append]
    rw [List.length_cons] at sz
    refine ⟨?_,ih _ _ (by rw [List.length_cons];omega)⟩
    split
    · rw [List.forall_mem_singleton]
      exact tag_valid d b (by simp only [List.length_cons];omega) _
    simp

theorem guard_spec (p : ι → ℕ) (hp : ∀ i, 0 < p i) (s : List ι)
    (hw : 0 < w) (b z : ℝ) :
    (tag s (guard w b z) true).holds p ↔ 2*z ≤ b - mass p s / w := by
  have h := mass_prod p hp s
  rw [tag_yes,guard,Nat.cast_lt,Nat.lt_succ_iff,Nat.le_floor_iff (exp_pos _).le,
    ← log_le_iff_le_exp h.1,h.2,le_sub_comm,div_le_iff₀ hw]

theorem threshold_yes (p : ι → ℕ) (s : List ι) (hf : 0 < f) (e : ℕ) :
    (tag s (threshold f e) true).holds p ↔ f*(s.map p).prod ≤ e := by
  have fp : (0:ℝ) < f := Nat.cast_pos.mpr hf
  rw [tag_yes,threshold,lt_div_iff₀ fp,mul_comm,← Nat.cast_mul,Nat.cast_lt,Nat.lt_succ_iff]

theorem threshold_no (p : ι → ℕ) (s : List ι) (hf : 0 < f) (e : ℕ) :
    (tag s (threshold f e) false).holds p ↔ e < f*(s.map p).prod := by
  rw [← not_le,← threshold_yes p s hf]
  rfl

#print axioms cubic_spec
#print axioms cubic_valid
#print axioms guard_spec
#print axioms threshold_no
end Gap287.G41.Slot
end
