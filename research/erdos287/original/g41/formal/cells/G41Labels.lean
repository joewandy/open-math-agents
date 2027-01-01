import G41Direct
import G41Switched

/-! The actual half-open marked bins partition into the cells of the tape.
A label is never permuted, even if its bin equals another label's bin. -/
namespace Gap287.G41.Cells
set_option maxHeartbeats 3000000

def pieces (k : ℕ) := if k = 0 then 1 else 20
def width (k : ℕ) := if k = 0 then 2000000 else 100000

def InCell : List ℕ → List ℝ → ℕ → ℕ → Prop
  | [], [], _, i => i = 0
  | x::xs, p::ps, k, i =>
      let q := 20^(min (k-1) xs.length)
      let j := i/q
      j < pieces k ∧
      tick (2000000*x + width k*j) ≤ p ∧
      p < tick (2000000*x + width k*(j+1)) ∧
      InCell xs ps (k-1) (i%q)
  | _, _, _, _ => False

private lemma part {x m u : ℕ} {p : ℝ} (lo : tick x ≤ p) (hi : p < tick (x+u*m)) :
    ∃ j < m, tick (x+u*j) ≤ p ∧ p < tick (x+u*(j+1)) := by
  induction m with
  | zero =>
    simp at hi
    exact (not_lt.mpr lo hi).elim
  | succ m ih =>
    rcases lt_or_ge p (tick (x+u*m)) with h|h
    · obtain ⟨j,hj,a,b⟩ := ih h
      exact ⟨j,by omega,a,b⟩
    · exact ⟨m,by omega,h,hi⟩

private lemma blocks (k n : ℕ) :
    20^(min k (n+1)) = 20^(min (k-1) n) * pieces k := by
  cases k with
  | zero => simp [pieces]
  | succ k =>
    rw [show min (k+1) (n+1) = min k n + 1 by omega, Nat.pow_succ]
    simp [pieces]

theorem locate {x : List ℕ} {l : List ℝ} (h : Binned x l) (k : ℕ) :
    ∃ i < 20^(min k x.length), InCell x l k i := by
  induction h generalizing k with
  | nil => exact ⟨0,by simp,rfl⟩
  | @cons b p xs ps h _ ih =>
    obtain ⟨_,lo,hi⟩ := h
    have a : tick (2000000*b) ≤ p := by
      norm_num [tick]
      linarith
    have c : p < tick (2000000*b + width k * pieces k) := by
      have e : width k * pieces k = 2000000 := by
        cases k <;> simp [width,pieces]
      rw [e]
      norm_num [tick]
      linarith
    obtain ⟨d,hd,z,w⟩ := part a c
    obtain ⟨j,hj,sub⟩ := ih (k-1)
    let q := 20^(min (k-1) xs.length)
    have qp : 0 < q := Nat.pow_pos (by decide)
    have quotient : (j+q*d)/q = d := by
      rw [Nat.add_mul_div_left _ _ qp,Nat.div_eq_of_lt hj,zero_add]
    have remainder : (j+q*d)%q = j := by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
    refine ⟨j+q*d,?_,?_⟩
    · rw [List.length_cons,blocks]
      calc
        j+q*d < q+q*d := Nat.add_lt_add_right hj _
        _ = q*(d+1) := by ring
        _ ≤ q*pieces k := Nat.mul_le_mul_left _ hd
    · rw [InCell]
      rw [quotient,remainder]
      exact ⟨hd,z,w,sub⟩

private lemma digitUnique {x u i j : ℕ} {p : ℝ}
    (lo : tick (x+u*i) ≤ p) (hi : p < tick (x+u*(j+1))) : i ≤ j := by
  by_contra! bad
  have z := tickMono (Nat.add_le_add_left (Nat.mul_le_mul_left u bad) x)
  exact (not_lt.mpr (z.trans lo) hi).elim

theorem uniqueLabel {x : List ℕ} {l : List ℝ} {k i j : ℕ}
    (a : InCell x l k i) (b : InCell x l k j) : i = j := by
  induction x generalizing l k i j with
  | nil =>
    cases l with
    | nil => exact (show i = 0 from a).trans (show j = 0 from b).symm
    | cons => contradiction
  | cons v xs ih =>
    cases l with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨_,ai,au,at'⟩ := a
      obtain ⟨_,bi,bu,bt⟩ := b
      have e := le_antisymm (digitUnique ai bu) (digitUnique bi au)
      have f := ih at' bt
      let q := 20^(min (k-1) xs.length)
      calc
        i = i%q + q*(i/q) := (Nat.mod_add_div _ _).symm
        _ = j%q + q*(j/q) := by rw [e,f]
        _ = j := Nat.mod_add_div _ _

theorem closedCaps {x : List ℕ} {l : List ℝ} {k i : ℕ} (a : InCell x l k i) :
    Within l (decode x k i) := by
  induction x generalizing l k i with
  | nil =>
    cases l with
    | nil => exact .nil
    | cons => contradiction
  | cons b xs ih =>
    cases l with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨hj,lo,hi,sub⟩ := a
      have hn : 0 ≤ p := le_trans (by norm_num [tick]) ((tickMono (Nat.zero_le _)).trans lo)
      rw [decode]
      refine .cons ⟨hn,?_⟩ (ih sub)
      by_cases hk : k = 0
      · have d : i / 20^(min (k-1) xs.length) = 0 := by
          simp [pieces,hk] at hj
          simpa [hk] using hj
        rw [d] at hi
        simpa [width,hk] using hi.le
      · simp only [pieces,hk,if_false] at hj
        rw [Nat.mod_eq_of_lt hj]
        simpa [width,hk] using hi.le

/-- Each labelled tuple has a unique paid cell. Its full upper-corner
certificate applies to the tuple and gives both comparisons. -/
theorem labelled {a : Row} (ha : a ∈ signedRows) {l : List ℝ} (h : Binned a.bins l) :
    ∃ i : Fin a.count, InCell a.bins l 3 i.val ∧
      (∀ j : Fin a.count, InCell a.bins l 3 j.val → j = i) ∧
      Cell.mk a i ∈ Cell.tape ∧ Ready l (tick (a.level i)) := by
  obtain ⟨i,hi,u⟩ := locate h 3
  refine ⟨⟨i,hi⟩,u,fun j v => Fin.ext (uniqueLabel v u),?_,rowReady ha (closedCaps u)⟩
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩⟩

#print axioms locate
#print axioms uniqueLabel
#print axioms closedCaps
#print axioms labelled
end Gap287.G41.Cells
