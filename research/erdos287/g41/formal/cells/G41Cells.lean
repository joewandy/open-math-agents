import G41Bands

/-! The signed trace as a priority list of rectangular downsets.
A row fallback always has a certificate at the full upper endpoints. -/
namespace Gap287.G41.Cells
set_option maxHeartbeats 3000000

/-- Level and two allocation witnesses for one upper box. -/
structure Ticket where
  price : ℕ
  smooth : ℕ
  links : List (ℕ × ℕ)

structure Box where
  cap : List ℕ
  ticket : Ticket

/-- Bins in label order, largest first. The signed numerator has denominator 10^8. -/
structure Row where
  bins : List ℕ
  numerator : ℤ
  cuts : List Box
  base : Ticket

def fullTop (xs : List ℕ) : List ℕ :=
  xs.map fun x => 2000000*x+2000000

/-- Split the first k labelled bins in twentieths, last varying digit fastest.
The remaining labels keep their full bins. -/
def decode : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | x::xs, k, i =>
    let v := if k = 0 then 20 else i / 20^(min (k-1) xs.length) % 20 + 1
    (2000000*x+100000*v) :: decode xs (k-1) (i % 20^(min (k-1) xs.length))

def Row.count (a : Row) : ℕ := 20^(min 3 a.bins.length)

def Row.top (a : Row) (i : Fin a.count) : List ℕ := decode a.bins 3 i.val

def under : List ℕ → List ℕ → Bool
  | [], [] => true
  | x::xs, y::ys => decide (x ≤ y) && under xs ys
  | _, _ => false

def firstPrice (top : List ℕ) (base : Ticket) : List Box → ℕ
  | [] => base.price
  | b::bs => if under top b.cap then b.ticket.price else firstPrice top base bs

/-- Paid level in 1/136000000 units. -/
def Row.level (a : Row) (i : Fin a.count) : ℕ :=
  firstPrice (a.top i) a.base a.cuts

theorem pointBound (xs : List ℕ) (k i : ℕ) :
    under (decode xs k i) (fullTop xs) = true := by
  induction xs generalizing k i with
  | nil => rfl
  | cons x xs ih =>
    simp only [decode,fullTop,List.map_cons,under,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨?_,ih (k-1) _⟩
    have m := Nat.mod_lt (i / 20^(min (k-1) xs.length)) (by decide : 0 < 20)
    split <;> omega

theorem enlarge {l : List ℝ} {cap cap' : List ℕ} (h : Within l cap)
    (le : under cap cap' = true) : Within l cap' := by
  induction h generalizing cap' with
  | nil =>
    cases cap' with
    | nil => exact .nil
    | cons => simp [under] at le
  | cons a _ ih =>
    cases cap' with
    | nil => simp [under] at le
    | cons =>
      simp only [under,Bool.and_eq_true,decide_eq_true_eq] at le
      exact .cons ⟨a.1,a.2.trans (tickMono le.1)⟩ (ih le.2)

def valid (cap : List ℕ) (q : Ticket) : Bool :=
  let a := load cap q.smooth
  decide (61200000 ≤ q.price ∧ q.price ≤ 77734880 ∧ cap.sum + 8000000 ≤ q.price ∧
      a.s ≤ 25160000 ∧ a.r ≤ 55080000) &&
    covers cap q.price 5437280 41934240 q.links

def good (a : Row) : Bool :=
  valid (fullTop a.bins) a.base && a.cuts.all (fun c => valid c.cap c.ticket)

/-- Both types of comparison, including the directed integration domain. -/
structure Ready (l : List ℝ) (b : ℝ) : Prop where
  budget : 0.45 ≤ b ∧ b ≤ 0.57158
  mass : l.sum + 4/68 ≤ b
  range : 1 ≤ 17*(b-l.sum) ∧ 17*(b-l.sum) ≤ 10
  smooth : Split l 0.185 0.405
  signed : ∀ w : ℝ, 0.03998 ≤ w → w ≤ 0.30834 → Prefix l w b

theorem validSound {l : List ℝ} {cap : List ℕ} {q : Ticket} (h : Within l cap)
    (ok : valid cap q = true) : Ready l (tick q.price) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,hc⟩ := ok
  have lo : 0.45 ≤ tick q.price := le_trans (by norm_num [tick]) (tickMono h₁)
  have hi : tick q.price ≤ 0.57158 := le_trans (tickMono h₂) (by norm_num [tick])
  have a : l.sum + 4/68 ≤ tick q.price := by
    obtain ⟨_,hs⟩ := withinSum h
    apply le_trans _ (tickMono h₃)
    simp only [tick,Nat.cast_add,add_div]
    unfold tick at hs
    norm_num
    linarith
  have n := (withinSum h).1
  refine ⟨⟨lo,hi⟩,a,⟨by linarith,by linarith⟩,?_,?_⟩
  · exact splitOfPack (loadSound h (code := q.smooth)
      (le_trans (tickMono h₄) (by norm_num [tick])) le_rfl le_rfl
      (le_trans (tickMono h₅) (by norm_num [tick])))
  · intro w h₆ h₇
    exact coversSound h hc ((by norm_num [tick] : tick 5437280 ≤ 0.03998).trans h₆)
      (h₇.trans (by norm_num [tick]))

private lemma lookupSound {l : List ℝ} {cap : List ℕ} {bs : List Box} {q : Ticket}
    (h : Within l cap) (ok : bs.all (fun c => valid c.cap c.ticket) = true)
    (base : Ready l (tick q.price)) : Ready l (tick (firstPrice cap q bs)) := by
  induction bs with
  | nil => exact base
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rw [firstPrice]
    split
    · rename_i hle
      exact validSound (enlarge h hle) ok.1
    · exact ih ok.2

theorem cellReady {a : Row} (ok : good a = true) {i : Fin a.count}
    {l : List ℝ} (h : Within l (a.top i)) : Ready l (tick (a.level i)) := by
  simp only [good,Bool.and_eq_true] at ok
  exact lookupSound h ok.2 (validSound (enlarge h (pointBound _ _ _)) ok.1)

/-- The alternating cubic tests on a decreasing list. The Boolean chooses
whether to test the first position (upper list) or the second (lower). -/
def Cubic : Bool → List ℝ → ℝ → Prop
  | _, [], _ => True
  | flag, p::t, b =>
    0 ≤ p ∧ (∀ q ∈ t, q ≤ p) ∧ (flag = true → 3*p ≤ b) ∧ Cubic (!flag) t (b-p)

theorem doubled {flag : Bool} {l : List ℝ} {b : ℝ} (h : Cubic flag l b)
    (e : flag = false → ∀ p ∈ l, 2*p ≤ b) : Double l b := by
  induction l generalizing flag b with
  | nil => trivial
  | cons p t ih =>
    obtain ⟨hn,ho,hf,ht⟩ := h
    refine ⟨hn,?_,ih ht ?_⟩
    · cases flag with
      | false => exact e rfl p (.head _)
      | true => linarith [hf rfl]
    · intro he q hq
      have hf' : flag = true := by simpa using he
      linarith [ho q hq, hf hf']

theorem direct {l t : List ℝ} {b w : ℝ} (h : Ready l b)
    (lo : 0.03998 ≤ w) (hi : w ≤ 0.30834) (hd : Double t (b-l.sum))
    (hc : ∀ p ∈ t, p ≤ 4/68) :
    Split (l ++ t) 0.185 0.405 ∧ ∃ ρ s r d, Fits (l ++ t) w b ρ s r d := by
  have hb := h.budget.2
  refine ⟨completeSplit h.smooth hd (by linarith), completePrefix (h.signed w lo hi) hd
    (by linarith) ?_⟩
  intro p hp
  linarith [hc p hp]

theorem directCubic {l t : List ℝ} {b ν : ℝ} {flag : Bool} (h : Ready l b)
    (lo : 0.065 ≤ ν) (hi : ν ≤ 1/3) (hd : Cubic flag t (b-l.sum))
    (hlo : flag = false → 2*(4/68) ≤ b-l.sum) (hc : ∀ p ∈ t, p ≤ 4/68) :
    Split (l ++ t) 0.185 0.405 ∧
    ∃ ρ s r d, Fits (l ++ t) (ν-0.025-0.000002) b ρ s r d := by
  apply direct h (by linarith) (by linarith) (doubled hd ?_) hc
  intro e p hp
  linarith [hc p hp,hlo e]

#print axioms pointBound
#print axioms enlarge
#print axioms validSound
#print axioms cellReady
#print axioms doubled
#print axioms direct
#print axioms directCubic
end Gap287.G41.Cells
