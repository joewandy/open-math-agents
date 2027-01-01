import G41Stencil
import G41Cells

/-! Evaluate the transfer on the actual list of signed rows. For the rows
with several tickets, use the ticket at the top of each grouped box. -/
namespace Gap287.G41.Price
open Cells
set_option maxHeartbeats 2200000

/-- Factorial multiplicity, adding one occurrence of a bin at a time. -/
def reps : List ℕ → ℕ
  | [] => 1
  | a::xs => (1+xs.count a)*reps xs

def ordered (base prev : ℕ) : List Box → Bool
  | [] => decide (base ≤ prev)
  | c::cs => decide (c.ticket.price ≤ prev) && ordered base c.ticket.price cs

def sound (a : Row) : Bool :=
  decide (a.bins.length ≤ 5 ∧ reps a.bins ∣ 120 ∧
    8000000 + 2000000*(a.bins.sum + a.bins.length) ≤ a.base.price ∧
    packed 1 true a.bins < B ∧ packed 1 false a.bins < B) &&
    a.bins.all (fun i => decide (4 ≤ i ∧ i ≤ 16)) &&
    ordered a.base.price 77734880 a.cuts

/-- Four equal groups per label on the rows with multiple tickets. -/
def groups : List ℕ → List (List ℕ)
  | [] => [[]]
  | b::xs => (List.range 4).flatMap fun j => (groups xs).map (fun y => (4*b+j)::y)

def boxes (a : Row) := if a.cuts.isEmpty then pieces a.bins else groups a.bins
def step (a : Row) : ℕ := if a.cuts.isEmpty then 100000 else 500000
def cap (a : Row) (x : List ℕ) : List ℕ := x.map (fun i => step a * (i+1))
def paid (a : Row) (x : List ℕ) : ℕ := firstPrice (cap a x) a.base a.cuts

def core (S : Sheet) (pos : Bool) (a : Row) : ℕ :=
  if a.cuts.isEmpty then fixed S pos a.base.price a.bins else
    weigh (groups a.bins) (fun x => boxCost S pos 500000 (paid a x) x)

def factor (a : Row) : ℕ :=
  a.numerator.natAbs * (120/reps a.bins) * W^(5-a.bins.length)

def plus (a : Row) := decide (0 < a.numerator)
def cost (S : Sheet) (pos : Bool) (a : Row) : ℕ :=
  if plus a = pos then factor a * core S pos a else 0

def total (S : Sheet) (pos : Bool) (rows : List Row) := weigh rows (cost S pos)

def volume (a : Row) : ℕ := factor a * packed 1 true a.bins
def scale : ℕ := 120*100000000*W^5
def den : ℕ := 2*D*P*scale

theorem coreSound (S : Sheet) (pos : Bool) (a : Row) (h : sound a = true) :
    core S pos a =
      weigh (boxes a) (fun x => boxCost S pos (step a) (paid a x) x) := by
  simp only [sound,Bool.and_eq_true,decide_eq_true_eq] at h
  have hs : packed 1 pos a.bins < B := by
    cases pos
    · exact h.1.1.2.2.2.2
    · exact h.1.1.2.2.2.1
  cases hc : a.cuts with
  | nil => simp [core,boxes,step,paid,hc,firstPrice,fixedSound _ _ _ _ hs]
  | cons c cs => simp [core,boxes,step,hc]

private lemma transUnder {x y z : List ℕ} (h : under x y = true)
    (k : under y z = true) : under x z = true := by
  induction x generalizing y z with
  | nil => cases y <;> simp_all [under]
  | cons a x ih =>
    cases y with
    | nil => simp [under] at h
    | cons b y =>
      cases z with
      | nil => simp [under] at k
      | cons c z =>
        simp only [under,Bool.and_eq_true,decide_eq_true_eq] at h k ⊢
        exact ⟨h.1.trans k.1,ih h.2 k.2⟩

theorem orderedBounds (x : List ℕ) (q : Ticket) {p : ℕ} {cs : List Box}
    (ho : ordered q.price p cs = true) :
    q.price ≤ firstPrice x q cs ∧ firstPrice x q cs ≤ p := by
  induction cs generalizing p with
  | nil => simp_all [ordered,firstPrice]
  | cons c cs ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at ho
    have h := ih ho.2
    rw [firstPrice]
    split <;> omega

theorem priceAnti {x y : List ℕ} {q : Ticket} {p : ℕ} {cs : List Box}
    (ho : ordered q.price p cs = true) (le : under x y = true) :
    firstPrice y q cs ≤ firstPrice x q cs := by
  induction cs generalizing p with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at ho
    rw [firstPrice,firstPrice]
    by_cases hy : under y c.cap = true
    · rw [if_pos hy,if_pos (transUnder le hy)]
    · rw [if_neg hy]
      split
      · exact (orderedBounds y q ho.2).2
      · exact ih ho.2

/-- Every cell whose emitted upper endpoints fit in this box pays at
least its grouped price. This uses the unmodified ticket priority list. -/
theorem paidLe {a : Row} (ok : sound a = true) {i : Fin a.count} {x : List ℕ}
    (h : under (a.top i) (cap a x) = true) : paid a x ≤ a.level i := by
  simp only [sound,Bool.and_eq_true] at ok
  exact priceAnti ok.2 h

#print axioms coreSound
#print axioms orderedBounds
#print axioms priceAnti
#print axioms paidLe
end Gap287.G41.Price
