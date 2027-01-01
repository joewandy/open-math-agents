import G41Pascal
import G41VertexNumber
import G41Catalogue

/-! Integer evaluation of the switched price and four independent counts. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 3200000

abbrev D : ℕ := 100000000
abbrev UnitCost : ℕ := 1000000000000000000000000

/-- Upper numerator for the slice of n+1 unit intervals at j+δ,
0 ≤ δ ≤ 1/D. Denominator n! * D^n. -/
def upper : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | n+1, 0 => upper n 0
  | n+1, i+1 => if i+1 > n+1 then 0 else
      ((i+1)*D+1)*upper n (i+1) + (n+1-i)*D*upper n i

def fee (r j e a b : ℕ) : ℕ :=
  let den := b * Nat.choose r j * 100000000 * Nat.factorial (r-1) * D^(r-1)
  let num := 68*e*a*upper (r-1) j * UnitCost
  (num+den-1)/den

/-- Encode profile counts in the four low digits. Any negative profile
outside the length or loss guards pays an additional full digit. -/
def bill (r j e cost : ℕ) : ℕ :=
  (if j = 0 then 1 else B) +
  if e = 0 then 0 else (if j = 0 then B^2 else B^3) +
    B^4 * (cost + if 4 ≤ r ∧ e ≤ 312302848295 then 0 else B)

def summand (r j h v p : ℕ) : ℕ :=
  if j < r then
    if 2 ≤ r then
      let e := rawLoss h
      bill r j e (fee r j e (v / B^j % B) p)
    else 0
  else 0

def sweep (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sweep f k + f (k+4)

/-- n is the remaining length, j the remaining sum, q the next ceiling,
b the current trailing multiplicity, v and p the vertex numerator and
denominator and a the packed signed table after the preceding slots. -/
def walk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, r, j, _, _, v, p, a => summand r j (a 0) v p
  | n+1, r, j, q, b, v, p, a =>
    summand r j (a 0) v p + sweep (fun i =>
      let u := if i=q then b+1 else 1
      walk n (r+1) (j-i) i u (v*(i+1+B*i)) (p*i*(i+1)*u) (advance a i)) (min j q - 3)

def bucket (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  walk 16 1 (68-i) i (if i=68 then 0+1 else 1) (1*(i+1+B*i))
    (1*i*(i+1)*(if i=68 then 0+1 else 1)) (advance a i)

theorem splitWalk (a : ℕ → ℕ) : walk 17 0 68 68 0 1 1 a = sweep (bucket a) 65 := by
  rw [walk]
  change 0 + sweep (bucket a) 65 = _
  rw [zero_add]

/-- The empty branch contributes zero. Add the tested buckets separately. -/
theorem addBucket {a : ℕ → ℕ} {k v z : ℕ} (h : sweep (bucket a) k = v)
    (b : bucket a (k+4) = z) : sweep (bucket a) (k+1) = v+z := by
  rw [sweep,h,b]

#print axioms splitWalk
#print axioms addBucket
end Gap287.G41.Reverse
