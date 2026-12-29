import Result

/-! Expanded independent import of the two list-level statements. -/
open Gap287 Gap287.G24.Contact

set_option exponentiation.threshold 80000
set_option maxRecDepth 150000
set_option maxHeartbeats 0

example {M : ℕ} (lo : 2^17000 ≤ M) (hi : M ≤ 2^34000) :
    Separated 1 M ∧ Separated 2 M :=
  ⟨uniform lo hi (.inl rfl),uniform lo hi (.inr rfl)⟩

example {A M p q d : ℕ} {S : Finset ℕ}
    (lo : 2^17000 ≤ M) (hi : M ≤ 2^34000)
    (unit : (∑ z ∈ S, 1 / (z:ℝ)) = 1)
    (bounds : ∀ z ∈ S, 0 < z ∧ z ≤ M)
    (first : A ∈ S) (last : M ∈ S)
    (ne : p ≠ q) (hp : p.Prime) (hq : q.Prime) (left : p ∣ A) (right : q ∣ M)
    (sp : M < (7*(M.log2+1)/10+1)*p) (sq : M < (7*(M.log2+1)/10+1)*q)
    (lg : M < (2^((M.log2+1)/20)+1)*d)
    (c : ∃ x m : ℕ, 0 < x ∧ x ≤ M ∧ p ∣ x ∧ 0 < m ∧ d*m ≤ M ∧
      (x+1 = d*m ∨ d*m+1 = x))
    (f : ∃ y n : ℕ, 0 < y ∧ y ≤ M ∧ q ∣ y ∧ 0 < n ∧ d*n ≤ M ∧
      (y+1 = d*n ∨ d*n+1 = y)) : False := by
  refine no_shared_factor (e := 1) lo hi (.inl rfl) unit bounds first last ne hp hq
    (d := d) ?_ ?_ ?_ ?_ lg ?_ ?_
  · simpa only [pow_one] using left
  · simpa only [pow_one] using right
  · simpa only [Short,length,limit,pow_one,mul_one] using sp
  · simpa only [Short,length,limit,pow_one,mul_one] using sq
  · simpa only [Touch,pow_one] using c
  · simpa only [Touch,pow_one] using f

example {A M p q r s : ℕ} {S : Finset ℕ}
    (lo : 2^17000 ≤ M) (hi : M ≤ 2^34000)
    (unit : (∑ z ∈ S, 1 / (z:ℝ)) = 1)
    (bounds : ∀ z ∈ S, 0 < z ∧ z ≤ M) (first : A ∈ S) (last : M ∈ S)
    (ne : p ≠ q) (hp : p.Prime) (hq : q.Prime)
    (left : p^2 ∣ A) (right : q^2 ∣ M)
    (sp : M < (7*(M.log2+1)/20+1)*p^2) (sq : M < (7*(M.log2+1)/20+1)*q^2)
    (rn : 0 < r) (sn : 0 < s) (rl : r ≤ 2^((M.log2+1)/40)) (sl : s ≤ 2^((M.log2+1)/40)) :
    (7*(M.log2+1)/20)*2^((M.log2+1)/40) < (A*r-M*s)+(M*s-A*r) :=
  endpoints_apart (e := 2) lo hi (.inr rfl) unit bounds first last ne hp hq
    left right sp sq rn sn rl sl

#print axioms Gap287.G24.Rigidity.outside
#print axioms Gap287.G24.Rigidity.atSite
#print axioms Gap287.G24.Rigidity.bit
#print axioms Gap287.G24.Rigidity.packet
#print axioms Gap287.G24.Rigidity.smallZero
#print axioms Gap287.G24.Rigidity.uniqueMass
#print axioms Gap287.G24.Rigidity.relation
#print axioms Gap287.G24.Rigidity.compareGaps
#print axioms Gap287.G24.Contact.power
#print axioms Gap287.G24.Contact.relate
#print axioms Gap287.G24.Contact.positive
#print axioms Gap287.G24.Contact.separate
#print axioms Gap287.G24.half
#print axioms Gap287.G24.cross
#print axioms Gap287.G24.split_product
#print axioms Gap287.G24.eliminate
#print axioms Gap287.G24.whole_sum
#print axioms Gap287.G24.only_zero
#print axioms Gap287.G24.omitted
#print axioms Gap287.G24.Contact.active
#print axioms Gap287.G24.Contact.packet
#print axioms Gap287.G24.Contact.far
#print axioms Gap287.G24.Contact.test_sound
#print axioms Gap287.G24.Contact.base_bound
#print axioms Gap287.G24.Contact.cell
#print axioms Gap287.G24.Contact.join
#print axioms Gap287.G24.Contact.short_bound
#print axioms Gap287.G24.Contact.dilate
#print axioms Gap287.G24.Contact.cofactor
#print axioms Gap287.G24.Contact.meet
#print axioms Gap287.G24.Contact.disconnected
#print axioms Gap287.G24.Contact.exact_disconnected
#print axioms Gap287.G24.Contact.exact_distance
#print axioms Gap287.G24.Contact.block1_17000
#print axioms Gap287.G24.Contact.block1_17510
#print axioms Gap287.G24.Contact.block1_18035
#print axioms Gap287.G24.Contact.block1_18576
#print axioms Gap287.G24.Contact.block1_19133
#print axioms Gap287.G24.Contact.block1_19706
#print axioms Gap287.G24.Contact.block1_20297
#print axioms Gap287.G24.Contact.block1_20905
#print axioms Gap287.G24.Contact.block1_21532
#print axioms Gap287.G24.Contact.block1_22177
#print axioms Gap287.G24.Contact.block1_22842
#print axioms Gap287.G24.Contact.block1_23527
#print axioms Gap287.G24.Contact.block1_24232
#print axioms Gap287.G24.Contact.block1_24958
#print axioms Gap287.G24.Contact.block1_25706
#print axioms Gap287.G24.Contact.block1_26477
#print axioms Gap287.G24.Contact.block1_27271
#print axioms Gap287.G24.Contact.block1_28089
#print axioms Gap287.G24.Contact.block1_28931
#print axioms Gap287.G24.Contact.block1_29798
#print axioms Gap287.G24.Contact.block1_30691
#print axioms Gap287.G24.Contact.block1_31611
#print axioms Gap287.G24.Contact.block1_32559
#print axioms Gap287.G24.Contact.block1_33535
#print axioms Gap287.G24.Contact.full1
#print axioms Gap287.G24.Contact.block2_17000
#print axioms Gap287.G24.Contact.block2_17340
#print axioms Gap287.G24.Contact.block2_17686
#print axioms Gap287.G24.Contact.block2_18039
#print axioms Gap287.G24.Contact.block2_18399
#print axioms Gap287.G24.Contact.block2_18766
#print axioms Gap287.G24.Contact.block2_19141
#print axioms Gap287.G24.Contact.block2_19523
#print axioms Gap287.G24.Contact.block2_19913
#print axioms Gap287.G24.Contact.block2_20311
#print axioms Gap287.G24.Contact.block2_20717
#print axioms Gap287.G24.Contact.block2_21131
#print axioms Gap287.G24.Contact.block2_21553
#print axioms Gap287.G24.Contact.block2_21984
#print axioms Gap287.G24.Contact.block2_22423
#print axioms Gap287.G24.Contact.block2_22871
#print axioms Gap287.G24.Contact.block2_23328
#print axioms Gap287.G24.Contact.block2_23794
#print axioms Gap287.G24.Contact.block2_24269
#print axioms Gap287.G24.Contact.block2_24754
#print axioms Gap287.G24.Contact.block2_25249
#print axioms Gap287.G24.Contact.block2_25753
#print axioms Gap287.G24.Contact.block2_26268
#print axioms Gap287.G24.Contact.block2_26793
#print axioms Gap287.G24.Contact.block2_27328
#print axioms Gap287.G24.Contact.block2_27874
#print axioms Gap287.G24.Contact.block2_28431
#print axioms Gap287.G24.Contact.block2_28999
#print axioms Gap287.G24.Contact.block2_29578
#print axioms Gap287.G24.Contact.block2_30169
#print axioms Gap287.G24.Contact.block2_30772
#print axioms Gap287.G24.Contact.block2_31387
#print axioms Gap287.G24.Contact.block2_32014
#print axioms Gap287.G24.Contact.block2_32654
#print axioms Gap287.G24.Contact.block2_33307
#print axioms Gap287.G24.Contact.block2_33973
#print axioms Gap287.G24.Contact.full2
#print axioms Gap287.G24.Contact.uniform
#print axioms Gap287.G24.Contact.no_shared_factor
#print axioms Gap287.G24.Contact.endpoints_apart
