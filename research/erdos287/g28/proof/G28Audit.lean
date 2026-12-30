import G27Joint
import G28Location
import G28Multiplicity
import G28Boundary
import G28Pinned

/-! Fresh type checks. Unfold the meaning of a missed pair and of
attainability so these conclusions can be read independently. -/

open Gap287 Gap287.G27 Gap287.G28 Finset
open scoped Classical

example (X : ℕ) (big : 2^17000 ≤ X) :
    ∃ M, X ≤ M ∧ M < 1181*X ∧
      (∃ S : Finset ℕ, 2 ∈ S ∧ M ∈ S ∧ (∀ n ∈ S, 2 ≤ n ∧ n ≤ M) ∧ (∑ n ∈ S, 1/(n:ℚ)) = 1) ∧
      ∀ (S : Finset ℕ) (m : ℕ), 0 < m → m ∈ S → M ∈ S →
        (∀ n ∈ S, m ≤ n ∧ n ≤ M) → (∑ n ∈ S, 1/(n:ℝ)) = 1 →
          1033*M < 100000 * #((Ico m M).filter (fun i => i ∉ S ∧ i+1 ∉ S)) := by
  obtain ⟨M,lo,hi,existsSet,loss⟩ := scale_loss X big
  refine ⟨M,lo,hi,existsSet,?_⟩
  intro S m pos start last bounds one
  let U := (Ico m M).filter (fun i => i ∉ S ∧ i+1 ∉ S)
  have eq : holes S m M = U.image (fun i => i+1) := by
    ext x
    rw [hole_iff start,mem_image]
    constructor
    · rintro ⟨a,b,c,d⟩
      have h : x-1+1 = x := by omega
      exact ⟨x-1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,c,by rwa [h]⟩,h⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨mem,ni,ns⟩ := mem_filter.mp hi
      obtain ⟨l,u⟩ := mem_Ico.mp mem
      exact ⟨by omega,by omega,by simpa using ni,ns⟩
  have h := loss S m pos start last bounds one
  rw [eq,card_image_of_injective _ (fun i j h => Nat.add_right_cancel h)] at h
  exact h

example (X : ℕ) (big : 2^17000 ≤ X) :
    ∃ A : Finset ℕ, #A = 7997 ∧ ∀ M ∈ A, X ≤ M ∧ M < 65536*X ∧ site M ∧
      (∃ S : Finset ℕ, 2 ∈ S ∧ M ∈ S ∧ (∀ n ∈ S, 2 ≤ n ∧ n ≤ M) ∧ (∑ n ∈ S, 1/(n:ℚ)) = 1) ∧
      ∀ (S : Finset ℕ) (m : ℕ), 0 < m → m ∈ S → M ∈ S →
        (∀ n ∈ S, m ≤ n ∧ n ≤ M) → (∑ n ∈ S, 1/(n:ℝ)) = 1 →
          489*M < 100000 * #(holes S m M) := many X big

example (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0, by omega⟩)
    (one : (∑ i, 1 / (s i : ℝ)) = 1) (e : ℕ) (he : 0 < e)
    (h : s ⟨k-1, by omega⟩ = 16*1181^e) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j :=
  G28.orderedGap hk s mono first one ⟨16,1181,e,le_rfl,by decide,G28.first,he,h⟩

example (a b L : ℕ) (h : a < 1181*b) :
    ∃ X : ℕ, L < X ∧ ∀ M : ℕ, X ≤ M → b*M ≤ a*X →
      ¬ ∃ K p e : ℕ, 16 ≤ K ∧ K ≤ 24 ∧ RowLoss K p ∧ 0 < e ∧ M = K*p^e :=
  sharp a b L h

example :
    ∃ X : ℕ, 12220*mid < X ∧ 1180*X < 2^(2^(4096*(145*2^400000000000)^10)) ∧
      ∀ M : ℕ, X ≤ M → M ≤ 1180*X → ¬site M :=
  (fun (z : ℕ) (w : ∃ X : ℕ, 12220*mid < X ∧ 1180*X < limit z ∧
      ∀ M : ℕ, X ≤ M → M ≤ 1180*X → ¬site M) =>
    show ∃ X : ℕ, 12220*mid < X ∧ 1180*X < 2^(2^(4096*(145*2^z)^10)) ∧
      ∀ M : ℕ, X ≤ M → M ≤ 1180*X → ¬site M from w) 400000000000 second_void

example (e : ℕ) (he : 0 < e) (big : 2^17000 ≤ 24*20107^e) (x y z : Bool) :
    (∃ S : Finset ℕ, fixedUnit (24*20107^e) S ∧
      (20107^e ∈ S ↔ x = true) ∧ (2*20107^e ∈ S ↔ y = true) ∧ (3*20107^e ∈ S ↔ z = true)) ↔
      x = true ∨ y = true ∨ z = true := three_bits he big x y z

example (e : ℕ) (he : 0 < e) :
    (Tail (16*1181^e) 1181 → ∃ S : Finset ℕ, S ⊆ Icc (2*1181^e) (16*1181^e) ∧
      16*1181^e ∈ S ∧ (∑ n ∈ S, 1/(n:ℚ)) = 1) ∧
    ¬∃ S : Finset ℕ, S ⊆ Icc (2*1181^e+1) (16*1181^e) ∧
      16*1181^e ∈ S ∧ (∑ n ∈ S, 1/(n:ℚ)) = 1 :=
  (bestTwo he).2

example (e : ℕ) (he : 0 < e) :
    (Tail (24*20107^e) 20107 → Late (24*20107^e) (3*20107^e)) ∧
    ¬Late (24*20107^e) (3*20107^e+1) := (bestThree he).2

example (e : ℕ) (he : 0 < e) (S : Finset ℕ)
    (between : ∀ n ∈ S, 6*1129^e < n ∧ n < 19*1129^e)
    (one : (∑ n ∈ S, 1/(n:ℝ)) = 1)
    (za : 8*1129^e-1 ∉ S) (zb : 18*1129^e-1 ∉ S) :
    ¬ ((8*1129^e-1 ∈ S ∨ 8*1129^e ∈ S) ∧
       (18*1129^e-1 ∈ S ∨ 18*1129^e ∈ S)) := by
  rintro ⟨a,b⟩
  exact (forbidBoth he between one).elim
    (fun h => h (a.resolve_left za)) (fun h => h (b.resolve_left zb))

example (W S : Finset ℕ) (m a M δ k : ℕ)
    (left : m ≤ a + δ) (gone : #(W \ S) ≤ k) :
    #(holes S a M) ≤ #(holes W m M) + δ + 2*k :=
  loss_of_erase left gone

example (M : ℕ) (lt : 2 < M)
    (S : Finset ℕ) (start : 2 ∈ S) (last : M ∈ S)
    (bounds : ∀ n ∈ S, 2 ≤ n ∧ n ≤ M) (one : (∑ n ∈ S, 1/(n:ℝ)) = 1) :
    (M:ℝ)+1 ≤ Real.exp 1 * (#(holes S 2 M) + 4 : ℝ) :=
  starts_at_two lt start last bounds one

#print axioms Gap287.G27.smallGrid
#print axioms Gap287.G27.denHit
#print axioms Gap287.G27.necessaryRows
#print axioms Gap287.G27.extendPattern
#print axioms Gap287.G27.powerRowLocal
#print axioms Gap287.G27.topLocal
#print axioms Gap287.G27.fillGrid
#print axioms Gap287.G27.cancelLeadingPower
#print axioms Gap287.G27.carryGrid
#print axioms Gap287.G27.forceStep
#print axioms Gap287.G27.shortSize
#print axioms Gap287.G27.augmentedSize
#print axioms Gap287.G27.shortRoot
#print axioms Gap287.G27.shortLarge
#print axioms Gap287.G27.projectWithRoom
#print axioms Gap287.G27.shortProjection
#print axioms Gap287.G27.rowwise
#print axioms Gap287.G27.needEndpoint
#print axioms Gap287.G27.endpointPower
#print axioms Gap287.G27.endpointProjection
#print axioms Gap287.G27.atKnownMaximum
#print axioms Gap287.G27.chosenOn_valid
#print axioms Gap287.G27.jointProjection
#print axioms Gap287.G27.maximumCriterion
#print axioms Gap287.G23.Grid.mass_nonneg
#print axioms Gap287.G23.Grid.mass_mono
#print axioms Gap287.G23.Grid.mass_union
#print axioms Gap287.G23.Grid.mass_remove
#print axioms Gap287.G23.Grid.OnGrid.sub_one
#print axioms Gap287.G23.Grid.crossing
#print axioms Gap287.G23.Grid.exact_crossing
#print axioms Gap287.row_dvd
#print axioms Gap287.absent
#print axioms Gap287.G27.rowExcluded_sound
#print axioms Gap287.G27.rowExcluded_notMem
#print axioms Gap287.G27.majorityPairs
#print axioms Gap287.G27.majorityProjection
#print axioms Gap287.G27.noBinaryFixedUnit
#print axioms Gap287.G27.longMask
#print axioms Gap287.G28.hole_iff
#print axioms Gap287.G28.displaced_cost
#print axioms Gap287.G28.displaced
#print axioms Gap287.G28.span_loss
#print axioms Gap287.G28.anchored_iff
#print axioms Gap287.G28.test_iff
#print axioms Gap287.G28.exactMask
#print axioms Gap287.G28.attainable
#print axioms Gap287.G28.realRow
#print axioms Gap287.G28.forced
#print axioms Gap287.G28.quantitative
#print axioms Gap287.G28.site_attained
#print axioms Gap287.G28.eighth
#print axioms Gap287.G28.site_cost
#print axioms Gap287.G28.gap
#print axioms Gap287.G28.orderedGap
#print axioms Gap287.G28.lower_base
#print axioms Gap287.G28.upper_base
#print axioms Gap287.G28.first
#print axioms Gap287.G28.triple
#print axioms Gap287.G28.two_bits
#print axioms Gap287.G28.three_bits
#print axioms Gap287.G28.unanchored
#print axioms Gap287.G28.synchronize
#print axioms Gap287.G28.every_scale
#print axioms Gap287.G28.scale_loss
#print axioms Gap287.G28.split_site
#print axioms Gap287.G28.empty_band
#print axioms Gap287.G28.sharp
#print axioms Gap287.G28.windows
#print axioms Gap287.G28.second_void
#print axioms Gap287.G28.count_eq
#print axioms Gap287.G28.extend
#print axioms Gap287.G28.census
#print axioms Gap287.G28.unique
#print axioms Gap287.G28.many
#print axioms Gap287.G28.highDigits
#print axioms Gap287.G28.seedFromTop
#print axioms Gap287.G28.seedMask
#print axioms Gap287.G28.highSeed
#print axioms Gap287.G28.lateFromMask
#print axioms Gap287.G28.late_iff
#print axioms Gap287.G28.bestTwo
#print axioms Gap287.G28.bestThree
#print axioms Gap287.G28.separately
#print axioms Gap287.G28.incompatible
#print axioms Gap287.G28.forbidBoth
#print axioms Gap287.G28.loss_of_erase
#print axioms Gap287.G28.repair
#print axioms Gap287.G28.charged
#print axioms Gap287.G28.fixed_start
#print axioms Gap287.G28.starts_at_two
