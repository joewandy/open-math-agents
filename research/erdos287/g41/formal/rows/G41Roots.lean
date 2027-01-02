import G41Cutoff

/-! For every prime outside D, each label has precisely one root, and
different labels have different roots. In the coordinate of one label,
all the other roots are nonzero. -/
namespace Gap287.G41.Setup
open Finset
set_option maxHeartbeats 1200000

variable {k v p u i j n t : ℕ} {h : ℕ → ℕ}

theorem slopeDvd (k : ℕ) (h : ℕ → ℕ) (u i : ℕ) : slope k h u i ∣ D k h :=
  ⟨c k h u i,by rw [mul_comm,coeffSlope]⟩

theorem atFixed (ok : Partial k v k h) (a : Intercept k h u) (hi : i < k)
    (pp : p.Prime) (dvd : p ∣ D k h) (n : ℕ) : ¬p ∣ form k h u i n := by
  obtain ⟨left,right⟩ := slopePrime ok a hi pp dvd
  exact fun bad => right ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left left _)).mpr bad)

theorem cancelForm (pp : p.Prime) (free : ¬p ∣ D k h) :
    form k h u i n ≡ form k h u i t [MOD p] ↔ n ≡ t [MOD p] := by
  have cop := pp.coprime_iff_not_dvd.mpr (fun d => free (d.trans (slopeDvd k h u i)))
  exact ⟨fun eq => Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one
    (Nat.ModEq.add_right_cancel' _ eq),fun eq => (eq.mul_left _).add_right _⟩

theorem oneRoot (pp : p.Prime) (free : ¬p ∣ D k h) (u i : ℕ) :
    ∃ r < p, ∀ n, p ∣ form k h u i n ↔ n ≡ r [MOD p] := by
  let f := fun n => form k h u i n % p
  have inj : Set.InjOn f (↑(range p)) := fun _ hn _ ht eq =>
    ((cancelForm (u := u) (i := i) pp free).mp eq).eq_of_lt_of_lt
      (mem_range.mp hn) (mem_range.mp ht)
  have cover : (range p).image f = range p := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun n _ => mem_range.mpr (Nat.mod_lt _ pp.pos))
    rw [card_image_of_injOn inj]
  have zero : 0 ∈ (range p).image f := cover.symm ▸ mem_range.mpr pp.pos
  obtain ⟨r,hr,eq⟩ := mem_image.mp zero
  have base : form k h u i r ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr
    (Nat.dvd_of_mod_eq_zero eq)
  refine ⟨r,mem_range.mp hr,fun n => ?_⟩
  rw [← Nat.modEq_zero_iff_dvd,← cancelForm (n := n) (t := r) (u := u) (i := i) pp free]
  exact ⟨fun e => e.trans base.symm,fun e => e.trans base⟩

theorem separate (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (a : Intercept k h u) (free : ¬p ∣ D k h) (hi : i < k) (hj : j < k)
    (x : p ∣ form k h u i n) (y : p ∣ form k h u j n) : i = j := by
  have d : p ∣ D k h*n + (u+h i) := by rw [← coeffForm]; exact dvd_mul_of_dvd_right x _
  have e : p ∣ D k h*n + (u+h j) := by rw [← coeffForm]; exact dvd_mul_of_dvd_right y _
  have eq := Nat.ModEq.add_left_cancel' u (Nat.ModEq.add_left_cancel' (D k h*n)
    ((Nat.modEq_zero_iff_dvd.mpr d).trans (Nat.modEq_zero_iff_dvd.mpr e).symm))
  by_contra ne
  exact free (((modDiff eq).trans (coeffIncident hk div ok a (oriented hi hj ne))).trans
    (Nat.gcd_dvd_left ..))

theorem roots (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (a : Intercept k h u) (pp : p.Prime) (free : ¬p ∣ D k h) :
    ∃ r : ℕ → ℕ, Set.InjOn r (↑(range k)) ∧ ∀ i < k,
      r i < p ∧ ∀ n, p ∣ form k h u i n ↔ n ≡ r i [MOD p] := by
  choose r hr spec using fun i => oneRoot pp free u i
  refine ⟨r,?_,fun i _ => ⟨hr i,spec i⟩⟩
  intro i hi j hj eq
  exact separate hk div ok a free (mem_range.mp hi) (mem_range.mp hj)
    ((spec i (r i)).mpr (Nat.ModEq.refl _)) ((spec j (r i)).mpr (by rw [eq]))

theorem transformed (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (a : Intercept k h u) (pp : p.Prime) (free : ¬p ∣ D k h) (hi : i < k) :
    ∃ r : ℕ → ℕ, Set.InjOn r (↑(range k)) ∧ r i = 0 ∧ ∀ j < k,
      r j < p ∧ (j ≠ i → r j ≠ 0) ∧
        c k h u i*r j + h j ≡ h i [MOD p] ∧
          ∀ n, p ∣ form k h u j n ↔ form k h u i n ≡ r j [MOD p] := by
  obtain ⟨t,inj,spec⟩ := roots hk div ok a pp free
  let r := fun j => form k h u i (t j) % p
  have base (j : ℕ) (hj : j < k) : p ∣ form k h u j (t j) :=
    ((spec j hj).2 _).mpr (Nat.ModEq.refl _)
  have one : Set.InjOn r (↑(range k)) := by
    intro j hj l hl eq
    exact inj hj hl (((cancelForm (i := i) (u := u) pp free).mp eq).eq_of_lt_of_lt
      (spec j (mem_range.mp hj)).1 (spec l (mem_range.mp hl)).1)
  have zero : r i = 0 := Nat.mod_eq_zero_of_dvd (base i hi)
  refine ⟨r,one,zero,?_⟩
  intro j hj
  have congr : form k h u i (t j) ≡ r j [MOD p] := (Nat.mod_mod _ _).symm
  refine ⟨Nat.mod_lt _ pp.pos,fun ne bad => ne (one (mem_range.mpr hj)
    (mem_range.mpr hi) (bad.trans zero.symm)),?_,?_⟩
  · have eq : D k h*t j + (u+h j) ≡ 0 [MOD p] := by
      rw [← coeffForm]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (base j hj) _)
    have step := (congr.symm.mul_left (c k h u i)).add_right (h j)
    rw [coeffForm,show D k h*t j + (u+h i)+h j = D k h*t j + (u+h j)+h i by omega] at step
    exact step.trans (by simpa only [zero_add] using eq.add_right (h i))
  intro n
  rw [(spec j hj).2,← cancelForm (u := u) (i := i) pp free]
  exact ⟨fun x => x.trans congr,fun x => x.trans congr.symm⟩

#print axioms slopeDvd
#print axioms atFixed
#print axioms cancelForm
#print axioms oneRoot
#print axioms separate
#print axioms roots
#print axioms transformed
end Gap287.G41.Setup
