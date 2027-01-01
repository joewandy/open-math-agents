import G41Book

/-! Each natural stores a whole length layer in base 2^128. Low and high
64-bit halves accumulate positive and negative entries separately. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 3600000

def encode (v : ℤ) : ℕ := v.toNat + (-v).toNat * Q

def token (w : List ℕ × ℤ) (k : ℕ) : ℕ :=
  if w.1.length = k then encode w.2 * B ^ rank w.1 else 0

def word (t : Book) (k : ℕ) : ℕ := (t.map (fun w => token w k)).sum

def cap (q k : ℕ) : ℕ := B ^ span q k

/-- Retain only words with largest bin at most q. For a copied mark
remove its leading q by shifting down the corresponding contiguous block. -/
def advance (a : ℕ → ℕ) (q k : ℕ) : ℕ :=
  if q ≤ 16 then
    if k < 6 then
      a k % cap q k +
        (if k < 5 then a (k+1) % cap q (k+1) / (B ^ offset q k) else 0)
    else 0
  else a k

private lemma encBound (v : ℤ) : encode v ≤ v.natAbs * Q := by
  unfold encode Q
  omega

private lemma wordCons (w : List ℕ × ℤ) (t : Book) (k : ℕ) :
    word (w::t) k = token w k + word t k := rfl

private lemma wordBound {t : Book} {k n : ℕ}
    (h : ∀ w ∈ t, w.1.length = k → rank w.1 < n) :
    word t k ≤ mass t * Q * B^(n-1) := by
  induction t with
  | nil => simp [word,mass]
  | cons w t ih =>
    have left : token w k ≤ w.2.natAbs * Q * B^(n-1) := by
      unfold token
      split
      · rename_i e
        have a := h w (.head _) e
        exact Nat.mul_le_mul (encBound _) (Nat.pow_le_pow_right (by decide) (by omega))
      · exact Nat.zero_le _
    change word (w::t) k ≤ (w.2.natAbs + mass t) * Q * B^(n-1)
    rw [wordCons,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add left (ih fun z hz => h z (.tail _ hz))

private lemma wordZero {t : Book} {k : ℕ} (h : ∀ w ∈ t, w.1.length ≠ k) :
    word t k = 0 := by
  induction t with
  | nil => rfl
  | cons w t ih =>
    rw [wordCons,ih (fun z hz => h z (.tail _ hz))]
    simp [token,h w (.head _)]

private lemma noCarry {t : Book} {k n : ℕ} (b : mass t < Q)
    (h : ∀ w ∈ t, w.1.length = k → rank w.1 < n) : word t k < B^n := by
  cases n with
  | zero =>
    rw [wordZero (fun w hw e => Nat.not_lt_zero _ (h w hw e))]
    exact Nat.zero_lt_one
  | succ n =>
    have bound := wordBound h
    have tiny : mass t * Q < B := Nat.mul_lt_mul_of_pos_right b (by decide : 0 < Q)
    rw [pow_succ']
    exact bound.trans_lt (Nat.mul_lt_mul_of_pos_right tiny (Nat.pow_pos (by decide)))

private lemma trimCons (q : ℕ) (w : List ℕ × ℤ) (t : Book) :
    trim q (w::t) = if first w.1 ≤ q then w::trim q t else trim q t := by
  simp [trim,List.filter_cons]

private lemma deriveCons (q : ℕ) (w : List ℕ × ℤ) (t : Book) :
    derive q (w::t) =
      if first w.1 = q then (w.1.tail,w.2)::derive q t else derive q t := by
  by_cases h : first w.1 = q <;> simp [derive,h]

private lemma trimMod {q : ℕ} (hq : 4 ≤ q) (t : Book) (k : ℕ) :
    word t k % cap q k = word (trim q t) k % cap q k := by
  induction t with
  | nil => rfl
  | cons w t ih =>
    rw [wordCons,trimCons]
    split
    · rw [wordCons,Nat.add_mod,ih,← Nat.add_mod]
    · rename_i h
      have m : cap q k ∣ token w k := by
        unfold token
        split
        · rename_i e
          have z := rankAbove hq (lt_of_not_ge h)
          rw [e] at z
          exact dvd_mul_of_dvd_right (pow_dvd_pow B z) _
        · exact dvd_zero _
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd m,zero_add,Nat.mod_mod,ih]

theorem trimmed {q : ℕ} (hq : 4 ≤ q) {t : Book} (a : legal t) (b : mass t < Q) (k : ℕ) :
    word t k % cap q k = word (trim q t) k := by
  rw [trimMod hq]
  apply Nat.mod_eq_of_lt
  apply noCarry ((massTrim _ _).trans_lt b)
  intro w hw e
  obtain ⟨m,u⟩ := List.mem_filter.mp hw
  rw [← e]
  exact rankBelow (a w m).1 (of_decide_eq_true u)

private lemma shift {q k : ℕ} (hq : 4 ≤ q) {w : List ℕ × ℤ} (h : first w.1 = q) :
    token w (k+1) = token (w.1.tail,w.2) k * B^offset q k := by
  obtain ⟨l,v⟩ := w
  cases l with
  | nil => simp [first] at h; omega
  | cons i l =>
    change i = q at h
    subst i
    by_cases e : l.length = k
    · simp [token,e,rank,offset,pow_add]
      ring
    · simp [token,e]

private lemma upperBlock {q : ℕ} (hq : 4 ≤ q) (t : Book) (k : ℕ) :
    word (trim q t) (k+1) =
      word (trim (q-1) t) (k+1) + word (derive q t) k * B^offset q k := by
  induction t with
  | nil => simp [trim,derive,word]
  | cons w t ih =>
    rw [trimCons,trimCons,deriveCons]
    rcases lt_trichotomy (first w.1) q with a|a|a
    · have e : first w.1 ≤ q-1 := by omega
      rw [if_pos a.le,if_pos e,if_neg a.ne,wordCons,wordCons,ih,add_assoc]
    · have e : ¬first w.1 ≤ q-1 := by omega
      rw [if_pos a.le,if_neg e,if_pos a,wordCons,wordCons,shift hq a,ih]
      ring
    · have e : ¬first w.1 ≤ q-1 := by omega
      rw [if_neg (not_le.mpr a),if_neg e,if_neg a.ne',ih]

theorem shifted {q : ℕ} (hq : 4 ≤ q) {t : Book} (a : legal t) (b : mass t < Q) (k : ℕ) :
    word t (k+1) % cap q (k+1) / B^offset q k = word (derive q t) k := by
  have le : word (trim (q-1) t) (k+1) < B^offset q k := by
    apply noCarry ((massTrim _ _).trans_lt b)
    intro w hw e
    obtain ⟨m,u⟩ := List.mem_filter.mp hw
    have v : first w.1 ≤ q-1 := of_decide_eq_true u
    exact rankPrev (a w m).1 (by omega) e
  rw [trimmed hq a b,upperBlock hq,Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt le,zero_add]

theorem advanceExact {q : ℕ} (hq : 4 ≤ q) (hi : q ≤ 16)
    {t : Book} (a : legal t) (b : mass t < Q) :
    advance (word t) q = word (step q t) := by
  funext k
  rw [advance,if_pos hi]
  by_cases z : k < 6
  · rw [if_pos z,trimmed hq a b]
    have e : word (step q t) k = word (trim q t) k + word (derive q t) k := by
      rw [step,word,List.map_append,List.sum_append]
      rfl
    rw [e]
    congr 1
    split
    · exact shifted hq a b k
    · rename_i h
      symm
      apply wordZero
      intro w hw e
      obtain ⟨⟨xs,v⟩,u,rfl⟩ := List.mem_map.mp hw
      have m := (a _ (List.mem_filter.mp u).1).2
      change xs.length ≤ 5 at m
      change xs.tail.length = k at e
      rw [List.length_tail] at e
      omega
  · rw [if_neg z]
    symm
    exact wordZero fun w hw => by have g := (legalStep a w hw).2; omega

#print axioms trimmed
#print axioms shifted
#print axioms advanceExact
end Gap287.G41.Reverse
