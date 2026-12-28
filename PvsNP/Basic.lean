/-
  P ≠ NP and NP ≠ coNP in Relational Mathematics, Lean file 1 of 10: basic tools.

  Positions in lists, the order "precedes" of Definition 2.3 on strings,
  a counting lemma, and the site-by-site rule of Definition 2.3 for an
  abstract question, with the core of Lemma 2.6.
-/
namespace PvsNP

/-! Two simp lemmas of Lean's core library (`Nat.add_eq_zero` and `Nat.right_eq_add`, in some
versions of Lean) have proofs that use `Classical.choice`. The two lemmas below state the same
facts with choice-free proofs. Their priority (20000) is above that of the core lemmas (at most
10000), so `simp` uses them first, and no proof in this project depends on the axiom of choice
(Axiom 7, Determined Choice, replaces it). -/
@[simp 20000] theorem nat_add_eq_zero {m n : Nat} : m + n = 0 ↔ m = 0 ∧ n = 0 :=
  Nat.add_eq_zero_iff
@[simp 20000] theorem nat_right_eq_add {a b : Nat} : b = a + b ↔ a = 0 :=
  ⟨fun h => by omega, fun h => by omega⟩

/-- A literal (s, b): a site (or a variable) and a value. `false` is 0, the
reference boundary, and `true` is 1, unity. -/
abbrev Lit (α : Type) := α × Bool

/-- A clause, listed as a list of literals (Definition 2.1 allows at most three). -/
abbrev Clause (α : Type) := List (Lit α)

/-- `if_pos`, proved here so that the file reads the same in older and newer versions
of Lean (newer versions rename it). -/
theorem ite_pos' {c : Prop} [inst : Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- `if_neg`, proved here for the same reason. -/
theorem ite_neg' {c : Prop} [inst : Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases inst with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

/-! ### Positions -/

/-- The position of `a` in `l`, counted from 0 (the length of `l` if `a` is absent). -/
def pos {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | b :: l => if a = b then 0 else pos a l + 1

section pos
variable {α : Type} [DecidableEq α]

theorem pos_lt {a : α} : ∀ {l : List α}, a ∈ l → pos a l < l.length
  | [], h => nomatch h
  | b :: l, h => by
    unfold pos
    by_cases hab : a = b
    · rw [ite_pos' hab]; simp
    · rw [ite_neg' hab]
      rcases List.mem_cons.mp h with h | h
      · exact absurd h hab
      · have := pos_lt h
        simp only [List.length_cons]; omega

theorem getElem?_pos {a : α} : ∀ {l : List α}, a ∈ l → l[pos a l]? = some a
  | [], h => nomatch h
  | b :: l, h => by
    unfold pos
    by_cases hab : a = b
    · rw [ite_pos' hab]; simp [hab]
    · rw [ite_neg' hab]
      rcases List.mem_cons.mp h with h | h
      · exact absurd h hab
      · simp [getElem?_pos h]

theorem pos_of_getElem? : ∀ {l : List α} {i : Nat} {a : α}, l.Nodup → l[i]? = some a → pos a l = i
  | [], i, a, _, h => by simp at h
  | b :: l, 0, a, _, h => by
    simp at h; subst h; simp [pos]
  | b :: l, i + 1, a, hn, h => by
    simp at h
    have hb : b ∉ l := (List.nodup_cons.mp hn).1
    have hab : a ≠ b := by
      intro e; subst e; exact hb (List.mem_of_getElem? h)
    unfold pos; rw [ite_neg' hab]
    rw [pos_of_getElem? (List.nodup_cons.mp hn).2 h]

theorem pos_inj {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (h : pos a l = pos b l) : a = b := by
  have h1 := getElem?_pos ha
  have h2 := getElem?_pos hb
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- Reading a string back along a duplicate-free list. -/
theorem map_pos_eq {l : List α} (hn : l.Nodup) {w : List Bool} (hw : w.length = l.length) :
    l.map (fun s => (w[pos s l]?).getD false) = w := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  cases h : l[i]? with
  | none =>
    have : l.length ≤ i := List.getElem?_eq_none_iff.mp h
    rw [List.getElem?_eq_none_iff.mpr (by omega)]
    rfl
  | some a =>
    have hi : i < l.length := by
      rcases Nat.lt_or_ge i l.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none_iff.mpr h'] at h; cases h
    show some ((w[pos a l]?).getD false) = w[i]?
    rw [pos_of_getElem? hn h]
    have : i < w.length := by omega
    simp [List.getElem?_eq_getElem this]

end pos

/-! ### Counting -/

/-- Remove the first occurrence of `a` (a choice-free stand-in for `List.erase`). -/
def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: l => if b = a then l else b :: eraseOne a l

theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {a b : α} (h : b ≠ a) :
    ∀ {U : List α}, b ∈ U → b ∈ eraseOne a U
  | [], hb => absurd hb List.not_mem_nil
  | c :: U, hb => by
    unfold eraseOne
    by_cases hc : c = a
    · rw [ite_pos' hc]
      rcases List.mem_cons.mp hb with e | e
      · exact absurd (e.trans hc) h
      · exact e
    · rw [ite_neg' hc]
      rcases List.mem_cons.mp hb with e | e
      · exact e ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_eraseOne_of_ne h e)

theorem length_eraseOne {α : Type} [DecidableEq α] {a : α} :
    ∀ {U : List α}, a ∈ U → (eraseOne a U).length + 1 = U.length
  | [], hb => absurd hb List.not_mem_nil
  | c :: U, hb => by
    unfold eraseOne
    by_cases hc : c = a
    · rw [ite_pos' hc]; rfl
    · rw [ite_neg' hc]
      rcases List.mem_cons.mp hb with e | e
      · exact absurd e.symm hc
      · show (eraseOne a U).length + 1 + 1 = U.length + 1
        rw [length_eraseOne e]

/-- A duplicate-free list inside a list `U` is no longer than `U`. -/
theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ {l : List α} (U : List α), l.Nodup → (∀ a ∈ l, a ∈ U) → l.length ≤ U.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, U, hn, hsub => by
    have ha : a ∉ l := (List.nodup_cons.mp hn).1
    have hl : l.Nodup := (List.nodup_cons.mp hn).2
    have haU : a ∈ U := hsub a (List.mem_cons_self ..)
    have h' : ∀ b ∈ l, b ∈ eraseOne a U := by
      intro b hb
      have hba : b ≠ a := by intro e; subst e; exact ha hb
      exact mem_eraseOne_of_ne hba (hsub b (List.mem_cons_of_mem _ hb))
    have := nodup_length_le (eraseOne a U) hl h'
    have hU := length_eraseOne haU
    simp only [List.length_cons]; omega

/-! ### Precedence (Definition 2.3) -/

/-- `LexLt u v`: at the first place where `u` and `v` differ, `u` has 0 and `v` has 1. -/
def LexLt : List Bool → List Bool → Prop
  | a :: u, b :: v => (a = false ∧ b = true) ∨ (a = b ∧ LexLt u v)
  | _, _ => False

theorem lexLt_append_left : ∀ (p : List Bool) {u v : List Bool}, LexLt (p ++ u) (p ++ v) ↔ LexLt u v
  | [], _, _ => Iff.rfl
  | a :: p, u, v => by
    have ih := lexLt_append_left p (u := u) (v := v)
    cases a <;> simp [LexLt, ih]

theorem lexLt_diff (p u v : List Bool) : LexLt (p ++ false :: u) (p ++ true :: v) := by
  rw [lexLt_append_left]; simp [LexLt]

theorem lexLt_witness : ∀ {u v : List Bool}, LexLt u v →
    ∃ p u' v', u = p ++ false :: u' ∧ v = p ++ true :: v'
  | [], _, h => by simp [LexLt] at h
  | _ :: _, [], h => by simp [LexLt] at h
  | a :: u, b :: v, h => by
    rcases h with ⟨ha, hb⟩ | ⟨hab, h⟩
    · subst ha; subst hb; exact ⟨[], u, v, rfl, rfl⟩
    · obtain ⟨p, u', v', h1, h2⟩ := lexLt_witness h
      subst hab
      exact ⟨a :: p, u', v', by simp [h1], by simp [h2]⟩

theorem lexLt_replicate : ∀ (z : Nat) {a t : List Bool},
    LexLt a (List.replicate z false ++ t) → ∃ a', a = List.replicate z false ++ a'
  | 0, a, _, _ => ⟨a, rfl⟩
  | z + 1, [], _, h => by simp [LexLt] at h
  | z + 1, x :: a, t, h => by
    simp only [List.replicate_succ, List.cons_append, LexLt] at h
    rcases h with ⟨_, h⟩ | ⟨hx, h⟩
    · cases h
    · obtain ⟨a', ha'⟩ := lexLt_replicate z h
      exact ⟨a', by simp [hx, ha', List.replicate_succ]⟩

/-! ### The site-by-site rule (Definition 2.3) for an abstract question -/

/-- One step of the rule: the next value is 0 if the question `q` answers yes
for the prefix extended by 0, and 1 otherwise. -/
def greedyStep (q : List Bool → Bool) (u : List Bool) : List Bool :=
  if q (u ++ [false]) = true then u ++ [false] else u ++ [true]

/-- `m` steps of the rule, starting from the prefix `u`. -/
def greedy (q : List Bool → Bool) : Nat → List Bool → List Bool
  | 0, u => u
  | m + 1, u => greedy q m (greedyStep q u)

theorem greedyStep_cases (q : List Bool → Bool) (u : List Bool) :
    (q (u ++ [false]) = true ∧ greedyStep q u = u ++ [false]) ∨
    (q (u ++ [false]) = false ∧ greedyStep q u = u ++ [true]) := by
  unfold greedyStep
  cases h : q (u ++ [false]) <;> simp

theorem greedy_prefix (q : List Bool → Bool) :
    ∀ (m : Nat) (u : List Bool), ∃ r, greedy q m u = u ++ r ∧ r.length = m
  | 0, u => ⟨[], by simp [greedy]⟩
  | m + 1, u => by
    obtain ⟨r, hr, hl⟩ := greedy_prefix q m (greedyStep q u)
    rcases greedyStep_cases q u with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h] at hr
      exact ⟨false :: r, by simp only [greedy, h, hr, List.append_assoc, List.singleton_append],
        by simp [hl]⟩
    · rw [h] at hr
      exact ⟨true :: r, by simp only [greedy, h, hr, List.append_assoc, List.singleton_append],
        by simp [hl]⟩

theorem greedy_length (q : List Bool → Bool) (m : Nat) (u : List Bool) :
    (greedy q m u).length = u.length + m := by
  obtain ⟨r, hr, hl⟩ := greedy_prefix q m u
  rw [hr, List.length_append, hl]

theorem greedy_eq_foldl {β : Type} (q : List Bool → Bool) :
    ∀ (xs : List β) (u : List Bool), greedy q xs.length u = xs.foldl (fun u _ => greedyStep q u) u
  | [], _ => rfl
  | _ :: xs, u => by simp [greedy, greedy_eq_foldl q xs]

theorem greedy_congr {q₁ q₂ : List Bool → Bool} (h : ∀ u, q₁ u = q₂ u) :
    ∀ m u, greedy q₁ m u = greedy q₂ m u
  | 0, _ => rfl
  | m + 1, u => by
    simp only [greedy, greedyStep, h]
    exact greedy_congr h m _

section greedy_spec
/-! The core of Lemma 2.6. `Good` is the set of sound (satisfying) strings,
all of length `n`, and `q` answers whether a prefix extends to a good string. -/
variable (q : List Bool → Bool) (Good : List Bool → Prop) (n : Nat)
  (hlen : ∀ w, Good w → w.length = n)
  (hq : ∀ u, q u = true ↔ ∃ w, Good w ∧ u <+: w)
include hlen hq

omit hq in
theorem extend_of_prefix {u w : List Bool} (hw : Good w) (hu : u <+: w) (hlt : u.length < n) :
    ∃ b t, w = u ++ b :: t := by
  obtain ⟨t, rfl⟩ := hu
  have := hlen _ hw
  cases t with
  | nil => simp at this; exfalso; omega
  | cons b t => exact ⟨b, t, rfl⟩

/-- The outcome of the rule is good (the first half of Lemma 2.6). -/
theorem greedy_good : ∀ (m : Nat) (u : List Bool), u.length + m = n →
    (∃ w, Good w ∧ u <+: w) → Good (greedy q m u)
  | 0, u, hm, ⟨w, hw, hu⟩ => by
    have h1 := hlen w hw
    have : u = w := hu.eq_of_length (by simp at hm; omega)
    subst this; exact hw
  | m + 1, u, hm, ⟨w, hw, hu⟩ => by
    simp only [greedy]
    apply greedy_good m (greedyStep q u) (by
      rcases greedyStep_cases q u with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h] <;> omega)
    rcases greedyStep_cases q u with ⟨hq0, h⟩ | ⟨hq0, h⟩
    · rw [h]; exact (hq _).mp hq0
    · rw [h]
      obtain ⟨b, t, rfl⟩ := extend_of_prefix Good n hlen hw hu (by omega)
      cases b with
      | false =>
        have : q (u ++ [false]) = true := (hq _).mpr ⟨_, hw, ⟨t, by simp⟩⟩
        rw [this] at hq0; cases hq0
      | true => exact ⟨_, hw, ⟨t, by simp⟩⟩

/-- The outcome of the rule precedes every other good string (the second half of Lemma 2.6). -/
theorem greedy_least : ∀ (m : Nat) (u : List Bool), u.length + m = n →
    ∀ w, Good w → u <+: w → w ≠ greedy q m u → LexLt (greedy q m u) w
  | 0, u, hm, w, hw, hu, hne => by
    have h1 := hlen w hw
    have : u = w := hu.eq_of_length (by simp at hm; omega)
    exact absurd this.symm hne
  | m + 1, u, hm, w, hw, hu, hne => by
    simp only [greedy] at hne ⊢
    obtain ⟨b, t, rfl⟩ := extend_of_prefix Good n hlen hw hu (by omega)
    have hm' : (greedyStep q u).length + m = n := by
      rcases greedyStep_cases q u with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h] <;> omega
    rcases greedyStep_cases q u with ⟨hq0, h⟩ | ⟨hq0, h⟩
    · rw [h] at hne hm' ⊢
      cases b with
      | false => exact greedy_least m _ hm' _ hw ⟨t, by simp⟩ hne
      | true =>
        obtain ⟨r, hr, _⟩ := greedy_prefix q m (u ++ [false])
        rw [hr]
        simpa using lexLt_diff u r t
    · rw [h] at hne hm' ⊢
      cases b with
      | false =>
        have : q (u ++ [false]) = true := (hq _).mpr ⟨_, hw, ⟨t, by simp⟩⟩
        rw [this] at hq0; cases hq0
      | true => exact greedy_least m _ hm' _ hw ⟨t, by simp⟩ hne

end greedy_spec

/-! ### Polynomial bounds of the form c · N^k -/

section bounds
variable {N : Nat}

theorem one_le_pow (hN : 1 ≤ N) : ∀ k : Nat, 1 ≤ N ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ]
    have h1 := one_le_pow hN k
    calc 1 ≤ N ^ k := h1
      _ = N ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ N ^ k * N := Nat.mul_le_mul_left _ hN

theorem pb_mono (hN : 1 ≤ N) {x c k k' : Nat} (h : x ≤ c * N ^ k) (hk : k ≤ k') :
    x ≤ c * N ^ k' :=
  Nat.le_trans h (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hN hk))

theorem pb_add {x y c₁ c₂ k : Nat} (h₁ : x ≤ c₁ * N ^ k) (h₂ : y ≤ c₂ * N ^ k) :
    x + y ≤ (c₁ + c₂) * N ^ k := by
  rw [Nat.add_mul]; exact Nat.add_le_add h₁ h₂

theorem pb_mul {x y c₁ c₂ k₁ k₂ : Nat} (h₁ : x ≤ c₁ * N ^ k₁) (h₂ : y ≤ c₂ * N ^ k₂) :
    x * y ≤ (c₁ * c₂) * N ^ (k₁ + k₂) := by
  calc x * y ≤ (c₁ * N ^ k₁) * (c₂ * N ^ k₂) := Nat.mul_le_mul h₁ h₂
    _ = (c₁ * c₂) * (N ^ k₁ * N ^ k₂) := Nat.mul_mul_mul_comm _ _ _ _
    _ = (c₁ * c₂) * N ^ (k₁ + k₂) := by rw [Nat.pow_add]

theorem pb_const (hN : 1 ≤ N) (c k : Nat) : c ≤ c * N ^ k :=
  calc c = c * 1 := (Nat.mul_one c).symm
    _ ≤ c * N ^ k := Nat.mul_le_mul_left c (one_le_pow hN k)

theorem pb_pow {x c k : Nat} (h : x ≤ c * N ^ k) (a : Nat) : x ^ a ≤ c ^ a * N ^ (k * a) :=
  calc x ^ a ≤ (c * N ^ k) ^ a := Nat.pow_le_pow_left h a
    _ = c ^ a * N ^ (k * a) := by rw [Nat.mul_pow, ← Nat.pow_mul]

theorem pb_N (n : Nat) : n ≤ 1 * (n + 1) ^ 1 := by simp

end bounds

/-- The last step of the cost estimate in Lemma 2.10: a bound C·(n+1)ᵈ is at most
nᵏ + k for every n, when k = C·2ᵈ + 2d. -/
theorem poly_final (C D n x : Nat) (h : x ≤ C * (n + 1) ^ D) :
    x ≤ n ^ (C * 2 ^ D + 2 * D) + (C * 2 ^ D + 2 * D) := by
  have h2D : 1 ≤ 2 ^ D := one_le_pow (by decide) D
  have hC : C ≤ C * 2 ^ D := pb_const (by decide) C D
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 : (n + 1) ^ D ≤ 2 ^ D := Nat.pow_le_pow_left (by omega) D
    have h2 : x ≤ C * 2 ^ D := Nat.le_trans h (Nat.mul_le_mul_left C h1)
    omega
  · have hsq : n + 1 ≤ n ^ 2 := by
      have : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
      rw [Nat.pow_two]; omega
    have h1 : (n + 1) ^ D ≤ n ^ (2 * D) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hsq D
    have h2 : C ≤ n ^ C := Nat.le_of_lt (Nat.lt_pow_self (by omega))
    have h3 : x ≤ n ^ (C + 2 * D) :=
      calc x ≤ C * (n + 1) ^ D := h
        _ ≤ n ^ C * n ^ (2 * D) := Nat.mul_le_mul h2 h1
        _ = n ^ (C + 2 * D) := (Nat.pow_add _ _ _).symm
    have h4 : n ^ (C + 2 * D) ≤ n ^ (C * 2 ^ D + 2 * D) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

end PvsNP
