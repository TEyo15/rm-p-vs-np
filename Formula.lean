/-
  P ≠ NP and NP ≠ coNP in Relational Mathematics, Lean file 2 of 10: formulas (Definition 2.4) and their
  outcomes, with Lemma 2.6 for formulas.
-/
import PvsNP.Basic

namespace PvsNP

/-- A formula on `n` variables (Definition 2.4). The clauses are
listed, each as a list of literals (i, b); the variables are numbered 1, …, n. -/
structure Formula where
  n : Nat
  cls : List (Clause Nat)

/-- The string `w` satisfies the literal (i, b) when wᵢ = b (variables numbered from 1). -/
def SatLit (w : List Bool) (l : Lit Nat) : Prop := l.1 ≠ 0 ∧ w[l.1 - 1]? = some l.2

/-- `w ∈ {0,1}ⁿ` satisfies φ when it satisfies a literal of every clause. -/
def Satisfies (w : List Bool) (φ : Formula) : Prop :=
  w.length = φ.n ∧ ∀ cl ∈ φ.cls, ∃ l ∈ cl, SatLit w l

def Satisfiable (φ : Formula) : Prop := ∃ w, Satisfies w φ

/-- Every clause has at most three literals, and every variable lies in 1, …, n. -/
def Formula.WF (φ : Formula) : Prop :=
  ∀ cl ∈ φ.cls, cl.length ≤ 3 ∧ ∀ l ∈ cl, 1 ≤ l.1 ∧ l.1 ≤ φ.n

def satLitB (w : List Bool) (l : Lit Nat) : Bool := l.1 != 0 && w[l.1 - 1]? == some l.2

theorem satLitB_iff (w : List Bool) (l : Lit Nat) : satLitB w l = true ↔ SatLit w l := by
  obtain ⟨i, b⟩ := l
  cases i with
  | zero => exact ⟨fun h => Bool.noConfusion (h : false = true), fun h => absurd rfl h.1⟩
  | succ k =>
    show (w[k + 1 - 1]? == some b) = true ↔ k + 1 ≠ 0 ∧ w[k + 1 - 1]? = some b
    cases w[k + 1 - 1]? with
    | none => exact ⟨fun h => Bool.noConfusion (h : false = true), fun h => nomatch h.2⟩
    | some x =>
      cases x <;> cases b
      · exact ⟨fun _ => ⟨Nat.succ_ne_zero k, rfl⟩, fun _ => rfl⟩
      · exact ⟨fun h => Bool.noConfusion (h : false = true),
          fun h => Bool.noConfusion (Option.some.inj h.2)⟩
      · exact ⟨fun h => Bool.noConfusion (h : false = true),
          fun h => Bool.noConfusion (Option.some.inj h.2)⟩
      · exact ⟨fun _ => ⟨Nat.succ_ne_zero k, rfl⟩, fun _ => rfl⟩

def satB (w : List Bool) (φ : Formula) : Bool :=
  Nat.beq w.length φ.n && φ.cls.all (fun cl => cl.any (satLitB w))

theorem satB_iff (w : List Bool) (φ : Formula) : satB w φ = true ↔ Satisfies w φ := by
  show (Nat.beq w.length φ.n && φ.cls.all (fun cl => cl.any (satLitB w))) = true ↔ Satisfies w φ
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro h
    refine ⟨Nat.eq_of_beq_eq_true h.1, fun cl hcl => ?_⟩
    obtain ⟨l, hl, hs⟩ := List.any_eq_true.mp (h.2 cl hcl)
    exact ⟨l, hl, (satLitB_iff w l).mp hs⟩
  · intro h
    refine ⟨?_, fun cl hcl => ?_⟩
    · cases hb : Nat.beq w.length φ.n
      · exact absurd h.1 (Nat.ne_of_beq_eq_false hb)
      · rfl
    · obtain ⟨l, hl, hs⟩ := h.2 cl hcl
      exact List.any_eq_true.mpr ⟨l, hl, (satLitB_iff w l).mpr hs⟩

/-- All strings of length `k`. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (words k).flatMap (fun t => [false :: t, true :: t])

theorem mem_words : ∀ {k : Nat} {t : List Bool}, t ∈ words k ↔ t.length = k
  | 0, t => by cases t <;> simp [words]
  | k + 1, t => by
    simp only [words, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨t', ht', rfl | rfl⟩ <;> simp [mem_words.mp ht']
    · intro h
      cases t with
      | nil => simp at h
      | cons b t' =>
        refine ⟨t', mem_words.mpr (by simpa using h), ?_⟩
        cases b <;> simp

/-- The question of Definition 2.3 for φ: some satisfying string begins with `u`. -/
def QW (φ : Formula) (u : List Bool) : Prop := ∃ w, Satisfies w φ ∧ u <+: w

/-- A decision procedure for `QW` (it tries every completion of `u`). -/
def decQW (φ : Formula) (u : List Bool) : Bool :=
  (words (φ.n - u.length)).any (fun t => satB (u ++ t) φ)

theorem decQW_iff (φ : Formula) (u : List Bool) : decQW φ u = true ↔ QW φ u := by
  unfold decQW QW
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨u ++ t, (satB_iff _ _).mp ht, List.prefix_append u t⟩
  · rintro ⟨w, hw, ⟨t, rfl⟩⟩
    refine ⟨t, mem_words.mpr ?_, (satB_iff _ _).mpr hw⟩
    have := hw.1
    simp at this
    omega

/-- The outcome y*(φ) of a formula (Definition 2.4): the rule of Definition
? with the variables in the order 1, …, n. -/
def ystar (φ : Formula) : List Bool := greedy (decQW φ) φ.n []

theorem ystar_length (φ : Formula) : (ystar φ).length = φ.n := by
  simp [ystar, greedy_length]

/-- Lemma 2.6 for formulas, first half: y*(φ) satisfies φ. -/
theorem ystar_satisfies {φ : Formula} (h : Satisfiable φ) : Satisfies (ystar φ) φ := by
  obtain ⟨w, hw⟩ := h
  exact greedy_good (decQW φ) (fun w => Satisfies w φ) φ.n (fun w hw => hw.1)
    (fun u => decQW_iff φ u) φ.n [] (by simp) ⟨w, hw, List.nil_prefix⟩

/-- Lemma 2.6 for formulas, second half: y*(φ) precedes every other satisfying string. -/
theorem ystar_precedes {φ : Formula} (w : List Bool) (hw : Satisfies w φ) (hne : w ≠ ystar φ) :
    LexLt (ystar φ) w :=
  greedy_least (decQW φ) (fun w => Satisfies w φ) φ.n (fun w hw => hw.1)
    (fun u => decQW_iff φ u) φ.n [] (by simp) w hw List.nil_prefix hne

end PvsNP
