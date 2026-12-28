/-
  P ≠ NP and NP ≠ coNP in Relational Mathematics, Lean file 4 of 10: the encoding of formulas as strings
  (Definition 2.4), the language 3-SAT (Definition 2.5), a parser that
  reads an encoding back, and the formulas φ[u] of Lemma 2.10.

  The encoding is 1ⁿ0 followed by the clauses in their listed order; a clause is
  its literals followed by 0, and the literal (i, b) is 1ⁱ0b. Definition 2.4
  writes i in binary; here it is written in unary, which keeps the bound
  n < L ≤ β(n + 1)⁴ (with β = 106, `encode_length_bound`) and changes no step.
-/
import PvsNP.Formula

namespace PvsNP

/-- 1ᵏ -/
def ones (k : Nat) : List Bool := List.replicate k true

/-- The literal (i, b) is written 1ⁱ 0 b. -/
def encLit (l : Lit Nat) : List Bool := ones l.1 ++ [false, l.2]

/-- A clause is written as its literals followed by 0. -/
def encClause (cl : Clause Nat) : List Bool := cl.flatMap encLit ++ [false]

/-- The encoding of a formula: 1ⁿ 0, followed by its clauses. -/
def encode (φ : Formula) : List Bool := ones φ.n ++ [false] ++ φ.cls.flatMap encClause

/-- 3-SAT (Definition 2.5): the set of encodings of satisfiable formulas
(with clauses of at most three literals). -/
def ThreeSAT (u : List Bool) : Prop := ∃ φ : Formula, φ.WF ∧ Satisfiable φ ∧ encode φ = u

@[simp] theorem ones_zero : ones 0 = [] := rfl

theorem ones_succ (k : Nat) : ones (k + 1) = ones k ++ [true] := by
  simp [ones, List.replicate_succ']

theorem ones_succ' (k : Nat) : ones (k + 1) = true :: ones k := rfl

theorem ones_length (k : Nat) : (ones k).length = k := by simp [ones]

/-! ### Reading an encoding back -/

/-- Where the reader is: in the header 1ⁿ, at the start of a literal or of the end
mark 0 of a clause, inside the 1s of a literal, or at the value b of a literal. -/
inductive Phase where
  | H | LS | IDX | POL
  deriving DecidableEq

/-- The state of the reader: the phase, n so far, the finished clauses, the
literals of the current clause, and the index of the current literal. -/
structure Ghost where
  ph : Phase
  n : Nat
  done : List (Clause Nat)
  cur : Clause Nat
  idx : Nat

/-- One step of the reader. -/
def gstep (g : Ghost) (b : Bool) : Ghost :=
  match g.ph, b with
  | .H, true => { g with n := g.n + 1 }
  | .H, false => { g with ph := .LS, done := [], cur := [], idx := 0 }
  | .LS, false => { g with done := g.done ++ [g.cur], cur := [], idx := 0 }
  | .LS, true => { g with ph := .IDX, idx := 1 }
  | .IDX, true => { g with idx := g.idx + 1 }
  | .IDX, false => { g with ph := .POL }
  | .POL, b => { g with ph := .LS, cur := g.cur ++ [(g.idx, b)], idx := 0 }

def g0 : Ghost := ⟨.H, 0, [], [], 0⟩

/-- The string that the reader has consumed, rebuilt from its state. -/
def render (g : Ghost) : List Bool :=
  match g.ph with
  | .H => ones g.n
  | .LS => ones g.n ++ [false] ++ g.done.flatMap encClause ++ g.cur.flatMap encLit
  | .IDX => ones g.n ++ [false] ++ g.done.flatMap encClause ++ g.cur.flatMap encLit ++ ones g.idx
  | .POL => ones g.n ++ [false] ++ g.done.flatMap encClause ++ g.cur.flatMap encLit ++
      ones g.idx ++ [false]

theorem render_step (g : Ghost) (b : Bool) : render (gstep g b) = render g ++ [b] := by
  cases g with
  | mk ph n done cur idx =>
    cases ph <;> cases b <;>
      simp [gstep, render, ones_succ, encClause, encLit, List.flatMap_append]

theorem render_run : ∀ (s : List Bool) (g : Ghost), render (s.foldl gstep g) = render g ++ s
  | [], g => by simp
  | b :: s, g => by
    rw [List.foldl_cons, render_run s (gstep g b), render_step]; simp

theorem render_g0 : render g0 = [] := rfl

/-- The reader's indices are at least 1. -/
def GInv (g : Ghost) : Prop :=
  (∀ cl ∈ g.done, ∀ l ∈ cl, 1 ≤ l.1) ∧ (∀ l ∈ g.cur, 1 ≤ l.1) ∧
    ((g.ph = .IDX ∨ g.ph = .POL) → 1 ≤ g.idx)

theorem ginv_step (g : Ghost) (b : Bool) (h : GInv g) : GInv (gstep g b) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases g with
  | mk ph n done cur idx =>
    simp only at h1 h2 h3
    cases ph <;> cases b <;> simp only [gstep] <;> refine ⟨?_, ?_, ?_⟩ <;> simp only
    · simp
    · simp
    · intro h; cases h <;> contradiction
    · exact h1
    · exact h2
    · intro h; cases h <;> contradiction
    · intro cl hcl l hl
      rcases List.mem_append.mp hcl with hcl | hcl
      · exact h1 cl hcl l hl
      · simp at hcl; subst hcl; exact h2 l hl
    · simp
    · intro h; cases h <;> contradiction
    · exact h1
    · exact h2
    · intro _; exact Nat.le_refl 1
    · exact h1
    · exact h2
    · intro _; exact h3 (Or.inl rfl)
    · exact h1
    · exact h2
    · intro _; omega
    all_goals first
      | exact h1
      | (intro l hl
         rcases List.mem_append.mp hl with hl | hl
         · exact h2 l hl
         · simp at hl; subst hl; exact h3 (Or.inr rfl))
      | (intro h; cases h <;> contradiction)

theorem ginv_run : ∀ (s : List Bool) (g : Ghost), GInv g → GInv (s.foldl gstep g)
  | [], _, h => h
  | b :: s, g, h => ginv_run s (gstep g b) (ginv_step g b h)

theorem ginv_g0 : GInv g0 := ⟨by simp [g0], by simp [g0], by simp [g0]⟩

theorem run_ones_H (n idx k : Nat) (cur' : Clause Nat) (done' : List (Clause Nat)) :
    (ones k).foldl gstep ⟨.H, n, done', cur', idx⟩ = ⟨.H, n + k, done', cur', idx⟩ := by
  induction k generalizing n with
  | zero => simp [ones]
  | succ k ih =>
    rw [ones_succ', List.foldl_cons]
    simp only [gstep]
    rw [ih]; congr 1; omega

theorem run_ones_IDX (n idx k : Nat) (cur : Clause Nat) (done : List (Clause Nat)) :
    (ones k).foldl gstep ⟨.IDX, n, done, cur, idx⟩ = ⟨.IDX, n, done, cur, idx + k⟩ := by
  induction k generalizing idx with
  | zero => simp [ones]
  | succ k ih =>
    rw [ones_succ', List.foldl_cons]
    simp only [gstep]
    rw [ih]; congr 1; omega

theorem run_encLit (n : Nat) (done : List (Clause Nat)) (cur : Clause Nat) (l : Lit Nat)
    (hl : 1 ≤ l.1) :
    (encLit l).foldl gstep ⟨.LS, n, done, cur, 0⟩ = ⟨.LS, n, done, cur ++ [l], 0⟩ := by
  obtain ⟨i, b⟩ := l
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp at hl; omega⟩
  simp only [encLit, ones_succ', List.cons_append, List.foldl_cons, List.foldl_append]
  simp only [gstep]
  rw [run_ones_IDX]
  simp [Nat.add_comm]

theorem run_lits (n : Nat) (done : List (Clause Nat)) :
    ∀ (cl cur : Clause Nat), (∀ l ∈ cl, 1 ≤ l.1) →
      (cl.flatMap encLit).foldl gstep ⟨.LS, n, done, cur, 0⟩ = ⟨.LS, n, done, cur ++ cl, 0⟩
  | [], cur, _ => by simp
  | l :: cl, cur, h => by
    rw [List.flatMap_cons, List.foldl_append, run_encLit n done cur l (h l (List.mem_cons_self ..)),
      run_lits n done cl (cur ++ [l]) (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]
    simp

theorem run_clauses (n : Nat) :
    ∀ (cls : List (Clause Nat)) (done : List (Clause Nat)), (∀ cl ∈ cls, ∀ l ∈ cl, 1 ≤ l.1) →
      (cls.flatMap encClause).foldl gstep ⟨.LS, n, done, [], 0⟩ = ⟨.LS, n, done ++ cls, [], 0⟩
  | [], done, _ => by simp
  | cl :: cls, done, h => by
    rw [List.flatMap_cons, List.foldl_append]
    simp only [encClause, List.foldl_append]
    rw [run_lits n done cl [] (h cl (List.mem_cons_self ..))]
    simp only [List.nil_append, List.foldl_cons, List.foldl_nil, gstep]
    rw [run_clauses n cls (done ++ [cl]) (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    simp

/-- The reader recovers a formula from its encoding. -/
theorem run_encode (φ : Formula) (h : ∀ cl ∈ φ.cls, ∀ l ∈ cl, 1 ≤ l.1) :
    (encode φ).foldl gstep g0 = ⟨.LS, φ.n, φ.cls, [], 0⟩ := by
  unfold encode g0
  rw [List.foldl_append, List.foldl_append, run_ones_H]
  simp only [List.foldl_cons, List.foldl_nil, gstep, Nat.zero_add]
  rw [run_clauses φ.n φ.cls [] h]
  simp

theorem wf_pos {φ : Formula} (h : φ.WF) : ∀ cl ∈ φ.cls, ∀ l ∈ cl, 1 ≤ l.1 :=
  fun cl hcl l hl => ((h cl hcl).2 l hl).1

/-- The encoding is one to one. -/
theorem encode_inj {φ ψ : Formula} (hφ : ∀ cl ∈ φ.cls, ∀ l ∈ cl, 1 ≤ l.1)
    (hψ : ∀ cl ∈ ψ.cls, ∀ l ∈ cl, 1 ≤ l.1) (h : encode φ = encode ψ) : φ = ψ := by
  have e := run_encode φ hφ
  rw [h, run_encode ψ hψ] at e
  simp only [Ghost.mk.injEq] at e
  cases φ; cases ψ
  simp only [Formula.mk.injEq]
  exact ⟨e.2.1.symm, e.2.2.1.symm⟩

theorem threeSAT_encode_iff (φ : Formula) (h : ∀ cl ∈ φ.cls, ∀ l ∈ cl, 1 ≤ l.1) :
    ThreeSAT (encode φ) ↔ φ.WF ∧ Satisfiable φ := by
  constructor
  · rintro ⟨ψ, hwf, hsat, he⟩
    have := encode_inj (wf_pos hwf) h he
    subst this; exact ⟨hwf, hsat⟩
  · rintro ⟨hwf, hsat⟩; exact ⟨φ, hwf, hsat, rfl⟩

/-! ### Lengths -/

theorem flatMap_length_le {α : Type} (f : α → List Bool) (B : Nat) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length ≤ B) → (l.flatMap f).length ≤ l.length * B
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := flatMap_length_le f B l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

theorem encLit_length (l : Lit Nat) : (encLit l).length = l.1 + 2 := by
  simp [encLit, ones_length]

theorem encClause_length_le (n : Nat) (cl : Clause Nat) (h : cl.length ≤ 3)
    (hl : ∀ l ∈ cl, l.1 ≤ n) : (encClause cl).length ≤ 3 * n + 7 := by
  have := flatMap_length_le encLit (n + 2) cl (fun l h' => by rw [encLit_length]; have := hl l h'; omega)
  have h3 : cl.length * (n + 2) ≤ 3 * (n + 2) := Nat.mul_le_mul_right _ h
  simp only [encClause, List.length_append, List.length_singleton]
  omega

theorem encode_length (φ : Formula) :
    (encode φ).length = φ.n + 1 + (φ.cls.flatMap encClause).length := by
  simp [encode, ones_length]; omega

theorem encode_length_le (φ : Formula) (hwf : φ.WF) :
    (encode φ).length ≤ φ.n + 1 + φ.cls.length * (3 * φ.n + 7) := by
  rw [encode_length]
  have := flatMap_length_le encClause (3 * φ.n + 7) φ.cls
    (fun cl hcl => encClause_length_le φ.n cl (hwf cl hcl).1 (fun l hl => ((hwf cl hcl).2 l hl).2))
  omega

/-! ### Counting clauses -/

/-- All literals on the variables 1, …, n. -/
def litsUpTo (n : Nat) : List (Lit Nat) :=
  (List.range n).flatMap (fun j => [(j + 1, false), (j + 1, true)])

theorem litsUpTo_length (n : Nat) : (litsUpTo n).length = 2 * n := by
  induction n with
  | zero => simp [litsUpTo]
  | succ n ih =>
    simp only [litsUpTo, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih]; simp; omega

theorem mem_litsUpTo (n : Nat) (l : Lit Nat) (h1 : 1 ≤ l.1) (h2 : l.1 ≤ n) : l ∈ litsUpTo n := by
  obtain ⟨i, b⟩ := l
  simp only [litsUpTo, List.mem_flatMap, List.mem_range]
  refine ⟨i - 1, by simp at h2 h1; omega, ?_⟩
  have : i - 1 + 1 = i := by simp at h1; omega
  cases b <;> simp [this]

/-- All lists of at most `k` elements of `A` (with repeats in the listing). -/
def upTo {α : Type} (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => [] :: A.flatMap (fun a => (upTo A k).map (a :: ·))

theorem upTo_length {α : Type} (A : List α) (k : Nat) :
    (upTo A (k + 1)).length = 1 + A.length * (upTo A k).length := by
  simp only [upTo, List.length_cons]
  have : ∀ B : List α, (B.flatMap (fun a => (upTo A k).map (a :: ·))).length =
      B.length * (upTo A k).length := by
    intro B
    induction B with
    | nil => simp
    | cons a B ih => rw [List.flatMap_cons, List.length_append, ih]; simp [Nat.succ_mul]; omega
  rw [this]; omega

theorem mem_upTo {α : Type} (A : List α) :
    ∀ (k : Nat) (l : List α), l.length ≤ k → (∀ a ∈ l, a ∈ A) → l ∈ upTo A k
  | 0, l, h, _ => by cases l <;> simp_all [upTo]
  | k + 1, [], _, _ => by simp [upTo]
  | k + 1, a :: l, h, hA => by
    simp only [upTo, List.mem_cons, List.mem_flatMap, List.mem_map]
    right
    exact ⟨a, hA a (List.mem_cons_self ..), l, mem_upTo A k l (by simp at h; omega)
      (fun b hb => hA b (List.mem_cons_of_mem _ hb)), rfl⟩

/-- A formula on n variables with its clauses listed without repeats has at most
1 + 2n + (2n)² + (2n)³ ≤ (2n + 1)³ clauses (Definition 2.4). -/
theorem clauses_count (φ : Formula) (hwf : φ.WF) (hnd : φ.cls.Nodup) :
    φ.cls.length ≤ 1 + 2 * φ.n * (1 + 2 * φ.n * (1 + 2 * φ.n * 1)) := by
  have hle := nodup_length_le (upTo (litsUpTo φ.n) 3) hnd (fun cl hcl =>
    mem_upTo _ 3 cl (hwf cl hcl).1 (fun l hl =>
      mem_litsUpTo φ.n l ((hwf cl hcl).2 l hl).1 ((hwf cl hcl).2 l hl).2))
  simp only [upTo_length, litsUpTo_length] at hle
  simpa [upTo] using hle

/-- n < L ≤ β(n + 1)⁴ with β = 106, for a formula listed without repeated clauses. -/
theorem encode_length_bound (φ : Formula) (hwf : φ.WF) (hnd : φ.cls.Nodup) :
    (encode φ).length ≤ 106 * (φ.n + 1) ^ 4 := by
  have hN : 1 ≤ φ.n + 1 := by omega
  have hL := encode_length_le φ hwf
  have hc := clauses_count φ hwf hnd
  have b1 : 2 * φ.n ≤ 2 * (φ.n + 1) ^ 1 := by simp; omega
  have b0 : 1 ≤ 1 * (φ.n + 1) ^ 0 := by simp
  have b2 : 1 + 2 * φ.n * 1 ≤ 3 * (φ.n + 1) ^ 1 := by simp; omega
  have b3 : 2 * φ.n * (1 + 2 * φ.n * 1) ≤ 6 * (φ.n + 1) ^ 2 := pb_mul b1 b2
  have b4 : 1 + 2 * φ.n * (1 + 2 * φ.n * 1) ≤ 7 * (φ.n + 1) ^ 2 :=
    pb_add (pb_mono hN b0 (by omega)) b3
  have b5 : 2 * φ.n * (1 + 2 * φ.n * (1 + 2 * φ.n * 1)) ≤ 14 * (φ.n + 1) ^ 3 := pb_mul b1 b4
  have b6 : φ.cls.length ≤ 15 * (φ.n + 1) ^ 3 :=
    Nat.le_trans hc (pb_add (pb_mono hN b0 (by omega)) b5)
  have b7 : 3 * φ.n + 7 ≤ 7 * (φ.n + 1) ^ 1 := by simp; omega
  have b8 : φ.cls.length * (3 * φ.n + 7) ≤ 105 * (φ.n + 1) ^ 4 := pb_mul b6 b7
  have b9 : φ.n + 1 ≤ 1 * (φ.n + 1) ^ 4 := pb_mono (k := 1) hN (by simp) (by omega)
  have := pb_add b9 b8
  omega

/-! ### The formulas φ[u] of Lemma 2.10 -/

/-- The one-literal clauses {(k + 1, u₁)}, {(k + 2, u₂)}, … -/
def unitsFrom (k : Nat) : List Bool → List (Clause Nat)
  | [] => []
  | b :: v => [(k + 1, b)] :: unitsFrom (k + 1) v

/-- φ[u]: φ with the one-literal clauses {(1, u₁)}, …, {(j, uⱼ)} added. -/
def pin (φ : Formula) (u : List Bool) : Formula := ⟨φ.n, φ.cls ++ unitsFrom 0 u⟩

theorem unitsFrom_snoc : ∀ (k : Nat) (v : List Bool) (b : Bool),
    unitsFrom k (v ++ [b]) = unitsFrom k v ++ [[(k + v.length + 1, b)]]
  | k, [], b => by simp [unitsFrom]
  | k, c :: v, b => by
    simp only [List.cons_append, unitsFrom, unitsFrom_snoc (k + 1) v b, List.length_cons]
    simp; omega

theorem prefix_drop_cons (w v : List Bool) (k : Nat) (b : Bool) :
    b :: v <+: w.drop k ↔ w[k]? = some b ∧ v <+: w.drop (k + 1) := by
  rw [← List.head?_drop, ← List.tail_drop]
  cases w.drop k with
  | nil => simp
  | cons x r => simp [List.cons_prefix_cons, eq_comm]

theorem units_sat (w : List Bool) : ∀ (k : Nat) (v : List Bool),
    (∀ cl ∈ unitsFrom k v, ∃ l ∈ cl, SatLit w l) ↔ v <+: w.drop k
  | k, [] => by simp [unitsFrom]
  | k, b :: v => by
    rw [prefix_drop_cons, ← units_sat w (k + 1) v]
    simp only [unitsFrom]
    constructor
    · intro h
      refine ⟨?_, fun cl hcl => h cl (List.mem_cons_of_mem _ hcl)⟩
      obtain ⟨l, hl, hsat⟩ := h [(k + 1, b)] (List.mem_cons_self ..)
      simp at hl; subst hl
      simpa [SatLit] using hsat.2
    · rintro ⟨h1, h2⟩ cl hcl
      rcases List.mem_cons.mp hcl with rfl | hcl
      · exact ⟨(k + 1, b), by simp, by simp [SatLit, h1]⟩
      · exact h2 cl hcl

/-- A string satisfies φ[u] exactly when it satisfies φ and begins with u. -/
theorem satisfies_pin (w : List Bool) (φ : Formula) (u : List Bool) :
    Satisfies w (pin φ u) ↔ Satisfies w φ ∧ u <+: w := by
  have := units_sat w 0 u
  simp only [List.drop_zero] at this
  simp only [Satisfies, pin, List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun cl hcl => h2 cl (Or.inl hcl)⟩, this.mp (fun cl hcl => h2 cl (Or.inr hcl))⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun cl hcl => ?_⟩
    rcases hcl with hcl | hcl
    · exact h2 cl hcl
    · exact this.mpr h3 cl hcl

theorem unitsFrom_pos : ∀ (k : Nat) (v : List Bool), ∀ cl ∈ unitsFrom k v, ∀ l ∈ cl, 1 ≤ l.1
  | k, [] => by simp [unitsFrom]
  | k, b :: v => by
    intro cl hcl l hl
    simp only [unitsFrom, List.mem_cons] at hcl
    rcases hcl with rfl | hcl
    · simp at hl; subst hl; simp
    · exact unitsFrom_pos (k + 1) v cl hcl l hl

theorem unitsFrom_wf : ∀ (k : Nat) (v : List Bool), ∀ cl ∈ unitsFrom k v,
    cl.length ≤ 3 ∧ ∀ l ∈ cl, 1 ≤ l.1 ∧ l.1 ≤ k + v.length
  | k, [] => by simp [unitsFrom]
  | k, b :: v => by
    intro cl hcl
    simp only [unitsFrom, List.mem_cons] at hcl
    rcases hcl with rfl | hcl
    · simp
    · have := unitsFrom_wf (k + 1) v cl hcl
      refine ⟨this.1, fun l hl => ?_⟩
      have := this.2 l hl
      simp only [List.length_cons]; exact ⟨by omega, by omega⟩

theorem pin_pos (φ : Formula) (u : List Bool) (h : ∀ cl ∈ φ.cls, ∀ l ∈ cl, 1 ≤ l.1) :
    ∀ cl ∈ (pin φ u).cls, ∀ l ∈ cl, 1 ≤ l.1 := by
  intro cl hcl
  simp only [pin, List.mem_append] at hcl
  rcases hcl with hcl | hcl
  · exact h cl hcl
  · exact unitsFrom_pos 0 u cl hcl

theorem pin_wf (φ : Formula) (u : List Bool) (hwf : φ.WF) (hu : u.length ≤ φ.n) :
    (pin φ u).WF := by
  intro cl hcl
  simp only [pin, List.mem_append] at hcl
  rcases hcl with hcl | hcl
  · exact hwf cl hcl
  · have := unitsFrom_wf 0 u cl hcl
    refine ⟨this.1, fun l hl => ⟨(this.2 l hl).1, ?_⟩⟩
    have := (this.2 l hl).2
    show l.1 ≤ φ.n
    omega

/-- The step of the sweep: φ[u] is in 3-SAT exactly when some satisfying string of
φ begins with u, the question of Definition 2.3 for φ. -/
theorem threeSAT_pin_iff (φ : Formula) (hwf : φ.WF) (u : List Bool) :
    ThreeSAT (encode (pin φ u)) ↔ QW φ u := by
  rw [threeSAT_encode_iff _ (pin_pos φ u (wf_pos hwf))]
  constructor
  · rintro ⟨_, w, hw⟩
    exact ⟨w, ((satisfies_pin w φ u).mp hw).1, ((satisfies_pin w φ u).mp hw).2⟩
  · rintro ⟨w, hw, hu⟩
    refine ⟨pin_wf φ u hwf ?_, w, (satisfies_pin w φ u).mpr ⟨hw, hu⟩⟩
    have := hu.length_le; have := hw.1; omega

/-- The encoding of the one-literal clauses of u. -/
def unitsEnc (u : List Bool) : List Bool := (unitsFrom 0 u).flatMap encClause

theorem encode_pin (φ : Formula) (u : List Bool) :
    encode (pin φ u) = encode φ ++ unitsEnc u := by
  simp [encode, pin, unitsEnc, List.flatMap_append]

theorem unitsEnc_snoc (u : List Bool) (b : Bool) :
    unitsEnc (u ++ [b]) = unitsEnc u ++ (ones (u.length + 1) ++ [false, b, false]) := by
  simp [unitsEnc, unitsFrom_snoc, List.flatMap_append, encClause, encLit]

theorem unitsFrom_length : ∀ (k : Nat) (v : List Bool), (unitsFrom k v).length = v.length
  | _, [] => rfl
  | k, _ :: v => by simp [unitsFrom, unitsFrom_length (k + 1) v]

theorem unitsEnc_length (u : List Bool) : (unitsEnc u).length ≤ u.length * (3 * u.length + 7) := by
  have := flatMap_length_le encClause (3 * u.length + 7) (unitsFrom 0 u) (fun cl hcl => by
    have h := unitsFrom_wf 0 u cl hcl
    exact encClause_length_le u.length cl h.1 (fun l hl => by have := (h.2 l hl).2; omega))
  rw [unitsFrom_length] at this
  exact this

end PvsNP
