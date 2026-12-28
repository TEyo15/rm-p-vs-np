/-
  P ≠ NP and NP ≠ coNP in Relational Mathematics, Lean file 5 of 10: the machine model, P and NP (Definition 2.5),
  and producers (Definition 2.5).

  Definition 2.5 counts steps of multitape Turing machines. Formalizing Turing
  machines is out of reach here, so this file uses a small programming language
  instead: data are binary trees, a program may pair, split, test, loop over a
  list, call a subprogram, and run a subprogram under a clock that stops it after a
  given number of steps; every step costs one unit. A run of this
  language is simulated by a multitape Turing machine with polynomial slowdown,
  and a Turing machine running nᵃ + a steps is simulated by a program of this
  language with polynomial slowdown. So P and NP below are the classes of
  Definition 2.5. That equivalence is a standard fact and is not formalized.
-/
import PvsNP.Encoding
import PvsNP.Sites

namespace PvsNP

/-- Data: binary trees. `nil` is the empty tree and `cons a b` pairs two trees. -/
inductive V where
  | nil : V
  | cons : V → V → V
  deriving DecidableEq

namespace V

def isCons : V → Bool
  | nil => false
  | cons _ _ => true

def hd : V → V
  | nil => nil
  | cons a _ => a

def tl : V → V
  | nil => nil
  | cons _ b => b

/-- A tree read as a list: cons x₁ (cons x₂ (… nil)) has the elements x₁, x₂, … -/
def elems : V → List V
  | nil => []
  | cons a b => a :: elems b

/-- A bit: 0 is `nil` and 1 is `cons nil nil`. -/
def bit : Bool → V
  | false => nil
  | true => cons nil nil

/-- A string of bits, as a list of bits. -/
def str : List Bool → V
  | [] => nil
  | b :: bs => cons (bit b) (str bs)

/-- A number k, as a list of k empty trees. -/
def num : Nat → V
  | 0 => nil
  | k + 1 => cons nil (num k)

@[simp] theorem isCons_nil : isCons nil = false := rfl
@[simp] theorem isCons_cons (a b : V) : isCons (cons a b) = true := rfl
@[simp] theorem hd_cons (a b : V) : hd (cons a b) = a := rfl
@[simp] theorem tl_cons (a b : V) : tl (cons a b) = b := rfl
@[simp] theorem hd_nil : hd nil = nil := rfl
@[simp] theorem tl_nil : tl nil = nil := rfl
@[simp] theorem bit_false : bit false = nil := rfl
@[simp] theorem bit_true : bit true = cons nil nil := rfl
@[simp] theorem str_nil : str [] = nil := rfl
@[simp] theorem str_cons (b : Bool) (bs : List Bool) : str (b :: bs) = cons (bit b) (str bs) := rfl
@[simp] theorem num_zero : num 0 = nil := rfl
@[simp] theorem num_succ (k : Nat) : num (k + 1) = cons nil (num k) := rfl

@[simp] theorem isCons_bit (b : Bool) : (bit b).isCons = b := by cases b <;> rfl

theorem elems_str (s : List Bool) : (str s).elems = s.map bit := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [elems, ih]

theorem num_tl3 (k : Nat) : (num k).tl.tl.tl.isCons = !Nat.ble k 3 := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => rfl

theorem isCons_num (k : Nat) : (num k).isCons = !Nat.beq k 0 := by
  cases k <;> rfl

end V

/-- Programs. Variables are numbered from the innermost binding (de Bruijn). -/
inductive Prog where
  /-- the value of variable i (the empty tree if there is none) -/
  | var : Nat → Prog
  | nil : Prog
  | cons : Prog → Prog → Prog
  | hd : Prog → Prog
  | tl : Prog → Prog
  /-- `ite c t e` runs t if c is a pair and e if c is empty -/
  | ite : Prog → Prog → Prog → Prog
  /-- `fold l i body` runs body once for each element x of the list l, with the
  accumulator starting at i; body sees x as variable 0 and the accumulator as 1 -/
  | fold : Prog → Prog → Prog → Prog
  /-- `call f a` runs the program f on the value of a, as its only variable -/
  | call : Prog → Prog → Prog
  /-- `letE a body` runs body with the value of a as variable 0 -/
  | letE : Prog → Prog → Prog
  /-- `clock f b a` runs f on the value of a, as its only variable, with a clock set to the
  number of elements of the list b: it gives f's value if f halts within that many steps, and
  the empty tree otherwise. A run that the clock cuts off costs the clock's setting. -/
  | clock : Prog → Prog → Prog → Prog

/-- The loop of `fold`: value and cost. -/
def foldRun (f : V → V → V × Nat) : List V → V → V × Nat
  | [], acc => (acc, 0)
  | x :: xs, acc =>
    let r := f x acc
    let r' := foldRun f xs r.1
    (r'.1, r.2 + r'.2 + 1)

/-- The value of a program and the number of steps it takes. -/
def eval : Prog → List V → V × Nat
  | .var i, ρ => (ρ.getD i .nil, 1)
  | .nil, _ => (.nil, 1)
  | .cons a b, ρ =>
    let ra := eval a ρ
    let rb := eval b ρ
    (.cons ra.1 rb.1, ra.2 + rb.2 + 1)
  | .hd a, ρ =>
    let ra := eval a ρ
    (ra.1.hd, ra.2 + 1)
  | .tl a, ρ =>
    let ra := eval a ρ
    (ra.1.tl, ra.2 + 1)
  | .ite c t e, ρ =>
    let rc := eval c ρ
    if rc.1.isCons then
      let rt := eval t ρ
      (rt.1, rc.2 + rt.2 + 1)
    else
      let re := eval e ρ
      (re.1, rc.2 + re.2 + 1)
  | .fold l i body, ρ =>
    let rl := eval l ρ
    let ri := eval i ρ
    let r := foldRun (fun x acc => eval body (x :: acc :: ρ)) rl.1.elems ri.1
    (r.1, rl.2 + ri.2 + r.2 + 1)
  | .call f a, ρ =>
    let ra := eval a ρ
    let rf := eval f [ra.1]
    (rf.1, ra.2 + rf.2 + 1)
  | .letE a body, ρ =>
    let ra := eval a ρ
    let rb := eval body (ra.1 :: ρ)
    (rb.1, ra.2 + rb.2 + 1)
  | .clock f b a, ρ =>
    let ra := eval a ρ
    let rb := eval b ρ
    let rf := eval f [ra.1]
    if rf.2 ≤ rb.1.elems.length then (rf.1, ra.2 + rb.2 + rf.2 + 1)
    else (.nil, ra.2 + rb.2 + rb.1.elems.length + 1)

@[simp] theorem eval_var (i : Nat) (ρ : List V) : eval (.var i) ρ = (ρ.getD i .nil, 1) := by
  simp [eval]
@[simp] theorem eval_nil (ρ : List V) : eval .nil ρ = (.nil, 1) := by simp [eval]
@[simp] theorem eval_cons (a b : Prog) (ρ : List V) :
    eval (.cons a b) ρ = (.cons (eval a ρ).1 (eval b ρ).1, (eval a ρ).2 + (eval b ρ).2 + 1) := by
  simp [eval]
@[simp] theorem eval_hd (a : Prog) (ρ : List V) : eval (.hd a) ρ = ((eval a ρ).1.hd, (eval a ρ).2 + 1) := by
  simp [eval]
@[simp] theorem eval_tl (a : Prog) (ρ : List V) : eval (.tl a) ρ = ((eval a ρ).1.tl, (eval a ρ).2 + 1) := by
  simp [eval]
@[simp] theorem eval_ite (c t e : Prog) (ρ : List V) :
    eval (.ite c t e) ρ = if (eval c ρ).1.isCons then ((eval t ρ).1, (eval c ρ).2 + (eval t ρ).2 + 1)
      else ((eval e ρ).1, (eval c ρ).2 + (eval e ρ).2 + 1) := by
  simp only [eval]
@[simp] theorem eval_call (f a : Prog) (ρ : List V) :
    eval (.call f a) ρ = ((eval f [(eval a ρ).1]).1, (eval a ρ).2 + (eval f [(eval a ρ).1]).2 + 1) := by
  simp [eval]
@[simp] theorem eval_letE (a body : Prog) (ρ : List V) :
    eval (.letE a body) ρ = ((eval body ((eval a ρ).1 :: ρ)).1, (eval a ρ).2 + (eval body ((eval a ρ).1 :: ρ)).2 + 1) := by
  simp [eval]
theorem eval_clock (f b a : Prog) (ρ : List V) :
    eval (.clock f b a) ρ =
      if (eval f [(eval a ρ).1]).2 ≤ (eval b ρ).1.elems.length then
        ((eval f [(eval a ρ).1]).1, (eval a ρ).2 + (eval b ρ).2 + (eval f [(eval a ρ).1]).2 + 1)
      else (.nil, (eval a ρ).2 + (eval b ρ).2 + (eval b ρ).1.elems.length + 1) := by
  simp only [eval]
/-- A clocked run within its budget gives f's value. -/
theorem eval_clock_le (f b a : Prog) (ρ : List V)
    (h : (eval f [(eval a ρ).1]).2 ≤ (eval b ρ).1.elems.length) :
    eval (.clock f b a) ρ =
      ((eval f [(eval a ρ).1]).1, (eval a ρ).2 + (eval b ρ).2 + (eval f [(eval a ρ).1]).2 + 1) := by
  rw [eval_clock, if_pos h]
/-- A clocked run gives either f's value or the empty tree, and never costs more than the
budget plus the costs of a and b. -/
theorem eval_clock_val (f b a : Prog) (ρ : List V) :
    ((eval (.clock f b a) ρ).1 = (eval f [(eval a ρ).1]).1 ∧
        (eval f [(eval a ρ).1]).2 ≤ (eval b ρ).1.elems.length) ∨
      (eval (.clock f b a) ρ).1 = .nil := by
  rw [eval_clock]; split
  · exact Or.inl ⟨rfl, by assumption⟩
  · exact Or.inr rfl
theorem eval_clock_cost (f b a : Prog) (ρ : List V) :
    (eval (.clock f b a) ρ).2 ≤ (eval a ρ).2 + (eval b ρ).2 + (eval b ρ).1.elems.length + 1 := by
  rw [eval_clock]; split
  · simp only; omega
  · exact Nat.le_refl _
theorem eval_fold (l i body : Prog) (ρ : List V) :
    eval (.fold l i body) ρ =
      ((foldRun (fun x acc => eval body (x :: acc :: ρ)) (eval l ρ).1.elems (eval i ρ).1).1,
       (eval l ρ).2 + (eval i ρ).2 +
         (foldRun (fun x acc => eval body (x :: acc :: ρ)) (eval l ρ).1.elems (eval i ρ).1).2 + 1) := by
  simp [eval]

/-- A loop whose body computes `f` on encoded data, at cost at most B per step. -/
theorem foldRun_spec {α β : Type} (F : V → V → V × Nat) (E : α → V) (A : β → V)
    (f : β → α → β) (P : Nat → β → Prop) (B N : Nat)
    (hF : ∀ i a x, i < N → P i a →
      (F (E x) (A a)).1 = A (f a x) ∧ (F (E x) (A a)).2 ≤ B ∧ P (i + 1) (f a x)) :
    ∀ (xs : List α) (i : Nat) (a : β), i + xs.length ≤ N → P i a →
      (foldRun F (xs.map E) (A a)).1 = A (xs.foldl f a) ∧
      (foldRun F (xs.map E) (A a)).2 ≤ xs.length * (B + 1)
  | [], _, _, _, _ => by simp [foldRun]
  | x :: xs, i, a, hN, hP => by
    simp only [List.length_cons] at hN
    obtain ⟨h1, h2, h3⟩ := hF i a x (by omega) hP
    have ih := foldRun_spec F E A f P B N hF xs (i + 1) (f a x) (by omega) h3
    simp only [List.map_cons, foldRun, h1, List.foldl_cons]
    refine ⟨ih.1, ?_⟩
    have := ih.2
    rw [List.length_cons, Nat.succ_mul]
    omega

/-! ### Small programs -/

namespace Prog

def tt : Prog := .cons .nil .nil
def notP (p : Prog) : Prog := .ite p .nil tt
def andP (p q : Prog) : Prog := .ite p q .nil
def orP (p q : Prog) : Prog := .ite p tt q
def eqBitP (p q : Prog) : Prog := .ite p q (notP q)

/-- `revApp p q`: the reverse of the list p, followed by q. -/
def revApp (p q : Prog) : Prog := .fold p q (.cons (.var 0) (.var 1))

/-- `app p q`: the list p followed by the list q. -/
def app (p q : Prog) : Prog := revApp (revApp p .nil) q

end Prog

theorem foldRun_revApp (ρ : List V) : ∀ (a b : List Bool),
    foldRun (fun x acc => eval (.cons (.var 0) (.var 1)) (x :: acc :: ρ)) (a.map V.bit) (V.str b) =
      (V.str (a.reverse ++ b), 4 * a.length)
  | [], b => by simp [foldRun]
  | x :: a, b => by
    simp only [List.map_cons, foldRun]
    have h1 : eval (.cons (.var 0) (.var 1)) (V.bit x :: V.str b :: ρ) = (V.str (x :: b), 3) := by
      simp
    rw [h1, foldRun_revApp ρ a (x :: b)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    congr 1
    omega

theorem eval_revApp (p q : Prog) (ρ : List V) {a b : List Bool}
    (hp : (eval p ρ).1 = V.str a) (hq : (eval q ρ).1 = V.str b) :
    eval (Prog.revApp p q) ρ =
      (V.str (a.reverse ++ b), (eval p ρ).2 + (eval q ρ).2 + 4 * a.length + 1) := by
  rw [Prog.revApp, eval_fold, hp, hq, V.elems_str, foldRun_revApp]

theorem eval_app (p q : Prog) (ρ : List V) {a b : List Bool}
    (hp : (eval p ρ).1 = V.str a) (hq : (eval q ρ).1 = V.str b) :
    eval (Prog.app p q) ρ =
      (V.str (a ++ b), (eval p ρ).2 + (eval q ρ).2 + 8 * a.length + 3) := by
  have h1 := eval_revApp p .nil ρ (b := []) hp (by simp)
  simp only [List.append_nil] at h1
  have h2 := eval_revApp (Prog.revApp p .nil) q ρ (a := a.reverse) (b := b) (by rw [h1]) hq
  rw [Prog.app, h2, h1]
  simp only [List.reverse_reverse, List.length_reverse, eval_nil]
  congr 1
  omega

/-! ### P and NP (Definition 2.5) -/

/-- The program `p` decides the language `L` within |u|ᵃ + a steps on every input u. -/
def DecidesWithin (p : Prog) (L : List Bool → Prop) (a : Nat) : Prop :=
  ∀ u, ((eval p [V.str u]).1.isCons = true ↔ L u) ∧ (eval p [V.str u]).2 ≤ u.length ^ a + a

/-- A language is in P when some program decides it within |u|ᵃ + a steps, for some a. -/
def InP (L : List Bool → Prop) : Prop := ∃ p a, DecidesWithin p L a

/-- A language of pairs of strings is in P. The pair (u, w) is given to the program
as the datum `cons u w`, the pairing of this model. -/
def InP₂ (R : List Bool → List Bool → Prop) : Prop :=
  ∃ p a, ∀ u w, ((eval p [V.cons (V.str u) (V.str w)]).1.isCons = true ↔ R u w) ∧
    (eval p [V.cons (V.str u) (V.str w)]).2 ≤ (u.length + w.length) ^ a + a

/-- A language is in NP when, for some a and some language R of pairs in P, u is in
it exactly when R contains (u, w) for some w of length at most |u|ᵃ + a. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ a R, InP₂ R ∧ ∀ u, L u ↔ ∃ w, w.length ≤ u.length ^ a + a ∧ R u w

/-! ### Producers (Definition 2.5) -/

section producers
variable {S : Type} [DecidableEq S]

/-- The producer (p, k) reaches the outcome of the site context x under the
presentation < when its run on ⟨x, <⟩ halts within nᵏ + k steps with output
w(y*(x, <)). Here n is the number of variables of ⟨x, <⟩, the size of x. -/
def Reaches (p : Prog) (k : Nat) (x : SiteContext S) (o : Presentation x) : Prop :=
  (eval p [V.str (encode (presented x o))]).1 = V.str (o.ord.map (outcome x o)) ∧
  (eval p [V.str (encode (presented x o))]).2 ≤ (presented x o).n ^ k + k

/-- The producer (p, k) reaches the outcome of the formula φ. -/
def ReachesF (p : Prog) (k : Nat) (φ : Formula) : Prop :=
  (eval p [V.str (encode φ)]).1 = V.str (ystar φ) ∧ (eval p [V.str (encode φ)]).2 ≤ φ.n ^ k + k

/-- A producer that reaches the outcome of a presented form reaches the outcome of
the site context (Lemma 2.9 (b)). -/
theorem reaches_of_reachesF (p : Prog) (k : Nat) (x : SiteContext S) (o : Presentation x)
    (h : ReachesF p k (presented x o)) : Reaches p k x o := by
  refine ⟨?_, h.2⟩
  rw [outcome_word_eq]
  exact h.1

end producers

end PvsNP
