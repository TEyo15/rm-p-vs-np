/-
  P ≠ NP and NP ≠ coNP in Relational Mathematics, Lean file 10 of 10: the negative part
  of Axiom 7 at polynomial cost on site contexts (Ax₇⁻, Section 6.3), and Theorem 6.3,
  (1) ⟺ (2): Ax₇⁻ holds exactly when 3-UNSAT is not in NP.

  Site specifications (Definition 2.1) are site contexts without the requirement of a
  sound configuration; a specification is realizable when it has one. 3-UNSAT is the set
  of encodings of unsatisfiable formulas, with the same encoding as 3-SAT. A checker
  (Definition 6.2) is a program e and an exponent k; it accepts (u, π) when e, run on
  the pair with a clock of mᵏ + k steps (m = |u| + |π|), halts within the clock and
  accepts. Nothing is assumed about e's running time on other inputs.

  The direction (1) ⟹ (2) is constructive. From the data of 3-UNSAT ∈ NP (a language R
  of pairs in P and a length bound |π| ≤ |u|ᵃ + a), it builds an explicit checker that
  accepts (u, π) only when |π| ≤ |u|ᵃ + a and R contains (u, π). The length test is
  needed for soundness: R may contain (u, π) for a satisfiable u when π is longer than
  the bound. The direction (2) ⟹ (1) builds an NP verifier for 3-UNSAT from a sound
  checker: it reads u, checks that u encodes a formula, rewrites that formula as a
  specification's presented form (clauses listed without repeats, satisfiable exactly
  when the formula is), and runs the checker on it under the clock instruction. It uses
  unboundedly many sites (S1) and, like Theorem 4.3 in Lean file 9, one step of excluded
  middle, taken as a hypothesis. The equivalence (2) ⟺ (3) uses the Cook–Levin
  theorem, cited and not formalized.
-/
import PvsNP.RouteB

namespace PvsNP

-- Choice-free simp set (see Basic.lean).
attribute [-simp] Nat.add_eq_zero Nat.right_eq_add

/-! ### Site specifications and realizability (Definition 2.1, Section 6.1) -/

/-- Definition 2.1. A site specification: a finite set of sites and a set of clauses on
them, each of at most three literals. It need not have a sound configuration. -/
structure SiteSpec (S : Type) where
  sites : List S
  clauses : List (Clause S)
  sites_nodup : sites.Nodup
  clauses_nodup : clauses.Nodup
  clause_small : ∀ cl ∈ clauses, cl.length ≤ 3
  on_sites : ∀ cl ∈ clauses, ∀ l ∈ cl, l.1 ∈ sites

/-- A specification is realizable when it has a sound configuration (Definition 2.1). -/
def SiteSpec.Realizable {S : Type} (x : SiteSpec S) : Prop :=
  ∃ c : S → Bool, ∀ cl ∈ x.clauses, SatClause c cl

/-- A presentation of a specification: a linear order of its sites (Definition 2.3). -/
structure SpecPresentation {S : Type} (x : SiteSpec S) where
  ord : List S
  nodup : ord.Nodup
  mem_iff : ∀ s, s ∈ ord ↔ s ∈ x.sites

section spec
variable {S : Type} [DecidableEq S]

/-- The presented form ⟨x, <⟩ of a specification (Definition 2.4). -/
def presentedSpec (x : SiteSpec S) (o : SpecPresentation x) : Formula :=
  ⟨o.ord.length, x.clauses.map (List.map (renameLit o.ord))⟩

theorem satLit_rename_ord (ord : List S) (c : S → Bool) (l : Lit S) (hl : l.1 ∈ ord) :
    SatLit (ord.map c) (renameLit ord l) ↔ c l.1 = l.2 := by
  simp [SatLit, renameLit, List.getElem?_map, getElem?_pos hl]

/-- Lemma 2.9 (a) for specifications: x is realizable exactly when ⟨x, <⟩ is
satisfiable. This does not use realizability. -/
theorem realizable_iff (x : SiteSpec S) (o : SpecPresentation x) :
    x.Realizable ↔ Satisfiable (presentedSpec x o) := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨o.ord.map c, by simp [presentedSpec], fun cl hcl => ?_⟩
    obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
    obtain ⟨l, hl, hsat⟩ := h cl0 h0
    exact ⟨renameLit o.ord l, List.mem_map.mpr ⟨l, hl, rfl⟩,
      (satLit_rename_ord o.ord c l ((o.mem_iff _).mpr (x.on_sites cl0 h0 l hl))).mpr hsat⟩
  · rintro ⟨w, hw⟩
    have hc : o.ord.map (fun s => (w[pos s o.ord]?).getD false) = w :=
      map_pos_eq o.nodup (by rw [hw.1]; rfl)
    refine ⟨fun s => (w[pos s o.ord]?).getD false, fun cl hcl => ?_⟩
    obtain ⟨l', hl', hsat⟩ := hw.2 (cl.map (renameLit o.ord)) (List.mem_map.mpr ⟨cl, hcl, rfl⟩)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    rw [← hc] at hsat
    exact ⟨l, hl, (satLit_rename_ord o.ord _ l ((o.mem_iff _).mpr (x.on_sites cl hcl l hl))).mp hsat⟩

theorem presentedSpec_wf (x : SiteSpec S) (o : SpecPresentation x) : (presentedSpec x o).WF := by
  intro cl hcl
  obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
  refine ⟨by simp [x.clause_small cl0 h0], fun l hl => ?_⟩
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
  have := pos_lt ((o.mem_iff _).mpr (x.on_sites cl0 h0 l0 hl0))
  simp only [renameLit, presentedSpec]
  exact ⟨by omega, by omega⟩

theorem presentedSpec_nodup (x : SiteSpec S) (o : SpecPresentation x) :
    (presentedSpec x o).cls.Nodup := by
  apply nodup_map_of_inj_on _ x.clauses_nodup
  intro cl hcl cl' hcl' h
  apply map_inj_of_inj_on _ h
  intro l hl l' hl' hll
  simp only [renameLit, Prod.mk.injEq] at hll
  exact Prod.ext (pos_inj ((o.mem_iff _).mpr (x.on_sites cl hcl l hl))
    ((o.mem_iff _).mpr (x.on_sites cl' hcl' l' hl')) (by omega)) hll.2

/-- Lemma 2.9 (c) for specifications, using (S1): every formula, with its clauses listed
without repeats, is ⟨x, <⟩ for some site specification x and presentation <. -/
theorem presentedSpec_surj (hinf : ∀ l : List S, ∃ s, s ∉ l) (φ : Formula) (hwf : φ.WF)
    (hnd : φ.cls.Nodup) :
    ∃ (x : SiteSpec S) (o : SpecPresentation x), presentedSpec x o = φ := by
  obtain ⟨t, ht, htn⟩ := exists_distinct hinf φ.n
  obtain ⟨s0, _⟩ := hinf []
  let r : Lit Nat → Lit S := fun l => (t.getD (l.1 - 1) s0, l.2)
  have hget : ∀ i, 1 ≤ i → i ≤ φ.n → t[i - 1]? = some (t.getD (i - 1) s0) := by
    intro i h1 h2
    have : i - 1 < t.length := by omega
    simp [List.getElem?_eq_getElem this, List.getD_eq_getElem?_getD]
  have hmem : ∀ i, 1 ≤ i → i ≤ φ.n → t.getD (i - 1) s0 ∈ t := fun i h1 h2 =>
    List.mem_of_getElem? (hget i h1 h2)
  have hpos : ∀ i, 1 ≤ i → i ≤ φ.n → pos (t.getD (i - 1) s0) t = i - 1 := fun i h1 h2 =>
    pos_of_getElem? htn (hget i h1 h2)
  let x : SiteSpec S := {
    sites := t
    clauses := φ.cls.map (List.map r)
    sites_nodup := htn
    clauses_nodup := by
      apply nodup_map_of_inj_on _ hnd
      intro cl hcl cl' hcl' h
      apply map_inj_of_inj_on _ h
      intro l hl l' hl' hll
      simp only [r, Prod.mk.injEq] at hll
      have a1 := (hwf cl hcl).2 l hl
      have a2 := (hwf cl' hcl').2 l' hl'
      have := congrArg (fun s => pos s t) hll.1
      simp only [hpos _ a1.1 a1.2, hpos _ a2.1 a2.2] at this
      exact Prod.ext (by omega) hll.2
    clause_small := by
      intro cl hcl
      obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
      simp [(hwf cl0 h0).1]
    on_sites := by
      intro cl hcl l hl
      obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
      have a := (hwf cl0 h0).2 l0 hl0
      exact hmem _ a.1 a.2 }
  let o : SpecPresentation x := ⟨t, htn, fun _ => Iff.rfl⟩
  refine ⟨x, o, ?_⟩
  cases φ with
  | mk n cls =>
    simp only [presentedSpec, Formula.mk.injEq]
    refine ⟨ht, ?_⟩
    show (cls.map (List.map r)).map (List.map (renameLit t)) = cls
    rw [List.map_map]
    conv => rhs; rw [← List.map_id cls]
    apply List.map_congr_left
    intro cl hcl
    simp only [Function.comp, List.map_map]
    conv => rhs; rw [← List.map_id cl]
    apply List.map_congr_left
    intro l hl
    have a := (hwf cl hcl).2 l hl
    simp only [Function.comp, renameLit, r, id]
    rw [hpos _ a.1 a.2]
    exact Prod.ext (by simp; omega) rfl

end spec

/-! ### 3-UNSAT, checkers and refutations (Definition 6.2) -/

/-- 3-UNSAT: the encodings of unsatisfiable formulas (the encoding of Definition 2.4, as
for 3-SAT). -/
def ThreeUNSAT (u : List Bool) : Prop :=
  ∃ φ : Formula, φ.WF ∧ ¬ Satisfiable φ ∧ encode φ = u

/-- Definition 6.2: the program `p`, run on the pair (u, π) (given as the datum
`cons u π`) with a clock of mᵏ + k steps, m = |u| + |π|, halts within the clock and
accepts. -/
def AcceptsWithin (p : Prog) (k : Nat) (u π : List Bool) : Prop :=
  (eval p [V.cons (V.str u) (V.str π)]).2 ≤ (u.length + π.length) ^ k + k ∧
    (eval p [V.cons (V.str u) (V.str π)]).1.isCons = true

/-- Definition 6.2: (p, k) is a sound checker when, run with its clock, it accepts some π
for u only if u encodes an unsatisfiable formula. -/
def SoundChecker (p : Prog) (k : Nat) : Prop :=
  ∀ u π, AcceptsWithin p k u π → ThreeUNSAT u

/-- The program `p` accepts the pair (u, π), with no clock. -/
def Accepts (p : Prog) (u π : List Bool) : Prop :=
  (eval p [V.cons (V.str u) (V.str π)]).1.isCons = true

/-- The program `p` runs within mᵏ + k steps on every pair (u, π), where m = |u| + |π|. -/
def RunsWithin (p : Prog) (k : Nat) : Prop :=
  ∀ u π : List Bool, (eval p [V.cons (V.str u) (V.str π)]).2 ≤ (u.length + π.length) ^ k + k

/-- A program that runs within its clock everywhere accepts with the clock exactly when
it accepts without it. -/
theorem acceptsWithin_of_runsWithin {p : Prog} {k : Nat} (h : RunsWithin p k) (u π : List Bool) :
    AcceptsWithin p k u π ↔ Accepts p u π :=
  ⟨fun h' => h'.2, fun h' => ⟨h u π, h'⟩⟩

section refutations
variable {S : Type} [DecidableEq S]

/-- Definition 6.2: π is a refutation of x under < for the checker (p, k): it has length
at most nᵏ + k, n the size of x, and (p, k) accepts it for ⟨x, <⟩. -/
def Refutes (p : Prog) (k : Nat) (x : SiteSpec S) (o : SpecPresentation x) (π : List Bool) :
    Prop :=
  π.length ≤ (presentedSpec x o).n ^ k + k ∧ AcceptsWithin p k (encode (presentedSpec x o)) π

/-- Axiom 7 at polynomial cost on site contexts, negative part (Ax₇⁻, Section 6.3): for
every sound checker (p, k), some unrealizable site specification x and presentation <
of it have no refutation that (p, k) accepts. -/
def Ax7Minus (S : Type) [DecidableEq S] : Prop :=
  ∀ (p : Prog) (k : Nat), SoundChecker p k →
    ∃ (x : SiteSpec S) (o : SpecPresentation x), ¬ x.Realizable ∧ ∀ π, ¬ Refutes p k x o π

end refutations

/-! ### The length test: a program that checks |π| ≤ |u|ᵃ + a -/

namespace NegPart

open Prog RouteB

theorem ones_append (a b : Nat) : ones a ++ ones b = ones (a + b) := by
  induction a with
  | zero => simp
  | succ a ih => rw [ones_succ', List.cons_append, ih, Nat.add_right_comm a 1 b, ones_succ']

theorem drop_tail_eq : ∀ (s : List Bool) (n : Nat), s.tail.drop n = s.drop (n + 1)
  | [], n => by simp
  | _ :: _, _ => rfl

theorem foldl_tail : ∀ (xs : List Bool) (s : List Bool),
    xs.foldl (fun s _ => s.tail) s = s.drop xs.length
  | [], s => by rw [List.foldl_nil, List.length_nil, List.drop_zero]
  | _ :: xs, s => by
    show xs.foldl (fun s _ => s.tail) s.tail = s.drop (xs.length + 1)
    rw [foldl_tail xs s.tail, drop_tail_eq]

/-- A loop, as an `Ev` statement. -/
theorem ev_fold_of {l i body : Prog} {ρ : List V} {vl vi v : V} {cl ci c : Nat}
    (hl : Ev l ρ vl cl) (hi : Ev i ρ vi ci)
    (hr : (foldRun (fun x acc => eval body (x :: acc :: ρ)) vl.elems vi).1 = v)
    (hc : (foldRun (fun x acc => eval body (x :: acc :: ρ)) vl.elems vi).2 ≤ c) :
    Ev (.fold l i body) ρ v (cl + ci + c + 1) := by
  have h1 := hl.2; have h2 := hi.2
  refine ⟨?_, ?_⟩
  · rw [eval_fold, hl.1, hi.1]; exact hr
  · rw [eval_fold, hl.1, hi.1]
    show (eval l ρ).2 + (eval i ρ).2 + _ + 1 ≤ _
    omega

/-- `powP j` computes the string 1^(|u|ʲ) from u. -/
def powP : Nat → Prog
  | 0 => .cons Prog.tt .nil
  | j + 1 => .fold (.var 0) .nil (app (.call (powP j) (.var 2)) (.var 1))

/-- The cost of `powP j` on an input of length U. -/
def powCost (U : Nat) : Nat → Nat
  | 0 => 5
  | j + 1 => U * (powCost U j + 8 * U ^ j + 6 + 1) + 3

/-- The constant of the polynomial bound on `powCost`. -/
def powConst : Nat → Nat
  | 0 => 5
  | j + 1 => 1 * (powConst j + 8 + 7) + 3

theorem ev_powP (u : List Bool) : ∀ j,
    Ev (powP j) [V.str u] (V.str (ones (u.length ^ j))) (powCost u.length j)
  | 0 => by
    have h := ev_cons (ev_tt [V.str u]) (ev_nil [V.str u])
    rw [Nat.pow_zero]
    exact h
  | j + 1 => by
    have ih := ev_powP u j
    have hbody : ∀ (a : Nat) (x : V),
        Ev (app (.call (powP j) (.var 2)) (.var 1))
          (x :: V.str (ones (a * u.length ^ j)) :: [V.str u])
          (V.str (ones ((a + 1) * u.length ^ j))) (powCost u.length j + 8 * u.length ^ j + 6) := by
      intro a x
      have h2 : Ev (.var 2) (x :: V.str (ones (a * u.length ^ j)) :: [V.str u]) (V.str u) 1 :=
        ev_var 2 _
      have h1 : Ev (.var 1) (x :: V.str (ones (a * u.length ^ j)) :: [V.str u])
          (V.str (ones (a * u.length ^ j))) 1 := ev_var 1 _
      have happ := ev_app (ev_call h2 ih) h1
      rw [ones_append, ones_length] at happ
      have heq : u.length ^ j + a * u.length ^ j = (a + 1) * u.length ^ j := by
        rw [Nat.succ_mul, Nat.add_comm]
      rw [heq] at happ
      exact happ.mono (by omega)
    have hfr := foldRun_spec
      (fun x acc => eval (app (.call (powP j) (.var 2)) (.var 1)) (x :: acc :: [V.str u])) V.bit
      (fun a => V.str (ones (a * u.length ^ j))) (fun a _ => a + 1) (fun _ _ => True)
      (powCost u.length j + 8 * u.length ^ j + 6) u.length
      (fun _ a x _ _ => ⟨(hbody a (V.bit x)).1, (hbody a (V.bit x)).2, trivial⟩) u 0 0
      (by omega) trivial
    rw [foldl_count] at hfr
    have h0 : (fun a => V.str (ones (a * u.length ^ j))) 0 = V.nil := by
      show V.str (ones (0 * u.length ^ j)) = V.nil
      rw [Nat.zero_mul]
      rfl
    rw [h0] at hfr
    have hv : Ev (.var 0) [V.str u] (V.str u) 1 := ev_var 0 _
    have hf := ev_fold_of (body := app (.call (powP j) (.var 2)) (.var 1))
      (v := V.str (ones ((0 + u.length) * u.length ^ j)))
      (c := u.length * (powCost u.length j + 8 * u.length ^ j + 6 + 1)) hv (ev_nil [V.str u])
      (by rw [V.elems_str]; exact hfr.1) (by rw [V.elems_str]; exact hfr.2)
    have hpow : (0 + u.length) * u.length ^ j = u.length ^ (j + 1) := by
      rw [Nat.zero_add, Nat.pow_succ, Nat.mul_comm]
    show Ev (.fold (.var 0) .nil (app (.call (powP j) (.var 2)) (.var 1))) [V.str u]
      (V.str (ones (u.length ^ (j + 1)))) (powCost u.length (j + 1))
    rw [← hpow]
    refine hf.mono ?_
    show 1 + 1 + u.length * (powCost u.length j + 8 * u.length ^ j + 6 + 1) + 1 ≤
      u.length * (powCost u.length j + 8 * u.length ^ j + 6 + 1) + 3
    omega

theorem powCost_le (U : Nat) : ∀ j, powCost U j ≤ powConst j * (U + 1) ^ j
  | 0 => by
    show 5 ≤ 5 * (U + 1) ^ 0
    rw [Nat.pow_zero]
    omega
  | j + 1 => by
    have hN : 1 ≤ U + 1 := by omega
    have ih := powCost_le U j
    have h8 : 8 * U ^ j ≤ 8 * (U + 1) ^ j :=
      Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) j)
    have h7 : 7 ≤ 7 * (U + 1) ^ j := pb_const hN 7 j
    have hs : powCost U j + 8 * U ^ j + 6 + 1 ≤ (powConst j + 8 + 7) * (U + 1) ^ j := by
      have := pb_add (pb_add ih h8) h7
      omega
    have hm := pb_mul (pb_N U) hs
    have h3 := pb_const hN 3 (1 + j)
    have ht := pb_add hm h3
    rw [Nat.add_comm 1 j] at ht
    exact ht

/-- The bound |u|ᵃ + a, as the string 1^(|u|ᵃ + a), from the pair (u, π). -/
def boundP (a : Nat) : Prog := app (.call (powP a) (.hd (.var 0))) (strP (ones a))

/-- π with its first |u|ᵃ + a symbols dropped: empty exactly when |π| ≤ |u|ᵃ + a. -/
def dropP (a : Nat) : Prog := .fold (boundP a) (.tl (.var 0)) (.tl (.var 1))

/-- The checker built from the program q: reject when |π| > |u|ᵃ + a, otherwise run q. -/
def checkP (a : Nat) (q : Prog) : Prog := .ite (dropP a) .nil q

/-- The cost of `dropP a` on (u, π). -/
def dropCost (a U : Nat) : Nat :=
  powCost U a + 8 * U ^ a + 4 * a + 7 + 2 + (U ^ a + a) * (2 + 1) + 1

theorem ev_boundP (a : Nat) (u π : List Bool) :
    Ev (boundP a) [V.cons (V.str u) (V.str π)] (V.str (ones (u.length ^ a + a)))
      (powCost u.length a + 8 * u.length ^ a + 4 * a + 7) := by
  have h0 : Ev (.hd (.var 0)) [V.cons (V.str u) (V.str π)] (V.str u) 2 := ev_hd (ev_var 0 _)
  have happ := ev_app (ev_call h0 (ev_powP u a)) (ev_strP [V.cons (V.str u) (V.str π)] (ones a))
  rw [ones_append, ones_length, ones_length] at happ
  exact happ.mono (by omega)

theorem ev_dropP (a : Nat) (u π : List Bool) :
    Ev (dropP a) [V.cons (V.str u) (V.str π)] (V.str (π.drop (u.length ^ a + a)))
      (dropCost a u.length) := by
  have hB := ev_boundP a u π
  have hπ : Ev (.tl (.var 0)) [V.cons (V.str u) (V.str π)] (V.str π) 2 := ev_tl (ev_var 0 _)
  have hfr := foldRun_spec
    (fun x acc => eval (.tl (.var 1)) (x :: acc :: [V.cons (V.str u) (V.str π)])) V.bit
    (fun s => V.str s) (fun s _ => s.tail) (fun _ _ => True) 2 (u.length ^ a + a)
    (fun _ s _ _ _ => ⟨str_tl s, Nat.le_refl _, trivial⟩) (ones (u.length ^ a + a)) 0 π
    (by rw [ones_length]; omega) trivial
  rw [foldl_tail, ones_length] at hfr
  exact ev_fold_of hB hπ (by rw [V.elems_str]; exact hfr.1) (by rw [V.elems_str]; exact hfr.2)

theorem checkP_eval (a : Nat) (q : Prog) (u π : List Bool) :
    (π.length ≤ u.length ^ a + a →
      (eval (checkP a q) [V.cons (V.str u) (V.str π)]).1 =
        (eval q [V.cons (V.str u) (V.str π)]).1) ∧
    (u.length ^ a + a < π.length → (eval (checkP a q) [V.cons (V.str u) (V.str π)]).1 = V.nil) ∧
    (eval (checkP a q) [V.cons (V.str u) (V.str π)]).2 ≤
      dropCost a u.length + (eval q [V.cons (V.str u) (V.str π)]).2 + 2 := by
  have hD := ev_dropP a u π
  have hq : Ev q [V.cons (V.str u) (V.str π)] (eval q [V.cons (V.str u) (V.str π)]).1
      (eval q [V.cons (V.str u) (V.str π)]).2 := ⟨rfl, Nat.le_refl _⟩
  rcases Nat.lt_or_ge (u.length ^ a + a) π.length with h | h
  · obtain ⟨b, t, hbt⟩ : ∃ b t, π.drop (u.length ^ a + a) = b :: t := by
      cases hd : π.drop (u.length ^ a + a) with
      | nil => exact absurd (List.drop_eq_nil_iff.mp hd) (by omega)
      | cons b t => exact ⟨b, t, rfl⟩
    have hv : (V.str (π.drop (u.length ^ a + a))).isCons = true := by rw [hbt]; rfl
    have he := ev_ite_t (e := q) hD hv (ev_nil [V.cons (V.str u) (V.str π)])
    exact ⟨fun h' => absurd h' (by omega), fun _ => he.1, by have := he.2; exact Nat.le_trans this (by omega)⟩
  · have hnil : π.drop (u.length ^ a + a) = [] := List.drop_eq_nil_iff.mpr h
    have hv : (V.str (π.drop (u.length ^ a + a))).isCons = false := by rw [hnil]; rfl
    have he := ev_ite_e (t := .nil) hD hv hq
    exact ⟨fun _ => he.1, fun h' => absurd h' (by omega), Nat.le_trans he.2 (by omega)⟩

theorem checkP_accepts (a : Nat) (q : Prog) (u π : List Bool) :
    Accepts (checkP a q) u π ↔
      π.length ≤ u.length ^ a + a ∧ (eval q [V.cons (V.str u) (V.str π)]).1.isCons = true := by
  rcases Nat.lt_or_ge (u.length ^ a + a) π.length with h | h
  · rw [Accepts, (checkP_eval a q u π).2.1 h]
    constructor
    · intro h'
      rw [V.isCons_nil] at h'
      exact absurd h' Bool.false_ne_true
    · rintro ⟨h1, _⟩
      omega
  · rw [Accepts, (checkP_eval a q u π).1 h]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩

/-- The exponent of the running time of `checkP a q`, when q runs within mᵇ + b. -/
def checkExp (a b : Nat) : Nat :=
  (powConst a + 7 * a + b + 30) * 2 ^ (a + b) + 2 * (a + b)

theorem checkP_runs (a b : Nat) (q : Prog)
    (hq : ∀ u π : List Bool,
      (eval q [V.cons (V.str u) (V.str π)]).2 ≤ (u.length + π.length) ^ b + b) :
    RunsWithin (checkP a q) (checkExp a b) := by
  intro u π
  apply poly_final (powConst a + 7 * a + b + 30) (a + b) (u.length + π.length)
  have hc := (checkP_eval a q u π).2.2
  have hqc := hq u π
  obtain ⟨m, hm⟩ : ∃ m, m = u.length + π.length := ⟨_, rfl⟩
  rw [← hm] at hqc ⊢
  have hN : 1 ≤ m + 1 := by omega
  have hU : u.length + 1 ≤ m + 1 := by omega
  have hX1 : 1 ≤ (m + 1) ^ (a + b) := one_le_pow hN _
  have hpw : powCost u.length a ≤ powConst a * (m + 1) ^ (a + b) :=
    Nat.le_trans (powCost_le u.length a)
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU a))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by omega))))
  have hY : u.length ^ a ≤ (m + 1) ^ (a + b) :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega : u.length ≤ m + 1) a)
      (Nat.pow_le_pow_right hN (by omega))
  have hZ : m ^ b ≤ (m + 1) ^ (a + b) :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega : m ≤ m + 1) b)
      (Nat.pow_le_pow_right hN (by omega))
  have h7a : 7 * a ≤ 7 * a * (m + 1) ^ (a + b) := pb_const hN (7 * a) (a + b)
  have hb : b ≤ b * (m + 1) ^ (a + b) := pb_const hN b (a + b)
  have hC : (powConst a + 7 * a + b + 30) * (m + 1) ^ (a + b) =
      powConst a * (m + 1) ^ (a + b) + 7 * a * (m + 1) ^ (a + b) + b * (m + 1) ^ (a + b) +
        30 * (m + 1) ^ (a + b) := by
    simp only [Nat.add_mul]
  rw [hC]
  simp only [dropCost] at hc
  omega

end NegPart

open NegPart

theorem pow_add_mono (m k k' : Nat) (h : k ≤ k') : m ^ k + k ≤ m ^ k' + k' := by
  rcases Nat.lt_or_ge 0 m with hm | hm
  · have := Nat.pow_le_pow_right hm h
    omega
  · have hm0 : m = 0 := by omega
    subst hm0
    rcases Nat.lt_or_ge k k' with hk | hk
    · have h0 : 0 ^ k ≤ 1 := by
        cases k with
        | zero => simp
        | succ j => simp [Nat.pow_succ]
      exact Nat.le_trans (Nat.add_le_add_right h0 k)
        (Nat.le_trans (by omega : 1 + k ≤ k') (Nat.le_add_left k' _))
    · have : k = k' := by omega
      subst this
      exact Nat.le_refl _

theorem runsWithin_mono {p : Prog} {k k' : Nat} (h : RunsWithin p k) (hk : k ≤ k') :
    RunsWithin p k' :=
  fun u π => Nat.le_trans (h u π) (pow_add_mono _ k k' hk)

theorem n_le_encode (φ : Formula) : φ.n ≤ (encode φ).length := by
  have := encode_length φ
  omega

/-! ### The converse: an NP verifier for 3-UNSAT built from a sound checker -/

namespace UnsatVerifier

open Prog RouteB

/-! #### Checking that the input encodes a formula -/

/-- The reader's state is that of a finished, well formed formula. -/
def validB (g : Ghost) : Bool :=
  ((match g.ph with | .LS => true | _ => false) && g.cur.isEmpty) &&
    g.done.all (fun cl => Nat.ble cl.length 3 && cl.all (fun l => Nat.ble l.1 g.n))

theorem validB_iff (u : List Bool) :
    validB (u.foldl gstep g0) = true ↔ ∃ φ : Formula, φ.WF ∧ encode φ = u := by
  constructor
  · intro h
    have hr := render_run u g0
    rw [render_g0, List.nil_append] at hr
    have hpos := (ginv_run u g0 ginv_g0).1
    generalize u.foldl gstep g0 = g at h hr hpos
    obtain ⟨ph, n, done, cur, idx⟩ := g
    cases ph with
    | LS =>
      simp only [validB, Bool.true_and, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hc, hd⟩ := h
      have hc' : cur = [] := by
        cases cur with
        | nil => rfl
        | cons l t => exact Bool.noConfusion hc
      subst hc'
      refine ⟨⟨n, done⟩, fun cl hcl => ⟨Nat.le_of_ble_eq_true (hd cl hcl).1,
        fun l hl => ⟨hpos cl hcl l hl, Nat.le_of_ble_eq_true ((hd cl hcl).2 l hl)⟩⟩, ?_⟩
      rw [← hr]; simp [render, encode]
    | H => exact Bool.noConfusion h
    | IDX => exact Bool.noConfusion h
    | POL => exact Bool.noConfusion h
  · rintro ⟨φ, hwf, rfl⟩
    rw [run_encode φ (wf_pos hwf)]
    simp only [validB, List.isEmpty_nil, Bool.and_true, Bool.true_and, List.all_eq_true,
      Bool.and_eq_true]
    intro cl hcl
    exact ⟨Nat.ble_eq_true_of_le (hwf cl hcl).1,
      fun l hl => Nat.ble_eq_true_of_le ((hwf cl hcl).2 l hl).2⟩

/-! #### Small programs and their runs -/

theorem elems_num : ∀ k, (V.num k).elems = List.replicate k V.nil
  | 0 => rfl
  | k + 1 => by simp [V.elems, elems_num k, List.replicate_succ]

theorem num_tl (a : Nat) : (V.num a).tl = V.num (a - 1) := by cases a <;> rfl

theorem foldRun_tl (ρ : List V) : ∀ (b a : Nat),
    foldRun (fun x acc => eval (.tl (.var 1)) (x :: acc :: ρ)) (List.replicate b V.nil) (V.num a) =
      (V.num (a - b), 3 * b)
  | 0, a => by simp [foldRun]
  | b + 1, a => by
    have hstep : ∀ x acc, eval (.tl (.var 1)) (x :: acc :: ρ) = (acc.tl, 2) := fun x acc => by simp
    simp only [List.replicate_succ, foldRun]
    rw [hstep]
    dsimp only
    rw [num_tl, foldRun_tl ρ b (a - 1)]
    simp only [Nat.sub_sub, Prod.mk.injEq]
    exact ⟨by rw [Nat.add_comm 1 b], by omega⟩

/-- `leP a b` decides a ≤ b for numbers. -/
def leP (a b : Prog) : Prog := notP (.fold b a (.tl (.var 1)))

theorem ev_notP {p : Prog} {ρ : List V} {v : V} {c : Nat} (h : Ev p ρ v c) :
    Ev (notP p) ρ (V.bit (!v.isCons)) (c + 4) := by
  cases hv : v.isCons with
  | true => exact (ev_ite_t h hv (ev_nil ρ)).mono (by omega)
  | false => exact ev_ite_e h hv (ev_tt ρ)

theorem ev_andP {p q : Prog} {ρ : List V} {b₁ b₂ : Bool} {cp cq : Nat} (hp : Ev p ρ (V.bit b₁) cp)
    (hq : Ev q ρ (V.bit b₂) cq) : Ev (andP p q) ρ (V.bit (b₁ && b₂)) (cp + cq + 2) := by
  cases b₁ with
  | true => exact (ev_ite_t hp (V.isCons_bit true) hq).mono (by omega)
  | false => exact (ev_ite_e hp (V.isCons_bit false) (ev_nil ρ)).mono (by omega)

theorem ev_leP {pa pb : Prog} {ρ : List V} {a b ca cb : Nat} (ha : Ev pa ρ (V.num a) ca)
    (hb : Ev pb ρ (V.num b) cb) : Ev (leP pa pb) ρ (V.bit (Nat.ble a b)) (ca + cb + 3 * b + 5) := by
  have hf : Ev (.fold pb pa (.tl (.var 1))) ρ (V.num (a - b)) (cb + ca + 3 * b + 1) :=
    ev_fold_of hb ha (by rw [elems_num, foldRun_tl]) (by rw [elems_num, foldRun_tl]; exact Nat.le_refl _)
  have hn := ev_notP hf
  rw [V.isCons_num] at hn
  have e : (!!Nat.beq (a - b) 0) = Nat.ble a b := by
    rcases Nat.lt_or_ge b a with h | h
    · obtain ⟨d, hd⟩ : ∃ d, a - b = d + 1 := ⟨a - b - 1, by omega⟩
      rw [hd]
      cases hb' : Nat.ble a b with
      | true => exact absurd (Nat.le_of_ble_eq_true hb') (by omega)
      | false => rfl
    · rw [Nat.ble_eq_true_of_le h, Nat.sub_eq_zero_of_le h]; rfl
  rw [e] at hn
  exact hn.mono (by omega)

/-- A loop that computes the conjunction of a test over a list. -/
theorem foldRun_all {α : Type} (F : V → V → V × Nat) (E : α → V) (t : α → Bool) (Q : α → Prop)
    (B : Nat) (hF : ∀ x b, Q x → (F (E x) (V.bit b)).1 = V.bit (b && t x) ∧ (F (E x) (V.bit b)).2 ≤ B) :
    ∀ (xs : List α) (b : Bool), (∀ x ∈ xs, Q x) →
      (foldRun F (xs.map E) (V.bit b)).1 = V.bit (b && xs.all t) ∧
      (foldRun F (xs.map E) (V.bit b)).2 ≤ xs.length * (B + 1)
  | [], b, _ => by simp [foldRun]
  | x :: xs, b, hQ => by
    obtain ⟨h1, h2⟩ := hF x b (hQ x (List.mem_cons_self ..))
    have ih := foldRun_all F E t Q B hF xs (b && t x) (fun y hy => hQ y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, foldRun, h1, List.all_cons]
    refine ⟨by rw [ih.1, Bool.and_assoc], ?_⟩
    have := ih.2
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- A clause as the program holds it has more than three literals exactly when its third
tail is a pair. -/
theorem clV_tl3 : ∀ R : Clause Nat, (clV R).tl.tl.tl.isCons = !Nat.ble R.length 3
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ => rfl

theorem clV_isCons (R : Clause Nat) : (clV R).isCons = !R.isEmpty := by cases R <;> rfl

theorem elems_clV (R : Clause Nat) : (clV R).elems = R.map litV := elems_ofList _

/-! #### The validity check, as a program on the reader's state -/

-- In `litOK`: 0 the literal, 1 the flag, 2 the clause, 3 the outer flag, 4 the state.
def litOK : Prog := andP (.var 1) (leP (.hd (.var 0)) (.hd (.tl (.var 4))))
-- In `clOK`: 0 the clause, 1 the flag, 2 the state.
def clOK : Prog := andP (.var 1) (andP (notP (.tl (.tl (.tl (.var 0))))) (.fold (.var 0) tt litOK))
def phOK : Prog := andP (notP (.hd (.hd (.var 0)))) (.tl (.hd (.var 0)))
def curOK : Prog := notP (.hd (.tl (.tl (.tl (.var 0)))))
def doneOK : Prog := .fold (.hd (.tl (.tl (.var 0)))) tt clOK

/-- The validity check, on the reader's state. -/
def validP : Prog := andP phOK (andP curOK doneOK)

theorem ev_litOK (g : Ghost) (R : Clause Nat) (b' : Bool) (l : Lit Nat) (b : Bool) :
    Ev litOK [litV l, V.bit b, clV R, V.bit b', gV g] (V.bit (b && Nat.ble l.1 g.n))
      (3 * g.n + 14) := by
  let ρ := [litV l, V.bit b, clV R, V.bit b', gV g]
  have h1 : Ev (.var 1) ρ (V.bit b) 1 := ev_var 1 ρ
  have ha : Ev (.hd (.var 0)) ρ (V.num l.1) 2 := ev_hd (ev_var 0 ρ)
  have hn : Ev (.hd (.tl (.var 4))) ρ (V.num g.n) 3 := ev_hd (ev_tl (ev_var 4 ρ))
  exact (ev_andP h1 (ev_leP ha hn)).mono (by omega)

/-- The cost of the check on one clause, when it and n are at most U. -/
def clCost (U : Nat) : Nat := U * (3 * U + 15) + 30

theorem ev_clOK (g : Ghost) (R : Clause Nat) (b : Bool) (U : Nat) (hn : g.n ≤ U) (hR : R.length ≤ U) :
    Ev clOK [clV R, V.bit b, gV g]
      (V.bit (b && (Nat.ble R.length 3 && R.all (fun l => Nat.ble l.1 g.n)))) (clCost U) := by
  let ρ := [clV R, V.bit b, gV g]
  have h1 : Ev (.var 1) ρ (V.bit b) 1 := ev_var 1 ρ
  have h3 := ev_notP (ev_tl (ev_tl (ev_tl (ev_var 0 ρ))))
  have h3' : Ev (notP (.tl (.tl (.tl (.var 0))))) ρ (V.bit (Nat.ble R.length 3)) 8 := by
    have e : (!((ρ.getD 0 V.nil).tl.tl.tl).isCons) = Nat.ble R.length 3 := by
      show (!(clV R).tl.tl.tl.isCons) = _
      rw [clV_tl3, Bool.not_not]
    rw [e] at h3; exact h3
  have hfr := foldRun_all (fun x acc => eval litOK (x :: acc :: ρ)) litV
    (fun l => Nat.ble l.1 g.n) (fun _ => True) (3 * g.n + 14)
    (fun l b' _ => ev_litOK g R b l b') R true (fun _ _ => trivial)
  have hf : Ev (.fold (.var 0) tt litOK) ρ (V.bit (R.all (fun l => Nat.ble l.1 g.n)))
      (1 + 3 + R.length * (3 * g.n + 14 + 1) + 1) :=
    ev_fold_of (ev_var 0 ρ) (ev_tt ρ) (by rw [show (ρ.getD 0 V.nil) = clV R from rfl, elems_clV]; rw [hfr.1, Bool.true_and])
      (by rw [show (ρ.getD 0 V.nil) = clV R from rfl, elems_clV]; exact hfr.2)
  have hm : R.length * (3 * g.n + 14 + 1) ≤ U * (3 * U + 15) :=
    Nat.mul_le_mul hR (by omega)
  exact (ev_andP h1 (ev_andP h3' hf)).mono (by simp only [clCost]; omega)

theorem phOK_eval (ph : Phase) (rest : V) :
    Ev phOK [V.cons (phaseV ph) rest] (V.bit (match ph with | .LS => true | _ => false)) 12 := by
  cases ph <;> simp [Ev, phOK, phaseV, notP, andP, Prog.tt]

/-- The cost of the validity check, when n, the number of clauses and their lengths are at
most U. -/
def validCost (U : Nat) : Nat := U * (clCost U + 1) + 40

theorem ev_validP (g : Ghost) (U : Nat) (hn : g.n ≤ U) (hd : g.done.length ≤ U)
    (hcl : ∀ cl ∈ g.done, cl.length ≤ U) :
    Ev validP [gV g] (V.bit (validB g)) (validCost U) := by
  have hph : Ev phOK [gV g] (V.bit (match g.ph with | .LS => true | _ => false)) 12 :=
    phOK_eval g.ph _
  have hcur0 := ev_notP (ev_hd (ev_tl (ev_tl (ev_tl (ev_var 0 [gV g])))))
  have hcur : Ev curOK [gV g] (V.bit g.cur.isEmpty) 9 := by
    have e : (!(([gV g].getD 0 V.nil).tl.tl.tl.hd).isCons) = g.cur.isEmpty := by
      show (!(clV g.cur.reverse).isCons) = _
      rw [clV_isCons, Bool.not_not]
      cases g.cur <;> simp
    rw [e] at hcur0; exact hcur0
  have hstep : ∀ (cl : Clause Nat) (b : Bool), cl.reverse.length ≤ U →
      (eval clOK (clV cl.reverse :: V.bit b :: [gV g])).1 =
        V.bit (b && (Nat.ble cl.reverse.length 3 && cl.reverse.all (fun l => Nat.ble l.1 g.n))) ∧
      (eval clOK (clV cl.reverse :: V.bit b :: [gV g])).2 ≤ clCost U :=
    fun cl b h => ev_clOK g cl.reverse b U hn h
  have hfr := foldRun_all (α := Clause Nat) (fun x acc => eval clOK (x :: acc :: [gV g]))
    (fun cl => clV cl.reverse)
    (fun cl => Nat.ble cl.reverse.length 3 && cl.reverse.all (fun l => Nat.ble l.1 g.n))
    (fun cl => cl.reverse.length ≤ U) (clCost U) hstep g.done.reverse true
    (fun cl hc => by show cl.reverse.length ≤ U; rw [List.length_reverse]; exact hcl cl (List.mem_reverse.mp hc))
  have hall : (g.done.reverse.all
      (fun cl => Nat.ble cl.reverse.length 3 && cl.reverse.all (fun l => Nat.ble l.1 g.n))) =
      g.done.all (fun cl => Nat.ble cl.length 3 && cl.all (fun l => Nat.ble l.1 g.n)) := by
    simp only [List.all_reverse, List.length_reverse]
  have hl : Ev (.hd (.tl (.tl (.var 0)))) [gV g]
      (ofList (g.done.reverse.map (fun cl => clV cl.reverse))) 4 :=
    ev_hd (ev_tl (ev_tl (ev_var 0 [gV g])))
  have hD : Ev doneOK [gV g]
      (V.bit (g.done.all (fun cl => Nat.ble cl.length 3 && cl.all (fun l => Nat.ble l.1 g.n))))
      (4 + 3 + g.done.reverse.length * (clCost U + 1) + 1) := by
    refine ev_fold_of hl (ev_tt [gV g]) ?_ ?_
    · rw [elems_ofList, hfr.1, Bool.true_and, hall]
    · rw [elems_ofList]; exact hfr.2
  have hm : g.done.reverse.length * (clCost U + 1) ≤ U * (clCost U + 1) := by
    rw [List.length_reverse]; exact Nat.mul_le_mul_right _ hd
  have h := ev_andP hph (ev_andP hcur hD)
  rw [← Bool.and_assoc] at h
  exact h.mono (by simp only [validCost]; omega)

/-! #### The presented form built from the input -/

/-- The finished clauses of the reader have length at most |u|. -/
theorem reader_clause_len (u : List Bool) :
    ∀ cl ∈ (u.foldl gstep g0).done, cl.length ≤ u.length := by
  have hr := render_run u g0
  rw [render_g0, List.nil_append] at hr
  have hv := vinv_run u g0 vinv_g0
  generalize u.foldl gstep g0 = g at hr hv
  intro cl hcl
  obtain ⟨ph, n, done, cur, idx⟩ := g
  have h1 : cl.length ≤ (encClause cl).length := by
    have := length_le_flatMap encLit (fun l => by rw [encLit_length]; omega) cl
    show _ ≤ (cl.flatMap encLit ++ [false]).length
    rw [List.length_append]; omega
  have h2 := len_le_flatMap encClause cl done hcl
  cases ph with
  | H =>
    have := (hv.2 rfl).1
    simp only at this
    subst this
    exact absurd hcl (by simp)
  | LS => rw [← hr]; simp only [render, List.length_append]; omega
  | IDX => rw [← hr]; simp only [render, List.length_append]; omega
  | POL => rw [← hr]; simp only [render, List.length_append]; omega

/-- The guarded formula with the clause ¬g added: satisfiable exactly when the formula read
is (Lemma `chi_sat_iff`), and listed without repeated clauses. -/
def chi (ψ : Formula) : Formula := ⟨ψ.n, ψ.cls ++ [[(1, false)]]⟩

/-- The formula that the verifier builds from u. -/
def chiOf (u : List Bool) : Formula := chi (guard u.length (RsOf (u.foldl gstep g0)))

theorem encode_chi (ψ : Formula) : encode (chi ψ) = encode ψ ++ [true, false, false, false] := by
  simp [chi, encode, encClause, encLit, ones, List.flatMap_append]

theorem chi_wf {ψ : Formula} (h : ψ.WF) (hn : 1 ≤ ψ.n) : (chi ψ).WF := by
  intro cl hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · exact h cl hcl
  · rw [List.mem_singleton] at hcl
    subst hcl
    refine ⟨by simp, fun l hl => ?_⟩
    rw [List.mem_singleton] at hl
    subst hl
    exact ⟨Nat.le_refl 1, hn⟩

theorem chi_nodup (L : Nat) (Rs : List (Clause Nat)) : (chi (guard L Rs)).cls.Nodup := by
  show List.Pairwise (· ≠ ·) (gcls L 0 Rs ++ [[(1, false)]])
  refine List.pairwise_append.mpr ⟨gcls_nodup 0 Rs, List.pairwise_singleton _ _, ?_⟩
  intro cl hcl b hb heq
  rw [List.mem_singleton] at hb
  subst hb
  obtain ⟨j, R, _, h⟩ := mem_gcls 0 Rs cl hcl
  rcases h with h | h <;> rw [h] at heq <;> simp [clA, clB] at heq <;> omega

theorem chi_sat_of {L : Nat} (Rs : List (Clause Nat)) (hlen : ∀ R ∈ Rs, R.length ≤ 3)
    (w : List Bool) (hw : ∀ R ∈ Rs, ∃ l ∈ R, SatLit w l) (hwL : w.length ≤ L) :
    Satisfiable (chi (guard L Rs)) := by
  obtain ⟨W, hW⟩ := guard_sat_false Rs hlen w hw hwL
  refine ⟨false :: W, hW.1, fun cl hcl => ?_⟩
  rcases List.mem_append.mp hcl with hcl | hcl
  · exact hW.2 cl hcl
  · rw [List.mem_singleton] at hcl
    subst hcl
    exact ⟨(1, false), List.mem_singleton_self _, Nat.one_ne_zero, rfl⟩

theorem sat_guard_of_chi {L : Nat} {Rs : List (Clause Nat)} {y : List Bool}
    (hy : Satisfies y (chi (guard L Rs))) :
    ∃ y', y = false :: y' ∧ Satisfies (false :: y') (guard L Rs) := by
  obtain ⟨l, hl, hs⟩ := hy.2 [(1, false)] (List.mem_append_right _ (List.mem_singleton_self _))
  rw [List.mem_singleton] at hl
  subst hl
  cases y with
  | nil => exact absurd hs.2 (by simp)
  | cons b y' =>
    have hb : b = false := by
      have := hs.2
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at this
      exact this
    subst hb
    exact ⟨y', rfl, hy.1, fun cl hcl => hy.2 cl (List.mem_append_left _ hcl)⟩

/-- The clauses that the reader gives on any input have variables in 1, …, |u|. -/
theorem rs_bounds (u : List Bool) :
    ∀ R ∈ RsOf (u.foldl gstep g0), ∀ l ∈ R, 1 ≤ l.1 ∧ l.1 ≤ u.length := by
  intro R hR l hl
  obtain ⟨cl, hcl, rfl⟩ := rsOf_mem hR
  exact (reader_bounds u).2.2 cl hcl l (List.mem_reverse.mp hl)

theorem rs_length (u : List Bool) : (RsOf (u.foldl gstep g0)).length ≤ u.length := by
  have := (reader_bounds u).2.1
  simp only [RsOf, List.length_map, List.length_reverse]
  exact this

theorem chiOf_wf (u : List Bool) : (chiOf u).WF :=
  chi_wf (guard_wf _ (fun R hR l hl => (rs_bounds u R hR l hl).2))
    (by show 1 ≤ u.length + 1 + _; omega)

theorem chiOf_pos (u : List Bool) : ∀ cl ∈ (chiOf u).cls, ∀ l ∈ cl, 1 ≤ l.1 :=
  wf_pos (chiOf_wf u)

theorem chiOf_n (u : List Bool) : (chiOf u).n ≤ 2 * u.length + 1 := by
  have := rs_length u
  show u.length + 1 + _ ≤ _
  omega

theorem encode_chiOf_length (u : List Bool) :
    (encode (chiOf u)).length ≤ 1696 * (u.length + 1) ^ 4 + 4 := by
  have hwf := guard_wf (L := u.length) (RsOf (u.foldl gstep g0))
    (fun R hR l hl => (rs_bounds u R hR l hl).2)
  have hb := encode_length_bound _ hwf (gcls_nodup 0 _)
  have hn : (guard u.length (RsOf (u.foldl gstep g0))).n + 1 ≤ 2 * (u.length + 1) := by
    have := rs_length u
    show u.length + 1 + _ + 1 ≤ _
    omega
  have hp := Nat.pow_le_pow_left hn 4
  rw [Nat.mul_pow] at hp
  rw [chiOf, encode_chi, List.length_append]
  simp only [List.length_cons, List.length_nil]
  have e : (2 : Nat) ^ 4 = 16 := rfl
  rw [e] at hp
  omega

/-- On the encoding of a formula φ, the verifier's formula is satisfiable exactly when φ is. -/
theorem chi_sat_iff (φ : Formula) (hwf : φ.WF) :
    Satisfiable (chiOf (encode φ)) ↔ Satisfiable φ := by
  have hg : (encode φ).foldl gstep g0 = ⟨.LS, φ.n, φ.cls, [], 0⟩ := run_encode φ (wf_pos hwf)
  have hRs : RsOf ((encode φ).foldl gstep g0) = φ.cls.reverse.map List.reverse := by
    rw [hg]; rfl
  have hmem : ∀ R ∈ RsOf ((encode φ).foldl gstep g0), ∃ cl ∈ φ.cls, R = cl.reverse := by
    intro R hR; rw [hRs] at hR
    simp only [List.mem_map, List.mem_reverse] at hR
    obtain ⟨cl, hcl, rfl⟩ := hR
    exact ⟨cl, hcl, rfl⟩
  have hnL : φ.n ≤ (encode φ).length := n_le_encode φ
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨y', rfl, hy'⟩ := sat_guard_of_chi hy
    have hpos : ∀ R ∈ RsOf ((encode φ).foldl gstep g0), ∀ l ∈ R, 1 ≤ l.1 :=
      fun R hR l hl => (rs_bounds _ R hR l hl).1
    have hcl := sat_of_guard _ hpos y' hy'
    have hy'l : φ.n ≤ y'.length := by
      have := hy.1
      simp only [List.length_cons] at this
      have e : (chiOf (encode φ)).n = (encode φ).length + 1 + (RsOf ((encode φ).foldl gstep g0)).length := rfl
      omega
    refine ⟨y'.take φ.n, by rw [List.length_take]; omega, fun cl hcl' => ?_⟩
    have hR : cl.reverse ∈ RsOf ((encode φ).foldl gstep g0) := by
      rw [hRs]; exact List.mem_map_of_mem (List.mem_reverse.mpr hcl')
    obtain ⟨l, hl, hs⟩ := hcl _ hR
    have hl' := List.mem_reverse.mp hl
    refine ⟨l, hl', hs.1, ?_⟩
    have := ((hwf cl hcl').2 l hl').2
    have hlt : l.1 - 1 < φ.n := by have := hs.1; omega
    rw [List.getElem?_take_of_lt hlt]; exact hs.2
  · rintro ⟨w, hw⟩
    have hlen : ∀ R ∈ RsOf ((encode φ).foldl gstep g0), R.length ≤ 3 := by
      intro R hR; obtain ⟨cl, hcl, rfl⟩ := hmem R hR; rw [List.length_reverse]; exact (hwf cl hcl).1
    have hsatR : ∀ R ∈ RsOf ((encode φ).foldl gstep g0), ∃ l ∈ R, SatLit w l := by
      intro R hR; obtain ⟨cl, hcl, rfl⟩ := hmem R hR
      obtain ⟨l, hl, hs⟩ := hw.2 cl hcl
      exact ⟨l, List.mem_reverse.mpr hl, hs⟩
    exact chi_sat_of _ hlen w hsatR (by rw [hw.1]; exact hnL)

/-! #### The verifier -/

/-- The NP verifier for 3-UNSAT built from the checker (p, k). On the pair (u, π) it reads
u, writes the encoding of χ(u), and accepts when u encodes a formula and p, run on
(χ(u), π) under the clock instruction set to mᵏ + k steps (m = |χ(u)| + |π|), halts within
the clock and accepts. -/
def unsatV (p : Prog) (k : Nat) : Prog :=
  .letE (.call ParseProg.parse (.hd (.var 0)))
    (.letE (app (.call BuildProg.buildP (.cons (.var 0) (.hd (.var 1))))
        (strP [true, false, false, false]))
      (andP (.call validP (.var 1))
        (.clock p (app (.call (powP k) (app (.var 0) (.tl (.var 2)))) (strP (ones k)))
          (.cons (.var 0) (.tl (.var 2))))))

theorem ev_andP' {p q : Prog} {ρ : List V} {b : Bool} {v : V} {cp cq : Nat}
    (hp : Ev p ρ (V.bit b) cp) (hq : Ev q ρ v cq) :
    Ev (andP p q) ρ (if b then v else V.nil) (cp + cq + 2) := by
  cases b with
  | true => exact (ev_ite_t hp (V.isCons_bit true) hq).mono (by omega)
  | false => exact (ev_ite_e hp (V.isCons_bit false) (ev_nil ρ)).mono (by omega)

/-- The clock instruction runs p on (s, π) with the clock of Definition 6.2. -/
theorem clock_spec {p a b : Prog} {ρ : List V} {k : Nat} {s π : List Bool} {ca cb : Nat}
    (ha : Ev a ρ (V.cons (V.str s) (V.str π)) ca)
    (hb : Ev b ρ (V.str (ones ((s.length + π.length) ^ k) ++ ones k)) cb) :
    ((eval (.clock p b a) ρ).1.isCons = true ↔ AcceptsWithin p k s π) ∧
    (eval (.clock p b a) ρ).2 ≤ ca + cb + ((s.length + π.length) ^ k + k) + 1 := by
  have hl : (eval b ρ).1.elems.length = (s.length + π.length) ^ k + k := by
    rw [hb.1, V.elems_str, List.length_map, List.length_append, ones_length, ones_length]
  have hc := eval_clock_cost p b a ρ
  rw [hl] at hc
  refine ⟨?_, by have := ha.2; have := hb.2; omega⟩
  rw [eval_clock, ha.1, hl]
  split
  · rename_i h
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rename_i h
    exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h'.1 h⟩

/-- The cost of the verifier: U = |u|, E = |the encoding of χ(u)|, P = |π|. -/
def vCost (k U E P : Nat) : Nat :=
  (41 * U + 23) + (1000 * ((U + 1) * (U + 1)) + 26 + 8 * E) + (validCost U + 2) +
    (4 + ((6 + 8 * E) + powCost (E + P) k + 1 + (4 * k + 1) + 8 * (E + P) ^ k + 3) +
      ((E + P) ^ k + k) + 1) + 10

theorem unsatV_spec (p : Prog) (k : Nat) (u π : List Bool) :
    ((eval (unsatV p k) [V.cons (V.str u) (V.str π)]).1.isCons = true ↔
      validB (u.foldl gstep g0) = true ∧ AcceptsWithin p k (encode (chiOf u)) π) ∧
    (eval (unsatV p k) [V.cons (V.str u) (V.str π)]).2 ≤
      vCost k u.length (encode (chiOf u)).length π.length := by
  -- stage 1: read u
  have h0 : Ev (.hd (.var 0)) [V.cons (V.str u) (V.str π)] (V.str u) 2 := ev_hd (ev_var 0 _)
  have h1 := ev_call h0 (ev_parse u)
  -- stage 2: write χ(u)
  obtain ⟨hn, hm, _⟩ := reader_bounds u
  have hRs : ∀ R ∈ RsOf (u.foldl gstep g0), ∀ l ∈ R, l.1 ≤ u.length :=
    fun R hR l hl => (rs_bounds u R hR l hl).2
  have hin : Ev (.cons (.var 0) (.hd (.var 1)))
      [gV (u.foldl gstep g0), V.cons (V.str u) (V.str π)]
      (V.cons (gV (u.foldl gstep g0)) (V.str u)) 4 :=
    ev_cons (ev_var 0 _) (ev_hd (ev_var 1 _))
  have hb := ev_call hin (ev_build (u.foldl gstep g0) u hRs (rs_length u))
  have h2 := ev_app hb (ev_strP [gV (u.foldl gstep g0), V.cons (V.str u) (V.str π)]
    [true, false, false, false])
  rw [← encode_chi] at h2
  have hE : (encode (guard u.length (RsOf (u.foldl gstep g0)))).length + 4 =
      (encode (chiOf u)).length := by
    rw [chiOf, encode_chi, List.length_append]; rfl
  -- stage 3: check validity and run the checker under the clock
  let ρ2 := [V.str (encode (chiOf u)), gV (u.foldl gstep g0), V.cons (V.str u) (V.str π)]
  have hv := ev_call (ev_var 1 ρ2) (ev_validP (u.foldl gstep g0) u.length hn hm
    (reader_clause_len u))
  have ha : Ev (.cons (.var 0) (.tl (.var 2))) ρ2
      (V.cons (V.str (encode (chiOf u))) (V.str π)) 4 := ev_cons (ev_var 0 ρ2) (ev_tl (ev_var 2 ρ2))
  have hs : Ev (app (.var 0) (.tl (.var 2))) ρ2 (V.str (encode (chiOf u) ++ π))
      (1 + 2 + 8 * (encode (chiOf u)).length + 3) := ev_app (ev_var 0 ρ2) (ev_tl (ev_var 2 ρ2))
  have hpw := ev_call hs (ev_powP (encode (chiOf u) ++ π) k)
  rw [List.length_append] at hpw
  have hbud := ev_app hpw (ev_strP ρ2 (ones k))
  rw [ones_length, ones_length] at hbud
  have hck := clock_spec (p := p) ha hbud
  have h3 := ev_andP' hv (⟨rfl, hck.2⟩ : Ev (.clock p _ _) ρ2 _ _)
  have hall := ev_letE h1 (ev_letE h2 h3)
  refine ⟨?_, ?_⟩
  · show (eval (unsatV p k) [V.cons (V.str u) (V.str π)]).1.isCons = true ↔ _
    have e : unsatV p k = .letE (.call ParseProg.parse (.hd (.var 0)))
      (.letE (app (.call BuildProg.buildP (.cons (.var 0) (.hd (.var 1))))
          (strP [true, false, false, false]))
        (andP (.call validP (.var 1))
          (.clock p (app (.call (powP k) (app (.var 0) (.tl (.var 2)))) (strP (ones k)))
            (.cons (.var 0) (.tl (.var 2)))))) := rfl
    rw [e, hall.1]
    cases validB (u.foldl gstep g0) with
    | true => simp only [if_true, true_and]; exact hck.1
    | false => simp
  · refine Nat.le_trans hall.2 ?_
    have hck2 := hck.2
    have hj : [true, false, false, false].length = 4 := rfl
    simp only [vCost]
    omega

/-! #### The verifier runs in polynomial time -/

/-- The constant of the polynomial bound on the verifier's cost. -/
def vConst (k : Nat) : Nat := (powConst k + 9) * 1702 ^ k + 5 * k + 30000

theorem vCost_poly (k U E P : Nat) (hE : E ≤ 1696 * (U + 1) ^ 4 + 4) :
    vCost k U E P ≤ vConst k * (U + P + 1) ^ (4 * k + 4) := by
  obtain ⟨X, hXd⟩ : ∃ X, X = U + P + 1 := ⟨_, rfl⟩
  rw [← hXd]
  have hX : 1 ≤ X := by omega
  have hUX : U + 1 ≤ X := by omega
  have hP : P ≤ X := by omega
  have hpow : ∀ j, j ≤ 4 * k + 4 → X ^ j ≤ X ^ (4 * k + 4) :=
    fun j hj => Nat.pow_le_pow_right hX hj
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X ^ (4 * k + 4) := ⟨_, rfl⟩
  have hX1 : X ≤ Z := by
    have := hpow 1 (by omega); rw [Nat.pow_one] at this; omega
  have hX2 : X * X ≤ Z := by
    have := hpow 2 (by omega); rw [Nat.pow_two] at this; omega
  have hX3 : X * (X * X) ≤ Z := by
    have := hpow 3 (by omega)
    rw [show X ^ 3 = X * (X * X) by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm]] at this
    omega
  have hX4 : X ^ 4 ≤ Z := by rw [hZ]; exact hpow 4 (by omega)
  have hU4 : (U + 1) ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hUX 4
  have h1X4 : 1 ≤ X ^ 4 := one_le_pow hX 4
  have hEZ : E ≤ 1700 * Z := by omega
  -- the terms with the exponent k
  have hM : E + P + 1 ≤ 1702 * X ^ 4 := by
    have hX4' : X ≤ X ^ 4 := by
      have := Nat.pow_le_pow_right hX (show 1 ≤ 4 by omega); rwa [Nat.pow_one] at this
    omega
  have hMk := pb_pow hM k
  have hXk : X ^ (4 * k) ≤ Z := by rw [hZ]; exact hpow (4 * k) (by omega)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1702 ^ k * Z := ⟨_, rfl⟩
  have hMY : (E + P + 1) ^ k ≤ Y := by
    rw [hY]; exact Nat.le_trans hMk (Nat.mul_le_mul_left _ hXk)
  have hMY' : (E + P) ^ k ≤ Y :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) k) hMY
  have hpc : powCost (E + P) k ≤ powConst k * Y :=
    Nat.le_trans (powCost_le (E + P) k) (Nat.mul_le_mul_left _ hMY)
  -- the check of validity
  have hcl : clCost U + 1 ≤ 49 * (X * X) := by
    simp only [clCost]
    have : U * (3 * U + 15) ≤ X * (18 * X) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_left_comm] at this
    have : 1 ≤ X * X := Nat.mul_le_mul hX hX
    omega
  have hval : validCost U ≤ 89 * Z := by
    simp only [validCost]
    have h := Nat.mul_le_mul (by omega : U ≤ X) hcl
    rw [Nat.mul_left_comm] at h
    omega
  have hUU : (U + 1) * (U + 1) ≤ Z := Nat.le_trans (Nat.mul_le_mul hUX hUX) hX2
  have hkZ : k ≤ k * Z := by
    have := Nat.mul_le_mul_left k (by omega : 1 ≤ Z); rw [Nat.mul_one] at this; exact this
  have hC : vConst k * Z = powConst k * Y + 9 * Y + 5 * (k * Z) + 30000 * Z := by
    simp only [vConst, hY, Nat.add_mul, Nat.mul_assoc]
  rw [← hZ, hC]
  simp only [vCost]
  omega

/-- The bound on a refutation's length, read as a bound in |u|. -/
theorem wit_bound (k U n m : Nat) (hn : n ≤ 2 * U + 1) (hm : m ≤ n ^ k + k) :
    m ≤ U ^ ((2 ^ k + k) * 2 ^ k + 2 * k) + ((2 ^ k + k) * 2 ^ k + 2 * k) := by
  apply poly_final (2 ^ k + k) k U
  have h1 : n ^ k ≤ 2 ^ k * (U + 1) ^ k := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) k
  have h2 : k ≤ k * (U + 1) ^ k := pb_const (by omega) k k
  rw [Nat.add_mul]
  omega

end UnsatVerifier

section results
variable {S : Type} [DecidableEq S]
open UnsatVerifier

/-- Theorem 6.3, (1) ⟹ (2): if 3-UNSAT is in NP, Ax₇⁻ fails. The proof builds the checker
explicitly. It uses neither (S1) nor excluded middle. -/
theorem ax7Minus_not_inNP (hA : Ax7Minus S) : ¬ InNP ThreeUNSAT := by
  intro ⟨a, R, ⟨q, b, hq⟩, hL⟩
  let K := checkExp a b + ((106 ^ a + a) * 2 ^ (4 * a) + 2 * (4 * a))
  have hacc : ∀ u π, Accepts (checkP a q) u π ↔ π.length ≤ u.length ^ a + a ∧ R u π :=
    fun u π => by rw [checkP_accepts, (hq u π).1]
  have hruns : RunsWithin (checkP a q) K :=
    runsWithin_mono (checkP_runs a b q (fun u π => (hq u π).2)) (Nat.le_add_right _ _)
  have hsound : SoundChecker (checkP a q) K :=
    fun u π h => (hL u).mpr ⟨π, (hacc u π).mp h.2⟩
  obtain ⟨x, o, hx, hno⟩ := hA (checkP a q) K hsound
  have hus : ¬ Satisfiable (presentedSpec x o) := fun h => hx ((realizable_iff x o).mpr h)
  obtain ⟨w, hw, hR⟩ := (hL _).mp ⟨presentedSpec x o, presentedSpec_wf x o, hus, rfl⟩
  apply hno w
  refine ⟨?_, (acceptsWithin_of_runsWithin hruns _ w).mpr ((hacc _ w).mpr ⟨hw, hR⟩)⟩
  -- The length bound: |w| ≤ |u|ᵃ + a with |u| ≤ 106(n + 1)⁴.
  have hU := encode_length_bound (presentedSpec x o) (presentedSpec_wf x o)
    (presentedSpec_nodup x o)
  have hN : 1 ≤ (presentedSpec x o).n + 1 := by omega
  have h1 := pb_pow hU a
  have h2 : a ≤ a * ((presentedSpec x o).n + 1) ^ (4 * a) := pb_const hN a (4 * a)
  have h3 : w.length ≤ (106 ^ a + a) * ((presentedSpec x o).n + 1) ^ (4 * a) := by
    rw [Nat.add_mul]
    omega
  exact Nat.le_trans (poly_final _ _ _ _ h3) (pow_add_mono _ _ _ (Nat.le_add_left _ _))

/-- Theorem 6.3, (1) ⟺ (2): with unboundedly many sites (S1), Ax₇⁻ holds exactly when
3-UNSAT is not in NP. Excluded middle, part of the logic of RM, is a hypothesis, because
Lean derives it from the axiom of choice, and Axiom 7 admits no choice principle. It is
used only in the direction (2) ⟹ (1). -/
theorem ax7Minus_iff (hinf : ∀ l : List S, ∃ s, s ∉ l) (em : ∀ q : Prop, q ∨ ¬ q) :
    Ax7Minus S ↔ ¬ InNP ThreeUNSAT := by
  refine ⟨ax7Minus_not_inNP, fun hN p k hsc => ?_⟩
  rcases em (∃ (x : SiteSpec S) (o : SpecPresentation x),
      ¬ x.Realizable ∧ ∀ π, ¬ Refutes p k x o π) with h | h
  · exact h
  · exfalso
    apply hN
    -- The relation of the NP verifier: u encodes a formula, and (p, k) accepts π for χ(u)
    -- within its clock.
    refine ⟨(2 ^ k + k) * 2 ^ k + 2 * k,
      fun u π => validB (u.foldl gstep g0) = true ∧ AcceptsWithin p k (encode (chiOf u)) π,
      ⟨unsatV p k, vConst k * 2 ^ (4 * k + 4) + 2 * (4 * k + 4), fun u π =>
        ⟨(unsatV_spec p k u π).1, Nat.le_trans (unsatV_spec p k u π).2
          (poly_final _ _ _ _ (vCost_poly k _ _ _ (encode_chiOf_length u)))⟩⟩,
      fun u => ⟨?_, ?_⟩⟩
    · rintro ⟨φ, hwf, hus, rfl⟩
      have hχ : ¬ Satisfiable (chiOf (encode φ)) := fun hs => hus ((chi_sat_iff φ hwf).mp hs)
      obtain ⟨x, o, hxo⟩ :=
        presentedSpec_surj hinf (chiOf (encode φ)) (chiOf_wf _) (chi_nodup _ _)
      have hx : ¬ x.Realizable := fun hr => hχ (hxo ▸ (realizable_iff x o).mp hr)
      rcases em (∃ π, Refutes p k x o π) with ⟨π, hπ1, hπ2⟩ | hno
      · rw [hxo] at hπ1 hπ2
        exact ⟨π, wit_bound k _ _ _ (chiOf_n (encode φ)) hπ1,
          (validB_iff _).mpr ⟨φ, hwf, rfl⟩, hπ2⟩
      · exact absurd ⟨x, o, hx, fun π hπ => hno ⟨π, hπ⟩⟩ h
    · rintro ⟨π, _, hv, hacc⟩
      obtain ⟨φ, hwf, rfl⟩ := (validB_iff u).mp hv
      obtain ⟨φ', hwf', hus', he'⟩ := hsc _ _ hacc
      have hEq : φ' = chiOf (encode φ) := encode_inj (wf_pos hwf') (chiOf_pos _) he'
      refine ⟨φ, hwf, fun hs => hus' ?_, rfl⟩
      rw [hEq]; exact (chi_sat_iff φ hwf).mpr hs

end results

end PvsNP
