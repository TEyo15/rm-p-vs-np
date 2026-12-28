/-
  P ≠ NP and NP ≠ coNP in Relational Mathematics, Lean file 9 of 10: the converse
  (Theorem 4.3, (1) ⟺ (2)). Ax₇⁺, the positive part of Axiom 7 at polynomial cost on
  site contexts, is equivalent to "3-SAT is not in P". This file was first called
  Route B, and its name is kept.

  Theorem 4.1 already gives one direction: Ax₇⁺ gives item 1 (Step 1), and item 1
  gives 3-SAT ∉ P (Step 3). This file proves the converse. If some producer (p, k)
  reaches the outcome of every site context under every presentation, then 3-SAT
  is in P. So, with unboundedly many sites (S1):

    item 1 of Theorem 4.1  ⟺  3-SAT ∉ P        (`pneNPWithSites_iff`)
    Ax₇⁺                      ⟺  3-SAT ∉ P        (`ax7Plus_iff`, with excluded middle)

  The decider built from (p, k) works in five stages, each a program of the model:

  1. `parse` reads u with the reader of Encoding.lean and keeps its state.
  2. `build` writes the guarded formula ψ = guard(|u|, clauses read). For each
     clause C it writes two clauses with a fresh variable z:
       A = z ∨ (first two literals of C),   B = ¬z ∨ (third literal of C) ∨ g,
     where g is variable 1 and the variables of C move up by one. ψ is satisfiable
     (all ones), its clauses have no repeats, and it is well formed, whatever u is.
     So ψ is a presented form (Lemma 2.9 (c)), and the producer reaches y*(ψ).
     When u encodes a satisfiable φ, ψ has a satisfying string beginning with 0,
     so y*(ψ) begins with 0, and then y*(ψ) restricted to φ's variables satisfies φ.
  3. `call p` computes y*(ψ) within ψ.nᵏ + k steps.
  4. `takeP` keeps the n bits of y*(ψ) after the first, n being φ's number of variables.
  5. The verifier of Step 2 checks that these bits satisfy the formula encoded by u.

  The verifier rejects every u that is not the encoding of a satisfiable formula,
  so the decider decides 3-SAT, and every stage runs in time polynomial in |u|.

  Cook–Levin is not used: the statement is about 3-SAT. With Cook–Levin (cited, not
  formalized), 3-SAT ∉ P is equivalent to P ≠ NP, which is (2) ⟺ (3) of Theorem 4.3.
  The paper's proof of (3 ⟹ 1) runs the producer with a clock; here the guard g
  does the same job without one.

  Excluded middle. `pneNPWithSites_iff` uses none. The step from item 1 to Ax₇⁺ in
  `ax7Plus_iff` turns "not every (x, <) is reached" into "some (x, <) is not reached",
  which needs excluded middle. The logic of RM includes it; Lean derives it from
  `Classical.choice`, and Axiom 7 (Determined Choice) admits no choice principle, so
  it is taken here as a hypothesis `em`.
-/
import PvsNP.Main

namespace PvsNP

-- Choice-free simp set (see Basic.lean).
attribute [-simp] Nat.add_eq_zero Nat.right_eq_add

namespace RouteB

open Prog

/-! ### The guarded formula -/

/-- A variable moves up by one, to make room for the guard variable g = 1. -/
def sh (l : Lit Nat) : Lit Nat := (l.1 + 1, l.2)

/-- The first clause for C, with the fresh variable z = L + 2 + i. -/
def clA (L i : Nat) (R : Clause Nat) : Clause Nat := (L + 2 + i, true) :: (R.take 2).map sh

/-- The second clause for C: ¬z, the third literal of C, and g. -/
def clB (L i : Nat) (R : Clause Nat) : Clause Nat :=
  (L + 2 + i, false) :: (((R.drop 2).take 1).map sh ++ [(1, true)])

/-- The clauses of the guarded formula, in the order the program writes them. -/
def gcls (L : Nat) : Nat → List (Clause Nat) → List (Clause Nat)
  | _, [] => []
  | i, R :: Rs => gcls L (i + 1) Rs ++ [clA L i R, clB L i R]

/-- The guarded formula: g, then L variables for those of C, then one z per clause. -/
def guard (L : Nat) (Rs : List (Clause Nat)) : Formula := ⟨L + 1 + Rs.length, gcls L 0 Rs⟩

section guard
variable {L : Nat}

theorem mem_gcls : ∀ (i : Nat) (Rs : List (Clause Nat)) (cl : Clause Nat), cl ∈ gcls L i Rs →
    ∃ j R, Rs[j]? = some R ∧ (cl = clA L (i + j) R ∨ cl = clB L (i + j) R)
  | i, [], cl, h => by simp [gcls] at h
  | i, R :: Rs, cl, h => by
    simp only [gcls, List.mem_append, List.mem_cons, List.mem_singleton] at h
    rcases h with h | h | h
    · obtain ⟨j, R', hj, h'⟩ := mem_gcls (i + 1) Rs cl h
      refine ⟨j + 1, R', by simpa using hj, ?_⟩
      have e : i + 1 + j = i + (j + 1) := by omega
      rw [e] at h'; exact h'
    · exact ⟨0, R, rfl, Or.inl (by simpa using h)⟩
    · rcases h with h | h
      · exact ⟨0, R, rfl, Or.inr (by simpa using h)⟩
      · simp at h

theorem gcls_mem : ∀ (i : Nat) (Rs : List (Clause Nat)) (j : Nat) (R : Clause Nat), Rs[j]? = some R →
    clA L (i + j) R ∈ gcls L i Rs ∧ clB L (i + j) R ∈ gcls L i Rs
  | _, [], j, R, h => by simp at h
  | i, R' :: Rs, 0, R, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [gcls]
  | i, R' :: Rs, j + 1, R, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := gcls_mem (i + 1) Rs j R h
    have e : i + 1 + j = i + (j + 1) := by omega
    rw [e] at ih
    simp only [gcls, List.mem_append]
    exact ⟨Or.inl ih.1, Or.inl ih.2⟩

theorem gcls_length : ∀ (i : Nat) (Rs : List (Clause Nat)), (gcls L i Rs).length = 2 * Rs.length
  | _, [] => rfl
  | i, R :: Rs => by simp [gcls, gcls_length (i + 1) Rs]; omega

theorem gcls_nodup : ∀ (i : Nat) (Rs : List (Clause Nat)), (gcls L i Rs).Nodup
  | _, [] => List.nodup_nil
  | i, R :: Rs => by
    have ih := gcls_nodup (i + 1) Rs
    simp only [gcls]
    unfold List.Nodup at *
    rw [List.pairwise_append]
    refine ⟨ih, by simp [clA, clB], ?_⟩
    intro a ha b hb hab
    obtain ⟨j, R', _, ha'⟩ := mem_gcls (i + 1) Rs a ha
    have hh := congrArg List.head? hab
    simp only [List.mem_cons, List.mem_singleton] at hb
    rcases ha' with rfl | rfl <;> rcases hb with rfl | rfl | hb <;>
      first | (simp at hb) | (simp [clA, clB] at hh <;> omega)

/-- Every clause of the guarded formula is satisfied by the string of ones. -/
theorem guard_sat (Rs : List (Clause Nat)) :
    Satisfies (List.replicate (L + 1 + Rs.length) true) (guard L Rs) := by
  refine ⟨by simp [guard], fun cl hcl => ?_⟩
  obtain ⟨j, R, hj, h⟩ := mem_gcls 0 Rs cl hcl
  have hjl : j < Rs.length := by
    rcases Nat.lt_or_ge j Rs.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hj; cases hj
  rcases h with rfl | rfl
  · refine ⟨(L + 2 + (0 + j), true), List.mem_cons_self .., ?_⟩
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_replicate]
    simp only [guard]
    rw [if_pos (by omega)]
  · refine ⟨(1, true), by simp [clB], by decide, ?_⟩
    rw [List.getElem?_replicate]
    simp only [guard]
    rw [if_pos (by omega)]

/-- The guarded formula is well formed, when the variables of the clauses are at most L. -/
theorem guard_wf (Rs : List (Clause Nat)) (hRs : ∀ R ∈ Rs, ∀ l ∈ R, l.1 ≤ L) :
    (guard L Rs).WF := by
  intro cl hcl
  obtain ⟨j, R, hj, h⟩ := mem_gcls 0 Rs cl hcl
  have hjl : j < Rs.length := by
    rcases Nat.lt_or_ge j Rs.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hj; cases hj
  have hR : ∀ l ∈ R, l.1 ≤ L := hRs R (List.mem_of_getElem? hj)
  simp only [guard]
  rcases h with rfl | rfl
  · refine ⟨by simp [clA]; omega, fun l hl => ?_⟩
    simp only [clA, List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨l', hl', rfl⟩
    · exact ⟨by omega, by omega⟩
    · have := hR l' (List.mem_of_mem_take hl')
      exact ⟨by simp [sh], by simp [sh]; omega⟩
  · refine ⟨by simp [clB]; omega, fun l hl => ?_⟩
    simp only [clB, List.mem_cons, List.mem_append, List.mem_map, List.mem_singleton] at hl
    rcases hl with rfl | ⟨l', hl', rfl⟩ | rfl | ⟨⟩
    · exact ⟨by omega, by omega⟩
    · have := hR l' (List.mem_of_mem_drop (List.mem_of_mem_take hl'))
      exact ⟨by simp [sh], by simp [sh]; omega⟩
    · exact ⟨by decide, by omega⟩
    · rename_i h; cases h

/-- When every clause is satisfied by `w` (of length at most L), the guarded formula
has a satisfying string that begins with 0. -/
theorem guard_sat_false (Rs : List (Clause Nat)) (hlen : ∀ R ∈ Rs, R.length ≤ 3)
    (w : List Bool) (hw : ∀ R ∈ Rs, ∃ l ∈ R, SatLit w l) (hwL : w.length ≤ L) :
    ∃ W, Satisfies (false :: W) (guard L Rs) := by
  let zb := Rs.map (fun R => !((R.take 2).any (satLitB w)))
  let X := w ++ (List.replicate (L - w.length) false ++ zb)
  have hXl : X.length = L + Rs.length := by simp [X, zb]; omega
  -- reading an original variable
  have horig : ∀ l : Lit Nat, SatLit w l → SatLit (false :: X) (sh l) := by
    intro l hl
    obtain ⟨hl0, hl1⟩ := hl
    have hlt : l.1 - 1 < w.length := by
      rcases Nat.lt_or_ge (l.1 - 1) w.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hl1; cases hl1
    refine ⟨by simp [sh], ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, l.1 = k + 1 := ⟨l.1 - 1, by omega⟩
    simp only [sh, hk, Nat.add_sub_cancel, List.getElem?_cons_succ]
    rw [hk] at hl1 hlt
    simp only [Nat.add_sub_cancel] at hl1 hlt
    simp only [X]
    rw [List.getElem?_append_left hlt]
    exact hl1
  -- reading the variable z of the j-th clause
  have hz : ∀ j R, Rs[j]? = some R →
      (false :: X)[L + 2 + (0 + j) - 1]? = some (!((R.take 2).any (satLitB w))) := by
    intro j R hj
    have e : L + 2 + (0 + j) - 1 = (L + j) + 1 := by omega
    rw [e, List.getElem?_cons_succ]
    simp only [X]
    rw [List.getElem?_append_right (by omega)]
    rw [List.getElem?_append_right (by simp; omega)]
    have e2 : L + j - w.length - (L - w.length) = j := by omega
    simp only [List.length_replicate]
    rw [e2]
    simp [zb, hj]
  refine ⟨X, ⟨by simp [guard, hXl]; omega, fun cl hcl => ?_⟩⟩
  obtain ⟨j, R, hj, h⟩ := mem_gcls 0 Rs cl hcl
  have hR := List.mem_of_getElem? hj
  have hzj := hz j R hj
  cases ht : (R.take 2).any (satLitB w) with
  | true =>
    rw [ht] at hzj
    rcases h with rfl | rfl
    · obtain ⟨l, hl, hs⟩ := List.any_eq_true.mp ht
      exact ⟨sh l, List.mem_cons_of_mem _ (List.mem_map_of_mem hl),
        horig l ((satLitB_iff w l).mp hs)⟩
    · exact ⟨(L + 2 + (0 + j), false), List.mem_cons_self .., ⟨by omega, hzj⟩⟩
  | false =>
    rw [ht] at hzj
    rcases h with rfl | rfl
    · exact ⟨(L + 2 + (0 + j), true), List.mem_cons_self .., ⟨by omega, hzj⟩⟩
    · obtain ⟨l, hl, hs⟩ := hw R hR
      have hnt : l ∉ R.take 2 := by
        intro hin
        have : (R.take 2).any (satLitB w) = true :=
          List.any_eq_true.mpr ⟨l, hin, (satLitB_iff w l).mpr hs⟩
        rw [ht] at this; cases this
      have hd : l ∈ R.drop 2 := by
        have hm : l ∈ R.take 2 ++ R.drop 2 := by rw [List.take_append_drop]; exact hl
        rcases List.mem_append.mp hm with h1 | h1
        · exact absurd h1 hnt
        · exact h1
      have hd1 : (R.drop 2).take 1 = R.drop 2 :=
        List.take_of_length_le (by simp; have := hlen R hR; omega)
      refine ⟨sh l, ?_, horig l hs⟩
      simp only [clB, List.mem_cons, List.mem_append, List.mem_map, hd1]
      exact Or.inr (Or.inl ⟨l, hd, rfl⟩)

/-- If a satisfying string of the guarded formula begins with 0, the rest satisfies
every clause, read with the original variables. -/
theorem sat_of_guard (Rs : List (Clause Nat)) (hpos : ∀ R ∈ Rs, ∀ l ∈ R, 1 ≤ l.1)
    (y : List Bool) (hy : Satisfies (false :: y) (guard L Rs)) :
    ∀ R ∈ Rs, ∃ l ∈ R, SatLit y l := by
  intro R hR
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hR
  have hm := gcls_mem (L := L) 0 Rs j R hj
  have back : ∀ l ∈ R, SatLit (false :: y) (sh l) → SatLit y l := by
    intro l hl hs
    obtain ⟨k, hk⟩ : ∃ k, l.1 = k + 1 := ⟨l.1 - 1, by have := hpos R hR l hl; omega⟩
    obtain ⟨_, h2⟩ := hs
    refine ⟨by omega, ?_⟩
    simp only [sh, hk, Nat.add_sub_cancel, List.getElem?_cons_succ] at h2 ⊢
    exact h2
  obtain ⟨lb, hlb, hsb⟩ := hy.2 _ hm.2
  simp only [clB, List.mem_cons, List.mem_append, List.mem_map, List.mem_singleton] at hlb
  rcases hlb with rfl | ⟨l, hl, rfl⟩ | rfl | ⟨⟩
  · obtain ⟨la, hla, hsa⟩ := hy.2 _ hm.1
    simp only [clA, List.mem_cons, List.mem_map] at hla
    rcases hla with rfl | ⟨l, hl, rfl⟩
    · have := hsb.2.symm.trans hsa.2
      simp at this
    · exact ⟨l, List.mem_of_mem_take hl, back l (List.mem_of_mem_take hl) hsa⟩
  · have hl' := List.mem_of_mem_drop (List.mem_of_mem_take hl)
    exact ⟨l, hl', back l hl' hsb⟩
  · simp [SatLit] at hsb
  · rename_i h; cases h

end guard

/-! ### Evaluation with a cost bound -/

/-- The program `P` on the variables `ρ` has value `v` and costs at most `c`. -/
def Ev (P : Prog) (ρ : List V) (v : V) (c : Nat) : Prop := (eval P ρ).1 = v ∧ (eval P ρ).2 ≤ c

theorem Ev.mono {P : Prog} {ρ : List V} {v : V} {c c' : Nat} (h : Ev P ρ v c) (hc : c ≤ c') :
    Ev P ρ v c' := ⟨h.1, Nat.le_trans h.2 hc⟩

theorem ev_var (i : Nat) (ρ : List V) : Ev (.var i) ρ (ρ.getD i .nil) 1 := by simp [Ev]
theorem ev_nil (ρ : List V) : Ev .nil ρ .nil 1 := by simp [Ev]
theorem ev_tt (ρ : List V) : Ev Prog.tt ρ (V.bit true) 3 := by simp [Ev, Prog.tt]

theorem ev_cons {p q : Prog} {ρ : List V} {v w : V} {cp cq : Nat} (hp : Ev p ρ v cp)
    (hq : Ev q ρ w cq) : Ev (.cons p q) ρ (.cons v w) (cp + cq + 1) := by
  have := hp.2; have := hq.2
  exact ⟨by simp [hp.1, hq.1], by simp; omega⟩

theorem ev_hd {p : Prog} {ρ : List V} {v : V} {c : Nat} (h : Ev p ρ v c) :
    Ev (.hd p) ρ v.hd (c + 1) := by
  have := h.2
  exact ⟨by simp [h.1], by simp; omega⟩

theorem ev_tl {p : Prog} {ρ : List V} {v : V} {c : Nat} (h : Ev p ρ v c) :
    Ev (.tl p) ρ v.tl (c + 1) := by
  have := h.2
  exact ⟨by simp [h.1], by simp; omega⟩

theorem ev_ite_t {c t e : Prog} {ρ : List V} {vc vt : V} {cc ct : Nat} (hc : Ev c ρ vc cc)
    (hv : vc.isCons = true) (ht : Ev t ρ vt ct) : Ev (.ite c t e) ρ vt (cc + ct + 1) := by
  have := hc.2; have := ht.2
  exact ⟨by simp [hc.1, hv, ht.1], by simp [hc.1, hv]; omega⟩

theorem ev_ite_e {c t e : Prog} {ρ : List V} {vc ve : V} {cc ce : Nat} (hc : Ev c ρ vc cc)
    (hv : vc.isCons = false) (he : Ev e ρ ve ce) : Ev (.ite c t e) ρ ve (cc + ce + 1) := by
  have := hc.2; have := he.2
  exact ⟨by simp [hc.1, hv, he.1], by simp [hc.1, hv]; omega⟩

theorem ev_app {p q : Prog} {ρ : List V} {a b : List Bool} {cp cq : Nat}
    (hp : Ev p ρ (V.str a) cp) (hq : Ev q ρ (V.str b) cq) :
    Ev (app p q) ρ (V.str (a ++ b)) (cp + cq + 8 * a.length + 3) := by
  have e := eval_app p q ρ hp.1 hq.1
  have := hp.2; have := hq.2
  exact ⟨by rw [e], by rw [e]; simp only; omega⟩

theorem ev_call {f a : Prog} {ρ : List V} {va vf : V} {ca cf : Nat} (ha : Ev a ρ va ca)
    (hf : Ev f [va] vf cf) : Ev (.call f a) ρ vf (ca + cf + 1) := by
  have := ha.2; have := hf.2
  exact ⟨by simp [ha.1, hf.1], by simp [ha.1]; omega⟩

theorem ev_letE {a b : Prog} {ρ : List V} {va vb : V} {ca cb : Nat} (ha : Ev a ρ va ca)
    (hb : Ev b (va :: ρ) vb cb) : Ev (.letE a b) ρ vb (ca + cb + 1) := by
  have := ha.2; have := hb.2
  exact ⟨by simp [ha.1, hb.1], by simp [ha.1]; omega⟩

/-- A loop, as `foldRun_spec`, when the cost bound needs a property of each element. -/
theorem foldRun_spec' {α β : Type} (F : V → V → V × Nat) (E : α → V) (A : β → V)
    (f : β → α → β) (P : Nat → β → Prop) (Q : α → Prop) (B N : Nat)
    (hF : ∀ i a x, i < N → P i a → Q x →
      (F (E x) (A a)).1 = A (f a x) ∧ (F (E x) (A a)).2 ≤ B ∧ P (i + 1) (f a x)) :
    ∀ (xs : List α) (i : Nat) (a : β), i + xs.length ≤ N → P i a → (∀ x ∈ xs, Q x) →
      (foldRun F (xs.map E) (A a)).1 = A (xs.foldl f a) ∧
      (foldRun F (xs.map E) (A a)).2 ≤ xs.length * (B + 1)
  | [], _, _, _, _, _ => by simp [foldRun]
  | x :: xs, i, a, hN, hP, hQ => by
    simp only [List.length_cons] at hN
    obtain ⟨h1, h2, h3⟩ := hF i a x (by omega) hP (hQ x (List.mem_cons_self ..))
    have ih := foldRun_spec' F E A f P Q B N hF xs (i + 1) (f a x) (by omega) h3
      (fun y hy => hQ y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, foldRun, h1, List.foldl_cons]
    refine ⟨ih.1, ?_⟩
    have := ih.2
    rw [List.length_cons, Nat.succ_mul]
    omega

/-! ### Small programs -/

def bitP : Bool → Prog
  | false => .nil
  | true => Prog.tt

/-- A constant string. -/
def strP : List Bool → Prog
  | [] => .nil
  | b :: s => .cons (bitP b) (strP s)

theorem ev_strP (ρ : List V) : ∀ s : List Bool, Ev (strP s) ρ (V.str s) (4 * s.length + 1)
  | [] => by simp [Ev, strP]
  | b :: s => by
    have hb : Ev (bitP b) ρ (V.bit b) 3 := by cases b <;> simp [Ev, bitP, Prog.tt]
    exact (ev_cons hb (ev_strP ρ s)).mono (by simp only [List.length_cons]; omega)

/-- `onesOf p`: a string of ones, one for each element of the list p. -/
def onesOf (p : Prog) : Prog := .fold p .nil (.cons Prog.tt (.var 1))

theorem foldl_count {α : Type} : ∀ (xs : List α) (k : Nat),
    xs.foldl (fun k _ => k + 1) k = k + xs.length
  | [], k => by simp
  | _ :: xs, k => by rw [List.foldl_cons, foldl_count xs (k + 1)]; simp; omega

theorem ev_onesOf {p : Prog} {ρ : List V} {v : V} {c : Nat} (h : Ev p ρ v c) :
    Ev (onesOf p) ρ (V.str (ones v.elems.length)) (c + 6 * v.elems.length + 2) := by
  have hfr := foldRun_spec (fun x acc => eval (.cons Prog.tt (.var 1)) (x :: acc :: ρ)) id
    (fun k => V.str (ones k)) (fun k _ => k + 1) (fun _ _ => True) 5 v.elems.length
    (fun _ a _ _ _ => ⟨by simp [Prog.tt, ones_succ'], by simp [Prog.tt], trivial⟩)
    v.elems 0 0 (by simp) trivial
  rw [List.map_id, foldl_count] at hfr
  try dsimp only at hfr
  have h0 : V.str (ones 0) = V.nil := rfl
  rw [h0] at hfr
  have := h.2
  refine ⟨?_, ?_⟩
  · simp only [onesOf, eval_fold, h.1, eval_nil]
    rw [hfr.1]; simp
  · simp only [onesOf, eval_fold, h.1, eval_nil]
    have := hfr.2
    omega

/-! ### Values -/

/-- A list of trees, as a tree. -/
def ofList : List V → V
  | [] => .nil
  | x :: xs => .cons x (ofList xs)

theorem elems_ofList : ∀ xs : List V, (ofList xs).elems = xs
  | [] => rfl
  | x :: xs => by simp [ofList, V.elems, elems_ofList xs]

/-- A literal (i, b), as a tree. -/
def litV (l : Lit Nat) : V := .cons (V.num l.1) (V.bit l.2)

/-- A clause, as a tree. -/
def clV (R : Clause Nat) : V := ofList (R.map litV)

theorem clV_tl (R : Clause Nat) : (clV R).tl = clV R.tail := by cases R <;> rfl

theorem str_hd (s : List Bool) : (V.str s).hd = V.bit (s.headD false) := by cases s <;> rfl
theorem str_tl (s : List Bool) : (V.str s).tl = V.str s.tail := by cases s <;> rfl

/-! ### Stage 4: the first n bits of a string -/

def tkf (st : List Bool × List Bool) (_ : Unit) : List Bool × List Bool :=
  (st.2.headD false :: st.1, st.2.tail)

def tkA (st : List Bool × List Bool) : V := .cons (V.str st.1) (V.str st.2)

theorem tk_foldl : ∀ (n : Nat) (out ys : List Bool), n ≤ ys.length →
    (List.replicate n ()).foldl tkf (out, ys) = ((ys.take n).reverse ++ out, ys.drop n)
  | 0, out, ys, _ => by simp
  | n + 1, out, [], h => by simp at h
  | n + 1, out, b :: ys, h => by
    rw [List.replicate_succ, List.foldl_cons]
    simp only [tkf, List.headD_cons, List.tail_cons]
    rw [tk_foldl n (b :: out) ys (by simp at h; omega)]
    simp

theorem tk_foldl_length : ∀ (n : Nat) (st : List Bool × List Bool),
    ((List.replicate n ()).foldl tkf st).1.length = st.1.length + n
  | 0, st => by simp
  | n + 1, st => by
    rw [List.replicate_succ, List.foldl_cons, tk_foldl_length n]
    simp [tkf]; omega

/-- The result of stage 4. -/
def tkRes (n : Nat) (ys : List Bool) : List Bool :=
  ((List.replicate n ()).foldl tkf ([], ys)).1.reverse

theorem tkRes_eq (n : Nat) (ys : List Bool) (h : n ≤ ys.length) : tkRes n ys = ys.take n := by
  simp [tkRes, tk_foldl n [] ys h]

theorem tkRes_length (n : Nat) (ys : List Bool) : (tkRes n ys).length = n := by
  simp [tkRes, tk_foldl_length]

namespace TakeProg

/-- The loop body: the accumulator (variable 1) is (out, rest). -/
def body : Prog := .cons (.cons (.hd (.tl (.var 1))) (.hd (.var 1))) (.tl (.tl (.var 1)))

/-- The loop, on the input (num n, ys). -/
def loop : Prog := .fold (.hd (.var 0)) (.cons .nil (.tl (.var 0))) body

/-- Stage 4: the first n bits of ys. -/
def takeP : Prog := revApp (.hd loop) .nil

end TakeProg

theorem ev_takeP (n : Nat) (ys : List Bool) :
    Ev TakeProg.takeP [V.cons (V.num n) (V.str ys)] (V.str (tkRes n ys)) (16 * n + 20) := by
  have hfr := foldRun_spec
    (fun x acc => eval TakeProg.body (x :: acc :: [V.cons (V.num n) (V.str ys)])) (fun _ => V.nil)
    tkA tkf (fun _ _ => True) 10 n
    (fun _ a _ _ _ => ⟨by simp [TakeProg.body, tkA, tkf, str_hd, str_tl],
      by simp [TakeProg.body, tkA], trivial⟩)
    (List.replicate n ()) 0 ([], ys) (by simp) trivial
  have hl : ((V.num n).elems) = (List.replicate n ()).map (fun _ => V.nil) := V.elems_num n
  have e : V.cons V.nil (V.str ys) = tkA ([], ys) := rfl
  have hloop : Ev (.hd TakeProg.loop) [V.cons (V.num n) (V.str ys)]
      (V.str ((List.replicate n ()).foldl tkf ([], ys)).1) (11 * n + 8) := by
    have h2 := hfr.2
    simp only [List.length_replicate] at h2
    refine ⟨?_, ?_⟩
    · simp only [TakeProg.loop, eval_hd, eval_fold, eval_cons, eval_var, eval_tl, eval_nil,
        List.getD_cons_zero, V.hd_cons, V.tl_cons, hl, e, hfr.1]
      rfl
    · simp only [TakeProg.loop, eval_hd, eval_fold, eval_cons, eval_var, eval_tl, eval_nil,
        List.getD_cons_zero, V.hd_cons, V.tl_cons, hl, e]
      omega
  have h := eval_revApp (.hd TakeProg.loop) .nil [V.cons (V.num n) (V.str ys)] (b := [])
    hloop.1 (by simp)
  have h2 := hloop.2
  refine ⟨?_, ?_⟩
  · simp only [TakeProg.takeP, h, List.append_nil, tkRes]
  · simp only [TakeProg.takeP, h, eval_nil, tk_foldl_length, List.length_nil]
    omega

/-! ### Stage 1: the reader -/

/-- The reader's state, as a tree. The finished clauses are listed last first, and
the literals of each clause last first. -/
def gV (g : Ghost) : V :=
  .cons (phaseV g.ph) (.cons (V.num g.n) (.cons (ofList (g.done.reverse.map (fun cl => clV cl.reverse)))
    (.cons (clV g.cur.reverse) (V.num g.idx))))

namespace ParseProg

-- In the loop body, variable 0 is the bit read and 1 the state.
def st : Prog := .var 1
def bitIn : Prog := .var 0
def ph : Prog := .hd st
def nP : Prog := .hd (.tl st)
def dnP : Prog := .hd (.tl (.tl st))
def cuP : Prog := .hd (.tl (.tl (.tl st)))
def ixP : Prog := .tl (.tl (.tl (.tl st)))
def mk (a b c d e : Prog) : Prog := .cons a (.cons b (.cons c (.cons d e)))
def phH : Prog := .cons .nil .nil
def phLS : Prog := .cons .nil Prog.tt
def phIDX : Prog := .cons Prog.tt .nil
def phPOL : Prog := .cons Prog.tt Prog.tt

/-- One step of the reader `gstep`. -/
def body : Prog :=
  .ite (.hd ph)
    (.ite (.tl ph)
      (mk phLS nP dnP (.cons (.cons ixP bitIn) cuP) .nil)
      (.ite bitIn (mk phIDX nP dnP cuP (.cons .nil ixP)) (mk phPOL nP dnP cuP ixP)))
    (.ite (.tl ph)
      (.ite bitIn (mk phIDX nP dnP cuP Prog.tt) (mk phLS nP (.cons cuP dnP) .nil .nil))
      (.ite bitIn (mk phH (.cons .nil nP) dnP cuP ixP) (mk phLS nP .nil .nil .nil)))

def init : Prog := mk phH .nil .nil .nil .nil

/-- Stage 1: read u. -/
def parse : Prog := .fold (.var 0) init body

end ParseProg

theorem eval_parse_body (g : Ghost) (b : Bool) (input : V) :
    (eval ParseProg.body [V.bit b, gV g, input]).1 = gV (gstep g b) ∧
    (eval ParseProg.body [V.bit b, gV g, input]).2 ≤ 40 := by
  obtain ⟨ph', n, done, cur, idx⟩ := g
  cases ph' <;> cases b <;>
    simp [ParseProg.body, ParseProg.st, ParseProg.bitIn, ParseProg.ph, ParseProg.nP,
      ParseProg.dnP, ParseProg.cuP, ParseProg.ixP, ParseProg.mk, ParseProg.phH, ParseProg.phLS,
      ParseProg.phIDX, ParseProg.phPOL, Prog.tt, gV, gstep, phaseV, clV, ofList, litV]

theorem ev_parse (u : List Bool) :
    Ev ParseProg.parse [V.str u] (gV (u.foldl gstep g0)) (41 * u.length + 20) := by
  have hloop := foldRun_spec (fun x acc => eval ParseProg.body (x :: acc :: [V.str u]))
    V.bit gV gstep (fun _ _ => True) 40 u.length
    (fun _ a x _ _ => ⟨(eval_parse_body a x _).1, (eval_parse_body a x _).2, trivial⟩)
    u 0 g0 (by simp) trivial
  have hinit : eval ParseProg.init [V.str u] = (gV g0, 11) := by
    simp [ParseProg.init, ParseProg.mk, ParseProg.phH, gV, g0, phaseV, clV, ofList]
  have := hloop.2
  refine ⟨?_, ?_⟩
  · simp only [ParseProg.parse, eval_fold, eval_var, List.getD_cons_zero, V.elems_str, hinit]
    exact hloop.1
  · simp only [ParseProg.parse, eval_fold, eval_var, List.getD_cons_zero, V.elems_str, hinit]
    rw [Nat.mul_succ] at this
    omega

/-! ### Stage 2: writing the guarded formula -/

/-- The encoding of a moved-up literal: ones(i+1) 0 b. -/
def encLitP (l : Prog) : Prog := .cons Prog.tt (app (onesOf (.hd l)) (.cons .nil (.cons (.tl l) .nil)))

theorem ev_encLitP {lp : Prog} {ρ : List V} {c : Nat} {l : Lit Nat} (h : Ev lp ρ (litV l) c) :
    Ev (encLitP lp) ρ (V.str (encLit (sh l))) (2 * c + 14 * l.1 + 20) := by
  have h1 : Ev (.hd lp) ρ (V.num l.1) (c + 1) := ev_hd h
  have h2 := ev_onesOf h1
  rw [V.elems_num, List.length_map, List.length_replicate] at h2
  have h3 : Ev (.cons .nil (.cons (.tl lp) .nil)) ρ (V.str [false, l.2]) (c + 5) :=
    (ev_cons (ev_nil ρ) (ev_cons (ev_tl h) (ev_nil ρ))).mono (by omega)
  have h4 := ev_app h2 h3
  have h5 := ev_cons (ev_tt ρ) h4
  exact h5.mono (by simp only [ones_length]; omega)

/-- The encoding of the first literal of a clause, moved up, or nothing. -/
def optEnc : Clause Nat → List Bool
  | [] => []
  | l :: _ => encLit (sh l)

theorem optEnc_length (R : Clause Nat) (M : Nat) (hM : ∀ l ∈ R, l.1 ≤ M) :
    (optEnc R).length ≤ M + 3 := by
  cases R with
  | nil => simp [optEnc]
  | cons l R => simp [optEnc, encLit_length, sh]; have := hM l (List.mem_cons_self ..); omega

def optLit (x : Prog) : Prog := .ite x (encLitP (.hd x)) .nil

theorem ev_optLit {xp : Prog} {ρ : List V} {c M : Nat} {R : Clause Nat} (h : Ev xp ρ (clV R) c)
    (hM : ∀ l ∈ R, l.1 ≤ M) : Ev (optLit xp) ρ (V.str (optEnc R)) (3 * c + 14 * M + 25) := by
  cases R with
  | nil => exact (ev_ite_e h rfl (ev_nil ρ)).mono (by omega)
  | cons l R =>
    have h1 : Ev (.hd xp) ρ (litV l) (c + 1) := ev_hd h
    have := hM l (List.mem_cons_self ..)
    exact (ev_ite_t h rfl (ev_encLitP h1)).mono (by omega)

theorem encClause_clA (L i : Nat) (R : Clause Nat) :
    encClause (clA L i R) = (ones (L + 2 + i) ++ [false, true]) ++ (optEnc R ++ (optEnc R.tail ++ [false])) := by
  rcases R with _ | ⟨a, _ | ⟨b, R⟩⟩ <;> simp [encClause, clA, optEnc, encLit]

theorem encClause_clB (L i : Nat) (R : Clause Nat) :
    encClause (clB L i R) =
      (ones (L + 2 + i) ++ [false, false]) ++ (optEnc R.tail.tail ++ [true, false, true, false]) := by
  rcases R with _ | ⟨a, _ | ⟨b, _ | ⟨c, R⟩⟩⟩ <;> simp [encClause, clB, optEnc, encLit, ones]

namespace BuildProg

-- In the loop body, variable 0 is the clause and 1 the accumulator (zs, out).
def zsP : Prog := .hd (.var 1)
def outP : Prog := .tl (.var 1)
def Rp : Prog := .var 0

def encAP : Prog :=
  app (app zsP (strP [false, true])) (app (optLit Rp) (app (optLit (.tl Rp)) (strP [false])))

def encBP : Prog :=
  app (app zsP (strP [false, false])) (app (optLit (.tl (.tl Rp))) (strP [true, false, true, false]))

/-- One clause: write its two guarded clauses in front, and one more 1 on z. -/
def pairBody : Prog := .cons (.cons Prog.tt zsP) (app encAP (app encBP outP))

/-- The loop over the finished clauses. Variable 0 is the input (state, u). -/
def loop : Prog :=
  .fold (.hd (.tl (.tl (.hd (.var 0)))))
    (.cons (.cons Prog.tt (.cons Prog.tt (onesOf (.tl (.var 0))))) .nil) pairBody

/-- Stage 2: the encoding of the guarded formula. -/
def buildP : Prog := .letE loop (app (.tl (.hd (.var 0))) (.cons .nil (.tl (.var 0))))

end BuildProg

/-- The accumulator of stage 2: the current z in unary, and the clauses written. -/
def accV (z : Nat) (out : List Bool) : V := .cons (V.str (ones z)) (V.str out)

/-- One step of stage 2, on lists. -/
def bstep (L : Nat) (a : Nat × List Bool) (R : Clause Nat) : Nat × List Bool :=
  (a.1 + 1, encClause (clA L a.1 R) ++ encClause (clB L a.1 R) ++ a.2)

theorem bstep_foldl (L : Nat) : ∀ (Rs : List (Clause Nat)) (i : Nat) (out : List Bool),
    Rs.foldl (bstep L) (i, out) = (i + Rs.length, (gcls L i Rs).flatMap encClause ++ out)
  | [], i, out => by simp [gcls]
  | R :: Rs, i, out => by
    rw [List.foldl_cons]
    simp only [bstep]
    rw [bstep_foldl L Rs (i + 1)]
    simp [gcls, List.flatMap_append]
    omega

theorem ev_pairBody (L i M : Nat) (R : Clause Nat) (out : List Bool) (input : V)
    (hM : ∀ l ∈ R, l.1 ≤ M) :
    Ev BuildProg.pairBody [clV R, accV (L + 2 + i) out, input]
      (accV (L + 2 + (i + 1)) (encClause (clA L i R) ++ encClause (clB L i R) ++ out))
      (100 * (L + i + M) + 600) := by
  let ρ := [clV R, accV (L + 2 + i) out, input]
  have hz : Ev BuildProg.zsP ρ (V.str (ones (L + 2 + i))) 2 := ev_hd (ev_var 1 ρ)
  have ho : Ev BuildProg.outP ρ (V.str out) 2 := ev_tl (ev_var 1 ρ)
  have hR : Ev BuildProg.Rp ρ (clV R) 1 := ev_var 0 ρ
  have hR1 : Ev (.tl BuildProg.Rp) ρ (clV R.tail) 2 := by
    have := ev_tl hR; rw [clV_tl] at this; exact this
  have hR2 : Ev (.tl (.tl BuildProg.Rp)) ρ (clV R.tail.tail) 3 := by
    have := ev_tl hR1; rw [clV_tl] at this; exact this
  have hM1 : ∀ l ∈ R.tail, l.1 ≤ M := fun l hl => hM l (List.mem_of_mem_tail hl)
  have hM2 : ∀ l ∈ R.tail.tail, l.1 ≤ M := fun l hl => hM1 l (List.mem_of_mem_tail hl)
  have o0 := optEnc_length R M hM
  have o1 := optEnc_length R.tail M hM1
  have o2 := optEnc_length R.tail.tail M hM2
  have hA := ev_app (ev_app hz (ev_strP ρ [false, true]))
    (ev_app (ev_optLit hR hM) (ev_app (ev_optLit hR1 hM1) (ev_strP ρ [false])))
  have hB := ev_app (ev_app hz (ev_strP ρ [false, false]))
    (ev_app (ev_optLit hR2 hM2) (ev_strP ρ [true, false, true, false]))
  have hAll := ev_cons (ev_cons (ev_tt ρ) hz) (ev_app hA (ev_app hB ho))
  have e1 : L + 2 + (i + 1) = (L + 2 + i) + 1 := by omega
  show Ev BuildProg.pairBody ρ _ _
  have hAll' : Ev BuildProg.pairBody ρ _ _ := hAll
  refine ⟨?_, ?_⟩
  · rw [hAll'.1, accV, e1, ones_succ', encClause_clA, encClause_clB]
    simp
  · refine Nat.le_trans hAll.2 ?_
    simp only [List.length_append, ones_length, List.length_cons, List.length_nil]
    omega

/-- The finished clauses as the program lists them. -/
def RsOf (g : Ghost) : List (Clause Nat) := g.done.reverse.map List.reverse

/-- The variables of stage 2: the input (state, u). -/
def ρB (g : Ghost) (u : List Bool) : List V := [V.cons (gV g) (V.str u)]

/-- The accumulator after the loop of stage 2. -/
def accEnd (g : Ghost) (u : List Bool) : V :=
  accV (u.length + 2 + (0 + (RsOf g).length)) ((gcls u.length 0 (RsOf g)).flatMap encClause ++ [])

theorem ev_build (g : Ghost) (u : List Bool) (hRs : ∀ R ∈ RsOf g, ∀ l ∈ R, l.1 ≤ u.length)
    (hm : (RsOf g).length ≤ u.length) :
    Ev BuildProg.buildP [V.cons (gV g) (V.str u)] (V.str (encode (guard u.length (RsOf g))))
      (1000 * ((u.length + 1) * (u.length + 1))) := by
  show Ev BuildProg.buildP (ρB g u) _ _
  have hdn : Ev (.hd (.tl (.tl (.hd (.var 0))))) (ρB g u) (ofList ((RsOf g).map clV)) 5 := by
    have h := ev_hd (ev_tl (ev_tl (ev_hd (ev_var 0 (ρB g u)))))
    have e : ofList ((RsOf g).map clV) = ofList (g.done.reverse.map (fun cl => clV cl.reverse)) := by
      simp [RsOf, List.map_map, Function.comp_def]
    rw [e]; exact h
  have hu : Ev (.tl (.var 0)) (ρB g u) (V.str u) 2 := ev_tl (ev_var 0 (ρB g u))
  have h1 := ev_onesOf hu
  rw [V.elems_str, List.length_map] at h1
  have hzs : Ev (.cons (.cons Prog.tt (.cons Prog.tt (onesOf (.tl (.var 0))))) .nil) (ρB g u)
      (accV (u.length + 2 + 0) []) (6 * u.length + 15) :=
    (ev_cons (ev_cons (ev_tt _) (ev_cons (ev_tt _) h1)) (ev_nil _)).mono (by omega)
  -- the loop
  have hfr := foldRun_spec' (fun x acc => eval BuildProg.pairBody (x :: acc :: ρB g u)) clV
    (fun a => accV (u.length + 2 + a.1) a.2) (bstep u.length) (fun i a => a.1 = i)
    (fun R => ∀ l ∈ R, l.1 ≤ u.length)
    (100 * (u.length + (RsOf g).length + u.length) + 600) (RsOf g).length
    (fun i a R hi hP hQ => by
      have h := ev_pairBody u.length a.1 u.length R a.2 (V.cons (gV g) (V.str u)) hQ
      refine ⟨h.1, Nat.le_trans h.2 ?_, by simp [bstep, hP]⟩
      rw [hP]; omega)
    (RsOf g) 0 (0, []) (by simp) rfl hRs
  rw [bstep_foldl] at hfr
  dsimp only at hfr
  have hloop : Ev BuildProg.loop (ρB g u) (accEnd g u)
      (5 + (6 * u.length + 15) +
        (RsOf g).length * (100 * (u.length + (RsOf g).length + u.length) + 600 + 1) + 1) := by
    have h2 := hfr.2
    have h3 := hdn.2
    have h4 := hzs.2
    refine ⟨?_, ?_⟩
    · simp only [BuildProg.loop, eval_fold, hdn.1, hzs.1, elems_ofList]
      exact hfr.1
    · simp only [BuildProg.loop, eval_fold, hdn.1, hzs.1, elems_ofList]
      omega
  -- the header
  have hv0 : Ev (.var 0) (accEnd g u :: ρB g u) (accEnd g u) 1 := ev_var 0 _
  have e2 : u.length + 2 + (0 + (RsOf g).length) = (u.length + 1 + (RsOf g).length) + 1 := by
    omega
  have hhd' : Ev (.tl (.hd (.var 0))) (accEnd g u :: ρB g u)
      (V.str (ones (u.length + 1 + (RsOf g).length))) 3 := by
    have h := ev_tl (ev_hd hv0)
    have e3 : (accEnd g u).hd.tl = V.str (ones (u.length + 1 + (RsOf g).length)) := by
      simp only [accEnd, accV, V.hd_cons]
      rw [e2, ones_succ', V.str_cons, V.tl_cons]
    exact ⟨h.1.trans e3, h.2⟩
  have hrest : Ev (.cons .nil (.tl (.var 0))) (accEnd g u :: ρB g u)
      (V.str (false :: ((gcls u.length 0 (RsOf g)).flatMap encClause ++ []))) 4 :=
    ev_cons (ev_nil _) (ev_tl hv0)
  have hfin := ev_app hhd' hrest
  have hall := ev_letE hloop hfin
  have hall' : Ev BuildProg.buildP (ρB g u) _ _ := hall
  refine ⟨?_, ?_⟩
  · rw [hall'.1]
    simp [encode, guard]
  · refine Nat.le_trans hall'.2 ?_
    simp only [ones_length]
    have k1 : (RsOf g).length * (100 * (u.length + (RsOf g).length + u.length) + 600 + 1) ≤
        u.length * (300 * u.length + 601) :=
      Nat.mul_le_mul hm (by omega)
    have k2 : u.length * (300 * u.length + 601) = 300 * (u.length * u.length) + 601 * u.length := by
      rw [Nat.mul_add, Nat.mul_comm u.length (300 * u.length), Nat.mul_assoc]; omega
    have k3 : (u.length + 1) * (u.length + 1) = u.length * u.length + 2 * u.length + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [k3]
    omega

/-! ### What the reader gives on any input -/

theorem vinv_run : ∀ (s : List Bool) (g : Ghost), VInv g → VInv (s.foldl gstep g)
  | [], _, h => h
  | b :: s, g, h => vinv_run s (gstep g b) (vinv_step g b h)

theorem len_le_flatMap {α β : Type} (f : α → List β) (x : α) :
    ∀ xs : List α, x ∈ xs → (f x).length ≤ (xs.flatMap f).length
  | [], h => by simp at h
  | y :: xs, h => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := len_le_flatMap f x xs h; omega

theorem length_le_flatMap {α β : Type} (f : α → List β) (hf : ∀ x, 1 ≤ (f x).length) :
    ∀ xs : List α, xs.length ≤ (xs.flatMap f).length
  | [] => by simp
  | y :: xs => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := length_le_flatMap f hf xs; have := hf y; omega

theorem encClause_length_pos (cl : Clause Nat) : 1 ≤ (encClause cl).length := by
  show 1 ≤ (cl.flatMap encLit ++ [false]).length
  rw [List.length_append]; simp

theorem lit_le_encClause (cl : Clause Nat) (l : Lit Nat) (hl : l ∈ cl) :
    l.1 + 2 ≤ (encClause cl).length := by
  have h1 := len_le_flatMap encLit l cl hl
  rw [encLit_length] at h1
  show l.1 + 2 ≤ (cl.flatMap encLit ++ [false]).length
  rw [List.length_append, List.length_singleton]; omega

/-- The reader's state after any input u: n, the number of finished clauses, and
their variables are at most |u|, and the variables are at least 1. -/
theorem reader_bounds (u : List Bool) :
    let g := u.foldl gstep g0
    g.n ≤ u.length ∧ g.done.length ≤ u.length ∧
      (∀ cl ∈ g.done, ∀ l ∈ cl, 1 ≤ l.1 ∧ l.1 ≤ u.length) := by
  intro g
  have hr := render_run u g0
  rw [render_g0, List.nil_append] at hr
  have hv := vinv_run u g0 vinv_g0
  have hpos := (ginv_run u g0 ginv_g0).1
  change render g = u at hr
  change VInv g at hv
  change ∀ cl ∈ g.done, ∀ l ∈ cl, 1 ≤ l.1 at hpos
  have key : g.ph ≠ .H → g.n + 1 + (g.done.flatMap encClause).length ≤ u.length := by
    intro hph
    rw [← hr]
    obtain ⟨ph', n, done, cur, idx⟩ := g
    cases ph' with
    | H => exact absurd rfl hph
    | _ => simp only [render, List.length_append, ones_length, List.length_cons, List.length_nil]; omega
  cases hph : g.ph with
  | H =>
    have hd := (hv.2 hph).1
    have hn : g.n = u.length := by
      rw [← hr]; obtain ⟨ph', n, done, cur, idx⟩ := g; simp at hph; subst hph; simp [render, ones_length]
    refine ⟨by omega, by rw [hd]; simp, by rw [hd]; simp⟩
  | _ =>
    have k := key (by rw [hph]; decide)
    have k2 := length_le_flatMap encClause encClause_length_pos g.done
    refine ⟨by omega, by omega, fun cl hcl l hl => ⟨hpos cl hcl l hl, ?_⟩⟩
    have := lit_le_encClause cl l hl
    have := len_le_flatMap encClause cl g.done hcl
    omega

theorem rsOf_mem {g : Ghost} {R : Clause Nat} (h : R ∈ RsOf g) : ∃ cl ∈ g.done, R = cl.reverse := by
  simp only [RsOf, List.mem_map, List.mem_reverse] at h
  obtain ⟨cl, hcl, rfl⟩ := h
  exact ⟨cl, hcl, rfl⟩

/-! ### Stages 3 to 5: the decider -/

/-- The decider for 3-SAT built from the producer `p`. -/
def decider (p : Prog) : Prog :=
  .letE ParseProg.parse
    (.letE (.call BuildProg.buildP (.cons (.var 0) (.var 1)))
      (.letE (.call p (.var 0))
        (.letE (.call TakeProg.takeP (.cons (.hd (.tl (.var 2))) (.tl (.var 0))))
          (.call VerifierProg.verifier (.cons (.var 4) (.var 0))))))

section decider
variable {S : Type} [DecidableEq S]

theorem guard_presented (hinf : ∀ l : List S, ∃ s, s ∉ l) (u : List Bool) :
    let g := u.foldl gstep g0
    ∃ (x : SiteContext S) (o : Presentation x), presented x o = guard u.length (RsOf g) := by
  intro g
  obtain ⟨_, _, hb⟩ := reader_bounds u
  have hRs : ∀ R ∈ RsOf g, ∀ l ∈ R, l.1 ≤ u.length := by
    intro R hR l hl
    obtain ⟨cl, hcl, rfl⟩ := rsOf_mem hR
    exact (hb cl hcl l (List.mem_reverse.mp hl)).2
  exact presented_surj hinf _ (guard_wf _ hRs) (gcls_nodup 0 _) ⟨_, guard_sat _⟩

/-- The decider's run on u, given a producer that reaches every site context. -/
theorem ev_decider (hinf : ∀ l : List S, ∃ s, s ∉ l) (p : Prog) (k : Nat)
    (hp : ∀ (x : SiteContext S) (o : Presentation x), Reaches p k x o) (u : List Bool) :
    let g := u.foldl gstep g0
    let ψ := guard u.length (RsOf g)
    Ev (decider p) [V.str u]
      (V.bit (accept (flagsOf (tkRes g.n (ystar ψ).tail) g)))
      ((41 * u.length + 20) + 1000 * ((u.length + 1) * (u.length + 1)) + (ψ.n ^ k + k) +
        (16 * g.n + 20) + (61 * u.length + 50) + 40) := by
  intro g ψ
  obtain ⟨hn, hm, hb⟩ := reader_bounds u
  have hRs : ∀ R ∈ RsOf g, ∀ l ∈ R, l.1 ≤ u.length := by
    intro R hR l hl
    obtain ⟨cl, hcl, rfl⟩ := rsOf_mem hR
    exact (hb cl hcl l (List.mem_reverse.mp hl)).2
  have hmR : (RsOf g).length ≤ u.length := by simp [RsOf]; exact hm
  -- stage 1
  have h1 := ev_parse u
  -- stage 2
  let ρ1 := [gV g, V.str u]
  have h2 : Ev (.call BuildProg.buildP (.cons (.var 0) (.var 1))) ρ1 (V.str (encode ψ))
      (3 + 1000 * ((u.length + 1) * (u.length + 1)) + 1) :=
    ev_call (ev_cons (ev_var 0 ρ1) (ev_var 1 ρ1)) (ev_build g u hRs hmR)
  -- stage 3
  obtain ⟨x, o, hxo⟩ := guard_presented hinf u
  have hpe : Ev p [V.str (encode ψ)] (V.str (ystar ψ)) (ψ.n ^ k + k) := by
    have r := hp x o
    rw [Reaches, outcome_word_eq, hxo] at r
    exact r
  let ρ2 := V.str (encode ψ) :: ρ1
  have h3 : Ev (.call p (.var 0)) ρ2 (V.str (ystar ψ)) (1 + (ψ.n ^ k + k) + 1) :=
    ev_call (ev_var 0 ρ2) hpe
  -- stage 4
  let ρ3 := V.str (ystar ψ) :: ρ2
  have hin : Ev (.cons (.hd (.tl (.var 2))) (.tl (.var 0))) ρ3
      (V.cons (V.num g.n) (V.str (ystar ψ).tail)) 6 := by
    have h := ev_cons (ev_hd (ev_tl (ev_var 2 ρ3))) (ev_tl (ev_var 0 ρ3))
    refine ⟨?_, Nat.le_trans h.2 (by omega)⟩
    rw [h.1]; simp [ρ3, ρ2, ρ1, gV, str_tl]
  have h4 := ev_call hin (ev_takeP g.n (ystar ψ).tail)
  -- stage 5
  let ρ4 := V.str (tkRes g.n (ystar ψ).tail) :: ρ3
  have hv := eval_verifier u (tkRes g.n (ystar ψ).tail)
  have h5 : Ev (.call VerifierProg.verifier (.cons (.var 4) (.var 0))) ρ4
      (V.bit (accept (flagsOf (tkRes g.n (ystar ψ).tail) g))) (3 + (61 * u.length + 50) + 1) :=
    ev_call (ev_cons (ev_var 4 ρ4) (ev_var 0 ρ4)) ⟨hv.1, hv.2⟩
  have hall := ev_letE h1 (ev_letE h2 (ev_letE h3 (ev_letE h4 h5)))
  exact hall.mono (by omega)

/-- The decider accepts exactly the encodings of satisfiable formulas. -/
theorem decider_correct (u : List Bool) :
    let g := u.foldl gstep g0
    let ψ := guard u.length (RsOf g)
    accept (flagsOf (tkRes g.n (ystar ψ).tail) g) = true ↔ ThreeSAT u := by
  intro g ψ
  rw [accept_iff]
  constructor
  · rintro ⟨φ, hwf, hs, he⟩
    exact ⟨φ, hwf, ⟨_, hs⟩, he⟩
  · rintro ⟨φ, hwf, ⟨w, hw⟩, rfl⟩
    have hg : g = ⟨.LS, φ.n, φ.cls, [], 0⟩ := run_encode φ (wf_pos hwf)
    have hRs : RsOf g = φ.cls.reverse.map List.reverse := by rw [hg]; rfl
    have hnL : φ.n ≤ (encode φ).length := by
      have := (reader_bounds (encode φ)).1
      change g.n ≤ _ at this
      rw [hg] at this; exact this
    have hwL : w.length ≤ (encode φ).length := by rw [hw.1]; exact hnL
    -- clauses as the program lists them
    have hmem : ∀ R ∈ RsOf g, ∃ cl ∈ φ.cls, R = cl.reverse := by
      intro R hR; rw [hRs] at hR
      simp only [List.mem_map, List.mem_reverse] at hR
      obtain ⟨cl, hcl, rfl⟩ := hR
      exact ⟨cl, hcl, rfl⟩
    have hlen : ∀ R ∈ RsOf g, R.length ≤ 3 := by
      intro R hR; obtain ⟨cl, hcl, rfl⟩ := hmem R hR; rw [List.length_reverse]; exact (hwf cl hcl).1
    have hsatR : ∀ R ∈ RsOf g, ∃ l ∈ R, SatLit w l := by
      intro R hR; obtain ⟨cl, hcl, rfl⟩ := hmem R hR
      obtain ⟨l, hl, hs⟩ := hw.2 cl hcl
      exact ⟨l, List.mem_reverse.mpr hl, hs⟩
    have hpos : ∀ R ∈ RsOf g, ∀ l ∈ R, 1 ≤ l.1 := by
      intro R hR l hl; obtain ⟨cl, hcl, rfl⟩ := hmem R hR
      exact ((hwf cl hcl).2 l (List.mem_reverse.mp hl)).1
    -- y*(ψ) begins with 0
    obtain ⟨W, hW⟩ := guard_sat_false (L := (encode φ).length) (RsOf g) hlen w hsatR hwL
    have hys := ystar_satisfies ⟨_, hW⟩
    have hyl := ystar_length ψ
    obtain ⟨y', hy'⟩ : ∃ y', ystar ψ = false :: y' := by
      cases hy : ystar ψ with
      | nil =>
        rw [hy] at hyl
        have e : ψ.n = (encode φ).length + 1 + (RsOf g).length := rfl
        simp only [List.length_nil] at hyl; exfalso; omega
      | cons b y' =>
        refine ⟨y', ?_⟩
        cases b with
        | false => rfl
        | true =>
          exfalso
          have hne : false :: W ≠ ystar ψ := by
            rw [hy]; intro h; exact Bool.noConfusion (List.cons.inj h).1
          have hlt := ystar_precedes (false :: W) hW hne
          rw [hy] at hlt
          simp only [LexLt] at hlt
          rcases hlt with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Bool.noConfusion h
    rw [hy'] at hys
    have hcl := sat_of_guard (RsOf g) hpos y' hys
    -- the bits for φ's variables
    have hy'l : φ.n ≤ y'.length := by
      have := hyl; rw [hy'] at this
      have e : ψ.n = (encode φ).length + 1 + (RsOf g).length := rfl
      simp only [List.length_cons] at this; omega
    have hg' : g.n = φ.n := by rw [hg]
    refine ⟨φ, hwf, ?_, rfl⟩
    rw [hg', hy', List.tail_cons, tkRes_eq _ _ hy'l]
    refine ⟨by rw [List.length_take]; omega, fun cl hcl' => ?_⟩
    have hR : cl.reverse ∈ RsOf g := by
      rw [hRs]; exact List.mem_map_of_mem (List.mem_reverse.mpr hcl')
    obtain ⟨l, hl, hs⟩ := hcl _ hR
    have hl' := List.mem_reverse.mp hl
    refine ⟨l, hl', hs.1, ?_⟩
    have := ((hwf cl hcl').2 l hl').2
    have hlt : l.1 - 1 < φ.n := by have := hs.1; omega
    have hlt' : l.1 - 1 < g.n := by rw [hg']; exact hlt
    rw [List.getElem?_take_of_lt hlt]; exact hs.2

end decider

end RouteB

open RouteB

section results
variable {S : Type} [DecidableEq S]

/-- The converse of Steps 1 and 3: with unboundedly many sites (S1), a producer that
reaches the outcome of every site context under every presentation gives a
polynomial-time decider for 3-SAT. -/
theorem threeSAT_inP_of_producer (hinf : ∀ l : List S, ∃ s, s ∉ l) (p : Prog) (k : Nat)
    (hp : ∀ (x : SiteContext S) (o : Presentation x), Reaches p k x o) : InP ThreeSAT := by
  let C := 1300 + 2 ^ k + k
  refine ⟨decider p, C * 2 ^ (k + 2) + 2 * (k + 2), fun u => ⟨?_, ?_⟩⟩
  · rw [(ev_decider hinf p k hp u).1, V.isCons_bit]
    exact decider_correct u
  · apply poly_final C (k + 2) u.length
    refine Nat.le_trans (ev_decider hinf p k hp u).2 ?_
    obtain ⟨hn, hm, _⟩ := reader_bounds u
    obtain ⟨N, hNdef⟩ : ∃ N, N = u.length + 1 := ⟨_, rfl⟩
    rw [← hNdef]
    have hN : 1 ≤ N := by omega
    have hNk : N ^ 2 ≤ N ^ (k + 2) := Nat.pow_le_pow_right hN (by omega)
    have hN1 : N ≤ N ^ (k + 2) := by
      have := Nat.pow_le_pow_right hN (show 1 ≤ k + 2 by omega); simpa using this
    have hNk' : N ^ k ≤ N ^ (k + 2) := Nat.pow_le_pow_right hN (by omega)
    have h1 : 1 ≤ N ^ (k + 2) := one_le_pow hN _
    have hψ : (RouteB.guard u.length (RsOf (u.foldl gstep g0))).n ≤ 2 * N := by
      show u.length + 1 + (RsOf (u.foldl gstep g0)).length ≤ 2 * N
      simp only [RsOf, List.length_map, List.length_reverse]; omega
    have hpow : (RouteB.guard u.length (RsOf (u.foldl gstep g0))).n ^ k ≤ 2 ^ k * N ^ (k + 2) := by
      calc _ ≤ (2 * N) ^ k := Nat.pow_le_pow_left hψ k
        _ = 2 ^ k * N ^ k := Nat.mul_pow 2 N k
        _ ≤ 2 ^ k * N ^ (k + 2) := Nat.mul_le_mul_left _ hNk'
    have hsq : N * N = N ^ 2 := (Nat.pow_two N).symm
    have hk : k ≤ k * N ^ (k + 2) := by
      have := Nat.mul_le_mul_left k h1; simpa using this
    rw [hsq]
    have hC : C * N ^ (k + 2) = 1300 * N ^ (k + 2) + 2 ^ k * N ^ (k + 2) + k * N ^ (k + 2) := by
      simp only [C, Nat.add_mul]
    rw [hC]
    have : 1000 * N ^ 2 ≤ 1000 * N ^ (k + 2) := Nat.mul_le_mul_left _ hNk
    omega
/-- Item 1 of Theorem 4.1: with unboundedly many sites (S1), no producer reaches
the outcome of every site context under every presentation exactly when 3-SAT is not
in P. No excluded middle is used. -/
theorem pneNPWithSites_iff (hinf : ∀ l : List S, ∃ s, s ∉ l) :
    PneNPWithSites S ↔ ¬ InP ThreeSAT :=
  ⟨step3, fun h ⟨p, k, hp⟩ => h (threeSAT_inP_of_producer hinf p k hp)⟩

/-- Theorem 4.3, (1) ⟺ (2): with unboundedly many sites (S1), Ax₇⁺ holds exactly when
3-SAT is not in P. Excluded middle, part of the logic of RM, is a hypothesis, because
Lean derives it from the axiom of choice, and Axiom 7 admits no choice principle. -/
theorem ax7Plus_iff (hinf : ∀ l : List S, ∃ s, s ∉ l) (em : ∀ q : Prop, q ∨ ¬ q) :
    Ax7Plus S ↔ ¬ InP ThreeSAT := by
  refine ⟨fun hA => step3 (step1 hA), fun h p k => ?_⟩
  rcases em (∃ (x : SiteContext S) (o : Presentation x), ¬ Reaches p k x o) with h1 | h1
  · exact h1
  · exfalso
    apply h
    apply threeSAT_inP_of_producer hinf p k
    intro x o
    rcases em (Reaches p k x o) with h2 | h2
    · exact h2
    · exact absurd ⟨x, o, h2⟩ h1

end results

end PvsNP