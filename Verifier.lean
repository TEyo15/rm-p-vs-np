/-
  P ≠ NP and NP ≠ coNP in Relational Mathematics, Lean file 6 of 10: 3-SAT is in NP (Theorem 4.1, Step 2).

  The verifier reads the pair (u, w) in one pass over u. It keeps five flags:
  where it is in the encoding, a pointer into w, whether the current clause is
  satisfied so far, how many literals the current clause has, and whether every
  check so far has passed. The flags are proved to be a function of the reader's
  state (`flagsOf`), and the reader rebuilds the string it has read (`render`),
  so the verifier accepts exactly the pairs (encode φ, w) with w satisfying φ.
-/
import PvsNP.Machine

namespace PvsNP

/-- The verifier's flags. -/
structure Flags where
  ph : Phase
  wp : List Bool
  csat : Bool
  cnt : Nat
  ok : Bool

/-- One step of the verifier, for the certificate `w`. -/
def fstep (w : List Bool) (f : Flags) (b : Bool) : Flags :=
  match f.ph, b with
  | .H, true =>
    match f.wp with
    | [] => { f with ok := false }
    | _ :: t => { f with wp := t }
  | .H, false => { f with ph := .LS, wp := [], csat := false, cnt := 0, ok := f.ok && f.wp.isEmpty }
  | .LS, false => { f with csat := false, cnt := 0, ok := f.ok && (f.csat && Nat.ble f.cnt 3) }
  | .LS, true => { f with ph := .IDX, wp := w }
  | .IDX, true => { f with wp := f.wp.tail }
  | .IDX, false => { f with ph := .POL }
  | .POL, b =>
    match f.wp with
    | [] => { f with ph := .LS, cnt := f.cnt + 1, ok := false }
    | x :: _ => { f with ph := .LS, wp := [], csat := f.csat || (x == b), cnt := f.cnt + 1 }

/-- The phase test of `accept`. -/
def Phase.isLS : Phase → Bool
  | .LS => true
  | _ => false

/-- The verifier accepts when the input ended at a clause boundary and every check passed. -/
def accept (f : Flags) : Bool := f.ph.isLS && (Nat.beq f.cnt 0 && f.ok)

/-- A clause passes: at most three literals, one satisfied by w, all variables at most |w|. -/
def clauseOK (w : List Bool) (cl : Clause Nat) : Bool :=
  Nat.ble cl.length 3 && (cl.any (satLitB w) && cl.all (fun l => Nat.ble l.1 w.length))

/-- The flags as a function of the reader's state. -/
def flagsOf (w : List Bool) (g : Ghost) : Flags where
  ph := g.ph
  wp := match g.ph with
    | .H => w.drop g.n
    | .LS => []
    | .IDX => w.drop (g.idx - 1)
    | .POL => w.drop (g.idx - 1)
  csat := g.cur.any (satLitB w)
  cnt := g.cur.length
  ok := (match g.ph with
    | .H => Nat.ble g.n w.length
    | _ => Nat.beq g.n w.length) &&
      (g.done.all (clauseOK w) && g.cur.all (fun l => Nat.ble l.1 w.length))

/-- The reader's invariant used here: indices at least 1, and nothing read in the header. -/
def VInv (g : Ghost) : Prop := GInv g ∧ (g.ph = .H → g.done = [] ∧ g.cur = [])

theorem vinv_step (g : Ghost) (b : Bool) (h : VInv g) : VInv (gstep g b) := by
  refine ⟨ginv_step g b h.1, ?_⟩
  obtain ⟨_, h2⟩ := h
  cases g with
  | mk ph n done cur idx =>
    cases ph <;> cases b <;> simp only [gstep] <;> intro hph <;> simp_all

theorem vinv_g0 : VInv g0 := ⟨ginv_g0, fun _ => ⟨rfl, rfl⟩⟩

/-! Small facts about `Nat.ble` and `Nat.beq`, the tests of `≤` and `=` on numbers. -/

theorem ble_true {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem ble_false {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem beq_true {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  cases hb : Nat.beq a b
  · exact absurd h (Nat.ne_of_beq_eq_false hb)
  · rfl

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_zero (n : Nat) : Nat.ble 0 n = true := ble_true (Nat.zero_le n)

theorem beq_zero_zero : Nat.beq 0 0 = true := rfl

theorem beq_succ_zero (k : Nat) : Nat.beq (k + 1) 0 = false := rfl

theorem ble_and_ble (a b : Nat) : (Nat.ble a b && Nat.ble b a) = Nat.beq a b := by
  rcases Nat.lt_or_ge b a with h | h
  · rw [ble_false (show ¬ a ≤ b by omega), beq_false (show a ≠ b by omega)]; rfl
  · rw [ble_true h]
    rcases Nat.lt_or_ge a b with h' | h'
    · rw [ble_false (show ¬ b ≤ a by omega), beq_false (show a ≠ b by omega)]; rfl
    · rw [ble_true h', beq_true (show a = b by omega)]; rfl

theorem isEmpty_drop (w : List Bool) (n : Nat) : (w.drop n).isEmpty = Nat.ble w.length n := by
  cases h : w.drop n with
  | nil => exact (ble_true (List.drop_eq_nil_iff.mp h)).symm
  | cons x t =>
    have : ¬ w.length ≤ n := fun h' => by rw [List.drop_eq_nil_iff.mpr h'] at h; cases h
    exact (ble_false this).symm

theorem drop_tail_eq (w : List Bool) (i : Nat) (hi : 1 ≤ i) :
    (w.drop (i - 1)).tail = w.drop (i + 1 - 1) := by
  rw [List.tail_drop]; congr 1; omega

theorem satLitB_of_none {w : List Bool} {i : Nat} (b : Bool) (h : w[i - 1]? = none) :
    satLitB w (i, b) = false := by
  cases i with
  | zero => rfl
  | succ k =>
    show (w[k + 1 - 1]? == some b) = false
    rw [h]
    rfl

theorem satLitB_of_some {w : List Bool} {i : Nat} {x : Bool} (b : Bool) (h : w[i - 1]? = some x)
    (hi : i ≠ 0) : satLitB w (i, b) = (x == b) := by
  cases i with
  | zero => exact absurd rfl hi
  | succ k =>
    show (w[k + 1 - 1]? == some b) = (x == b)
    rw [h]
    cases x <;> cases b <;> rfl

theorem Flags.ext' {f g : Flags} (h1 : f.ph = g.ph) (h2 : f.wp = g.wp) (h3 : f.csat = g.csat)
    (h4 : f.cnt = g.cnt) (h5 : f.ok = g.ok) : f = g := by
  cases f; cases g; simp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5; rfl

/-! `fstep` in the two cases that look at the pointer. -/

theorem fstep_H_nil (w : List Bool) (f : Flags) (h1 : f.ph = .H) (h2 : f.wp = []) :
    fstep w f true = { f with ok := false } := by
  cases f with
  | mk ph wp csat cnt ok => simp only at h1 h2; subst h1 h2; rfl

theorem fstep_H_cons (w : List Bool) (f : Flags) (x : Bool) (t : List Bool) (h1 : f.ph = .H)
    (h2 : f.wp = x :: t) : fstep w f true = { f with wp := t } := by
  cases f with
  | mk ph wp csat cnt ok => simp only at h1 h2; subst h1 h2; rfl

theorem fstep_POL_nil (w : List Bool) (f : Flags) (b : Bool) (h1 : f.ph = .POL) (h2 : f.wp = []) :
    fstep w f b = { f with ph := .LS, cnt := f.cnt + 1, ok := false } := by
  cases f with
  | mk ph wp csat cnt ok => simp only at h1 h2; subst h1 h2; cases b <;> rfl

theorem fstep_POL_cons (w : List Bool) (f : Flags) (b x : Bool) (t : List Bool) (h1 : f.ph = .POL)
    (h2 : f.wp = x :: t) :
    fstep w f b = { f with ph := .LS, wp := [], csat := f.csat || (x == b), cnt := f.cnt + 1 } := by
  cases f with
  | mk ph wp csat cnt ok => simp only at h1 h2; subst h1 h2; cases b <;> rfl

/-- One step of the verifier computes the flags of the reader's next state. -/
theorem fstep_flagsOf (w : List Bool) (g : Ghost) (hg : VInv g) (b : Bool) :
    fstep w (flagsOf w g) b = flagsOf w (gstep g b) := by
  obtain ⟨⟨_, _, h3⟩, h4⟩ := hg
  cases g with
  | mk ph n done cur idx =>
    simp only at h3 h4
    cases ph
    · -- H
      obtain ⟨rfl, rfl⟩ := h4 rfl
      cases b
      · -- H, false
        apply Flags.ext'
        · rfl
        · rfl
        · rfl
        · rfl
        · show ((Nat.ble n w.length && true) && (w.drop n).isEmpty) = (Nat.beq n w.length && true)
          rw [Bool.and_true, Bool.and_true, isEmpty_drop, ble_and_ble]
      · -- H, true
        cases hd : w.drop n with
        | nil =>
          have hle : w.length ≤ n := List.drop_eq_nil_iff.mp hd
          rw [fstep_H_nil w (flagsOf w ⟨.H, n, [], [], idx⟩) rfl hd]
          apply Flags.ext'
          · rfl
          · show w.drop n = w.drop (n + 1)
            rw [hd, List.drop_eq_nil_iff.mpr (show w.length ≤ n + 1 by omega)]
          · rfl
          · rfl
          · show false = (Nat.ble (n + 1) w.length && true)
            rw [ble_false (show ¬ n + 1 ≤ w.length by omega)]
            rfl
        | cons x t =>
          have hlt : n < w.length := by
            rcases Nat.lt_or_ge n w.length with h | h
            · exact h
            · rw [List.drop_eq_nil_iff.mpr h] at hd; cases hd
          have ht : w.drop (n + 1) = t := by
            rw [← List.tail_drop, hd]; rfl
          rw [fstep_H_cons w (flagsOf w ⟨.H, n, [], [], idx⟩) x t rfl hd]
          apply Flags.ext'
          · rfl
          · exact ht.symm
          · rfl
          · rfl
          · show (Nat.ble n w.length && true) = (Nat.ble (n + 1) w.length && true)
            rw [ble_true (show n ≤ w.length by omega), ble_true (show n + 1 ≤ w.length by omega)]
    · -- LS
      cases b
      · -- LS, false
        apply Flags.ext'
        · rfl
        · rfl
        · rfl
        · rfl
        · show ((Nat.beq n w.length && (done.all (clauseOK w) &&
              cur.all (fun l => Nat.ble l.1 w.length))) &&
              (cur.any (satLitB w) && Nat.ble cur.length 3)) =
            (Nat.beq n w.length && (List.all (done ++ [cur]) (clauseOK w) && true))
          rw [List.all_append]
          show _ = (Nat.beq n w.length && ((done.all (clauseOK w) &&
            ((Nat.ble cur.length 3 && (cur.any (satLitB w) &&
              cur.all (fun l => Nat.ble l.1 w.length))) && true)) && true))
          generalize Nat.beq n w.length = A
          generalize done.all (clauseOK w) = D
          generalize cur.all (fun l => Nat.ble l.1 w.length) = C
          generalize cur.any (satLitB w) = S
          generalize Nat.ble cur.length 3 = K
          cases A <;> cases D <;> cases C <;> cases S <;> cases K <;> rfl
      · -- LS, true
        apply Flags.ext' <;> rfl
    · -- IDX
      cases b
      · -- IDX, false
        apply Flags.ext' <;> rfl
      · -- IDX, true
        apply Flags.ext'
        · rfl
        · exact drop_tail_eq w idx (h3 (Or.inl rfl))
        · rfl
        · rfl
        · rfl
    · -- POL, b
      have hi : 1 ≤ idx := h3 (Or.inr rfl)
      cases hd : w.drop (idx - 1) with
      | nil =>
        have hle : w.length ≤ idx - 1 := List.drop_eq_nil_iff.mp hd
        have hnone : w[idx - 1]? = none := List.getElem?_eq_none_iff.mpr hle
        rw [fstep_POL_nil w (flagsOf w ⟨.POL, n, done, cur, idx⟩) b rfl hd]
        apply Flags.ext'
        · rfl
        · exact hd
        · show cur.any (satLitB w) = List.any (cur ++ [(idx, b)]) (satLitB w)
          rw [List.any_append]
          show _ = (cur.any (satLitB w) || (satLitB w (idx, b) || false))
          rw [satLitB_of_none b hnone, Bool.or_false, Bool.or_false]
        · show cur.length + 1 = List.length (cur ++ [(idx, b)])
          rw [List.length_append]
          rfl
        · show false = (Nat.beq n w.length && (done.all (clauseOK w) &&
            List.all (cur ++ [(idx, b)]) (fun l => Nat.ble l.1 w.length)))
          rw [List.all_append]
          show false = (Nat.beq n w.length && (done.all (clauseOK w) &&
            (cur.all (fun l => Nat.ble l.1 w.length) && (Nat.ble idx w.length && true))))
          rw [ble_false (show ¬ idx ≤ w.length by omega)]
          simp only [Bool.false_and, Bool.and_false]
      | cons x t =>
        have hx : w[idx - 1]? = some x := by rw [← List.head?_drop, hd]; rfl
        have hlt : idx ≤ w.length := by
          rcases Nat.lt_or_ge (idx - 1) w.length with h | h
          · omega
          · rw [List.drop_eq_nil_iff.mpr h] at hd; cases hd
        have hne : idx ≠ 0 := by omega
        rw [fstep_POL_cons w (flagsOf w ⟨.POL, n, done, cur, idx⟩) b x t rfl hd]
        apply Flags.ext'
        · rfl
        · rfl
        · show (cur.any (satLitB w) || (x == b)) = List.any (cur ++ [(idx, b)]) (satLitB w)
          rw [List.any_append]
          show _ = (cur.any (satLitB w) || (satLitB w (idx, b) || false))
          rw [satLitB_of_some b hx hne, Bool.or_false]
        · show cur.length + 1 = List.length (cur ++ [(idx, b)])
          rw [List.length_append]
          rfl
        · show (Nat.beq n w.length && (done.all (clauseOK w) &&
            cur.all (fun l => Nat.ble l.1 w.length))) =
            (Nat.beq n w.length && (done.all (clauseOK w) &&
            List.all (cur ++ [(idx, b)]) (fun l => Nat.ble l.1 w.length)))
          rw [List.all_append]
          show _ = (Nat.beq n w.length && (done.all (clauseOK w) &&
            (cur.all (fun l => Nat.ble l.1 w.length) && (Nat.ble idx w.length && true))))
          rw [ble_true hlt]
          simp only [Bool.and_true]

theorem run_flags (w : List Bool) : ∀ (s : List Bool) (g : Ghost), VInv g →
    s.foldl (fstep w) (flagsOf w g) = flagsOf w (s.foldl gstep g)
  | [], _, _ => rfl
  | b :: s, g, h => by
    rw [List.foldl_cons, List.foldl_cons, fstep_flagsOf w g h b]
    exact run_flags w s (gstep g b) (vinv_step g b h)

/-- The verifier accepts exactly the pairs (encode φ, w) with φ well formed and w
satisfying φ. -/
theorem accept_iff (s w : List Bool) :
    accept (flagsOf w (s.foldl gstep g0)) = true ↔
      ∃ φ : Formula, φ.WF ∧ Satisfies w φ ∧ encode φ = s := by
  constructor
  · intro hacc
    have hr := render_run s g0
    rw [render_g0, List.nil_append] at hr
    have hinv := ginv_run s g0 ginv_g0
    generalize s.foldl gstep g0 = g at hacc hr hinv
    obtain ⟨hd1, _, _⟩ := hinv
    cases g with
    | mk ph n done cur idx =>
      cases ph
      · exact Bool.noConfusion (hacc : false = true)
      · have h' : (Nat.beq cur.length 0 && (Nat.beq n w.length && (done.all (clauseOK w) &&
            cur.all (fun l => Nat.ble l.1 w.length)))) = true := hacc
        simp only [Bool.and_eq_true] at h'
        obtain ⟨hc0, hn, hdone, _⟩ := h'
        have hcur : cur = [] := by
          cases cur with
          | nil => rfl
          | cons l cur' => exact Bool.noConfusion (hc0 : false = true)
        subst hcur
        have hn' : n = w.length := Nat.eq_of_beq_eq_true hn
        have hcl : ∀ cl ∈ done, clauseOK w cl = true := List.all_eq_true.mp hdone
        refine ⟨⟨n, done⟩, ?_, ?_, ?_⟩
        · intro cl hcl'
          have h := hcl cl hcl'
          simp only [clauseOK, Bool.and_eq_true, List.all_eq_true] at h
          exact ⟨Nat.le_of_ble_eq_true h.1, fun l hl => ⟨hd1 cl hcl' l hl, by
            have := Nat.le_of_ble_eq_true (h.2.2 l hl); show l.1 ≤ n; omega⟩⟩
        · refine ⟨hn'.symm, fun cl hcl' => ?_⟩
          have h := hcl cl hcl'
          simp only [clauseOK, Bool.and_eq_true, List.any_eq_true] at h
          obtain ⟨l, hl, hs⟩ := h.2.1
          exact ⟨l, hl, (satLitB_iff w l).mp hs⟩
        · rw [← hr]; simp [render, encode]
      · exact Bool.noConfusion (hacc : false = true)
      · exact Bool.noConfusion (hacc : false = true)
  · rintro ⟨φ, hwf, hsat, rfl⟩
    rw [run_encode φ (wf_pos hwf)]
    have hall : φ.cls.all (clauseOK w) = true := by
      apply List.all_eq_true.mpr
      intro cl hcl
      obtain ⟨l, hl, hs⟩ := hsat.2 cl hcl
      show (Nat.ble cl.length 3 && (cl.any (satLitB w) &&
        cl.all (fun l => Nat.ble l.1 w.length))) = true
      rw [ble_true (hwf cl hcl).1, List.any_eq_true.mpr ⟨l, hl, (satLitB_iff w l).mpr hs⟩,
        List.all_eq_true.mpr (fun l' hl' => ble_true (by
          have := ((hwf cl hcl).2 l' hl').2; have := hsat.1; omega))]
      rfl
    show (true && (Nat.beq 0 0 && (Nat.beq φ.n w.length && (φ.cls.all (clauseOK w) && true)))) = true
    rw [hall, beq_true hsat.1.symm]
    rfl

/-! ### The verifier as a program -/

def phaseV : Phase → V
  | .H => V.cons .nil .nil
  | .LS => V.cons .nil (V.bit true)
  | .IDX => V.cons (V.bit true) .nil
  | .POL => V.cons (V.bit true) (V.bit true)

def Flags.toV (f : Flags) : V :=
  V.cons (phaseV f.ph) (V.cons (V.str f.wp) (V.cons (V.bit f.csat) (V.cons (V.num f.cnt) (V.bit f.ok))))

namespace VerifierProg
open Prog

-- In the loop body, variable 0 is the bit read, 1 the flags, 2 the input pair (u, w).
def st : Prog := .var 1
def bitIn : Prog := .var 0
def ph : Prog := .hd st
def wp : Prog := .hd (.tl st)
def csat : Prog := .hd (.tl (.tl st))
def cnt : Prog := .hd (.tl (.tl (.tl st)))
def ok : Prog := .tl (.tl (.tl (.tl st)))
def wIn : Prog := .tl (.var 2)
def mk (a b c d e : Prog) : Prog := .cons a (.cons b (.cons c (.cons d e)))
def phH : Prog := .cons .nil .nil
def phLS : Prog := .cons .nil tt
def phIDX : Prog := .cons tt .nil
def phPOL : Prog := .cons tt tt

/-- The loop body: one step of `fstep`. -/
def body : Prog :=
  .ite (.hd ph)
    (.ite (.tl ph)
      (.ite wp
        (mk phLS .nil (orP csat (eqBitP (.hd wp) bitIn)) (.cons .nil cnt) ok)
        (mk phLS .nil csat (.cons .nil cnt) .nil))
      (.ite bitIn
        (mk phIDX (.tl wp) csat cnt ok)
        (mk phPOL wp csat cnt ok)))
    (.ite (.tl ph)
      (.ite bitIn
        (mk phIDX wIn csat cnt ok)
        (mk phLS wp .nil .nil (andP ok (andP csat (notP (.tl (.tl (.tl cnt))))))))
      (.ite bitIn
        (.ite wp (mk phH (.tl wp) csat cnt ok) (mk phH wp csat cnt .nil))
        (mk phLS .nil .nil .nil (andP ok (notP wp)))))

/-- The starting flags: in the header, the pointer at the start of w. -/
def init : Prog := .cons phH (.cons (.tl (.var 0)) (.cons .nil (.cons .nil tt)))

/-- The final test, on the flags (variable 0). -/
def acceptP : Prog :=
  andP (notP (.hd (.hd (.var 0))))
    (andP (.tl (.hd (.var 0))) (andP (notP (.hd (.tl (.tl (.tl (.var 0)))))) (.tl (.tl (.tl (.tl (.var 0)))))))

/-- The verifier: read u with the loop, then test the flags. -/
def verifier : Prog := .letE (.fold (.hd (.var 0)) init body) acceptP

end VerifierProg

open VerifierProg Prog in
theorem eval_body (w : List Bool) (input : V) (hin : input.tl = V.str w) (f : Flags) (b : Bool) :
    (eval body [V.bit b, f.toV, input]).1 = (fstep w f b).toV ∧
    (eval body [V.bit b, f.toV, input]).2 ≤ 60 := by
  obtain ⟨ph', wp', csat', cnt', ok'⟩ := f
  cases hc : Nat.ble cnt' 3 <;> cases ph' <;> cases b
  all_goals first
    | (cases wp' with
       | nil =>
         cases csat' <;> cases ok' <;>
           simp [body, st, bitIn, ph, wp, csat, cnt, ok, wIn, mk, phH, phLS, phIDX, phPOL, tt, notP,
             andP, orP, eqBitP, Flags.toV, phaseV, fstep, hin, V.num_tl3, hc]
       | cons x t =>
         cases x <;> cases csat' <;> cases ok' <;>
           simp [body, st, bitIn, ph, wp, csat, cnt, ok, wIn, mk, phH, phLS, phIDX, phPOL, tt, notP,
             andP, orP, eqBitP, Flags.toV, phaseV, fstep, hin, V.num_tl3, hc])

open VerifierProg Prog in
theorem eval_acceptP (f : Flags) (input : V) :
    (eval acceptP [f.toV, input]).1 = V.bit (accept f) ∧ (eval acceptP [f.toV, input]).2 ≤ 30 := by
  obtain ⟨ph', wp', csat', cnt', ok'⟩ := f
  cases ph' <;> cases ok' <;> cases cnt' <;>
    simp [acceptP, notP, andP, tt, Flags.toV, phaseV, accept, Phase.isLS, beq_succ_zero]

open VerifierProg Prog in
theorem eval_verifier (s w : List Bool) :
    (eval verifier [V.cons (V.str s) (V.str w)]).1 = V.bit (accept (flagsOf w (s.foldl gstep g0))) ∧
    (eval verifier [V.cons (V.str s) (V.str w)]).2 ≤ 61 * s.length + 50 := by
  have hinit : (eval init [V.cons (V.str s) (V.str w)]).1 = (flagsOf w g0).toV ∧
      (eval init [V.cons (V.str s) (V.str w)]).2 ≤ 15 := by
    simp [init, phH, tt, Flags.toV, flagsOf, g0, phaseV, ble_zero]
  have hloop := foldRun_spec (fun x acc => eval body (x :: acc :: [V.cons (V.str s) (V.str w)]))
    V.bit Flags.toV (fstep w) (fun _ _ => True) 60 s.length
    (fun _ a x _ _ => ⟨(eval_body w _ rfl a x).1, (eval_body w _ rfl a x).2, trivial⟩)
    s 0 (flagsOf w g0) (by simp) trivial
  rw [run_flags w s g0 vinv_g0] at hloop
  simp only [verifier, eval_letE, eval_fold, eval_hd, eval_var, List.getD_cons_zero, V.hd_cons,
    V.elems_str, hinit.1]
  have hacc := eval_acceptP (flagsOf w (s.foldl gstep g0)) (V.cons (V.str s) (V.str w))
  rw [hloop.1]
  refine ⟨hacc.1, ?_⟩
  have h1 := hloop.2
  have h2 := hacc.2
  have h3 := hinit.2
  rw [Nat.mul_succ] at h1
  omega

/-- The relation of Theorem 4.1, Step 2: u encodes a formula that w satisfies. -/
def SatRel (u w : List Bool) : Prop := ∃ φ : Formula, φ.WF ∧ Satisfies w φ ∧ encode φ = u

theorem satRel_inP : InP₂ SatRel := by
  refine ⟨VerifierProg.verifier, 111 * 2 ^ 1 + 2 * 1, fun u w => ⟨?_, ?_⟩⟩
  · rw [(eval_verifier u w).1, V.isCons_bit]
    exact accept_iff u w
  · apply poly_final 111 1 (u.length + w.length)
    have := (eval_verifier u w).2
    simp only [Nat.pow_one]
    rw [Nat.mul_add, Nat.mul_add]
    omega

/-- Theorem 4.1, Step 2: 3-SAT is in NP, with a = 1 in Definition 2.5. -/
theorem threeSAT_inNP : InNP ThreeSAT := by
  refine ⟨1, SatRel, satRel_inP, fun u => ⟨?_, ?_⟩⟩
  · rintro ⟨φ, hwf, ⟨w, hw⟩, rfl⟩
    refine ⟨w, ?_, φ, hwf, hw, rfl⟩
    have := encode_length φ
    have := hw.1
    simp only [Nat.pow_one]
    omega
  · rintro ⟨w, _, φ, hwf, hw, rfl⟩
    exact ⟨φ, hwf, ⟨w, hw⟩, rfl⟩

end PvsNP
