/-
  P ≠ NP and NP ≠ coNP in Relational Mathematics, Lean file 7 of 10: Lemma 2.10, the pinning sweep.

  If a program D decides 3-SAT within |u|ᵃ + a steps, then the program `sweep D`
  reaches the outcome y*(φ) of every well-formed formula φ with distinct clauses
  within nᵏ + k steps, where k depends only on a. It builds y* with the site-by-site
  rule of Definition 2.3: at each position it asks D whether φ, pinned to the
  prefix u followed by 0, is satisfiable, and it takes 0 if so and 1 otherwise.
-/
import PvsNP.Verifier

namespace PvsNP

namespace SweepProg
open Prog

/-- Header loop body. The state is `cons flag count`; variable 0 is the bit read and
variable 1 the state. While the flag is 1, each 1 read adds one to the count, and the
first 0 read sets the flag to 0. -/
def hdrBody : Prog :=
  .ite (.hd (.var 1))
    (.ite (.var 0) (.cons tt (.cons .nil (.tl (.var 1)))) (.cons .nil (.tl (.var 1))))
    (.var 1)

/-- Count the leading 1s of the input, which is the number n of variables. -/
def hdrProg : Prog := .fold (.var 0) (.cons tt .nil) hdrBody

-- In the main loop body, variable 0 is the loop element (not used), 1 the state
-- `cons u (cons units ones)`, 2 the result of the header loop, and 3 the input.
def unitsP : Prog := .hd (.tl (.var 1))
def onesP' : Prog := .cons tt (.tl (.tl (.var 1)))
def zeros3 : Prog := .cons .nil (.cons .nil (.cons .nil .nil))

/-- The encoding of φ pinned to u0: the input, then the unit clauses of u, then the
unit clause 1^(|u|+1) 0 0 0. -/
def query : Prog := app (.var 3) (app unitsP (app onesP' zeros3))

-- Once the new bit b is bound as variable 0, the other variables move up by one.
def uP1 : Prog := .hd (.var 2)
def unitsP1 : Prog := .hd (.tl (.var 2))
def onesP1' : Prog := .cons tt (.tl (.tl (.var 2)))
def litB : Prog := .cons .nil (.cons (.var 0) (.cons .nil .nil))
def newState : Prog :=
  .cons (app uP1 (.cons (.var 0) .nil)) (.cons (app unitsP1 (app onesP1' litB)) onesP1')

/-- One step of the site-by-site rule: b = 0 if D accepts φ pinned to u0, else b = 1. -/
def mainBody (D : Prog) : Prog := .letE (notP (.call D query)) newState

/-- The producer of Lemma 2.10. -/
def sweep (D : Prog) : Prog :=
  .letE hdrProg (.hd (.fold (.tl (.var 0)) (.cons .nil (.cons .nil .nil)) (mainBody D)))

end SweepProg

/-! ### The header loop -/

/-- The header loop as a function on (flag, count). -/
def hdrF : Bool × Nat → Bool → Bool × Nat
  | (true, k), true => (true, k + 1)
  | (true, k), false => (false, k)
  | (false, k), _ => (false, k)

def hdrA (p : Bool × Nat) : V := V.cons (V.bit p.1) (V.num p.2)

theorem eval_hdrBody (b : Bool) (p : Bool × Nat) (ρ : List V) :
    (eval SweepProg.hdrBody (V.bit b :: hdrA p :: ρ)).1 = hdrA (hdrF p b) ∧
    (eval SweepProg.hdrBody (V.bit b :: hdrA p :: ρ)).2 ≤ 13 := by
  obtain ⟨f, k⟩ := p
  cases f <;> cases b <;> simp [SweepProg.hdrBody, hdrA, hdrF, Prog.tt]

theorem hdrF_false (k : Nat) : ∀ r : List Bool, r.foldl hdrF (false, k) = (false, k)
  | [] => rfl
  | b :: r => by
    rw [List.foldl_cons]
    have : hdrF (false, k) b = (false, k) := by cases b <;> rfl
    rw [this]
    exact hdrF_false k r

theorem hdrF_ones (r : List Bool) : ∀ n k : Nat,
    (ones n ++ false :: r).foldl hdrF (true, k) = (false, k + n)
  | 0, k => by
    show List.foldl hdrF (hdrF (true, k) false) r = (false, k + 0)
    exact hdrF_false k r
  | n + 1, k => by
    show (ones n ++ false :: r).foldl hdrF (hdrF (true, k) true) = (false, k + (n + 1))
    rw [show hdrF (true, k) true = (true, k + 1) from rfl, hdrF_ones r n (k + 1)]
    congr 1
    omega

theorem eval_hdrProg (φ : Formula) :
    (eval SweepProg.hdrProg [V.str (encode φ)]).1 = hdrA (false, φ.n) ∧
    (eval SweepProg.hdrProg [V.str (encode φ)]).2 ≤ 14 * (encode φ).length + 7 := by
  have hloop := foldRun_spec (fun x acc => eval SweepProg.hdrBody (x :: acc :: [V.str (encode φ)]))
    V.bit hdrA hdrF (fun _ _ => True) 13 (encode φ).length
    (fun _ p b _ _ => ⟨(eval_hdrBody b p _).1, (eval_hdrBody b p _).2, trivial⟩)
    (encode φ) 0 (true, 0) (by simp) trivial
  have hf : (encode φ).foldl hdrF (true, 0) = (false, φ.n) := by
    rw [encode, List.append_assoc, List.singleton_append, hdrF_ones, Nat.zero_add]
  rw [hf] at hloop
  have hinit : eval (.cons Prog.tt .nil) [V.str (encode φ)] = (hdrA (true, 0), 5) := by
    simp [hdrA, Prog.tt]
  rw [SweepProg.hdrProg, eval_fold, hinit]
  simp only [eval_var, List.getD_cons_zero, V.elems_str]
  refine ⟨hloop.1, ?_⟩
  have := hloop.2
  omega

/-! ### The main loop -/

theorem V.elems_num : ∀ k : Nat, (V.num k).elems = (List.replicate k ()).map (fun _ => V.nil)
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.map_cons, ← V.elems_num k]
    rfl

/-- The state of the main loop for the prefix u: u, the unit clauses pinning u, and 1^|u|. -/
def stateV (u : List Bool) : V :=
  V.cons (V.str u) (V.cons (V.str (unitsEnc u)) (V.str (ones u.length)))

theorem eval_app' {p q : Prog} {ρ : List V} {a b : List Bool} {cp cq : Nat}
    (hp : eval p ρ = (V.str a, cp)) (hq : eval q ρ = (V.str b, cq)) :
    eval (Prog.app p q) ρ = (V.str (a ++ b), cp + cq + 8 * a.length + 3) := by
  rw [eval_app p q ρ (a := a) (b := b) (by rw [hp]) (by rw [hq]), hp, hq]

theorem str_ones_succ (k : Nat) : V.str (ones (k + 1)) = V.cons (V.cons .nil .nil) (V.str (ones k)) := rfl

theorem eval_query (s u : List Bool) (x h : V) :
    eval SweepProg.query [x, stateV u, h, V.str s] =
      (V.str (s ++ (unitsEnc u ++ (ones (u.length + 1) ++ [false, false, false]))),
        35 + 8 * s.length + 8 * (unitsEnc u).length + 8 * u.length) := by
  have hz : eval SweepProg.zeros3 [x, stateV u, h, V.str s] = (V.str [false, false, false], 7) := by
    simp [SweepProg.zeros3]
  have ho : eval SweepProg.onesP' [x, stateV u, h, V.str s] = (V.str (ones (u.length + 1)), 7) := by
    simp [SweepProg.onesP', stateV, Prog.tt, str_ones_succ]
  have hu : eval SweepProg.unitsP [x, stateV u, h, V.str s] = (V.str (unitsEnc u), 3) := by
    simp [SweepProg.unitsP, stateV]
  have hs : eval (.var 3) [x, stateV u, h, V.str s] = (V.str s, 1) := by simp
  rw [SweepProg.query, eval_app' hs (eval_app' hu (eval_app' ho hz)), ones_length]
  congr 1
  omega

theorem eval_newState (u : List Bool) (b : Bool) (x h : V) (ρ : List V) :
    eval SweepProg.newState (V.bit b :: x :: stateV u :: h :: ρ) =
      (stateV (u ++ [b]), 48 + 16 * u.length + 8 * (unitsEnc u).length) := by
  have h1 : eval SweepProg.uP1 (V.bit b :: x :: stateV u :: h :: ρ) = (V.str u, 2) := by
    simp [SweepProg.uP1, stateV]
  have h2 : eval (.cons (.var 0) .nil) (V.bit b :: x :: stateV u :: h :: ρ) = (V.str [b], 3) := by
    simp
  have h3 : eval SweepProg.unitsP1 (V.bit b :: x :: stateV u :: h :: ρ) = (V.str (unitsEnc u), 3) := by
    simp [SweepProg.unitsP1, stateV]
  have h4 : eval SweepProg.onesP1' (V.bit b :: x :: stateV u :: h :: ρ) =
      (V.str (ones (u.length + 1)), 7) := by
    simp [SweepProg.onesP1', stateV, Prog.tt, str_ones_succ]
  have h5 : eval SweepProg.litB (V.bit b :: x :: stateV u :: h :: ρ) = (V.str [false, b, false], 7) := by
    simp [SweepProg.litB]
  rw [SweepProg.newState, eval_cons, eval_cons, eval_app' h1 h2, eval_app' h3 (eval_app' h4 h5), h4]
  simp only [stateV, unitsEnc_snoc, List.length_append, List.length_singleton, ones_length]
  congr 1
  omega

theorem greedyStep_eq (q : List Bool → Bool) (u : List Bool) :
    greedyStep q u = u ++ [!q (u ++ [false])] := by
  unfold greedyStep
  cases q (u ++ [false]) <;> rfl

/-- One step of the main loop computes one step of the site-by-site rule. -/
theorem eval_mainBody (D : Prog) (a : Nat) (hD : DecidesWithin D ThreeSAT a) (φ : Formula)
    (hwf : φ.WF) (u : List Bool) (x h : V) :
    (eval (SweepProg.mainBody D) [x, stateV u, h, V.str (encode φ)]).1 =
      stateV (greedyStep (decQW φ) u) ∧
    (eval (SweepProg.mainBody D) [x, stateV u, h, V.str (encode φ)]).2 ≤
      100 + 24 * ((encode φ).length + (unitsEnc u).length + u.length + 4) +
        (((encode φ).length + (unitsEnc u).length + u.length + 4) ^ a + a) := by
  -- the pinned formula and D's answer on it
  have hq : encode φ ++ (unitsEnc u ++ (ones (u.length + 1) ++ [false, false, false])) =
      encode (pin φ (u ++ [false])) := by
    rw [encode_pin, unitsEnc_snoc]
  have hlen : (encode (pin φ (u ++ [false]))).length =
      (encode φ).length + (unitsEnc u).length + u.length + 4 := by
    rw [← hq]; simp only [List.length_append, ones_length, List.length_cons, List.length_nil]
    omega
  have hDq := hD (encode (pin φ (u ++ [false])))
  have hacc : (eval D [V.str (encode (pin φ (u ++ [false])))]).1.isCons = decQW φ (u ++ [false]) := by
    apply Bool.eq_iff_iff.mpr
    rw [hDq.1, decQW_iff, threeSAT_pin_iff φ hwf]
  have hqe := eval_query (encode φ) u x h
  rw [hq] at hqe
  -- the new bit
  have hb : eval (Prog.notP (.call D SweepProg.query)) [x, stateV u, h, V.str (encode φ)] =
      (V.bit (!decQW φ (u ++ [false])),
        (35 + 8 * (encode φ).length + 8 * (unitsEnc u).length + 8 * u.length) +
          (eval D [V.str (encode (pin φ (u ++ [false])))]).2 + 1 +
          (if decQW φ (u ++ [false]) then 1 else 3) + 1) := by
    simp only [Prog.notP, eval_ite, eval_call, hqe, hacc]
    cases decQW φ (u ++ [false]) <;> simp [Prog.tt]
  rw [SweepProg.mainBody, eval_letE, hb, eval_newState, ← greedyStep_eq]
  refine ⟨rfl, ?_⟩
  simp only
  have hcost := hDq.2
  rw [hlen] at hcost
  have hif : (if decQW φ (u ++ [false]) = true then 1 else 3) ≤ 3 := by
    split <;> omega
  omega

/-! ### Lemma 2.10 -/

/-- The bound of Lemma 2.10 as a polynomial in n + 1. -/
theorem sweep_poly (a n T M : Nat) (hM : M = 121 * (n + 1) ^ 4)
    (hT : T ≤ 17 + 14 * M + M * (24 * M + 100 + (M ^ a + a) + 1)) :
    T ≤ (17 + 14 * 121 + 121 * (24 * 121 + 101 + (121 ^ a + a))) * (n + 1) ^ (4 + (4 * a + 4)) := by
  have hN : 1 ≤ n + 1 := by omega
  have hM' : M ≤ 121 * (n + 1) ^ 4 := Nat.le_of_eq hM
  have e1 : 24 * M + 100 + (M ^ a + a) + 1 = 24 * M + 101 + (M ^ a + a) := by omega
  rw [e1] at hT
  have hA : 24 * M ≤ (24 * 121) * (n + 1) ^ (4 * a + 4) := by
    have : 24 * M ≤ (24 * 121) * (n + 1) ^ 4 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 24 hM'
    exact pb_mono hN this (by omega)
  have hB : 101 ≤ 101 * (n + 1) ^ (4 * a + 4) := pb_const hN 101 _
  have hC : M ^ a ≤ 121 ^ a * (n + 1) ^ (4 * a + 4) := pb_mono hN (pb_pow hM' a) (by omega)
  have hD : a ≤ a * (n + 1) ^ (4 * a + 4) := pb_const hN a _
  have hmul := pb_mul hM' (pb_add (pb_add hA hB) (pb_add hC hD))
  have h17 : 17 ≤ 17 * (n + 1) ^ (4 + (4 * a + 4)) := pb_const hN 17 _
  have h14 : 14 * M ≤ (14 * 121) * (n + 1) ^ (4 + (4 * a + 4)) := by
    have : 14 * M ≤ (14 * 121) * (n + 1) ^ 4 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 hM'
    exact pb_mono hN this (by omega)
  exact Nat.le_trans hT (pb_add (pb_add h17 h14) hmul)

/-- The length of every query is at most 121 (n + 1)⁴. -/
theorem query_len (φ : Formula) (hwf : φ.WF) (hnd : φ.cls.Nodup) (u : List Bool)
    (hu : u.length ≤ φ.n) :
    (encode φ).length + (unitsEnc u).length + u.length + 4 ≤ 121 * (φ.n + 1) ^ 4 := by
  have hs := encode_length_bound φ hwf hnd
  have hU := unitsEnc_length u
  have hN : 1 ≤ φ.n + 1 := by omega
  have h4 : (φ.n + 1) * (φ.n + 1) ≤ (φ.n + 1) ^ 4 := by
    have : (φ.n + 1) ^ 2 ≤ (φ.n + 1) ^ 4 := Nat.pow_le_pow_right hN (by omega)
    rw [Nat.pow_two] at this; exact this
  have h1 : φ.n + 1 ≤ (φ.n + 1) * (φ.n + 1) := Nat.le_mul_of_pos_left _ hN
  have hU' : u.length * (3 * u.length + 7) ≤ 10 * ((φ.n + 1) * (φ.n + 1)) := by
    calc u.length * (3 * u.length + 7) ≤ (φ.n + 1) * (10 * (φ.n + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 10 * ((φ.n + 1) * (φ.n + 1)) := Nat.mul_left_comm _ _ _
  omega

/-- Lemma 2.10: if D decides 3-SAT within |u|ᵃ + a steps, then `sweep D` reaches the
outcome y*(φ) of every well-formed formula φ with distinct clauses within nᵏ + k steps,
for one k = C·2ᴱ + 2E with C and E depending only on a. -/
theorem sweep_reaches (D : Prog) (a : Nat) (hD : DecidesWithin D ThreeSAT a) :
    ∃ k, ∀ φ : Formula, φ.WF → φ.cls.Nodup → ReachesF (SweepProg.sweep D) k φ := by
  refine ⟨(17 + 14 * 121 + 121 * (24 * 121 + 101 + (121 ^ a + a))) * 2 ^ (4 + (4 * a + 4)) +
    2 * (4 + (4 * a + 4)), fun φ hwf hnd => ?_⟩
  have hhdr := eval_hdrProg φ
  -- the main loop, by `foldRun_spec`
  have hloop := foldRun_spec
    (fun x acc => eval (SweepProg.mainBody D) (x :: acc :: [hdrA (false, φ.n), V.str (encode φ)]))
    (fun _ : Unit => V.nil) stateV (fun u _ => greedyStep (decQW φ) u) (fun i u => u.length = i)
    (24 * (121 * (φ.n + 1) ^ 4) + 100 + ((121 * (φ.n + 1) ^ 4) ^ a + a)) φ.n
    (fun i u _ hi hu => by
      have hm := eval_mainBody D a hD φ hwf u V.nil (hdrA (false, φ.n))
      refine ⟨hm.1, ?_, ?_⟩
      · have hL := query_len φ hwf hnd u (by omega)
        have hp : ((encode φ).length + (unitsEnc u).length + u.length + 4) ^ a ≤
            (121 * (φ.n + 1) ^ 4) ^ a := Nat.pow_le_pow_left hL a
        have := hm.2
        show (eval (SweepProg.mainBody D) [V.nil, stateV u, hdrA (false, φ.n), V.str (encode φ)]).2 ≤ _
        omega
      · show (greedyStep (decQW φ) u).length = i + 1
        rw [greedyStep_eq, List.length_append, hu]; rfl)
    (List.replicate φ.n ()) 0 [] (by simp) rfl
  have hfold : (List.replicate φ.n ()).foldl (fun u _ => greedyStep (decQW φ) u) [] = ystar φ := by
    rw [ystar, ← greedy_eq_foldl (decQW φ) (List.replicate φ.n ()), List.length_replicate]
  rw [hfold] at hloop
  have hinit : eval (.cons .nil (.cons .nil .nil)) [hdrA (false, φ.n), V.str (encode φ)] =
      (stateV [], 5) := by
    simp [stateV, unitsEnc, unitsFrom]
  have htl : eval (.tl (.var 0)) [hdrA (false, φ.n), V.str (encode φ)] = (V.num φ.n, 2) := by
    simp [hdrA]
  constructor
  · simp only [SweepProg.sweep, eval_letE, eval_hd, eval_fold, hhdr.1, htl, hinit, V.elems_num]
    rw [hloop.1]
    rfl
  · simp only [SweepProg.sweep, eval_letE, eval_hd, eval_fold, hhdr.1, htl, hinit, V.elems_num]
    have h2 := hloop.2
    rw [List.length_replicate] at h2
    have h1 := hhdr.2
    have hs : (encode φ).length ≤ 121 * (φ.n + 1) ^ 4 := by
      have := query_len φ hwf hnd [] (by simp); omega
    have hn : φ.n ≤ 121 * (φ.n + 1) ^ 4 := by
      have := query_len φ hwf hnd [] (by simp); have := encode_length φ; omega
    have hnm : φ.n * (24 * (121 * (φ.n + 1) ^ 4) + 100 + ((121 * (φ.n + 1) ^ 4) ^ a + a) + 1) ≤
        (121 * (φ.n + 1) ^ 4) *
          (24 * (121 * (φ.n + 1) ^ 4) + 100 + ((121 * (φ.n + 1) ^ 4) ^ a + a) + 1) :=
      Nat.mul_le_mul_right _ hn
    apply poly_final
    apply sweep_poly a φ.n _ (121 * (φ.n + 1) ^ 4) rfl
    omega

/-- Lemma 2.10 for site contexts: with Lemma 2.9 (a) and (b), `sweep D` reaches
the outcome of every site context under every presentation. -/
theorem sweep_reaches_sites {S : Type} [DecidableEq S] (D : Prog) (a : Nat)
    (hD : DecidesWithin D ThreeSAT a) :
    ∃ p k, ∀ (x : SiteContext S) (o : Presentation x), Reaches p k x o := by
  obtain ⟨k, hk⟩ := sweep_reaches D a hD
  exact ⟨SweepProg.sweep D, k, fun x o =>
    reaches_of_reachesF _ _ x o (hk _ (presented_wf x o) (presented_nodup x o))⟩

end PvsNP
