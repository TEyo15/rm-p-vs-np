/-
  Run with `lake env lean Check.lean` after `lake build`.

  1. `#print axioms` for the main results.
  2. A scan of every declaration in the project for `sorryAx` (an unfinished proof)
     and `Classical.choice` (the axiom of choice; Axiom 7, Determined Choice, admits none).
-/
import PvsNP
import Lean

-- Theorem 4.1 with Ax₇⁺ as a hypothesis: Lean's propext and Quot.sound only.
#print axioms PvsNP.theorem_4_1
#print axioms PvsNP.classes_differ

-- Theorem 4.1 with Ax₇⁺ as an axiom: also Site, Site.decEq and ax7_plus.
#print axioms PvsNP.WithAxiom.P_ne_NP_with_sites
#print axioms PvsNP.WithAxiom.threeSAT_in_NP_not_P
#print axioms PvsNP.WithAxiom.P_ne_NP
#print axioms PvsNP.WithAxiom.P_ne_NP'

-- The lemmas of Section 2 and Step 2, which use no cost axiom.
#print axioms PvsNP.outcome_sound
#print axioms PvsNP.outcome_precedes
#print axioms PvsNP.outcome_mem_sigma
#print axioms PvsNP.sigma_is_outcome
#print axioms PvsNP.sigma_perm
#print axioms PvsNP.no_selector
#print axioms PvsNP.presented_satisfiable
#print axioms PvsNP.outcome_word_eq
#print axioms PvsNP.presented_surj
#print axioms PvsNP.lemma_2_10
#print axioms PvsNP.threeSAT_inNP

-- Theorem 4.3, (1) ⟺ (2): Ax₇⁺ is equivalent to 3-SAT ∉ P, with unboundedly many sites (S1).
#print axioms PvsNP.threeSAT_inP_of_producer
#print axioms PvsNP.pneNPWithSites_iff
#print axioms PvsNP.ax7Plus_iff

-- Theorem 6.3, (1) ⟺ (2): Ax₇⁻ is equivalent to 3-UNSAT ∉ NP, with unboundedly many sites (S1).
#print axioms PvsNP.realizable_iff
#print axioms PvsNP.presentedSpec_surj
#print axioms PvsNP.NegPart.checkP_accepts
#print axioms PvsNP.NegPart.checkP_runs
#print axioms PvsNP.eval_clock
#print axioms PvsNP.UnsatVerifier.validB_iff
#print axioms PvsNP.UnsatVerifier.chi_sat_iff
#print axioms PvsNP.UnsatVerifier.clock_spec
#print axioms PvsNP.UnsatVerifier.unsatV_spec
#print axioms PvsNP.UnsatVerifier.vCost_poly
#print axioms PvsNP.ax7Minus_not_inNP
#print axioms PvsNP.ax7Minus_iff

open Lean Elab Command in
elab "#scan_project" : command => do
  let env ← getEnv
  let mut total : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, _) in env.constants.toList do
    if (`PvsNP).isPrefixOf n then
      total := total + 1
      let axs ← liftCoreM <| Lean.collectAxioms n
      let hits := axs.filter (fun a => a == ``sorryAx || a == ``Classical.choice)
      if !hits.isEmpty then bad := bad.push (n, hits)
  logInfo m!"Checked {total} declarations in PvsNP. Declarations that depend on sorryAx or Classical.choice: {bad.size}"
  for (n, hits) in bad do
    logInfo m!"  {n}: {hits.toList}"

#scan_project
