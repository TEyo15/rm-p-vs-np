# rm-p-vs-np

Lean 4 formalization for the paper *P ≠ NP and NP ≠ coNP from Axioms 7 and 9 of Relational Mathematics at Polynomial Cost*. The two companion papers on P versus NP and ZF have no code of their own and are listed below.

## What is formalized

Section 8 of the paper. The derivation of Theorem 4.1 (the main theorem), the equivalence (1) ⟺ (2) of Theorem 4.3 and the equivalence (1) ⟺ (2) of Theorem 6.3 are formalized in ten files, using Lean's core library only (no Mathlib).

- `theorem_4_1` proves items (1)–(3) of Theorem 4.1 from the hypothesis `Ax7Plus S`, the positive part of Axiom 7 at polynomial cost, for any type `S` of sites with decidable equality. `WithAxiom.P_ne_NP` proves P ≠ NP with that part declared as the axiom `ax7_plus` and the sites as an axiomatic type.
- `ax7Plus_iff` proves (1) ⟺ (2) of Theorem 4.3: with infinitely many sites ((S1), as a hypothesis), `Ax7Plus S` holds exactly when 3-SAT is not in P. Its new direction is `threeSAT_inP_of_producer`, which builds an explicit polynomial-time decider for 3-SAT. `pneNPWithSites_iff` is the same equivalence for item (1) of Theorem 4.1.
- `ax7Minus_iff` proves (1) ⟺ (2) of Theorem 6.3: with (S1), the negative part `Ax7Minus S` holds exactly when 3-UNSAT is not in NP. The direction (1) ⟹ (2) is `ax7Minus_not_inNP`, which builds an explicit checker and needs neither (S1) nor excluded middle.
- Lemmas 2.6, 2.7, 2.8 (with (S1) and (S2) as hypotheses), 2.9 and 2.10 (with an explicit producer and polynomial bound), and Step 2 of Theorem 4.1 (an explicit verifier running within 61|u| + 50 steps) are formalized with complete proofs.
- Excluded middle belongs to the logic of Relational Mathematics, but Lean derives it from `Classical.choice`, so the one step of `ax7Plus_iff` and of `ax7Minus_iff` that uses it takes it as an explicit hypothesis `em`. No proof uses `Classical.choice`, and there is no `sorry`.

## What is not formalized

- The positive part of Axiom 7 at polynomial cost itself. Lean checks validity: that the conclusions follow from the premises. The axiom enters as a premise and is not, and cannot be, verified by the check.
- The machine model. Lean uses a small programming language on binary trees with unit-cost steps and a clock instruction, rather than multitape Turing machines. The two models simulate each other with polynomial overhead; this standard fact is not formalized.
- The encoding. Indices are unary, clauses are kept as lists, and pairs are given to programs as a tree node. Each change is a polynomial-time translation of the paper's encoding and is not formalized.
- Sites and relabellings. (S1) and (S2) appear as hypotheses where they are used.
- Corollary 4.2; the Cook–Levin theorem, cited for (2) ⟺ (3) of Theorems 4.3 and 6.3; Section 5; and Section 6 apart from (1) ⟺ (2) of Theorem 6.3, so Proposition 6.1, Theorem 6.4, Pudlák's implication CON^N ⟹ NP ≠ coNP in Remark 6.6, and Theorem 6.8. Theorems 6.10 and 6.12 are not formalized either: they concern proofs in ZF and the lengths of those proofs, and the Lean files contain no theory of provability.

## Files

- `PvsNP/Basic.lean`, `Formula.lean`, `Sites.lean`, `Encoding.lean`, `Machine.lean`, `Verifier.lean`, `Sweep.lean`, `Main.lean`, `RouteB.lean`, `NegativePart.lean`: the ten files, in build order. `Main.lean` has Theorem 4.1, `RouteB.lean` Theorem 4.3 and `NegativePart.lean` Theorem 6.3.
- `PvsNP.lean`: imports the ten files.
- `Check.lean`: the `#print axioms` lines for the main results, and a scan of every declaration for `sorryAx` and `Classical.choice`.

## Build

1. Install elan, the Lean version manager: https://github.com/leanprover/elan
2. In this folder, run:

```
lake build
lake env lean Check.lean
```

`lean-toolchain` pins Lean 4.20.0, and elan fetches it. There are no dependencies.

## Checking the axioms

`Check.lean` runs `#print axioms` on the main results, for example:

```
#print axioms PvsNP.theorem_4_1
#print axioms PvsNP.WithAxiom.P_ne_NP
#print axioms PvsNP.ax7Plus_iff
#print axioms PvsNP.ax7Minus_iff
```

and then scans every declaration of the project for `sorryAx` and `Classical.choice`. Section 8 of the paper reports `propext` and `Quot.sound` only for `theorem_4_1`, `ax7Plus_iff`, `pneNPWithSites_iff`, `threeSAT_inP_of_producer`, `ax7Minus_iff` and `ax7Minus_not_inNP`; for `WithAxiom.P_ne_NP` it reports also `Site`, `Site.decEq` and `ax7_plus`. With Lean 4.20.0 the scan found no declaration depending on `Classical.choice` among the 2,064 declarations of the project.

## Papers

- T. Eyo, *P ≠ NP and NP ≠ coNP from Axioms 7 and 9 of Relational Mathematics at Polynomial Cost*, doi:10.5281/zenodo.TBD-PNP
- T. Eyo, *P versus NP and ZF: the case for undecidability*, doi:10.5281/zenodo.TBD-UND
- T. Eyo, *Relative unprovability of P ≠ NP in ZF: what the hypothesis must do*, doi:10.5281/zenodo.TBD-REL

## How to cite

T. Eyo, *rm-p-vs-np: Lean 4 formalization for the P versus NP papers in Relational Mathematics*, 2026, doi:10.5281/zenodo.TBD-CODE-PNP

## Licence

Copyright 2026 Timothy Eyo. Licensed under the Apache License, Version 2.0.

See `LICENSE`.
