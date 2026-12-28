/-
  P ≠ NP and NP ≠ coNP in Relational Mathematics, Lean file 8 of 10: Axiom 7 at polynomial cost on
  site contexts, positive part (Ax₇⁺, Section 3), and Theorem 4.1.

  What Lean checks here is validity: that each statement follows from its premises
  by the rules of the logic. Ax₇⁺ is the certification, from outside the P domain
  (Remark 3.2), and Lean does not certify it. It enters as a premise: as the
  hypothesis `Ax7Plus S` in the first part of this file, and as the axiom `ax7_plus`
  in the second, where `#print axioms` shows it.

  Steps 3 and 4 of Theorem 4.1 carry the certification that Step 1 gives and add
  none of their own. So Lean confirms the derivation from item 1 to items 2 and 3.
-/
import PvsNP.Sweep

namespace PvsNP

/-- Axiom 7 at polynomial cost on site contexts, positive part (Ax₇⁺, Section 3): for
every producer (p, k) there are a site context x and a presentation < of x such that
(p, k) does not reach y*(x, <). -/
def Ax7Plus (S : Type) [DecidableEq S] : Prop :=
  ∀ (p : Prog) (k : Nat), ∃ (x : SiteContext S) (o : Presentation x), ¬ Reaches p k x o

/-- Item 1 of Theorem 4.1, P ≠ NP with sites: no producer reaches the outcome of
every site context under every presentation. -/
def PneNPWithSites (S : Type) [DecidableEq S] : Prop :=
  ¬ ∃ (p : Prog) (k : Nat), ∀ (x : SiteContext S) (o : Presentation x), Reaches p k x o

/-- P ≠ NP (Definition 2.5): some language in NP is not in P. -/
def PneNP : Prop := ∃ L : List Bool → Prop, InNP L ∧ ¬ InP L

/-- Lemma 2.10: if 3-SAT is in P, then some producer reaches the outcome of every
site context under every presentation. -/
theorem lemma_2_10 {S : Type} [DecidableEq S] (h : InP ThreeSAT) :
    ∃ (p : Prog) (k : Nat), ∀ (x : SiteContext S) (o : Presentation x), Reaches p k x o := by
  obtain ⟨D, a, hD⟩ := h
  exact sweep_reaches_sites D a hD

section theorem_4_1
variable {S : Type} [DecidableEq S]

/-- Step 1, certification: item 1 is Ax₇⁺. -/
theorem step1 (hA : Ax7Plus S) : PneNPWithSites S := by
  rintro ⟨p, k, hall⟩
  obtain ⟨x, o, hx⟩ := hA p k
  exact hx (hall x o)

/-- Step 3, 3-SAT is not in P: item 1 extended by deduction, through Lemma 2.10. -/
theorem step3 (h1 : PneNPWithSites S) : ¬ InP ThreeSAT :=
  fun h => h1 (lemma_2_10 h)

/-- Step 4, P ≠ NP: by Steps 2 and 3, 3-SAT is a language in NP that is not in P. -/
theorem step4 (h3 : ¬ InP ThreeSAT) : PneNP :=
  ⟨ThreeSAT, threeSAT_inNP, h3⟩

/-- Theorem 4.1, with Ax₇⁺ as a hypothesis: (1) P ≠ NP with sites, (2) 3-SAT is in NP
and not in P, (3) P ≠ NP. Step 2 is `threeSAT_inNP`. -/
theorem theorem_4_1 (hA : Ax7Plus S) :
    PneNPWithSites S ∧ (InNP ThreeSAT ∧ ¬ InP ThreeSAT) ∧ PneNP :=
  ⟨step1 hA, ⟨threeSAT_inNP, step3 (step1 hA)⟩, step4 (step3 (step1 hA))⟩

/-- Item 3 in a second form: the class P is not the class NP. -/
theorem classes_differ (hA : Ax7Plus S) : InP ≠ InNP := by
  intro h
  have h2 : InNP ThreeSAT := threeSAT_inNP
  rw [← h] at h2
  exact step3 (step1 hA) h2

end theorem_4_1

/-! ### Ax₇⁺ as an axiom

The sites are a type `Site` with decidable equality, and Ax₇⁺ is the axiom
`ax7_plus`. For the theorems below, `#print axioms` lists `Site`, `Site.decEq`
and `ax7_plus`, with Lean's `propext` and `Quot.sound`, and no `Classical.choice`. -/

namespace WithAxiom

/-- The sites: the positions of a differentiated context. They carry no labels. -/
axiom Site : Type

/-- Two sites are equal or they are not. -/
axiom Site.decEq : DecidableEq Site

attribute [instance] Site.decEq

/-- Ax₇⁺, Axiom 7 at polynomial cost on site contexts, positive part, as an axiom. -/
axiom ax7_plus : Ax7Plus Site

/-- Theorem 4.1, item 1 (Step 1, the certification). -/
theorem P_ne_NP_with_sites : PneNPWithSites Site := step1 ax7_plus

/-- Theorem 4.1, item 2 (Steps 2 and 3). -/
theorem threeSAT_in_NP_not_P : InNP ThreeSAT ∧ ¬ InP ThreeSAT :=
  ⟨threeSAT_inNP, step3 P_ne_NP_with_sites⟩

/-- Theorem 4.1, item 3 (Step 4): P ≠ NP. -/
theorem P_ne_NP : PneNP := step4 threeSAT_in_NP_not_P.2

/-- Item 3 in its second form: the class P is not the class NP. -/
theorem P_ne_NP' : InP ≠ InNP := classes_differ ax7_plus

end WithAxiom

end PvsNP
