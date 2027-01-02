/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.DefectEquations
import CslibFrontier.Computability.Languages.ElementaryBoundedDelay

/-!
# Collected results: the defect theorem for equations and elementary morphisms
-/

register_result "defect-theorem-equations-solutions" where
  title := "Defect theorem for equations, solution by solution: every solution of a nontrivial \
    equation has rank below the number of unknowns"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 4.5, in solution form (the rank r(E) is not defined)",
      locator := "Section 4.5, p. 367" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.WordEquation.IsSolution.freeRank_lt_card,
    Cslib.Combinatorics.Words.WordEquation.IsSolution.prefixRank_lt_card,
    Cslib.Combinatorics.Words.WordEquation.IsSolution.combinatorialRank_lt_card
  ]
  scope := "A constant-free word equation E over a finite set of unknowns Ξ is a pair of words \
    lhs, rhs over Ξ, and a solution is a word morphism h : Ξ* → β* with h lhs = h rhs (any \
    target alphabet; erasing solutions are allowed, while the source takes h : Ξ⁺ → Σ⁺). The \
    source does not define a nontrivial equation; we read it as lhs ≠ rhs. If lhs ≠ rhs, then \
    the free rank, the prefix rank and the combinatorial rank of h(Ξ) = {h(x) | x ∈ Ξ} are \
    all < ‖Ξ‖. The source defines the rank r(E) of the equation as \
    the largest rank of a solution and uses Theorem 4.4 (p. 367, not formalized) to see that \
    it does not depend on which rank is used. Neither r(E) nor the u-rank is defined in Lean; \
    the bound is stated for each solution and for each of the three ranks separately, which \
    gives r(E) < ‖Ξ‖ for each of these ranks once r(E) is read as that maximum."
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source checks by claude-source-25587 at #25587 \
    head 72b601fc86 and claude-source-25587-r2 at head 852b599a86 against ChoffrutKarhumaki1997 \
    (first edition, Vol. 1, Ch. 6; scan SHA-256 10c9ada5…a83bab) from rendered page images: PASS \
    (#25587, issuecomment-8280912256 and issuecomment-8281422121; printed p. 367). The entry and \
    the cited Lean files are byte-identical on main 78337ef5f4."

register_result "unbounded-delay-prefix-rank-defect" where
  title := "A morphism without bounded delay has prefix rank p(h(Σ)) < |Σ|"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Corollary 4.4, for the letter images of a morphism",
      locator := "Section 4.2, p. 359" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.Hom.prefixRank_lt_card_of_forall_not_hasBoundedDelay
  ]
  scope := "For a word morphism h : Σ* → β* on a finite alphabet Σ that has no bounded delay \
    from left to right (no p with HasBoundedDelay h p; bounded delay p is the definition \
    of the source's Section 2.4, p. 339, with |u| ≥ p in place of the equivalent u ∈ Σ^p), \
    the prefix rank of h(Σ) = {h(a) | a ∈ Σ} is < ‖Σ‖. The source states this for a finite \
    set X ⊆ Σ⁺ without bounded delay, with ‖X(p)‖ < ‖X‖; that is the case of the morphism \
    whose letters are the words of X. The Lean statement also allows erasing morphisms and \
    morphisms that identify letters. The source's proof refers to Procedure P (p. 357), which \
    is not formalized; the Lean proof runs one step of it on morphisms (h(b) = h(a)t is \
    replaced by t, which keeps the prefix hull and unbounded delay) by induction on the total \
    length of the letter images."
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source checks by claude-source-25587 at #25587 \
    head 72b601fc86 and claude-source-25587-r2 at head 852b599a86 against ChoffrutKarhumaki1997 \
    (first edition, Vol. 1, Ch. 6; scan SHA-256 10c9ada5…a83bab) from rendered page images: PASS \
    (#25587, issuecomment-8280912256 and issuecomment-8281422121; printed pp. 339, 357–359). The \
    entry and the cited Lean files are byte-identical on main 78337ef5f4."

register_result "elementary-morphism-bounded-delay" where
  title := "An elementary morphism has bounded delay"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 4.6",
      locator := "Section 4.6, p. 368" }
  ]
  theorems := [Cslib.Combinatorics.Words.IsElementary.exists_hasBoundedDelay]
  scope := "For a word morphism h on a finite alphabet, IsElementary h (h does not factor \
    through a free monoid over fewer letters) implies HasBoundedDelay h p for some p (bounded \
    delay from left to right, as defined in the source's Section 2.4, p. 339, with |u| ≥ p \
    in place of the equivalent u ∈ Σ^p). As in the source, the proof combines Corollary 4.4 \
    (p. 359, here prefixRank_lt_card_of_forall_not_hasBoundedDelay) with d(X) ≤ p(X) and the \
    characterization of elementary morphisms by d(h(Σ)) = ‖Σ‖."
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source checks by claude-source-25587 at #25587 \
    head 72b601fc86 and claude-source-25587-r2 at head 852b599a86 against ChoffrutKarhumaki1997 \
    (first edition, Vol. 1, Ch. 6; scan SHA-256 10c9ada5…a83bab) from rendered page images: PASS \
    (#25587, issuecomment-8280912256 and issuecomment-8281422121; printed pp. 339, 368). The entry \
    and the cited Lean files are byte-identical on main 78337ef5f4."

register_result "degree-composition-b-cab-cabca" where
  title := "X = {b, cab, cabca} has degree 2, while X ∘ X has degree 1"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Example 4.9",
      locator := "Section 4.6, p. 368" }
  ]
  theorems := [Cslib.Combinatorics.Words.combinatorialRank_b_cab_cabca]
  scope := "Over the alphabet Fin 3 (a = 0, b = 1, c = 2), let h be the morphism a ↦ b, \
    b ↦ cab, c ↦ cabca. Then the combinatorial rank of h(Σ) = X = {b, cab, cabca} is 2 and \
    that of h(h(Σ)) = X ∘ X = {cab, (cab)³, (cab)⁵} is 1. Composition of sets in the sense of \
    codes is not defined in Lean; X ∘ X is written as the letter images of h ∘ h. The source \
    presents the example as showing that elementary sets are not closed under composition; \
    the Lean statement records only the two printed degrees (note that X itself has \
    d(X) = 2 < 3 = ‖X‖)."
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source checks by claude-source-25587 at #25587 \
    head 72b601fc86 and claude-source-25587-r2 at head 852b599a86 against ChoffrutKarhumaki1997 \
    (first edition, Vol. 1, Ch. 6; scan SHA-256 10c9ada5…a83bab) from rendered page images: PASS \
    (#25587, issuecomment-8280912256 and issuecomment-8281422121; printed p. 368). The entry and \
    the cited Lean files are byte-identical on main 78337ef5f4."
