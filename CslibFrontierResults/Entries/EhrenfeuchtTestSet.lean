/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.TestSet

/-!
# Ehrenfeucht's Conjecture: finite test sets for morphism equality
-/

register_result "ehrenfeucht-finite-test-set" where
  title := "Compactness of word equations and Ehrenfeucht's Conjecture: finite test sets for \
    morphism equality"
  topic := "combinatorics on words"
  sources := [
    { paper := Guba1986,
      theorem := "Ehrenfeucht's Conjecture (*) and constant-free free-monoid case of Theorem \
        (compactness of word equations)",
      locator := "Russian original Mat. Zametki 40(3), 1986 (Math-Net.Ru mzm5162): statement (*) \
        p. 321 & deduction p. 322; Theorem pp. 321-324 eqs. (2)-(3)" },
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 7.5",
      locator := "Section 7.6, p. 400; systems of equations, solutions and equivalence defined in \
        Section 7.5, p. 398" }
  ]
  theorems := [
    Cslib.Language.exists_finite_testSet,
    Cslib.Language.exists_finite_equivalent_subsystem
  ]
  corollaries := [
    Cslib.Language.exists_finite_testSet_language,
    Cslib.Language.not_exists_finite_testSet_of_infinite
  ]
  review := .agentReviewed
  reviewNote := "ChoffrutKarhumaki1997: separate-context agent primary-source check by \
    claude-source-25732 at #25732 head ad4ab38cad (first edition, Vol. 1, Ch. 6; scan SHA-256 \
    10c9ada5…a83bab) from rendered page images: SOURCE PASS (#25732, issuecomment-8288777142; \
    printed pp. 398–403) for Theorem 7.5, the title and the scope paragraph on it. Guba1986: \
    separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit f8f729208858, \
    #23185 / results/source-check-audit.md; not human review) against the Russian original Mat. \
    Zametki 40(3):321-324, 1986, Math-Net.Ru mzm5162, SHA-256 b00e65a9 (statement (*) pp. 321-322 \
    and constant-free free-monoid case of Theorem pp. 321-324 eqs. (2)-(3)): all 2 theorems and 2 \
    corollaries in TestSet.lean match on all 6 points (Guba's Theorem also treats free groups and \
    equations with constants, which Lean does not formalize). The unread co-citations \
    AlbertLawrence1985 and HarjuKarhumaki1997 (no one verified their theorem or locator) were \
    moved from sources to scope when the tier was raised; that was the only reason the entry had \
    stayed at .recorded. TestSet.lean is byte-identical on main 41b5b0bd6d to both checked \
    revisions (git diff f8f729208858 41b5b0bd6d and git diff ad4ab38cad 41b5b0bd6d are empty for \
    it); apart from this tier change the entry is byte-identical to its state at ad4ab38cad."
  scope := "Proves that every language `L ⊆ FreeMonoid α` over a finite alphabet `α` admits a \
    finite subset `F ⊆ L` on which agreement of any two free-monoid morphisms `g, h : FreeMonoid α \
    →* FreeMonoid β` (into an arbitrary target alphabet `β`, independent of `F`) is equivalent to \
    agreement on `L`, via compactness of systems of word equations proved from Hilbert's Basis \
    Theorem and an embedding of binary free monoids into `M₂(ℤ)`. Also bridges to CSLib's \
    `Language` / `Language.Hom` API and proves finiteness of `α` is sharp. Non-constructive; no \
    effective test-set construction is claimed. Guba1986 (Russian original Mat. Zametki \
    40(3):321-324, 1986) was inspected locally. Further credit, kept out of `sources` because \
    neither was read: Albert and Lawrence (AlbertLawrence1985) gave the other original proof, and \
    Harju and Karhumäki (HarjuKarhumaki1997, Chapter 7, Section 6.2, Theorem 6.1) present the \
    result; both are cited in the TestSet.lean docstrings. ChoffrutKarhumaki1997 Theorem 7.5 \
    (p. 400): each system of equations with a finite number of unknowns over a free monoid is \
    equivalent to one of its finite subsystems. \
    On p. 398 such a system is S : u_i = v_i (i ∈ I) with u_i, v_i ∈ Ξ* for a finite set Ξ of \
    unknowns and no constants; its solutions in a free monoid Σ* are the morphisms h : Ξ* → Σ* \
    with h(u_i) = h(v_i) for all i, and two systems are equivalent when they have the same \
    solutions. exists_finite_equivalent_subsystem states this with Ξ = α (`Finite α`), S an \
    arbitrary set E of pairs of words (empty sides allowed, as on p. 398) and solutions \
    σ : FreeMonoid α →* FreeMonoid β for an arbitrary β : Type v (of any cardinality, as the \
    proof on p. 400 allows). It chooses one finite F ⊆ E for all β at once, which implies the \
    printed statement for each fixed Σ. Like the source it covers only constant-free equations in \
    free monoids. The printed proof encodes words as n-ary numbers and applies Hilbert's Basis \
    Theorem; the Lean proof applies Hilbert's Basis Theorem through the embedding into 2 × 2 \
    integer matrices, which p. 402 names as an alternative. The test-set form of Ehrenfeucht's \
    Conjecture (exists_finite_testSet) is displayed, unnumbered, on p. 399, where the source \
    restates it as the case S : u_i = ū_i (ū_i a copy of u_i in a disjoint alphabet) of the \
    equation form."
