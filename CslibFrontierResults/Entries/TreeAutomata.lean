/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Tree.Basic
import CslibFrontier.Computability.Automata.Tree.Ogden
import CslibFrontier.Computability.Automata.Tree.TopDown
import CslibFrontier.Computability.Automata.Tree.Homomorphism

/-!
# Collected results: Regular Tree Languages and Finite Tree Automata (Handbook 3.1)

Records the checked Lean references for regular tree languages over finite ranked alphabets
(Handbook of Formal Languages, Volume 3, Chapter 1 [GecsegSteinby1997]; *Tree Automata Techniques
and Applications* [ComonEtAl2008]): bottom-up determinization, Boolean closure, Myhill–Nerode,
Ogden's and pumping lemmas, top-down equivalence and deterministic weakness, homomorphism closure
and non-closure, and decidable emptiness.
-/

register_result "tree-automata-determinization" where
  title := "Powerset determinization and equivalence of deterministic and nondeterministic \
    bottom-up finite tree automata"
  topic := "automata theory"
  sources := [
    { paper := ComonEtAl2008, theorem := "Theorem 1.1.9",
      locator := "TATA (Nov 18, 2008, HAL hal-03367725), Chapter 1, Section 1.1, printed pp. 25-26 \
        (PDF pp. 26-27)" }
  ]
  theorems := [
    Cslib.Automata.Tree.NFTA.language_toDFTA,
    Cslib.Automata.Tree.isRegular_iff_exists_nfta
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ComonEtAl2008 \
    (TATA Nov 18, 2008, HAL hal-03367725, SHA-256 ede87c31, Section 1.1, Theorem 1.1.9, printed \
    pp. 25-26): faithful; GecsegSteinby1997 and ThatcherWright1968 not directly inspected. \
    Uninspected historical credit (GecsegSteinby1997, ThatcherWright1968) kept out of sources."
  scope := "Finite ranked alphabets RankedAlphabet.{u} and ground trees RTree A; computable \
    powerset determinization NFTA.toDFTA from bottom-up NFTA to complete bottom-up TreeAutomaton \
    preserving the recognized tree language."

register_result "tree-automata-boolean-closure" where
  title := "Closure of regular tree languages under Boolean operations"
  topic := "automata theory"
  sources := [
    { paper := ComonEtAl2008, theorem := "Theorem 1.3.1",
      locator := "TATA (Nov 18, 2008, HAL hal-03367725), Chapter 1, Section 1.3, printed p. 30 \
        (PDF p. 31)" }
  ]
  theorems := [
    Cslib.Automata.Tree.IsRegular.compl,
    Cslib.Automata.Tree.IsRegular.inter,
    Cslib.Automata.Tree.IsRegular.union,
    Cslib.Automata.Tree.IsRegular.sdiff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ComonEtAl2008 \
    (TATA Nov 18, 2008, HAL hal-03367725, SHA-256 ede87c31, Section 1.3, Theorem 1.3.1, printed p. \
    30): faithful; GecsegSteinby1997 not directly inspected. Uninspected historical credit \
    (GecsegSteinby1997) kept out of sources."
  scope := "Regular tree languages IsRegular over arbitrary finite ranked alphabets \
    RankedAlphabet.{u}, proved via complement and product constructions on complete bottom-up \
    deterministic tree automata (together with empty and universal regular tree languages)."

register_result "tree-automata-myhill-nerode" where
  title := "Myhill–Nerode theorem for regular tree languages"
  topic := "automata theory"
  sources := [
    { paper := ComonEtAl2008, theorem := "Myhill-Nerode Theorem (equivalence (i) iff (iii))",
      locator := "TATA (Nov 18, 2008, HAL hal-03367725), Chapter 1, Section 1.5, printed p. 36 \
        (PDF p. 37)" }
  ]
  theorems := [
    Cslib.Automata.Tree.isRegular_iff_finite_nerodeQuotient
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ComonEtAl2008 \
    (TATA Nov 18, 2008, HAL hal-03367725, SHA-256 ede87c31, Section 1.5, Myhill-Nerode Theorem, \
    printed p. 36): faithful for (i) iff (iii); GecsegSteinby1997 not directly inspected. \
    Uninspected historical credit (GecsegSteinby1997) kept out of sources."
  scope := "A tree language L over a finite ranked alphabet RankedAlphabet.{u} is regular if and \
    only if the quotient of RTree A by the syntactic single-hole context congruence nerodeSetoid L \
    is finite."

register_result "tree-automata-ogden-and-pumping" where
  title := "Ogden's lemma and pumping lemma for regular tree languages"
  topic := "automata theory"
  sources := [
    { paper := Kuhlmann2008, theorem := "Lemma 1 (pumping lemma), Lemma 2 (Ogden's lemma), Lemma 3 \
        (chain decomposition), and Lemma 4 (generalized Ogden's lemma)",
      locator := "arXiv:0810.4249v1, Section 3 pp. 2 and 4, Section 4 pp. 4 and 6" },
    { paper := ComonEtAl2008, theorem := "Pumping Lemma (height form)",
      locator := "TATA (Nov 18, 2008, HAL hal-03367725), Chapter 1, Section 1.2, printed p. 29 \
        (PDF p. 30)" }
  ]
  theorems := [
    Cslib.Automata.Tree.IsRegular.ogden_strong,
    Cslib.Automata.Tree.IsRegular.ogden,
    Cslib.Automata.Tree.IsRegular.pumping
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Kuhlmann2008 \
    (arXiv:0810.4249v1, SHA-256 4e6888c1, Section 3 Lemmas 1 and 2 pp. 2 and 4, Section 4 Lemma 4 \
    p. 6) and ComonEtAl2008 (TATA Nov 18, 2008, HAL hal-03367725, SHA-256 ede87c31, Section 1.2 \
    Pumping Lemma, printed p. 29): faithful across all three theorems (ogden_strong generalizes m \
    >= 1 to m: Nat)."
  scope := "Generalized synchronized m-context Ogden's lemma, single-context Ogden's lemma, and \
    classical size pumping lemma for regular tree languages over finite ranked alphabets \
    RankedAlphabet.{u}."

register_result "tree-automata-top-down" where
  title := "Equivalence of nondeterministic top-down and bottom-up tree automata and strict \
    weakness of deterministic top-down tree automata"
  topic := "automata theory"
  sources := [
    { paper := ComonEtAl2008, theorem := "Theorem 1.6.1 and Proposition 1.6.2",
      locator := "TATA (Nov 18, 2008, HAL hal-03367725), Chapter 1, Section 1.6, printed p. 38 \
        (PDF p. 39)" }
  ]
  theorems := [
    Cslib.Automata.Tree.isRegular_iff_exists_topDownNFTA,
    Cslib.Automata.Tree.TopDownDFTA.isRegular,
    Cslib.Automata.Tree.exists_isRegular_not_topDownDFTA
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ComonEtAl2008 \
    (TATA Nov 18, 2008, HAL hal-03367725, SHA-256 ede87c31, Section 1.6, Theorem 1.6.1 and \
    Proposition 1.6.2, printed p. 38): faithful including the exact {f(a, b), f(b, a)} separation \
    witness; GecsegSteinby1997 not directly inspected. Uninspected historical credit \
    (GecsegSteinby1997) kept out of sources."
  scope := "Nondeterministic top-down automata TopDownNFTA recognize exactly IsRegular over any \
    RankedAlphabet.{u}; single-initial-state deterministic top-down automata TopDownDFTA recognize \
    a strict subclass, separated by {f(a, b), f(b, a)}."

register_result "tree-automata-homomorphism-closure" where
  title := "Closure of regular tree languages under inverse and linear tree homomorphisms and \
    non-closure under non-linear tree homomorphisms"
  topic := "automata theory"
  sources := [
    { paper := ComonEtAl2008, theorem := "Example 1.4.2, Theorem 1.4.3, and Theorem 1.4.4",
      locator := "TATA (Nov 18, 2008, HAL hal-03367725), Chapter 1, Section 1.4, printed pp. 32-34 \
        (PDF pp. 33-35)" }
  ]
  theorems := [
    Cslib.Automata.Tree.IsRegular.preimage_treeHom,
    Cslib.Automata.Tree.IsRegular.image_treeHom_of_isLinear,
    Cslib.Automata.Tree.exists_treeHom_isRegular_not_isRegular_image
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ComonEtAl2008 \
    (TATA Nov 18, 2008, HAL hal-03367725, SHA-256 ede87c31, Section 1.4, Example 1.4.2 and \
    Theorems 1.4.3 and 1.4.4, printed pp. 32-34): faithful; GecsegSteinby1997 not directly \
    inspected. Uninspected historical credit (GecsegSteinby1997) kept out of sources."
  scope := "Arbitrary tree homomorphisms TreeHom A B preserve IsRegular under preimage; linear \
    tree homomorphisms (including erasing and variable-only maps) preserve IsRegular under direct \
    image; duplicating non-linear homomorphisms do not preserve IsRegular in general."

register_result "tree-automata-emptiness-decidable" where
  title := "Reachability characterization and decidability of emptiness, inclusion, and \
    equivalence for finite tree automata"
  topic := "automata theory"
  sources := [
    { paper := ComonEtAl2008, theorem := "Reduction Algorithm RED, Theorem 1.7.4 (decidability \
        part), and Theorem 1.7.8",
      locator := "TATA (Nov 18, 2008, HAL hal-03367725), Chapter 1, Section 1.1 printed p. 25 (PDF \
        p. 26) and Section 1.7 printed pp. 40-41 (PDF pp. 41-42)" }
  ]
  theorems := [
    Cslib.Automata.Tree.TreeAutomaton.mem_reachableStates_iff,
    Cslib.Automata.Tree.TreeAutomaton.nonempty_language_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ComonEtAl2008 \
    (TATA Nov 18, 2008, HAL hal-03367725, SHA-256 ede87c31, Section 1.1 Algorithm RED p. 25 and \
    Section 1.7 Theorems 1.7.4 and 1.7.8 pp. 40-41): faithful for reachability and decidability of \
    emptiness, inclusion, and equivalence (with machine running-time bound explicitly disclaimed \
    in scope); GecsegSteinby1997 not directly inspected. Uninspected historical credit \
    (GecsegSteinby1997) kept out of sources."
  scope := "Computable fixed-point reachable state set TreeAutomaton.reachableStates for any \
    bottom-up TreeAutomaton over RankedAlphabet.{u}, yielding Decidable instances for emptiness, \
    language inclusion, and language equivalence (without claiming a machine running-time bound)."
