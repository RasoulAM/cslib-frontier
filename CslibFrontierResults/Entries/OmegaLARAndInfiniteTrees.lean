/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Omega.LAR
import CslibFrontier.Computability.Automata.Tree.Infinite

/-! # Collected results: LAR ω-automata conversions and infinite-tree automata (Handbook 3.7) -/

register_result "gurevich-harrington-lar-parity" where
  title := "Gurevich–Harrington Latest Appearance Record: equivalence of deterministic Muller, \
    max-parity, and Streett ω-automata"
  topic := "automata theory"
  sources := [
    { paper := GurevichHarrington1982, theorem := unverified, locator := unverified },
    { paper := Thomas1990, theorem := unverified, locator := unverified },
    { paper := Thomas1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Automata.DA.Muller.toParity_language_eq,
    Cslib.Automata.DA.exists_muller_iff_parity,
    Cslib.Automata.DA.exists_muller_iff_streett,
    Cslib.ωLanguage.IsRegular.iff_da_parity,
    Cslib.ωLanguage.IsRegular.iff_da_streett
  ]
  corollaries := [
    Cslib.Automata.DA.Parity.compl_language_eq,
    Cslib.Automata.DA.Parity.toRabin_language_eq,
    Cslib.Automata.DA.Parity.toStreett_language_eq,
    Cslib.Automata.DA.Streett.toMuller_language_eq
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): cited \
    primary sources GurevichHarrington1982 (doi:10.1145/800070.802177; UMich Opera/40 HTTP 404), \
    Thomas1990 (Elsevier paywalled), and the published Springer chapter Thomas1997 \
    (doi:10.1007/978-3-642-59126-6_7) could not be retrieved; Lean statements and helper \
    definitions were inspected directly and show no internal defects; not human review."
  scope := "Over any alphabet Type*, compiles any finite-state deterministic Muller automaton to \
    an equivalent deterministic max-parity automaton on the structured Latest Appearance Record \
    state space DA.LARState State (DA.Muller.toParity), and proves language-exact complementation \
    and conversions across deterministic max-parity, Rabin, Streett, and Muller ω-automata \
    (DA.exists_muller_iff_parity, DA.exists_muller_iff_streett), composing with McNaughton's \
    theorem (Cslib.ωLanguage.IsRegular.iff_da_muller in Omega/McNaughton.lean, #15169) to obtain \
    IsRegular.iff_da_parity and IsRegular.iff_da_streett. Handbook 3.7 word-MSO and S1S \
    decidability are already covered by Cslib.Logic.WordMSO.sentenceToFinBuchi and \
    Cslib.Logic.WordMSO.decidableS1SValid; finite ranked-tree MSO (Theorem 3.6) is proved as \
    Cslib.Logic.TreeMSO.definable_iff_isRegular, and Rabin infinite-tree complementation and \
    S2S decidability as Cslib.Automata.Tree.ParityTreeAutomaton.language_compl and \
    Cslib.Logic.S2S.s2sValidTest_eq_true_iff. Exact \
    primary-source theorem numbers and page locators remain unverified."

register_result "rabin-infinite-tree-automata" where
  title := "Infinite binary tree automata: parity-game emptiness, Rabin's regular-tree basis \
    theorem, non-determinizability, and Büchi vs. parity separation"
  topic := "automata theory"
  sources := [
    { paper := Rabin1969,
      theorem := "Theorem 1.3 (union), Theorem 1.4 (projection), and Theorem 1.6 (decidability \
        of emptiness)",
      locator := "Trans. AMS 141 (1969), Section 1.4 pp. 6-7 and Section 3.12 pp. 32-34" },
    { paper := Thomas1997,
      theorem := "Examples 6.2-6.3 (Buchi tree non-closure and strict weakness), Example 6.12 \
        (emptiness game), Definition 6.17 (regular tree), and Theorem 6.18 (Rabin Basis Theorem \
        and emptiness decidability)",
      locator := "Kiel Bericht 9607 (May 1996 preprint of Handbook Vol. 3 Ch. 7), Section 6.1 \
        pp. 44-45, Section 6.2 pp. 51 and 56-57 (PDF pp. 47-48, 54, 59-60)" }
  ]
  theorems := [
    Cslib.Automata.Tree.ParityTreeAutomaton.nonempty_iff_mem_winEven,
    Cslib.Automata.Tree.ParityTreeAutomaton.exists_regularTree_of_nonempty,
    Cslib.Automata.Tree.ParityTreeAutomaton.decideNonempty_eq_true_iff,
    Cslib.Automata.Tree.exists_buchiTree_not_detTree,
    Cslib.Automata.Tree.not_buchiTree_finTrue,
    Cslib.Automata.Tree.buchiTree_not_closed_compl,
    Cslib.Automata.Tree.buchiTree_strictly_weaker_parityTree
  ]
  corollaries := [
    Cslib.Automata.Tree.ParityTreeAutomaton.language_union,
    Cslib.Automata.Tree.ParityTreeAutomaton.language_map,
    Cslib.Automata.Tree.BuchiTreeAutomaton.language_toParity,
    Cslib.Automata.Tree.InfTree.isRegularTree_ofGenerator
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Rabin1969 \
    (Trans. AMS 141:1-35, 35 pp., Wayback archive \
    https://web.archive.org/web/2020if_/https://www.ams.org/journals/tran/1969-141-00/\
    S0002-9947-1969-0246760-1/S0002-9947-1969-0246760-1.pdf, SHA-256 b1dda0bfffd56b65; real DOI \
    10.1090/S0002-9947-1969-0246760-1) and Thomas1997 Kiel Bericht 9607 preprint (May 1996, \
    75 pp., Wayback archive \
    https://web.archive.org/web/20060518014755if_/http://www.cs.uiuc.edu:80/class/fa05/\
    cs598mp/LangAutomataLogic.pdf, SHA-256 d700728fc5d5c282; published Springer Handbook \
    pagination not checked): verified all 7 theorems and 4 corollaries; populated verified \
    Rabin1969 and Thomas1997 locators and moved unretrieved Rabin1970 and EmersonJutla1991 out \
    of sources into scope. Follow-ups outside registry files: dead 404 DOIs in references.bib \
    for Rabin1969/Rabin1970 and Rabin1969 vs Rabin 1972 regular-tree basis docstrings in \
    Infinite.lean."
  scope := "Automata on infinite full binary trees InfTree α := List Bool → α, kept separate from \
    finite ranked trees RTree. Proves emptiness reduction to parity games over arbitrary state and \
    alphabet types (nonempty_iff_mem_winEven) and computable decidability via \
    ParityGame.zielonkaEven, Rabin's regular-tree basis theorem (originally Rabin 1972, cited via \
    Thomas1997 Theorem 6.18 / Handbook Theorem 6.6; not proved in Rabin1969, which proves \
    emptiness decidability via WS2S) for finite-state parity tree automata over arbitrary \
    alphabets (exists_regularTree_of_nonempty, stated existentially/noncomputably over arbitrary \
    α rather than effectively as in Thomas1997 Theorem 6.18), non-determinizability against \
    arbitrary deterministic top-down tree automata (exists_buchiTree_not_detTree, standard \
    example absent from Section 6 of the May 1996 Bericht 9607 preprint), and Rabin's separation \
    showing nondeterministic Büchi tree automata are not complement-closed and are strictly \
    weaker than parity tree automata. Handbook 3.7 word-MSO / S1S coverage is provided by \
    Cslib.Logic.WordMSO.sentenceToFinBuchi and Cslib.Logic.WordMSO.decidableS1SValid, and \
    McNaughton-Safra determinization is covered by \
    CslibFrontier.Computability.Automata.Omega.McNaughton (#15169); Rabin complementation 6.3 \
    (Cslib.Automata.Tree.ParityTreeAutomaton.language_compl), tree MSO 6.7 \
    (Cslib.Logic.S2S.definable_iff_isRabinTreeRegular), S2S decidability 6.8 \
    (Cslib.Logic.S2S.s2sValidTest_eq_true_iff) and finite ranked-tree MSO Theorem 3.6 \
    (Cslib.Logic.TreeMSO.definable_iff_isRegular) are proved in separate modules. Historical \
    credits Rabin1970 and EmersonJutla1991 (and published Springer Handbook pagination of \
    Thomas1997) were not directly retrieved and are excluded from sources."
