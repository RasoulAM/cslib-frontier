/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Omega.McNaughton

/-!
# Collected results: McNaughton's theorem and Safra determinization
-/

register_result "mcnaughton-determinization" where
  title := "McNaughton's theorem and Safra's determinization of Büchi automata"
  topic := "automata theory"
  sources := [
    { paper := Thomas1997, theorem := "Theorem 5.4 (McNaughton's Theorem), Proposition 5.6 (Safra \
        determinization to deterministic Rabin automaton), Proposition 5.11 (Boolean-of-G_delta / \
        Rabin-pair prefix characterization)",
      locator := "Kiel Bericht 9607 (May 1996 preprint of Handbook Vol. 3 Ch. 7), Sections \
        5.1-5.3, pp. 28-39 (PDF pp. 31-42)" }
  ]
  theorems := [
    Cslib.ωLanguage.IsRegular.iff_da_muller,
    Cslib.ωLanguage.IsRegular.iff_da_rabin,
    Cslib.ωLanguage.IsRegular.iff_fin_iSup_omegaLim_inf_compl
  ]
  corollaries := [
    Cslib.Automata.DA.Rabin.toMuller_language_eq,
    Cslib.Automata.DA.Muller.toNAMuller_language_eq,
    Cslib.Automata.DA.Muller.compl_language_eq,
    Cslib.Automata.DA.Buchi.toMuller_language_eq
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Thomas1997 \
    (Kiel Bericht 9607 preprint of Handbook Vol. 3 Ch. 7, SHA-256 d700728fc5d5c282, Sections \
    5.1-5.3, Theorem 5.4 p. 31, Proposition 5.6 p. 35, Proposition 5.11 pp. 38-39; published \
    Handbook Theorem 5.1 pagination not separately checked) and Rabin1969 (Trans. AMS 141:1-35, \
    SHA-256 b1dda0bfffd56b65, Section 3.1 p. 18): verified IsRegular.iff_da_rabin, \
    IsRegular.iff_da_muller, IsRegular.iff_fin_iSup_omegaLim_inf_compl, and all four \
    conversion/complementation corollaries over arbitrary Symbol : Type*; existential \
    language-class framing (noncomputable safraRabin without effectivity or the 2^{O(n log n)} \
    state-size bound) and SafraTree n node bounds are accurately stated in scope. Pinned source: \
    Thomas1997 Kiel Bericht 9607 (Wayback archive of \
    http://www.cs.uiuc.edu:80/class/fa05/cs598mp/LangAutomataLogic.pdf, 75 pp., SHA-256 \
    d700728fc5d5c282); Rabin1969 (AMS PII S0002-9947-1969-0246760-1, 35 pp., SHA-256 \
    b1dda0bfffd56b65). Uninspected historical credit (McNaughton1966, Safra1988, Thomas1990) kept \
    out of sources."
  scope := "Over any alphabet Symbol : Type* (without finiteness or nonemptiness assumptions), \
    proves existential language-class equivalences: an ω-language is ω-regular (accepted by a \
    finite-state nondeterministic Büchi automaton) iff it is accepted by a finite-state \
    deterministic Rabin automaton (via noncomputable safraRabin over SafraTree n with at most n \
    active nodes drawn from Fin (2 * n) node names, without effectivity or the 2^{O(n log n)} \
    state-size bound of Proposition 5.6), iff it is accepted by a finite-state deterministic \
    Muller automaton (McNaughton's theorem), iff it is a finite union of intersections Lᵢ↗ω ⊓ \
    (Mᵢ↗ω)ᶜ of regular ω-limits and complements of regular ω-limits. Resolves the upstream CSLib \
    proof_wanted IsRegular.iff_da_muller."
