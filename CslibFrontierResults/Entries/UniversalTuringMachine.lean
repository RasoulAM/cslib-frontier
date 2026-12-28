/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Kolmogorov.UniversalMachine

/-! # Existence of a universal Turing machine -/

register_result "goldreich-universal-turing-machine" where
  title := "Existence of a universal Turing machine"
  topic := "computability"
  sources := [
    { paper := Goldreich2006DraftR1, theorem := "Theorem 1.9",
      locator := "December 2006 r1.pdf, printed p. 33, PDF p. 58 (Definition 1.8)" }
  ]
  theorems := [Turing.MultiTapeTM.exists_isUniversal]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Goldreich2006DraftR1 (December 30, 2006 draft r1.pdf, SHA-256 f534896a3db686fe, Section \
    1.2.3.4, Definition 1.8 and Theorem 1.9, printed p. 33, PDF p. 58): opened exists_isUniversal, \
    IsUniversal, desc, eDesc, eBit, encProd, encBits, and MultiTapeTM.Computes. Both \
    halting-with-output and divergence behavior match Definition 1.8 and Theorem 1.9 cleanly with \
    no extra premises. Pinned source: Goldreich2006DraftR1 (Wayback archive of \
    https://www.wisdom.weizmann.ac.il/~oded/CC/r1.pdf, dated December 30, 2006, 139 pp., SHA-256 \
    f534896a3db686fe)."
  scope := "One finite-state deterministic binary multi-tape machine interprets every machine \
    of that model with any state numbering. On the framed description followed by the raw bit \
    word, the interpreter halts with output o exactly when the source halts with o on that \
    word. Theorem 1.9 imposes no resource bound."
