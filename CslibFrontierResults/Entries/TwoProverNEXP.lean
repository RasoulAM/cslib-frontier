/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.MIP

/-! # The two-prover characterization of nondeterministic exponential time -/

register_result "babai-fortnow-lund-two-prover-nexp" where
  title := "Two-prover interactive proofs characterize nondeterministic exponential time"
  topic := "interactive proofs"
  sources := [
    { paper := BabaiFortnowLund1991, theorem := "Theorem 1.1",
      locator := "Author copy mip2.pdf p. 2, §2 pp. 4-6, §3.4 pp. 11-12" }
  ]
  theorems := [Cslib.Complexity.MIP₂_eq_NEXP, Cslib.Complexity.MIP_eq_NEXP]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Babai, Fortnow \
    & Lund author copy (https://lance.fortnow.com/papers/files/mip2.pdf, p. 2, §2 pp. 4-6, §3.4 \
    pp. 11-12, matching CC 1(1) pp. 4, 6-8, 13 via +2 offset; paywalled Springer copy not \
    inspected): MIP2 = NEXP and constant-prover MIP = NEXP match Theorem 1.1 with 2/3-1/3 error \
    thresholds and constant-prover MIP convention disclosed in scope. Pinned source: Babai, \
    Fortnow & Lund author PDF (https://lance.fortnow.com/papers/files/mip2.pdf; 39 pp; SHA-256 \
    9ce427aa7c41e9ec)."
  scope := "For every fixed input encoding, a strict polynomial-time private-coin verifier \
    with two classical noncommunicating provers recognizes exactly nondeterministic exponential \
    time. Lean uses completeness 2/3 and soundness 1/3. The paper gives amplified error bounds. \
    The equality also holds for the class allowing a constant number of provers per language."
