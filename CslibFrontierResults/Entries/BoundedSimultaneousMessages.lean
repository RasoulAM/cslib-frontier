/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.BSM.Computability
import CslibFrontier.Computability.Communication.BSM.PolynomialDegree

/-! # Bounded Simultaneous Messages (BSM) computability and polynomial degree bounds -/

section
open Cslib.Communication.BSM

register_result "bsm-computable-re-core" where
  title := "Every RE and co-RE binary language is BSM-computable with message size 2n + 1"
  topic := "communication complexity"
  sources := [
    { paper := BogdanovEtAl2023,
      theorem := "Proposition 5.1",
      locator := "§5 (arXiv:2310.00334v4)" }
  ]
  theorems := [
    bsmComputable_of_re,
    bsmComputable_of_coRE
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2310.00334v4 (SHA-256 00c6740d): bsmComputable_of_re and bsmComputable_of_coRE \
    faithfully match Proposition 5.1 and its complement remark (§5 p. 14), with the Partrec \
    referee formalization clearly stated in scope."
  scope := "Two-party Bounded Simultaneous Messages (BSM) model where arbitrary (not required to \
    be computable) senders Alice and Bob send messages of lengths m(|x|) and m(|y|) without \
    knowing each other's input length, and the referee Carol is modeled by a Mathlib Partrec \
    function (replacing a Turing machine in §5) required to halt on all valid encoded pairs \
    (alice x, bob y) rather than on arbitrary invalid pairs. Covers both RE languages \
    (Proposition 5.1) and co-RE languages via closure under complement (BSMComputable.compl)."

register_result "bsm-poly-degree-upper-bound" where
  title := "Universal polynomial-degree upper bound d(n, m) ≤ 12 n / log₂(m / n) in BSM"
  topic := "communication complexity"
  sources := [
    { paper := BogdanovEtAl2023,
      theorem := "Proposition 4.1",
      locator := "§4 (arXiv:2310.00334v4)" }
  ]
  theorems := [
    maxPolyBSMDeg_le_twelve_mul_div_logb
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2310.00334v4 (SHA-256 00c6740d): maxPolyBSMDeg_le_twelve_mul_div_logb faithfully \
    formalizes and generalizes Proposition 4.1 (§4 pp. 12-13) with explicit constant 12 over any \
    commutative ring."
  scope := "Holds over any commutative ring R (generalizing the paper's ℝ statement) for all \
    n < m < 2^n, with explicit constant 12. PolyBSMProtocol uses fixed m-bit messages per \
    sender (equivalent to at most m bits since Carol's polynomial may ignore unused bits). \
    polyBSMDeg and maxPolyBSMDeg take values in ℕ∞ (⊤ when no protocol exists), and the upper \
    bound in ℝ≥0∞ guarantees finiteness and protocol extraction via maxPolyBSMDeg_le_iff."

register_result "bsm-poly-degree-equality-lower-bound" where
  title := "Equality polynomial-degree lower bound n / log₂(m + 1) ≤ d_EQ(n, m) in BSM"
  topic := "communication complexity"
  sources := [
    { paper := BogdanovEtAl2023,
      theorem := "Proposition 4.2",
      locator := "§4 (arXiv:2310.00334v4)" }
  ]
  theorems := [
    two_pow_le_of_polyBSMProtocol_equality,
    div_logb_le_polyBSMDeg_equality
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2310.00334v4 (SHA-256 00c6740d): both theorems faithfully prove and generalize \
    Proposition 4.2 (§4 pp. 13-14) to arbitrary fields F and all 1 <= m."
  scope := "Holds over any field F (generalizing the paper's 𝔽₂ proof) for all 1 ≤ m, using \
    Cslib.Communication.equality on Fin n → Bool, Cslib.BitString.bitVal, and ℕ∞-valued \
    polyBSMDeg (taking value ⊤ when no m-bit protocol exists). Also proves the underlying \
    combinatorial bound 2^n ≤ (m + 1)^d for every m-bit degree-≤ d protocol computing equality."

register_result "bsm-poly-degree-polynomial-message-theta" where
  title := "Tight BSM polynomial-degree bound d(n, ⌊n^C⌋) = Θ(n / log₂ n) for C > 1"
  topic := "communication complexity"
  sources := [
    { paper := BogdanovEtAl2023,
      theorem := "Corollary 4.3",
      locator := "§4 (arXiv:2310.00334v4)" }
  ]
  theorems := [
    maxPolyBSMDeg_poly_isTheta
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2310.00334v4 (SHA-256 00c6740d): maxPolyBSMDeg_poly_isTheta faithfully formalizes \
    Corollary 4.3 (§4 p. 14) over any field F."
  scope := "Holds over any field F for every real constant C > 1, with integer message length \
    ⌊n^C⌋₊. maxPolyBSMDeg is ℕ∞-valued and coerced via ENat.toNat; since ENat.toNat ⊤ = 0, \
    the =Ω lower bound against n / log₂ n also implies eventual finiteness."

end
