/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.ComputationalDP

/-!
# Collected results: computational differential privacy and CDP-to-IT-DP rounding
-/

register_result "vadhan2016-computational-dp" where
  title := "Computational differential privacy, pure-DP collapse, pseudodensity equivalence, and \
    CDP-to-IT-DP rounding for real-valued outputs"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 10.1 Definition 10.1 and Remark 1, Section 10.3 Theorem 10.4, and \
        Section 10.4",
      locator := "August 9, 2016 tutorial manuscript, §§10.1, 10.3, 10.4, printed pp. 78, 80, 81 \
        (PDF pp. 79, 81, 82)" }
  ]
  theorems := [
    Cslib.Privacy.ComputationallyDifferentiallyPrivate.differentiallyPrivate_round_of_monotone,
    Cslib.Privacy.ComputationallyDifferentiallyPrivate.differentiallyPrivate_round,
    Cslib.Privacy.eventually_differentiallyPrivate_zero_of_circuitTests_zero,
    Cslib.Privacy.computationallyDifferentiallyPrivate_iff_pseudodensity
  ]
  corollaries := [
    Cslib.Privacy.TestDifferentiallyPrivate.differentiallyPrivate_roundToMultiple,
    Cslib.Privacy.TestDifferentiallyPrivate.differentiallyPrivate_map_of_finset_tail,
    Cslib.Privacy.testDifferentiallyPrivate_circuitTests_zero_iff,
    Cslib.Privacy.differentiallyPrivate_zero_iff_hasDensity,
    Cslib.Privacy.abs_roundToMultiple_sub_le,
    Cslib.Privacy.mem_circuitTests_Ico_of_monotone
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source audit by \
    tholop-source-vadhan-computational-dp at commit c50b02185d65c510a3890ea8bb35a50287cc8872 \
    (meaning hash 3f5585c550f28820; not human review): 6/6 SOURCE PASS against Salil Vadhan, \
    The Complexity of Differential Privacy (August 9, 2016 tutorial manuscript PDF, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692), §§10.1, 10.3, 10.4, \
    printed pp. 78, 80, 81 (PDF pp. 79, 81, 82); verified all 10 registered theorems/corollaries, \
    opened SuperPolynomial/Density/ComputationalDP/Basic/Negligible/Circuit definitions, model \
    disclosures, standard-3 axioms [propext, Classical.choice, Quot.sound], and all 3 inline \
    non-vacuous positive and falsification witnesses; full audit report embedded in PR body."
  scope := "Models computational ε-differential privacy (Vadhan2016 §10.1 Definition 10.1, \
    originally Beimel–Nissim–Omri 2008) for arbitrary PMF mechanism families \
    M n : D n → PMF (BitString (m n)) with polymorphic dataset types D n, polymorphic adjacency \
    relations Adj n, and unconstrained output bit-lengths m : ℕ → ℕ against superpolynomial-size \
    De Morgan Boolean circuits (Cslib.Circuits.Boolean, counting constants, NOT, AND, and OR \
    gates) with negligible additive slack Cslib.Crypto.Negligible δ. Discloses the Definition \
    10.1 prose typo writing T : 𝒳ⁿ → {0, 1} for the output-domain test T(ℳ(x)); polynomial-time \
    samplability of M n itself is not modeled. Proves Remark 1's eventual pure-DP collapse (∀ᶠ n) \
    when δ = 0 on poly(n)-bit outputs (via 2 * k + 1-gate singleton equality circuits), §10.4's \
    exact equivalences between pure DP and exp (-ε) relative density \
    (Cslib.Probability.PMF.HasDensity) and between computational ε-DP and simultaneous exp (-ε) \
    circuit pseudodensity (sharing a single (s, δ) pair across all n and Adj n-adjacent pairs), \
    and §10.3 Theorem 10.4 (originally Groce–Katz–Yerukhimovich 2011) both in non-asymptotic \
    finite-grid form and asymptotically for real-valued outputs rounded via roundToMultiple \
    (⌊r / α + 1 / 2⌋ · α, error ≤ α / 2) at step w n / max 1 (n ^ c) (equal to w n / n ^ c for \
    all n ≥ 1, avoiding division by zero at n = 0). Under non-uniform Boolean circuits and any \
    order-preserving poly(n)-bit decoding decode n : BitString (m n) → ℝ, half-open real interval \
    tests are hardwired in 12 * m n + 6 De Morgan gates (mem_circuitTests_Ico_of_monotone), so no \
    rational-endpoint precision assumption on the concentration intervals I_x is needed; the \
    general poly-size interval-test version (differentiallyPrivate_round) also covers arbitrary \
    decodings with poly(n)-gate interval circuits. Multiparty MPC constructions (Theorem 10.2) \
    and cryptographic single-curator separations (Theorem 10.5) are not formalized here."
