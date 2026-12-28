/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Quantum.TopologicalDepthLB

/-!
# Collected results: topological and correlation-based quantum state-preparation lower bounds
-/

register_result "bhv-correlation-decay-and-state-prep-time" where
  title := "Bravyi–Hastings–Verstraete exponential correlation-decay and state-preparation time \
    lower bounds (time-independent local Hamiltonians, product initial states)"
  topic := "quantum information"
  sources := [
    { paper := BravyiHastingsVerstraete2006,
      theorem := "Unnumbered connected-correlation decay bound following Eq. (2) and GHZ \
        state-preparation time lower bound (specialized to time-independent Hamiltonians and \
        product initial states, χ = 0)",
      locator := "arXiv:quant-ph/0603121v1 (14 Mar 2006, SHA-256 06a2512c), pp. 2–3 \
        (unnumbered connected-correlation bound following Eq. (2) and GHZ state-preparation \
        application on p. 3)" }
  ]
  theorems := [
    Cslib.Quantum.bhv_connectedCorr_le,
    Cslib.Quantum.bhv_state_prep_time_lower_bound,
    Cslib.Quantum.bhv_state_prep_time_linear_lb,
    Cslib.Quantum.bhv_ghz_time_lower_bound
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BravyiHastingsVerstraete2006 arXiv:quant-ph/0603121v1 (14 Mar 2006, SHA-256 06a2512c, pp. \
    2-3). Verified all 4 theorems in TopologicalDepthLB.lean and LiebRobinson.lean helpers \
    (LocalInteraction, unitaryEvol, bhvVelocity, connectedCorr, piProdState, ghzState); all 6 \
    points match and the specializations to time-independent Hamiltonians and product initial \
    states (chi = 0) are explicitly stated in title and scope."
  scope := "Continuous-time evolution U(t) = e^{-i t H} (unitaryEvol) under a time-independent \
    finite-range Hermitian LocalInteraction G q r J N_site on n q-level qudits over a finite \
    simple graph G : SimpleGraph (Fin n) of maximum degree at most Δ, with L2 operator norm. \
    For observables A supported on X and B supported on Y at graph distance L ≥ 1, decay rate \
    μ ≥ 0, and arbitrary normalized product state piProdState φ, proves connected-correlation \
    decay |C_{U(t)|φ⟩}(A, B)| ≤ 2 ‖A‖ ‖B‖ (|X| + |Y|) exp(v_BHV |t| - μ ⌊(L - 1) / 2⌋) \
    (bhv_connectedCorr_le), the fidelity-tolerant preparation time lower bound \
    (bhv_state_prep_time_lower_bound), the explicit linear-in-L regime \
    (bhv_state_prep_time_linear_lb), and the 1D n-qubit GHZ instantiation \
    (bhv_ghz_time_lower_bound). Specialized to time-independent finite-range graph Hamiltonians \
    e^{-i t H} (rather than time-dependent nearest-neighbor Hamiltonians H(t)) and product \
    initial states (correlation length χ = 0, rather than finite correlation length χ > 0) \
    compared to the unnumbered connected-correlation bound on pp. 2–3 of \
    BravyiHastingsVerstraete2006 (arXiv:quant-ph/0603121v1)."
