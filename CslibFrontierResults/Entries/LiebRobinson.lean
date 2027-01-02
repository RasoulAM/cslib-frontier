/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.LiebRobinson

/-!
# Collected results: Lieb-Robinson commutator bounds and local-evolution truncation
-/

register_result "lieb-robinson-commutator-bound" where
  title := "Finite-range Lieb–Robinson commutator bound for local qudit Hamiltonians on \
    bounded-degree graphs"
  topic := "quantum information"
  sources := [
    { paper := NachtergaeleSims2006,
      theorem := "Section 2, Eq. (6) (explicit Lieb–Robinson commutator norm bound, derived from \
        Theorem 1)",
      locator := "arXiv:math-ph/0506030v3 (2 Sep 2005, SHA-256 c6af8d70), §2 Eq. (6), p. 3" },
    { paper := BravyiHastingsVerstraete2006,
      theorem := "Lieb–Robinson commutator bound and Endnote [11]",
      locator := "arXiv:quant-ph/0603121v1 (14 Mar 2006, SHA-256 06a2512c), p. 2 and Endnote [11] \
        p. 4" }
  ]
  theorems := [
    Cslib.Quantum.lieb_robinson_commutator_bound,
    Cslib.Quantum.lieb_robinson_commutator_bound_right,
    Cslib.Quantum.lieb_robinson_commutator_bound_velocity
  ]
  review := .recorded
  scope := "Continuous-time Heisenberg evolution τ_t(A) = e^{i t H} A e^{-i t H} (heisenbergEvol) \
    under a finite-range Hermitian LocalInteraction G q r J N_site on n q-level qudits over a \
    finite simple graph G : SimpleGraph (Fin n) of maximum degree at most Δ, with operator norm \
    l2OpNorm. For observables A supported on X and B supported on Y with L ≤ setEdist G X Y, \
    decay parameter μ ≥ 0, and arbitrary real time t (positive or negative), proves \
    ‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ |X| exp(r_LR |t| - μ L) (lieb_robinson_commutator_bound) and the \
    symmetric |Y|-factor bound (lieb_robinson_commutator_bound_right) with temporal growth rate \
    r_LR = lrRate Δ r J N_site μ = 2 J (Δ + 1)^r N_site e^{μ r}; for μ > 0, \
    lieb_robinson_commutator_bound_velocity rewrites the exponent to μ (v_LR |t| - L) with \
    effective light-cone velocity v_LR = lrVelocity Δ r J N_site μ = r_LR / μ (historically \
    crediting LiebRobinson1972, paywalled). Specialized to time-independent finite-range graph \
    interactions rather than general exponentially decaying infinite-volume B_λ interactions or \
    the supremum-form Theorem 1 / Eqs. (4)-(5) of NachtergaeleSims2006, or time-dependent \
    Hamiltonians (BravyiHastingsVerstraete2006)."

register_result "bhv-local-evolution-truncation" where
  title := "Restricted-Hamiltonian graph-ball local-evolution truncation bound for Heisenberg \
    dynamics"
  topic := "quantum information"
  original := true
  sources := [
    { paper := BravyiHastingsVerstraete2006,
      theorem := "Eq. (2) (background context: local light-cone approximation via normalized \
        partial trace / Haar average)",
      locator := "arXiv:quant-ph/0603121v1 (14 Mar 2006, SHA-256 06a2512c), pp. 2-3, Eq. (2)" }
  ]
  theorems := [
    Cslib.Quantum.bhv_local_evolution_truncation,
    Cslib.Quantum.bhv_local_evolution_truncation_velocity
  ]
  review := .recorded
  scope := "Independent restricted-Hamiltonian graph-ball result (not claiming the normalized \
    partial trace / Haar-average approximant endpoint of BravyiHastingsVerstraete2006 Eq. (2), \
    which is credited as background context only). For any finite-range Hermitian \
    LocalInteraction G q r J N_site on a finite simple graph G of maximum degree at most Δ, \
    observable A supported on X, ball radius ℓ : ℕ, decay parameter μ ≥ 0, and real time t, \
    proves ‖τ_t(A) - τ_t^{loc}(A)‖ ≤ ‖A‖ |X| exp(r_BHV |t| - μ ℓ), where τ_t^{loc} evolves \
    under the restricted interaction H.restrict (graphBall G X ℓ) and \
    r_BHV = bhvRate Δ r J N_site μ = 2 J (Δ + 1)^(2 r) N_site e^{μ r} is the temporal growth \
    rate; for μ > 0, bhv_local_evolution_truncation_velocity rewrites the exponent to \
    μ (v_BHV |t| - ℓ) with single-ball truncation velocity v_BHV = bhvVelocity Δ r J N_site μ = \
    r_BHV / μ, decaying exponentially in ℓ. Approximates τ_t(A) directly by \
    restricted-Hamiltonian Heisenberg evolution on graphBall G X ℓ via Duhamel interpolation \
    rather than by normalized partial trace (equivalently Haar averaging) outside distance ℓ as \
    in BravyiHastingsVerstraete2006 Eq. (2); no bridge to that approximant is claimed."
