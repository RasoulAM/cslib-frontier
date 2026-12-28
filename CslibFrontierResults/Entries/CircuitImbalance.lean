/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CircuitImbalance
import CslibFrontier.Algorithms.WordRAM.LinearProgramming.CircuitImbalance

/-!
# Collected results: circuit-imbalance duality, single-round Tardos rounding, and Gram–Bareiss
kernel projection
-/

register_result "circuit-imbalance-duality-and-tardos-rounding" where
  title := "Circuit-imbalance duality, subdeterminant upper bound, and single-round Tardos \
    variable fixing"
  topic := "combinatorial optimization"
  sources := [
    { paper := Tardos1986, theorem := unverified, locator := unverified },
    { paper := Schrijver1986, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.LinearAlgebra.CircuitImbalance.exists_conformal_circuit_sum,
    Cslib.LinearAlgebra.CircuitImbalance.circuitImbalance_eq_dual,
    Cslib.LinearAlgebra.CircuitImbalance.circuitImbalance_le_maxSubdet,
    Cslib.LinearAlgebra.CircuitImbalance.convexQP_kkt_coord_bounds,
    Cslib.LinearAlgebra.CircuitImbalance.optimal_eq_zero_of_circuit_slack_gt,
    Cslib.LinearAlgebra.CircuitImbalance.optimal_slack_eq_zero_of_cocircuit_primal_gt,
    Cslib.LinearAlgebra.CircuitImbalance.tardos_ceil_round_fixes_variable
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    all seven theorems in CircuitImbalance.lean were inspected and show no internal defects, with \
    honest scope excluding the full strongly polynomial LP outer loop, but Tardos (1986) and \
    Schrijver (1986) are paywalled and could not be inspected directly. Not yet verified."
  scope := "Pure linear-algebraic and LP optimality foundations over linearly ordered fields \
    (and ℤ-matrices via Cramer's rule): conformal circuit decompositions, self-duality \
    HasCircuitImbalanceLe (ker A) κ ↔ HasCircuitImbalanceLe (range Aᵀ) κ, Hadamard/subdeterminant \
    bound κ ≤ Δ, convex QP KKT coordinate bounds, circuit/cocircuit active-set crossover criteria, \
    and a single-round Tardos ceiling-rounding variable-fixing step. Does not formalize Tardos's \
    complete strongly polynomial LP algorithm, an iterative variable-elimination outer loop, or \
    the layered least-squares extensions of Vavasis–Ye (1996) and \
    Dadush–Huiberts–Natura–Végh (2024)."

register_result "gram-bareiss-kernel-projection-wordram" where
  title := "Exact unweighted Gram–Bareiss kernel projection in O((m + n)³) instructions on \
    Θ((m + n)(L + log(m + n)))-bit words"
  topic := "combinatorial optimization"
  sources := [
    { paper := Tardos1986, theorem := unverified, locator := unverified },
    { paper := Schrijver1986, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.LinearProgramming.bareissKernelProjectCode_execWithin
  ]
  corollaries := [
    Cslib.Algorithms.WordRAM.LinearProgramming.bareissKernelProjectCode_not_readsWidth,
    Cslib.Algorithms.WordRAM.LinearProgramming.bareissKernelProjectCode_isRandFree
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    Lean Word-RAM theorems and EncodesKernelProjection specification were inspected and show no \
    internal defects (with the super-logarithmic word-width assumption explicitly stated in title \
    and scope), but Tardos (1986) and Schrijver (1986) are paywalled and could not be inspected \
    directly. Not yet verified."
  scope := "Width-blind deterministic Basis.standard Word-RAM subroutine computing an exact \
    minor-scaled rational representation (p_num, p_den) of the unweighted orthogonal projection of \
    c ∈ ℤⁿ onto ker(A) (A ∈ ℤᵐˣⁿ, including rank-deficient A) via fraction-free Sylvester–Bareiss \
    elimination of [A Aᵀ | A c]. Instruction count 184 * (m + n + 1) ^ 3 is independent of entry \
    bit-length L under the super-logarithmic single-word width assumption \
    w ≥ bareissGramWidth (m + n) L = Θ((m + n) * (L + log(m + n))); does not formalize the full \
    strongly polynomial LP algorithm or weighted Dikin projections."
