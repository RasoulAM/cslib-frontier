/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.GoldenRatioParity

/-!
# Collected results: Paturi–Saks golden-ratio threshold circuits for parity
-/

register_result "paturi-saks-golden-ratio-parity" where
  title := "Paturi–Saks all-depth golden-ratio threshold circuits for parity"
  topic := "circuit complexity"
  sources := [
    { paper := PaturiSaks1994,
      theorem := "Theorem 1",
      locator := "Information and Computation 112(2):257–272 (1994), Section 3, Theorem 1, \
        p. 260 (proof pp. 261–262)" },
    { paper := PaturiSaks1990,
      theorem := "Theorem 1",
      locator := "FOCS 1990, pp. 397–404, Section 2, Theorem 1, p. 399" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Threshold.exists_goldenRatio_parity_circuit,
    Cslib.Circuits.Boolean.WeightedThreshold.exists_goldenRatio_parity_circuit,
    Cslib.Circuits.Boolean.Threshold.exists_linear_wire_parity_circuit,
    Cslib.Circuits.Boolean.WeightedThreshold.exists_linear_wire_parity_circuit
  ]
  corollaries := [
    Cslib.Circuits.Boolean.inv_fib_sub_one_le_goldenRatio_pow,
    Cslib.Circuits.Boolean.le_two_pow_fib_sub_one_log_log
  ]
  review := .recorded
  reviewNote := "Upgraded Theorem 1 Lean proof (eliminating the extra multiplicative factor D, \
    adding O(m) node-count bounds, and adding O(log log m)-depth linear-wire specializations) \
    awaits separate-context delta primary-source check against Paturi-Saks (1994) §3 Theorem 1 \
    (pp. 260-262) and Paturi-Saks (1990) §2 Theorem 1 (p. 399); not human review."
  scope := "For every depth D ≥ 2, constructs a depth-D threshold circuit computing parity m with \
    exact Fibonacci wire excess exponent 1 / (F_{D+1} - 1) (where F_k = Nat.fib k and \
    1 / (F_{D+1} - 1) ≤ 4 * Real.goldenRatio ^ (-D) via inv_fib_sub_one_le_goldenRatio_pow), \
    constant prefactor independent of D, and O(m) gates/nodes. In unweighted Threshold.signature \
    (m ≥ 1, Layer-0 input negations only), proves depthWith thresholdCost ≤ D, unweighted \
    depth ≤ D + 1, totalFanIn ≤ 59 * m ^ (1 + 1 / (F_{D+1} - 1)), and size ≤ 5 * m; for all \
    D : ℕ and m ≥ 1 with m ≤ 2 ^ (F_{D+1} - 1) (attained at D = 2 * Nat.log 2 (Nat.log 2 m + 1) \
    + 4 by le_two_pow_fib_sub_one_log_log), Threshold.exists_linear_wire_parity_circuit yields \
    totalFanIn ≤ 118 * m and size ≤ 5 * m. In WeightedThreshold.signature (all m : ℕ, compiling \
    Layer-0 negations into ±1 per-slot weights and integer thresholds t with |t| ≤ arity + 1), \
    proves exact depth ≤ D, both totalFanIn and active wireCount \
    ≤ 58 * m ^ (1 + 1 / (F_{D+1} - 1)), and size ≤ 4 * m + 1; for all D ≥ 1 and m : ℕ with \
    m ≤ 2 ^ (F_{D+1} - 1), WeightedThreshold.exists_linear_wire_parity_circuit yields \
    totalFanIn ≤ 116 * m, wireCount ≤ 116 * m, and size ≤ 4 * m + 1. \
    Model conventions relative to Paturi-Saks Theorem 1: certifies general bounded-depth threshold \
    DAGs (where a higher-level gate may consume original input wires directly alongside \
    intermediate wires, e.g., at m = 2, D = 2 via BlockBundle.linPos1 / BlockBundle.topLines), \
    whereas Paturi-Saks's layered presentation assumes adjacent-level edges (leaving an explicit \
    layered-only wire bound separate); holds for all D ≥ 2 (and down to D ≥ 0 / D ≥ 1 on the \
    linear-wire specializations) without requiring a D = O(log log m) upper cutoff; uses \
    unweighted gates with Layer-0 negations or ±1 per-slot weights with integer thresholds under \
    ≥ threshold (note that duplicated parallel wire slots merge to aggregated lineWeight = 2 in \
    wireCount) rather than O(log m)-bit integer weights under strict > 0 with a constant-1 source. \
    For lower-bound comparison, Impagliazzo, Paturi, and Saks (ImpagliazzoPaturiSaks1997, Section \
    1, p. 694; Corollaries 2 and 4) match the O(log log m) depth threshold for linear wire count \
    while using a different exponential base in the superlinear wire-count exponent \
    (1 + 1 / (F_{D+1} - 1) with Fibonacci base φ = Real.goldenRatio here, versus lower-bound \
    bases 3 and 1 + √2 in ImpagliazzoPaturiSaks1997)."
