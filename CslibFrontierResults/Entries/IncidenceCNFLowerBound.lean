/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.ArbitraryCharacteristic

/-!
# Collected results: exponential lower bounds for syntactically multilinear circuits on the
incidence-graph 2-CNF and its corollaries
-/

section
open Cslib.Circuits.IncidenceCNF

register_result "incidence-cnf-sml-lower-bound" where
  title := "Exponential lower bound for syntactically multilinear circuits computing the \
    incidence-graph monotone 2-CNF over every field"
  topic := "circuit complexity"
  sources := [
    { paper := Anonymous2026MonotoneCNF, theorem := "Theorem 1",
      locator := "multilinear-circuit-lower-bound.tex at 3ab2d8e0feb3883882cebdb79134efc65a828544, \
        Section 1 (sec:function), Theorem 1 (thm:main)" }
  ]
  theorems := [
    exists_uniform_rpow_le_size,
    exists_rpow_le_size
  ]
  review := .recorded
  scope := "Unconditional exponential lower bound for syntactically multilinear binary arithmetic \
    circuits computing the multilinear representative P_n of the incidence-graph monotone 2-CNF \
    H_n on N = n + n(n-1)/2 bits. exists_uniform_rpow_le_size matches Theorem 1's \
    uniform-in-characteristic quantifier: for every characteristic p (zero or prime), one \
    existential exponent δ > 0 and one threshold on n give 2^(N^δ) ≤ A.size simultaneously over \
    every field F of characteristic p (UniformSMLBound p δ); exists_rpow_le_size specializes this \
    to any field F (SMLBound F δ). Differences from Theorem 1: (1) proves only an existential \
    δ > 0 per characteristic, not the explicit no-ports exponents Ω(N^(α/(6+3α))) of Eq. (2) or \
    Ω(N^(1/4)/(log N)^(5/4)) in characteristic two of Eq. (3), and uses the complete-graph \
    projection on the ports side rather than the sparse degree-3 projection; (2) counts gates \
    (A.size) in arithSignature F (binary addition, multiplication and field constants, without a \
    separate subtraction gate) where Theorem 1 counts wires with multiplicity in {+, -, *, \
    constants} (for fan-in two these differ by at most a constant factor)."

register_result "incidence-cnf-dd-lower-bound" where
  title := "Exponential lower bound for deterministic decomposable Boolean circuits (d-Ds) \
    computing the incidence-graph 2-CNF"
  topic := "circuit complexity"
  sources := [
    { paper := Anonymous2026MonotoneCNF, theorem := "Corollary 2",
      locator := "multilinear-circuit-lower-bound.tex at 3ab2d8e0feb3883882cebdb79134efc65a828544, \
        Section 1.1, Corollary 2 (cor:dd)" }
  ]
  theorems := [exists_rpow_le_size_of_isDeterministicDecomposable]
  review := .recorded
  scope := "Unconditional bound 2^(N^δ) ≤ 4 * c.size for some δ > 0 and all sufficiently large n, \
    for every deterministic decomposable Boolean circuit (Circuit.IsDeterministicDecomposable \
    over Boolean.signature, allowing arbitrary fan-out and NOT gates) computing H_n on \
    N = n + n(n-1)/2 bits. Differences from Corollary 2: counts gates (4 * c.size) where \
    Corollary 2 counts wires (2^(N^Ω(1)) wires), and proves an existential δ > 0 without \
    inheriting the explicit characteristic-two no-ports rate of Eq. (3)."

register_result "incidence-cnf-read-once-parity-bp-lower-bound" where
  title := "Exponential lower bound for syntactic read-once parity branching programs computing \
    the incidence-graph 2-CNF"
  topic := "circuit complexity"
  sources := [
    { paper := Anonymous2026MonotoneCNF, theorem := "Corollary 3",
      locator := "multilinear-circuit-lower-bound.tex at 3ab2d8e0feb3883882cebdb79134efc65a828544, \
        Section 1.1, Corollary 3 (cor:bp)" }
  ]
  theorems := [exists_rpow_le_wireCount_of_isReadOnce]
  review := .recorded
  scope := "Unconditional bound 2^(N^δ) ≤ 2 + 5 * B.wireCount for some δ > 0 and all sufficiently \
    large n, for every syntactic read-once parity branching program (NBP.IsReadOnce, \
    NBP.AcceptsParity, allowing path-dependent variable orders) computing H_n on N = n + n(n-1)/2 \
    bits. Differences from Corollary 3: bounds 2 + 5 * B.wireCount (branching-program wires/edges) \
    with an existential δ > 0 rather than bare edge count, and does not inherit the explicit \
    characteristic-two no-ports rate of Eq. (3)."

register_result "incidence-cnf-read-once-abp-lower-bound" where
  title := "Exponential lower bound for syntactic read-once algebraic branching programs agreeing \
    with the incidence-graph 2-CNF"
  topic := "circuit complexity"
  sources := [
    { paper := Anonymous2026MonotoneCNF, theorem := "Corollary 4",
      locator := "multilinear-circuit-lower-bound.tex at 3ab2d8e0feb3883882cebdb79134efc65a828544, \
        Section 1.1, Corollary 4 (cor:abp)" }
  ]
  theorems := [exists_rpow_le_edgeCount]
  review := .recorded
  scope := "Over any field F, proves 2^(N^δ) ≤ 2 + 6 * P.edgeCount for some δ > 0 and all \
    sufficiently large n, for every syntactic read-once algebraic branching program \
    (ABP.IsReadOnce, ABP.AgreesWith, allowing path-dependent variable orders) agreeing with H_n \
    on the Boolean cube. Differences from Corollary 4: gives an existential δ > 0 per field F \
    rather than every 0 < δ < δ_χ uniformly across fields of characteristic χ from Theorem 1's \
    δ_χ, and bounds 2 + 6 * P.edgeCount rather than P.edgeCount directly (the linear factor is \
    absorbed by any smaller exponent)."

register_result "incidence-cnf-probabilistic-circuit-lower-bound" where
  title := "Exponential lower bound for decomposable probabilistic circuits with signed weights \
    computing a nonzero multiple of the incidence-graph 2-CNF"
  topic := "circuit complexity"
  sources := [
    { paper := Anonymous2026MonotoneCNF, theorem := "Corollary 5",
      locator := "multilinear-circuit-lower-bound.tex at 3ab2d8e0feb3883882cebdb79134efc65a828544, \
        Section 1.1, Corollary 5 (cor:pc)" }
  ]
  theorems := [exists_rpow_le_size_of_probabilistic]
  review := .recorded
  scope := "Over any field F (in particular F = ℝ), proves 2^(N^δ) ≤ 5 * c.size + 2 for some \
    δ > 0 and all sufficiently large n, for every decomposable probabilistic circuit \
    (Circuit (Probabilistic.signature F), IsDecomposableAt (· = .mul), binary products, binary \
    weighted sums of either sign, univariate input leaves) computing a nonzero scalar multiple k \
    of H_n on the Boolean cube. Differences from Corollary 5: gives an existential δ > 0 per \
    field F rather than every 0 < δ < δ_0 over ℝ from Theorem 1's δ_0, and counts units \
    (5 * c.size + 2) where Corollary 5 counts edges."

register_result "incidence-cnf-single-cycle-lower-bound" where
  title := "Exponential lower bound for syntactically multilinear circuits computing the \
    single-cycle predicate"
  topic := "circuit complexity"
  sources := [
    { paper := Anonymous2026MonotoneCNF, theorem := "Corollary 6",
      locator := "multilinear-circuit-lower-bound.tex at 3ab2d8e0feb3883882cebdb79134efc65a828544, \
        Section 1.1, Corollary 6 (cor:cycle)" }
  ]
  theorems := [exists_rpow_le_size_cycleFn]
  review := .recorded
  scope := "Over any field F, proves 2^((m^2)^γ) ≤ A.size for some γ > 0 and all sufficiently \
    large m, for every syntactically multilinear binary arithmetic circuit computing the \
    multilinear representative of the single-cycle predicate cycleFn m on m^2 bits. Differences \
    from Corollary 6: gives an existential γ > 0 per field F (chosen as δ / 4 rather than every \
    0 < γ < δ_χ / 2 uniformly across fields of characteristic χ from Theorem 1's δ_χ), and counts \
    gates (A.size) in arithSignature F where Corollary 6 counts wires."

end
