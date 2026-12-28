/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.QIP.IP
import CslibFrontier.Computability.Complexity.Classes.QIP.InputUniform
import CslibFrontier.Computability.Complexity.Classes.QIP.PSPACE

/-! # Quantum interactive proofs equal polynomial space (Jain–Ji–Upadhyay–Watrous) -/

register_result "qip-eq-pspace" where
  title := "Jain–Ji–Upadhyay–Watrous: QIP equals PSPACE"
  topic := "quantum complexity"
  sources := [
    { paper := JainJiUpadhyayWatrous2011,
      theorem := "QIP = PSPACE (unnumbered)",
      locator := "§1.2, p. 4 and §§3–4, pp. 13–23 (author's Nov. 29, 2011 manuscript; \
        journal pagination unchecked)" }
  ]
  theorems := [
    Cslib.Complexity.QIPInput_eq_PSPACE,
    Cslib.Complexity.PromiseQIPInput_eq_promiseClass_PSPACE,
    Cslib.Complexity.QIP_eq_PSPACE,
    Cslib.Complexity.PromiseQIP_eq_promiseClass_PSPACE
  ]
  corollaries := [
    Cslib.Complexity.PromiseQIPInput_subset_promiseClass_PSPACE,
    Cslib.Complexity.PromiseQIP_subset_PromiseQIPInput,
    Cslib.Complexity.PSPACE_subset_QIP
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent outside-authoring-fleet agent primary-source check (SOURCE PASS, \
    2026-12-25; agent review is not human review) at commit \
    15870ae66cfd0bfcdc676b44a97ffaaf8d841888 \
    (https://github.com/cslib-community/cslib-frontier/pull/22212#issuecomment-8056189842) \
    against the Nov. 29, 2011 author manuscript \
    (https://cs.uwaterloo.ca/~watrous/Papers/QIPequalsPSPACE.pdf, §1.2 p. 4, §2.4 p. 10, and \
    §§3–4 pp. 13–23). Subsequent edits on PR #22212 factored shared fixed-instance circuit \
    semantics across both verifier models (requiring the positive private width that both verifier \
    structures already carry), shared the Fin register packings, removed the parallel \
    length-uniform oracle surface and redundant class corollaries, and updated attribution and \
    scope notes without changing the four registered equality statements or verifier semantics."
  scope := "Proves QIPInput enc = PSPACE enc, PromiseQIPInput enc = promiseClass (PSPACE enc), \
    QIP enc = PSPACE enc, and PromiseQIP enc = promiseClass (PSPACE enc) — from which \
    QIPInput enc = QIP enc and PromiseQIPInput enc = PromiseQIP enc follow directly — together \
    with the direct upper bound PromiseQIPInput_subset_promiseClass_PSPACE, the exact embedding \
    PromiseQIP_subset_PromiseQIPInput, and PSPACE_subset_QIP (from QIP.IP), for every α : Type \
    (universe 0) and every injective binary encoding enc : α ↪ List Bool. PromiseQIPInput and \
    QIPInput use full-input-generated polynomial-time verifiers (InputUniformInteractiveVerifier \
    in QIP.InputUniform) whose unary register widths and circuit turns are computed in polynomial \
    time from the full binary input x : List Bool, starting in the all-zero basis state with no \
    x.length ≤ privateWidth x bound (matching §2.4, p. 10 of the Nov. 29, 2011 author manuscript). \
    PromiseQIP and QIP use length-uniform verifiers (UniformInteractiveVerifier, matching \
    Watrous2008 §VI.1) generated from unary x.length with x placed in inputState, embedded with \
    exact acceptance-probability preservation via UniformInteractiveVerifier.toInputUniform \
    (prepending NOT gates on the 1-bits of x). Both models share the fixed-instance unitary \
    circuit and measurement semantics in Circuit.Quantum.Interactive over the PhaseGateCode gate \
    set (Hadamard, NOT, CNOT, Toffoli, S = diag(1, i), controlled-S, and their inverses, \
    containing the manuscript's Toffoli, Hadamard, and S gates), with zero-initialized ancillas, \
    a final measurement of output qubit 0, polynomially many messages (empty initial turn for \
    prover-first protocols), completeness 2/3, and soundness 1/3 against unrestricted \
    finite-dimensional unitary prover strategies (equivalently general finite-dimensional \
    CPTP-channel provers via mem_PromiseQIPInput_iff_qipChannelValue and \
    mem_PromiseQIP_iff_qipChannelValue). PSPACE is total deterministic decision by one native \
    multi-tape Turing machine in polynomial space (ComputableInPolySpace), and \
    promiseClass (PSPACE enc) comprises promise problems separated by a PSPACE enc language. \
    Proof-route distinction: the Jain–Ji–Upadhyay–Watrous manuscript starts from the \
    Marriott–Watrous one-coin normal form (with a computational-basis measurement followed by a \
    classical acceptance predicate, compatible with the output-qubit convention since that \
    predicate can be computed into an output qubit) and applies a parallel finite-precision SDP \
    analysis. By contrast, the Lean proof proves PromiseQIPInput_subset_promiseClass_PSPACE \
    directly from the full-input verifier by padding 0-message verifiers to 2 messages, computing \
    exact GaussianInt / (√2)^h matrix entries in polynomial space (Aharonov2003, \
    FortnowRogers1999), reducing to exact perfect completeness at threshold 1/2 with soundness at \
    most 35/36, lifting the exact entry oracle through Kitaev–Watrous round compression \
    (KitaevWatrous2000, Watrous2008) without compiling back to a gate set, and invoking the \
    fixed-point matrix multiplicative-weights (MMWU) SDP solver (AroraHazanKale2012, \
    JainJiUpadhyayWatrous2011). For the reverse inclusion, PSPACE_subset_QIP (via PSPACE ⊆ IP, \
    Shamir1992, and IP ⊆ AM[poly], GoldwasserSipser1986) is lifted to promiseClass (PSPACE enc) \
    and transported into PromiseQIPInput through PromiseQIP_subset_PromiseQIPInput. Equivalence to \
    arbitrary elementary universal gate sets (Solovay–Kitaev), uniform QIP(m) = QIP(3) gate \
    compilation, and general inverse-polynomial-gap multi-round thresholds are not proved. The \
    locator cites the Nov. 29, 2011 author manuscript; published J. ACM 58(6) pagination is \
    unchecked."
