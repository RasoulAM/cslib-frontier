/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Quantum.Synthesis.EulerSU2
import CslibFrontier.Computability.Circuit.Quantum.FiniteField.KetBraCompilation

/-!
# Collected results: `SU(2)` Euler synthesis and active-qubit ket–bra compilation
-/

register_result "su2-euler-zyz-decomposition" where
  title := "Z–Y–Z Euler decomposition of single-qubit unitary gates"
  topic := "quantum information"
  sources := [
    { paper := NielsenChuang2010,
      theorem := "Theorem 4.1",
      locator := unverified }
  ]
  theorems := [
    Cslib.Quantum.Synthesis.su2_euler_zyz
  ]
  corollaries := [
    Cslib.Quantum.Synthesis.su2_euler_zyz_of_det_one,
    Cslib.Quantum.Synthesis.su2_euler_orthAxes
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    NielsenChuang2010 (DOI 10.1017/CBO9780511976667) is a paywalled textbook and could not be \
    legally retrieved for direct verification. Lean statements and opened definitions in \
    EulerSU2.lean were inspected with no internal defect found; locator remains null pending \
    direct inspection of the printed book. Not yet verified."
  scope := "Proves that every single-qubit unitary gate U : Cslib.Quantum.Gate 1 factors as \
    e^{i φ} R_z(α) R_y(β) R_z(γ) (su2_euler_zyz), that every U ∈ SU(2) (det U = 1) factors as \
    R_z(α) R_y(β) R_z(γ) (su2_euler_zyz_of_det_one), and that every U ∈ SU(2) factors as \
    R_n(α) R_m(β) R_n(γ) along any orthonormal pair (n, m) in ℝ³ (su2_euler_orthAxes). The \
    Section 4.2 / Theorem 4.1 locator in NielsenChuang2010 is marked unverified pending direct \
    inspection of the printed book."

register_result "dawson-nielsen-su2-balanced-commutator" where
  title := "Exact SU(2) balanced group-commutator factorization"
  topic := "quantum information"
  sources := [
    { paper := DawsonNielsen2006,
      theorem := "Section 4.1, Balanced commutators in SU(2) (Eqs. 10–13)",
      locator := "arXiv:quant-ph/0505030v2 (2005-08-23, SHA-256 4cd7033b), §4.1 pp. 8–9" }
  ]
  theorems := [
    Cslib.Quantum.Synthesis.su2_commutator_factor,
    Cslib.Quantum.Synthesis.norm_rotAxis_sub_one
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against DawsonNielsen2006 arXiv:quant-ph/0505030v2 \
    (https://arxiv.org/pdf/quant-ph/0505030v2.pdf, 2005-08-23, 15 pp., SHA-256 4cd7033b, \
    §4.1 pp. 8–9, Eqs. 10–13). Checked norm_rotAxis_sub_one, su2_commutator_factor, rotAxis, \
    and Matrix.Norms.L2Operator scope; published QIC 6(1):81–95 (2006) pagination was not \
    inspected."
  scope := "Under Mathlib's ℓ² operator norm (Matrix.Norms.L2Operator), norm_rotAxis_sub_one \
    proves ‖rotAxis n hn θ - 1‖ = 2 |sin(θ / 4)|, and su2_commutator_factor proves that every \
    U : Cslib.Quantum.Gate 1 with det U = 1 factors as U = V W V† W† with V, W ∈ SU(2) and \
    ‖V - 1‖ ≤ √‖U - 1‖ and ‖W - 1‖ ≤ √‖U - 1‖. This establishes the rigorous global constant \
    c_gc = 1 for all U ∈ SU(2), whereas DawsonNielsen2006 Section 4.1 (inspected directly in \
    arXiv:quant-ph/0505030v2, submit-qic-v2.tex) gives an informal local asymptotic c_gc ≈ 1 / √2 \
    near the identity and leaves an explicit global bound to the reader. The full Solovay–Kitaev \
    recursive approximation algorithm is not formalized in this module."

register_result "exact-quantum-ket-bra-compilation" where
  title := "Active-qubit sparse doubled ket–bra compilation of exact quantum circuits"
  topic := "quantum complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Quantum.FiniteField.compileExactQuantumCircuit,
    Cslib.Quantum.FiniteField.compileExactQuantumCircuit_normalized
  ]
  review := .agentReviewed
  reviewNote := "Agent faithfulness and non-vacuity audit of original library result by \
    reviewer-t1-1c-shard3 on 2026-12-11 (not human review). Checked compileExactQuantumCircuit, \
    compileExactQuantumCircuit_normalized, projProb, activeWires, multiQubitCount, \
    compiledKetBraNetwork, Loopless, MaxDegreeLE, toMultigraph_compiledKetBraNetwork_eq, and \
    checked non-vacuous test witnesses (p = 0, p = 1 with α = 1/2 over cliffordToF17, and \
    r = 0) in CslibFrontierTests/Computability/Circuit/Quantum/FiniteField/KetBraCompilation.lean."
  scope := "Original library infrastructure compiling any exact or uniformly postselected quantum \
    circuit Q : Cslib.Quantum.Circuit (n + m) with gate arities ≤ r (1 ≤ r), entries in a \
    conjugate-closed subring R ⊆ ℂ, disjoint output/postselection wires \
    measWires : Fin ℓ ⊕ Fin p ↪ Fin (n + m), and unital ring homomorphism π : R →+* K into a \
    loopless sparse doubled ket–bra Boolean tensor network N over K with at most \
    r * s₂ + (ℓ + p) active qubits, at most (3 * r + 2) * s₂ + 3 * (ℓ + p) vertices, at most \
    4 * r * s₂ + 2 * (ℓ + p) edges, MaxDegreeLE (2 * r), input/target/homomorphism-independent \
    multigraph (via toMultigraph_compiledKetBraNetwork_eq), and contraction π α * [y = f x] \
    (and normalized indicator [y = f x] over any field K when π α ≠ 0). Non-vacuous witnesses \
    for p = 0, p = 1 (α = 1/2 over cliffordToF17), and the r = 0 degree boundary are checked in \
    CslibFrontierTests/Computability/Circuit/Quantum/FiniteField/KetBraCompilation.lean."
