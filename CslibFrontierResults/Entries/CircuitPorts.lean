/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.Electrical.Port
import CslibFrontier.Languages.Electrical.PhasorCircuit
import CslibFrontier.Languages.Electrical.TwoPort

/-!
# Ports of linear circuits: Thévenin–Norton, two-port parameters, Tellegen and complex power
-/

register_result "dc-thevenin-norton-n-port" where
  title := "Thévenin and Norton equivalents of the DC port behaviour of a linear netlist"
  topic := "circuit theory"
  sources := [
    { paper := DesoerKuh1969, theorem := "Thévenin–Norton equivalent network theorem",
      locator := "Ch. 16, §3, pp. 667–678 (statement p. 669, Remark 1 p. 671, proof §3.3 p. 675)" }
  ]
  theorems := [
    Cslib.Electrical.Netlist.exists_impedance_of_unique,
    Cslib.Electrical.Netlist.exists_admittance_of_unique
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    DesoerKuh1969 (McGraw-Hill, 1969) is access-restricted and could not be retrieved for direct \
    verification of Ch. 16, §3, pp. 667-678. Lean statements and definitions in Port.lean were \
    inspected with no internal defect found. Prior PR #10456 non-author review at 0b4fa3426da7 \
    (statements, hypotheses, sign conventions, and web spot-check of §3.3 p. 675): \
    https://github.com/cslib-community/cslib-frontier/pull/10456#issuecomment-7356738634."
  scope := "For a well-formed netlist of linear resistive elements with independent and \
    controlled sources (LinearCircuit.lean) at a fixed constant input, with n well-formed ports \
    whose two terminal currents are paired (the current enters at pos and leaves at neg), the \
    DC port behaviour is the set of port voltages V and inward port currents I for which the \
    netlist with its ports driven has an operating point. If every I has exactly one V, then \
    V = V₀ + Z I for some vector V₀ and real matrix Z (Thévenin); if every V has exactly one I, \
    then I = I₀ + Y V (Norton). The book states the theorem for one terminal pair, at all times \
    and with time-varying elements allowed, under uniqueness of the network's solution when the \
    port is driven by a source; this is the DC case, generalized to n ports, and only the port \
    signals, not the internal potentials and currents, are assumed unique."

register_result "two-port-parameter-conversions" where
  title := "Conversions between impedance, admittance, hybrid and transmission parameters"
  topic := "circuit theory"
  sources := [
    { paper := DesoerKuh1969, theorem := "Table 17.1 (Conversion chart of two-port matrices)",
      locator := "Ch. 17, §5.1 p. 735, §5.2 p. 738, Eq. 5.7 p. 741, §6.1 Eq. 6.2a \
        pp. 744–745, §6.2 Eq. 6.7 p. 746, Table 17.1 p. 747" }
  ]
  theorems := [
    Cslib.Electrical.satisfiesAdmittance_inv_iff,
    Cslib.Electrical.TwoPort.satisfiesABCD_abcdOfImpedance_iff,
    Cslib.Electrical.TwoPort.satisfiesImpedance_impedanceOfABCD_iff,
    Cslib.Electrical.TwoPort.satisfiesABCD_abcdOfAdmittance_iff,
    Cslib.Electrical.TwoPort.satisfiesAdmittance_admittanceOfABCD_iff,
    Cslib.Electrical.TwoPort.satisfiesHybrid_hybridOfImpedance_iff,
    Cslib.Electrical.TwoPort.satisfiesImpedance_impedanceOfHybrid_iff
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    DesoerKuh1969 (McGraw-Hill, 1969) is access-restricted and could not be retrieved for direct \
    verification of Ch. 17, Table 17.1, pp. 735-747. Lean statements and definitions in \
    TwoPort.lean were inspected with no internal defect found. Prior PR #10456 non-author review \
    at 0b4fa3426da7 (algebraic verification and web spot-check of Table 17.1 p. 747): \
    https://github.com/cslib-community/cslib-frontier/pull/10456#issuecomment-7356738634."
  scope := "Port behaviours are relations between port voltages V and port currents I, each \
    current flowing into its port, with entries in any field K. Y = Z⁻¹ holds for any number \
    of ports when det Z is a unit. For two-ports, hybrid is (V₁, I₂) = H (I₁, V₂) and \
    transmission is (V₁, I₁) = [[A, B], [C, D]] (V₂, -I₂). Each conversion is an equivalence \
    of relations under the nonzero denominator of its column of Table 17.1: Z₂₁ for Z to ABCD, \
    C for ABCD to Z, Y₂₁ for Y to ABCD, B for ABCD to Y, Z₂₂ for Z to H and H₂₂ for H to Z. The \
    book does not list these as conditions; Cslib.Electrical.TwoPort.\
    not_satisfiesABCD_iff_of_impedance shows that Z₂₁ ≠ 0 cannot be dropped."

register_result "two-port-cascade-transmission-product" where
  title := "The transmission matrix of a cascade of two-ports is the product"
  topic := "circuit theory"
  sources := [
    { paper := DesoerKuh1969, theorem := "Eqs. 6.8–6.9",
      locator := "Ch. 17, §6.2, Fig. 6.2, pp. 746–748" }
  ]
  theorems := [
    Cslib.Electrical.TwoPort.satisfiesABCD_mul_iff
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    DesoerKuh1969 (McGraw-Hill, 1969) is access-restricted and could not be retrieved for direct \
    verification of Ch. 17, §6.2, Eqs. 6.8-6.9, pp. 746-748. Lean statement and definitions in \
    TwoPort.lean were inspected with no internal defect found. Prior PR #10456 non-author review \
    at 0b4fa3426da7 (statement and sign conventions): \
    https://github.com/cslib-community/cslib-frontier/pull/10456#issuecomment-7356738634."
  scope := "Over any field, the cascade of two two-port behaviours joins port 2 of the first to \
    port 1 of the second at a common voltage, with the current into the first's port 2 leaving \
    through the second's port 1; the second stage's current is whatever it draws, so loading is \
    included. A pair (V, I) satisfies the transmission matrix M * N exactly when it is in the \
    cascade of the behaviours with transmission matrices M and N."

register_result "tellegen-theorem" where
  title := "Tellegen's theorem for netlists"
  topic := "circuit theory"
  sources := [
    { paper := DesoerKuh1969, theorem := "Tellegen's theorem",
      locator := "Ch. 9, §4, p. 392ff" }
  ]
  theorems := [
    Cslib.Electrical.Netlist.sum_branchVoltage_mul_eq_zero
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    DesoerKuh1969 (McGraw-Hill, 1969) is access-restricted and could not be retrieved for direct \
    verification of Ch. 9, §4, p. 392ff. Lean statement and definitions in PhasorCircuit.lean were \
    inspected with no internal defect found. Prior PR #14141 non-author reviews at 7033b3b5e9 \
    (statement, hypotheses, and sign conventions; division-ring weakening applied after review): \
    https://github.com/cslib-community/cslib-frontier/pull/14141#pullrequestreview-6297075956."
  scope := "For a netlist (LinearCircuit.lean), any node potentials φ and any branch quantities j \
    with values in a division ring (for example ℝ, ℂ or ZMod 2) that satisfy KCL at every \
    non-ground node, Σ_b (φ_pos - φ_neg) j_b = 0. The book states it for branch voltages \
    satisfying KVL and branch currents satisfying KCL in any lumped network; here KVL holds by \
    construction (branch voltages are potential differences), nodes outside the netlist count as \
    ground, and the two vectors may come from different solutions or be complex conjugates."

register_result "rlc-complex-power-identity" where
  title := "Complex power of an RLC network: dissipated power and stored energies"
  topic := "circuit theory"
  sources := [
    { paper := DesoerKuh1969,
      theorem := "Driving-point impedance, power dissipated and energy stored",
      locator := "Ch. 9, §5.3–§5.4, pp. 399–402, Eqs. (5.3), (5.5), (5.6)" }
  ]
  theorems := [
    Cslib.Electrical.Netlist.IsPhasor.sum_port_mul_conj,
    Cslib.Electrical.Netlist.PhasorPortBehavior.re_sum_mul_conj_nonneg,
    Cslib.Electrical.Netlist.PhasorPortBehavior.re_sum_mul_conj_eq_zero
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    DesoerKuh1969 (McGraw-Hill, 1969) is access-restricted and could not be retrieved for direct \
    verification of Ch. 9, §5.3-§5.4, pp. 399-402, Eqs. (5.3), (5.5), (5.6). Lean statements and \
    definitions in PhasorCircuit.lean were inspected with no internal defect found. Prior PR \
    #14141 non-author reviews at 7033b3b5e9 (statements, hypotheses, and sign conventions): \
    https://github.com/cslib-community/cslib-frontier/pull/14141#pullrequestreview-6297075956."
  scope := "For a netlist of positive resistors, capacitors and inductors with n driven ports \
    (withPorts) and a phasor solution at any complex frequency s (PhasorCircuit.lean, the \
    Laplace-domain form of the Kirchhoff semantics with constant sources dropped): \
    Σ_k V_k conj(I_k) = Σ_R R|i|² + s Σ_L L|i|² + conj(s) Σ_C C|v|². The book states it for one \
    port driven by a sinusoidal current at s = jω, with (1/jω) Σ_C |I_C|²/C in place of \
    conj(s) Σ_C C|V_C|² (equal for ω ≠ 0), and reads the terms as 2 P_av and 4 jω(E_M - E_E) \
    for peak phasors. Corollaries: the real part is nonnegative for Re s ≥ 0 (passivity) and \
    zero on the imaginary axis for an LC netlist (Case 4, Eq. (5.3)). No mutual inductances or \
    ideal transformers, which the book allows."
