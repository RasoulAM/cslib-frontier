/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.Electrical.LosslessTwoPort

/-!
# Lossless two-ports between resistive terminations
-/

register_result "lossless-two-port-transducer-gain" where
  title := "A passive two-port delivers at most the available power; |Γ_in|² + G_T = 1 if lossless"
  topic := "circuit theory"
  sources := [
    { paper := Daniels1974,
      theorem := "Available power and the nonnegative attenuation of a passive coupling network",
      locator := "§16.2–§16.3, pp. 294–296, Eqs. (16.4), (16.11)" }
  ]
  theorems := [
    Cslib.Electrical.Netlist.PhasorPortBehavior.powerBalance,
    Cslib.Electrical.Netlist.PhasorPortBehavior.transducerGain_le
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    Daniels1974 (McGraw-Hill, 1974) is not open-access and could not be retrieved for direct \
    verification of §16.2-§16.3, pp. 294-296, Eqs. (16.4), (16.11). Lean statements and \
    definitions in LosslessTwoPort.lean were inspected with no internal defect found. Prior note: \
    the name Feldtkeller's equation is cited from memory."
  scope := "For a netlist with two driven ports at s = iω, driven at port 0 by a source E with \
    internal resistance R_S and loaded at port 1 by R_L: for an RLC netlist and R_S ≥ 0, \
    4R_S R_L|J₁|² ≤ |E|², i.e. G_T ≤ 1 with G_T = 4R_S R_L|J₁|²/|E|² (the book's statement for \
    a passive coupling network: the load power is at most the available power |V₀|²/(4R₁), \
    here for peak phasors with the same ratio); for an LC netlist the equality \
    |E - 2R_S J₀|² + 4R_S R_L|J₁|² = |E|², i.e. |Γ_in|² + G_T = 1."
