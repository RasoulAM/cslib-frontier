/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.KPlayerGame.Basic
import CslibFrontier.Computability.PCP.KPlayerGame.Bridges
import CslibFrontier.Computability.PCP.KPlayerGame.Quantum
import CslibFrontier.Computability.PCP.KPlayerGame.NoSignaling

/-!
# Collected results: multiplayer quantum, commuting-operator, and no-signaling hierarchy

## References

* Uses `CslibFrontierResults.Registry` authored by Christian Reitwiessner.
-/

register_result "mermin-ghz-quantum-pseudo-telepathy" where
  title := "Mermin three-player GHZ quantum pseudo-telepathy separation"
  topic := "nonlocal games"
  sources := [
    { paper := DinurHarshaVenkatYuen2017, theorem := "Three-player GHZ game (val=3/4, omega*=1)",
      locator := "arXiv:1610.08349v2 (26 June 2017, 18 pp.), Section 1.2, p. 8" }]
  theorems := [Cslib.PCP.KPlayerGame.quantumWinProb_ghzGame_ghzQuantumStrategy,
    Cslib.PCP.KPlayerGame.quantumValue_ghzGame, Cslib.PCP.KPlayerGame.commutingValue_ghzGame,
    Cslib.PCP.KPlayerGame.value_ghzGame_lt_quantumValue]
  corollaries := [Cslib.PCP.KPlayerGame.value_ghzGame]
  review := .recorded
  scope := "GHZ over odd-parity triples: value 3/4 vs 3-qubit GHZ state + Pauli -X/-Y prob 1. \
    Background credit: Mermin (1990, paywalled; not in sources)."

register_result "bvy15-kplayer-anchoring" where
  title := "Multiplayer k-player anchoring value identities"
  topic := "nonlocal games"
  sources := [{ paper := BavarianVidickYuen2015,
    theorem := "Definition 9 and Proposition 10, equation (8)",
    locator := "arXiv:1509.07466v1 (24 Sept. 2015, 37 pp.), Section 3.3, pp. 12-13" }]
  theorems := [Cslib.PCP.KPlayerGame.quantumValue_anchored]
  corollaries := [Cslib.PCP.KPlayerGame.value_anchored,
    Cslib.PCP.KPlayerGame.commutingValue_anchored, Cslib.PCP.KPlayerGame.noSignalingValue_anchored]
  review := .recorded
  scope := "For finite P, nonempty finite A, alpha in [0, 1], proves \
    (G.anchored alpha).quantumValue = 1 - (1 - alpha)^|P| * (1 - G.quantumValue), plus classical, \
    commuting, and NS identities."

register_result "holmgren-yang-honest-referee-sub-nosignaling" where
  title := "Holmgren-Yang honest-referee parallel repetition and sub-no-signaling equivalence"
  topic := "nonlocal games"
  sources := [{ paper := HolmgrenYang2019,
    theorem := "Definitions 3.1 and 3.3, Proposition 3.5, and Proposition 3.6",
    locator := "ECCC Technical Report TR18-121 (2018, 25 pp.), Section 3, pp. 9-10" }]
  theorems := [Cslib.PCP.KPlayerGame.pow_honestRefereeNSValue_le_honestRefereeNSValue_pow,
    Cslib.PCP.KPlayerGame.subNoSignalingValue_eq_one_iff_honestRefereeNSValue_eq_one]
  corollaries := [Cslib.PCP.KPlayerGame.noSignalingValue_le_honestRefereeNSValue,
    Cslib.PCP.KPlayerGame.honestRefereeNSValue_le_subNoSignalingValue]
  review := .recorded
  scope := "Proves G.honestRefereeNSValue^n <= (G.pow n).honestRefereeNSValue (Prop. 3.5) and \
    G.subNoSignalingValue = 1 <-> G.honestRefereeNSValue = 1 (Prop. 3.6) by compactness."

register_result "pr-box-chsh-nosignaling-separation" where
  title := "Popescu-Rohrlich box no-signaling separation on CHSH"
  topic := "nonlocal games"
  sources := [{ paper := BarrettLindenMassarPironioPopescuRoberts2005,
    theorem := "Section I (PR box achieving CHSH value 1) and Sections II.A and III",
    locator := "arXiv:quant-ph/0404097v1 (12 pp.), Section I p. 2, Section II.A eqs. (1)-(4) \
      p. 2, Section III pp. 7-8" }]
  theorems := [Cslib.PCP.KPlayerGame.noSignalingWinProb_chsh_prBox,
    Cslib.PCP.KPlayerGame.noSignalingValue_ofTwoProverGame_chsh,
    Cslib.PCP.KPlayerGame.commutingValue_lt_noSignalingValue_chsh]
  corollaries := [Cslib.PCP.KPlayerGame.commutingValue_le_noSignalingValue,
    Cslib.PCP.KPlayerGame.isNoSignaling_iff_singleUpdate]
  review := .recorded
  scope := "PR box on ofTwoProverGame chsh: win prob 1 and commutingValue = cos^2(pi/8) < 1."
