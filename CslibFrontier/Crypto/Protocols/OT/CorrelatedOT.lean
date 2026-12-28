/-
Copyright (c) 2026 Cslib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Frontier Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedOT.Basic
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedOT.HashedROT
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedOT.Realization
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedOT.TwoBatchClient

/-!
# Shared-Offset Correlated Random Oblivious Transfer (`F_COT`) Interface

Barrel module for the shared-offset batched correlated random oblivious transfer (`F_COT`) ideal
interface, correlation-robust hashed random-OT bridge, silent-compatible realization layer, and
two-batch reversed-role client:

* **`CslibFrontier.Crypto.Protocols.OT.CorrelatedOT.Basic`**: `COTCorrelation`, `COTSenderView`,
  `COTReceiverView`, `COTCorrelation.Valid`, `cotSample`, `cotIdealDist`, `cotSpec`, `cotAnswer`,
  `cotWorld`, `cotFunctionality`, the exact receiver-view conditional law
  (`cotIdealDist_receiver_view_law`), and formal separation from independent `MPC.randomOTDist`
  for `2 ≤ k` and `2 ≤ Fintype.card R` (`cotIdealDist_ne_randomOTDist`).
* **`CslibFrontier.Crypto.Protocols.OT.CorrelatedOT.HashedROT`**: role-swapped subfield-VOLE
  bridge (`cotToVOLE`; COT sender = VOLE receiver, COT receiver = VOLE sender), unhashed linear
  correlation invariant (`cotUnhashed_unchosen_add_chosen`), and correlation-robust hash conversion
  (`cotHashedSender`, `cotHashedReceiver`, `cotHashedUnchosen`, `cotHashedIdealReceiverView`,
  `cotHashToROT_correct`, `cotHashToROT_idealCOT_sender_indistinguishable`) delegating directly to
  `Cslib.Crypto.Protocols.VOLE.silentROT_idealVOLE_sender_indistinguishable`.
* **`CslibFrontier.Crypto.Protocols.OT.CorrelatedOT.Realization`**: silent-compatible
  transcript-emitting `COTRealization` interface mirroring `VOLE.Realization` (`COTSenderSimOut`,
  `COTReceiverSimOut`, `fcotCorruptSenderIdeal`, `fcotCorruptReceiverIdeal`,
  `fcotCorruptSenderAdvantage`, `fcotCorruptReceiverAdvantage`, `idealCOTRealization`, and
  single-session hybrid lifts).
* **`CslibFrontier.Crypto.Protocols.OT.CorrelatedOT.TwoBatchClient`**: two-batch reversed-role
  bidirectional chosen-bit correlated transfer client (`twoBatchReversedCOTSpec`,
  `twoBatchReversedCOTWorld`, `twoBatchReversedCOTClient`, `twoBatchReversedCOTFunctionality`,
  `twoBatchReversedCOTSim`), ideal proper-coalition privacy
  (`perfectSemiHonestPrivateProper_twoBatchReversedCOTClient`), and statistical / all-distinguisher
  concrete additive two-batch realization hybrid bounds
  (`twoBatchReversedCOT_realization_corruptP0_le`, `twoBatchReversedCOT_realization_corruptP1_le`).

## Scope

This module suite provides the ideal `F_COT` interface, correlated-vs-independent separation,
hashed ROT bridge, silent-compatible `COTRealization` hybrid composition, and two-batch
reversed-role client. Concrete semi-honest silent/LPN-based COT protocols realizing
`COTRealization` (such as base COT, GGM SPCOT/MPCOT, and regular-LPN expansion) are left to
separate modules.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §5.2, Fig. 4 (full version HAL `hal-03373123v1`).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.2.2.1 (Definition 7.2.1, pp. 620–622) and Section 7.5.1.2 (Definition 7.5.1,
  pp. 696–697) (locator not verified).
* [Y. Ishai, J. Kilian, K. Nissim, E. Petrank, *Extending Oblivious Transfers
  Efficiently*][IshaiKilianNissimPetrank2003], CRYPTO 2003, §5 (Definition 1, p. 157).
-/
