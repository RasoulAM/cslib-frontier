/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBCBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMARealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.ProtocolPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Circuit-Family `n`-Party Malicious GMW from EUF-CMA Signatures and Bit OT

Library-original construction in the static-corruption word-port UC model (background context:
`#1212` and `#5285`; no external source endpoint is claimed). The protocol
`maliciousGMWCircuitFamilyProtocolOfEUFCMA` emulates `fsfeCircuitFamily` (under the retained
synchronous barriers and corruption threshold below) from local ideal bit OT
`fot Bool` over a synchronous network with per-session round-`0` key registration. It replaces both
ideal broadcasts `fMultiBCWord` of `maliciousGMWCircuitFamilyProtocolOfBCBitOT` by Dolev–Strong
broadcast [DolevStrong1983] over real signatures, `DolevStrong.multiDSWordProtocolOfEUFCMA`, so
neither ideal broadcast nor the ideal signature functionality `fMultiSyncSigWord` remains.

The straight-line simulator is fixed before the adversary. For static corruption sets `D` with
`D.card ≤ t` or `D = Finset.univ`, its error is at most the scaled advantages of two explicit
EUF-CMA forgers (each scaled by `n - D.card`) plus the error left over ideal broadcast. Emulation
holds for the execution-capped `Computational.Profile.execCut` target
`maliciousGMWCircuitFamilyExecCutTarget`.

## Main definitions and results

* `maliciousGMWCircuitFamilyProtocolOfEUFCMA`, `maliciousGMWCircuitFamilySimOfEUFCMA`: the protocol
  and its simulator, with strict-PPT certificates `maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT`
  and `maliciousGMWCircuitFamilySimOfEUFCMA_isPPT` for fixed `n ≥ 1` and `t`.
* `authGMWEufCmaErr`, `advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add`,
  `advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma`: concrete pointwise bounds for
  unbounded adversaries and environments; the second inserts the ideal-broadcast statistical error
  at `2 * q` whenever `absorbAdversary D A Z κ z` makes at most `q` external calls (private coins
  uncharged), discharging the broadcast simulator's overhead of at most two external calls per
  activation.
* `maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma`,
  `maliciousGMWCircuitFamilyOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma`:
  explicit-simulator witness and emulation into `maliciousGMWCircuitFamilyExecCutTarget` under
  `S.EUFCMA`.
* `execCap_maliciousGMWCircuitFamilyProtocolOfEUFCMA_of_cost`,
  `isPPT_real_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost`,
  `isPPT_ideal_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost`: real execution cap and strict-PPT
  output laws of the untruncated real and ideal executions, without `S.EUFCMA` or steadiness.

## Model boundary

* The broadcasts of the authenticated layer and of the commitment layer use independent honest keys.
* The synchronous barriers `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort` and `MultiHComNetQ.abort`
  remain, as the suffix `_of_syncBarrier` records.
* Adversaries are `SteadyAdversaryAdmissible` (`#5293`) and environments `HasPolyRequestCost`
  (`#10521`). Neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor
  equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [D. Dolev and H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability DolevStrong
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Protocols, slot simulators and word ports over `fot Bool` -/

/-- Backdoor queries of the slots of `multiHComWordProtocolOfEUFCMA`: the signature-based broadcast
at slot `0` and `HCom2BitOTCompNetQ` at each slot `e.succ`. -/
abbrev MultiHComOfEUFCMASubBackQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiDSSigFullNetQ n) fun _ => HCom2BitOTCompNetQ

/-- Backdoor replies of the slots of `multiHComWordProtocolOfEUFCMA`. -/
abbrev MultiHComOfEUFCMASubBackR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (DSSigFullNetR n) fun _ => HCom2BitOTCompNetR

/-- Unrouted network queries of `multiHComWordProtocolOfEUFCMA`. -/
abbrev MultiHComOfEUFCMACompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 1) (MultiHComBCNetQ n) fun j =>
    RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComOfEUFCMASubBackQ n j)

/-- Unrouted network replies of `multiHComWordProtocolOfEUFCMA`. -/
abbrev MultiHComOfEUFCMACompNetR (n : ℕ) : Type :=
  MultiHComNetR ⊕ ((j : Fin (pairCount n + 1)) ×
    RoutedNetR (MultiHComBCSubOut n j) (MultiHComOfEUFCMASubBackR n j))

/-- Backdoor queries of the slots of `authGMWWordProtocolOfEUFCMA`. -/
abbrev AuthGMWOfEUFCMASubBackQ (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (MultiDSSigFullNetQ n)
    (Fin.cases (MultiHComOfEUFCMACompNetQ n) fun _ => HComMulOfBitOTCompNetQ)

/-- Backdoor replies of the slots of `authGMWWordProtocolOfEUFCMA`. -/
abbrev AuthGMWOfEUFCMASubBackR (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (DSSigFullNetR n)
    (Fin.cases (MultiHComOfEUFCMACompNetR n) fun _ => HComMulOfBitOTCompNetR)

/-- Unrouted network queries of `authGMWWordProtocolOfEUFCMA`. -/
abbrev AuthGMWOfEUFCMACompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) fun j =>
    RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfEUFCMASubBackQ n j)

/-- Unrouted network replies of `authGMWWordProtocolOfEUFCMA`. -/
abbrev AuthGMWOfEUFCMACompNetR (n : ℕ) : Type :=
  AuthGMWNetR ⊕ ((j : Fin (pairCount n + 2)) ×
    RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWOfEUFCMASubBackR n j))

/-- Statically routed network queries of `authGMWWordProtocolOfEUFCMA`. -/
abbrev AuthGMWOfEUFCMARealQ (n : ℕ) : Type :=
  RoutedNetQ n (AuthGMWInput n) (AuthGMWOfEUFCMACompNetQ n)

/-- Statically routed network replies of `authGMWWordProtocolOfEUFCMA`. -/
abbrev AuthGMWOfEUFCMARealR (n : ℕ) : Type := RoutedNetR AuthGMWOutput (AuthGMWOfEUFCMACompNetR n)

/-- Backdoor ports of the slots of `multiHComWordProtocolOfEUFCMA` (`n ≥ 1`). -/
@[expose] noncomputable def multiHComOfEUFCMASubBackPort (n : ℕ) [NeZero n] :
    (j : Fin (pairCount n + 1)) →
      WordPort (MultiHComOfEUFCMASubBackQ n j) (MultiHComOfEUFCMASubBackR n j) :=
  singleSlotPort (multiDSSigFullNetPort n) fun _ => hCom2CompNetPortOf hComBitOTRealNetPort

/-- Network port of `multiHComWordProtocolOfEUFCMA` (`n ≥ 1`). -/
@[expose] noncomputable def multiHComOfEUFCMACompNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComOfEUFCMACompNetQ n) (MultiHComOfEUFCMACompNetR n) :=
  (multiHComBCNetPort n).hetMultiNet fun j =>
    (multiHComBCSubPartyPort n j).sum (multiHComOfEUFCMASubBackPort n j)

/-- Backdoor ports of the slots of `authGMWWordProtocolOfEUFCMA` (`n ≥ 1`). -/
@[expose] noncomputable def authGMWOfEUFCMASubBackPort (n : ℕ) [NeZero n] :
    (j : Fin (pairCount n + 2)) →
      WordPort (AuthGMWOfEUFCMASubBackQ n j) (AuthGMWOfEUFCMASubBackR n j) :=
  singleSlotPort (multiDSSigFullNetPort n)
    (singleSlotPort (multiHComOfEUFCMACompNetPort n) fun _ => hComMulOfBitOTCompNetPort)

/-- Statically routed network port of `authGMWWordProtocolOfEUFCMA` (`n ≥ 1`). -/
noncomputable abbrev authGMWOfEUFCMARealNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfEUFCMARealQ n) (AuthGMWOfEUFCMARealR n) :=
  (authGMWPartyPort n).sum ((authGMWBCNetPort n).hetMultiNet fun j =>
    (authGMWBCSubPartyPort n j).sum (authGMWOfEUFCMASubBackPort n j))

/-- Statically routed network port of `maliciousGMWCircuitFamilyProtocolOfEUFCMA` (`n ≥ 1`). -/
noncomputable abbrev maliciousGMWCircuitFamilyOfEUFCMARealNetPort (n : ℕ) [NeZero n] :=
  maliciousGMWCircuitFamilyComposeRealNetPort n (authGMWOfEUFCMARealNetPort n)

section Defs

variable (S : WordSignatureScheme) (n t : ℕ) (cap : ℕ → ℕ)

/-- Slot protocols of `multiHComWordProtocolOfEUFCMA`: signature-based broadcast at slot `0`, then
pairwise commitments over `fot Bool`. -/
@[expose] def multiHComWordSlotsOfEUFCMA : (j : Fin (pairCount n + 1)) →
    Protocol n (MultiHComBCSubIn n j) (MultiHComBCSubOut n j)
      (MultiHComOfEUFCMASubBackQ n j) (MultiHComOfEUFCMASubBackR n j) :=
  singleSlotProto (multiDSWordProtocolOfEUFCMA S n t (multiHComBCCap n cap) multiHComBCMsgCap)
    (multiHComPairSubsOfBitOT n cap)

/-- The `n`-party commitment protocol of `multiHComWordProtocolOfBCBitOT` with its ideal broadcast
replaced by `DolevStrong.multiDSWordProtocolOfEUFCMA`. -/
@[expose] def multiHComWordProtocolOfEUFCMA :
    Protocol n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfEUFCMACompNetQ n) (MultiHComOfEUFCMACompNetR n) :=
  composeHetFamily (multiHComHybridWordOfBC n cap) (multiHComWordSlotsOfEUFCMA S n t cap)

/-- Slot simulators translating `multiHComWordProtocolOfEUFCMA` to
`multiHComWordProtocolOfBCBitOT`: the broadcast simulator at slot `0`, forwarding elsewhere. -/
@[expose] def multiHComWordSlotSimsOfEUFCMA : (j : Fin (pairCount n + 1)) →
    ExecAdversary n (MultiHComBCSubIn n j) (MultiHComBCSubOut n j)
      (MultiHComOfBCBitOTSubBackQ n j) (MultiHComOfBCBitOTSubBackR n j)
      (RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComOfEUFCMASubBackQ n j))
      (RoutedNetR (MultiHComBCSubOut n j) (MultiHComOfEUFCMASubBackR n j)) :=
  Fin.cases (multiDSWordSimOfEUFCMA S n t (multiHComBCCap n cap) multiHComBCMsgCap)
    fun _ => dummyAdversary n _ _

/-- Slot protocols of `authGMWWordProtocolOfEUFCMA`: signature-based broadcast at slot `0`, the
commitment protocol at slot `1`, then pairwise multiplications over `fot Bool`. -/
@[expose] def authGMWWordSlotsOfEUFCMA : (j : Fin (pairCount n + 2)) →
    Protocol n (AuthGMWBCSubIn n j) (AuthGMWBCSubOut n j)
      (AuthGMWOfEUFCMASubBackQ n j) (AuthGMWOfEUFCMASubBackR n j) :=
  singleSlotProto (multiDSWordProtocolOfEUFCMA S n t (authGMWBCCap n cap) multiBCBitMsgCap)
    (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
      (multiHComWordProtocolOfEUFCMA S n t (authGMWMultiCap n cap)) fun e =>
      (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e))

/-- The authenticated GMW protocol of `authGMWWordProtocolOfBCBitOT` with both ideal broadcasts
replaced by separate instances of `DolevStrong.multiDSWordProtocolOfEUFCMA`. -/
@[expose] def authGMWWordProtocolOfEUFCMA :
    Protocol n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfEUFCMACompNetQ n) (AuthGMWOfEUFCMACompNetR n) :=
  composeHetFamily (authGMWHybridWordOfBC n cap) (authGMWWordSlotsOfEUFCMA S n t cap)

/-- Slot simulators translating `authGMWWordProtocolOfEUFCMA` to `authGMWWordProtocolOfBCBitOT`. -/
@[expose] def authGMWWordSlotSimsOfEUFCMA : (j : Fin (pairCount n + 2)) →
    ExecAdversary n (AuthGMWBCSubIn n j) (AuthGMWBCSubOut n j)
      (AuthGMWOfBCBitOTSubBackQ n j) (AuthGMWOfBCBitOTSubBackR n j)
      (RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfEUFCMASubBackQ n j))
      (RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWOfEUFCMASubBackR n j)) :=
  Fin.cases (multiDSWordSimOfEUFCMA S n t (authGMWBCCap n cap) multiBCBitMsgCap)
    (Fin.cases (hetMultiHybridSim (multiHComWordSlotSimsOfEUFCMA S n t (authGMWMultiCap n cap)))
      fun _ => dummyAdversary n _ _)

variable (wIn wOut : ℕ → ℕ) (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))

/-- Uniform circuit-family malicious GMW whose only ideal functionality besides the synchronous
network with per-session round-`0` key registration is the local bit OT `fot Bool`. -/
@[expose] def maliciousGMWCircuitFamilyProtocolOfEUFCMA :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) :=
  maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C (authGMWWordProtocolOfEUFCMA S n t)

/-- Adversary against `maliciousGMWCircuitFamilyProtocolOfBCBitOT` simulating both signature-based
broadcasts and forwarding all other network traffic. -/
@[expose] def maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA :
    ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n)
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n)) :=
  hybridSim (hetMultiHybridSim
    (authGMWWordSlotSimsOfEUFCMA S n t (gmwCircuitFamilyCap n wIn wOut C)))

/-- Straight-line simulator of `maliciousGMWCircuitFamilyProtocolOfEUFCMA` against
`fsfeCircuitFamily`, fixed before the adversary, corruption set, environment and sampler. -/
@[expose] def maliciousGMWCircuitFamilySimOfEUFCMA :
    ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor n)
      (SFEBackdoorReply n) (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n)) :=
  compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C)
    (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C)

end Defs

/-! ### Concrete EUF-CMA and statistical bound -/

section Concrete

variable (S : WordSignatureScheme) {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) (D : Finset (Fin n))

/-- `n - |D|` times the success probability of the explicit forger `multiSyncSigForger` running
`Z` wrapped with `multiDSHybrid` via `absorbHybrid` on the auxiliary word `z`. -/
@[expose] noncomputable def broadcastEufCmaErr (msgCap : ℕ → ℕ)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)))
    (κ : ℕ) (z : List Bool) : ℝ≥0 :=
  ((n - D.card : ℕ) : ℝ≥0) * Game.succProbability (S.eufCmaGame
    (multiSyncSigForger S n (t + 1) cap msgCap D
      (absorbHybrid D (multiDSHybrid n t cap msgCap) Z) fun _ => pure z) κ).eval

/-- Environment of the broadcast slot inside `multiHComWordProtocolOfEUFCMA`. -/
@[expose] def multiHComBroadcastEnvOfEUFCMA (Z : Environment n (MultiHComInput n)
      (MultiHComOutput n) (RoutedNetQ n (MultiHComInput n) (MultiHComOfEUFCMACompNetQ n))
      (RoutedNetR (MultiHComOutput n) (MultiHComOfEUFCMACompNetR n))) :=
  hetSessionHopEnv D (multiHComHybridWordOfBC n cap) (multiHComWordSlotsOfEUFCMA S n t cap)
    (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
      (fMultiBCWord n (multiHComBCCap n cap) multiHComBCMsgCap).toProtocol
      (multiHComPairSubsOfBitOT n cap)) (multiHComWordSlotSimsOfEUFCMA S n t cap) Z 0

/-- Environment of each slot inside `authGMWWordProtocolOfEUFCMA`. -/
@[expose] def authGMWSlotEnvOfEUFCMA (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfEUFCMARealQ n) (AuthGMWOfEUFCMARealR n)) :=
  hetSessionHopEnv D (authGMWHybridWordOfBC n cap) (authGMWWordSlotsOfEUFCMA S n t cap)
    (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
      (fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol
      (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
        (multiHComWordProtocolOfBCBitOT n (authGMWMultiCap n cap))
        fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
          (pair0 e) (pair1 e) (pair0_ne_pair1 e))) (authGMWWordSlotSimsOfEUFCMA S n t cap) Z

/-- Sum of the EUF-CMA errors of the two broadcasts run by `authGMWWordProtocolOfEUFCMA`. -/
@[expose] noncomputable def authGMWEufCmaErr (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfEUFCMARealQ n) (AuthGMWOfEUFCMARealR n)) (κ : ℕ) (z : List Bool) : ℝ≥0 :=
  broadcastEufCmaErr S t (authGMWBCCap n cap) D multiBCBitMsgCap
      (authGMWSlotEnvOfEUFCMA S t cap D Z 0) κ z +
    broadcastEufCmaErr S t (multiHComBCCap n (authGMWMultiCap n cap)) D multiHComBCMsgCap
      (multiHComBroadcastEnvOfEUFCMA S t (authGMWMultiCap n cap) D
        (authGMWSlotEnvOfEUFCMA S t cap D Z (0 : Fin (pairCount n + 1)).succ)) κ z

variable {D} (hD : D.card ≤ t ∨ D = Finset.univ)
include hD

private theorem advantage_broadcast_le_eufCma (msgCap : ℕ → ℕ) (Z) (κ : ℕ) (z : List Bool) :
    advantage (multiDSWordProtocolOfEUFCMA S n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      (dummyAdversary n _ _) (multiDSWordSimOfEUFCMA S n t cap msgCap) D Z κ z ≤
      broadcastEufCmaErr S t cap D msgCap Z κ z := by
  simpa only [broadcastEufCmaErr, advantage_compSim_dummy, absorbAdversary_dummy] using
    ucAdvantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le S t cap msgCap
      (dummyAdversary n _ _) D hD Z κ z

private theorem advantage_multiHCom_le_eufCma (Z) (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfEUFCMA S n t cap) (multiHComWordProtocolOfBCBitOT n cap)
      (dummyAdversary n _ _) (hetMultiHybridSim (multiHComWordSlotSimsOfEUFCMA S n t cap)) D Z κ z ≤
      broadcastEufCmaErr S t (multiHComBCCap n cap) D multiHComBCMsgCap
        (multiHComBroadcastEnvOfEUFCMA S t cap D Z) κ z := by
  refine (advantage_composeHetFamily_le_sum _ _ _ _ D Z κ z).trans ?_
  rw [Fin.sum_univ_succ]
  exact (add_le_add (advantage_broadcast_le_eufCma S t _ hD _ _ κ z) (Finset.sum_le_sum fun _ _ =>
    (Game.advantage_self _).le)).trans_eq ((congrArg _ Finset.sum_const_zero).trans (add_zero _))

private theorem advantage_authGMWWordProtocolOfEUFCMA_le_eufCma (Z) (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfEUFCMA S n t cap) (authGMWWordProtocolOfBCBitOT n cap)
      (dummyAdversary n _ _) (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)) D Z κ z ≤
      authGMWEufCmaErr S t cap D Z κ z := by
  refine (advantage_composeHetFamily_le_sum _ _ _ _ D Z κ z).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  exact (add_le_add (advantage_broadcast_le_eufCma S t _ hD _ _ κ z)
    (add_le_add (advantage_multiHCom_le_eufCma S t _ hD _ κ z) (Finset.sum_le_sum fun _ _ =>
      (Game.advantage_self _).le))).trans_eq (congrArg _ ((congrArg _ Finset.sum_const_zero).trans
        (add_zero _)))

variable {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  {Q R : Type} (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) Q R)
  (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (κ : ℕ) (z : List Bool)

omit hD in
private theorem exec_simOfEUFCMA_eq :
    exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C)
          (compSim (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) A)) D Z κ z =
      exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) D Z κ z := by
  rw [exec_compSim, absorbAdversary_compSim, exec_compSim, maliciousGMWCircuitFamilySimOfEUFCMA,
    exec_compSim]

/-- Pointwise bound for every `n`, circuit family, unbounded adversary, environment, and
corruption set with `|D| ≤ t` or full corruption `D = Finset.univ`: `authGMWEufCmaErr` (sum of
the success probabilities of two explicit EUF-CMA forgers, each scaled by `n - |D|`) plus the
simulator gap left over ideal broadcast and `fot Bool`. -/
theorem advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add :
    let B := compSim (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) A
    advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) D Z κ z ≤
      authGMWEufCmaErr S t (gmwCircuitFamilyCap n wIn wOut C) D (absorbHybrid D
          (maliciousGMWCircuitFamilyHybrid n wIn wOut C) (absorbAdversary D A Z)) κ z +
        advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
          (fsfeCircuitFamily n wIn wOut C).toProtocol B
          (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) B) D Z κ z := by
  intro B
  refine (advantage_triangle _ (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C) _ _ B _ D
    Z κ z).trans (add_le_add (le_of_eq_of_le ?_ (advantage_authGMWWordProtocolOfEUFCMA_le_eufCma S t
      (gmwCircuitFamilyCap n wIn wOut C) hD _ κ z)) (le_of_eq ?_))
  · rw [advantage, exec_eq_exec_dummy, exec_compSim]
    exact congrArg₂ Game.advantage (congrArg ProbComp.eval (exec_compose_dummy _ _ D _ κ z))
      (eval_exec_compose_hybridSim _ _ _ D _ κ z)
  · rw [advantage, advantage, exec_simOfEUFCMA_eq]

omit hD in
private theorem isQueryBounded_hetMultiHybridSim {m : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {Sf : (j : Fin m) → ExecAdversary n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)
      (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))}
    {k : ℕ} (hk : 1 ≤ k)
    (hS : ∀ j q s, ProbOracleComp.IsQueryBounded (((Sf j κ D).handle q).run s) k)
    (q) (s : (hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      Sf κ D).State) :
    ProbOracleComp.IsQueryBounded (((hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ)
      (NetR := NetR) Sf κ D).handle q).run s) k := by
  revert s
  rw [hetMultiHybridSim_eq_pkg]
  intro s
  rcases q with p | (u | ⟨j, u⟩)
  · exact (OracleComp.isCostBounded_run_lift_map _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono hk)
  · exact (OracleComp.isCostBounded_run_lift_map _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono hk)
  · dsimp only [pkgMultiHybridSim, pkgMultiHybridSimMachine, StateT.run, liftPkgMultiSubNet]
    refine OracleComp.IsCostBounded.interpret ?_
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS j u (s j)))
    rintro (_ | _)
    · exact .query _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

omit hD in
private theorem isQueryBounded_broadcastSim (q)
    (s : (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C κ D).State) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C κ D).handle q).run s)
      2 := by
  have hdummy {X Y : Type} (r) (st : (dummyAdversary n X Y κ D).State) :
      ProbOracleComp.IsQueryBounded (((dummyAdversary n X Y κ D).handle r).run st) 2 :=
    (OracleComp.isCostBounded_run_lift _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono (Nat.le_succ 1))
  have hauth := isQueryBounded_hetMultiHybridSim (κ := κ) (D := D)
    (In := AuthGMWInput n) (Out := AuthGMWOutput) (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR)
    (Sf := authGMWWordSlotSimsOfEUFCMA S n t (gmwCircuitFamilyCap n wIn wOut C)) (Nat.le_succ 1)
    (Fin.cases (isQueryBounded_multiDSWordSimOfEUFCMA S n t _ _ κ D)
      (Fin.cases (isQueryBounded_hetMultiHybridSim (κ := κ) (D := D) (Nat.le_succ 1)
        (Fin.cases (isQueryBounded_multiDSWordSimOfEUFCMA S n t _ _ κ D) fun _ => hdummy))
        fun _ => hdummy))
  rcases q with p | (u | u)
  · exact (OracleComp.isCostBounded_run_lift_map _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono (Nat.le_succ 1))
  · exact (OracleComp.isCostBounded_run_lift_map _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono (Nat.le_succ 1))
  · dsimp only [maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA, hybridSim, hybridSimMachine,
      StateT.run, liftSubNet]
    refine OracleComp.IsCostBounded.interpret ?_ ((hauth u s).bind fun _ => .pure _ 0)
    rintro (_ | _)
    · exact .query _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

omit hD in
private theorem isQueryBounded_absorb_broadcastSim {q : ℕ}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary D A Z κ z) q) :
    ProbOracleComp.IsQueryBounded (absorbAdversary D
      (compSim (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) A) Z κ z)
      (2 * q) := by
  rw [absorbAdversary_compSim]
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 2) (fun r st => ?_)
        (hq.mul_of_le (c := 2) fun | .inl _ => Nat.zero_le _ | .inr _ => by simp) s)).mono
    (by omega)
  rcases r with pq | nq
  · exact (OracleComp.isCostBounded_run_lift _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono (Nat.le_succ 1))
  · exact (isQueryBounded_broadcastSim S t C κ nq st).interpret fun
      | .inl _ => .query _
      | .inr _ => .query _

/-- Concrete bound with the statistical error of `maliciousGMWCircuitFamilyProtocolOfBCBitOT` when
`absorbAdversary D A Z κ z` makes at most `q` external calls (private coins uncharged). Each
activation of `maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA` makes at most two external calls, so
the ideal-broadcast statistical error is evaluated at `2 * q`. -/
theorem advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma {q : ℕ}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary D A Z κ z) q) :
    advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) D Z κ z ≤
      authGMWEufCmaErr S t (gmwCircuitFamilyCap n wIn wOut C) D (absorbHybrid D
          (maliciousGMWCircuitFamilyHybrid n wIn wOut C) (absorbAdversary D A Z)) κ z +
        authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
          (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ (2 * q)) :=
  (advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add S t hD C A Z κ z).trans
    (add_le_add_right (advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le n wIn wOut C _ D Z κ
      (2 * q) z (isQueryBounded_absorb_broadcastSim S t C A Z κ z hq)) _)

end Concrete

/-! ### Uniform strict-PPT and steadiness certificates -/

section Certificates

variable (S : WordSignatureScheme) (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
  (hcap : ComputableInPolyTime cap encUnary encUnary)
include hcap

private theorem multiHComWordProtocolOfEUFCMA_isPPT :
    (multiHComWordProtocolOfEUFCMA S n t cap).IsPPT (multiHComPartyPort n)
      (multiHComOfEUFCMACompNetPort n) :=
  isPPT_composeHetFamily_multiHComPairSubsOfBitOT n hcap
    (multiDSWordProtocolOfEUFCMA_isPPT S n t
      (computable_multiHComBCCap n (ComputableInPolyTime.unary_to_binary.comp hcap))
      (msgCap := multiHComBCMsgCap) (.const 1) fun _ => le_rfl)

private theorem steady_multiHComSlotSims : ∀ j : Fin (pairCount n + 1), SteadyAdversaryAdmissible
    ((multiHComBCSubPartyPort n j).sum (multiHComOfBCBitOTSubBackPort n j))
    ((multiHComBCSubPartyPort n j).sum (multiHComOfEUFCMASubBackPort n j))
    (multiHComWordSlotSimsOfEUFCMA S n t cap j) :=
  Fin.cases (steadyAdversaryAdmissible_multiDSWordSimOfEUFCMA S n t (msgCap := multiHComBCMsgCap)
    (computable_multiHComBCCap n (ComputableInPolyTime.unary_to_binary.comp hcap)) (.const 1)
      (.const 1)) fun _ => steadyAdversaryAdmissible_dummy n _

private theorem steady_authGMWSlotSims : ∀ j : Fin (pairCount n + 2), SteadyAdversaryAdmissible
    ((authGMWBCSubPartyPort n j).sum (authGMWOfBCBitOTSubBackPort n j))
    ((authGMWBCSubPartyPort n j).sum (authGMWOfEUFCMASubBackPort n j))
    (authGMWWordSlotSimsOfEUFCMA S n t cap j) :=
  Fin.cases (steadyAdversaryAdmissible_multiDSWordSimOfEUFCMA S n t (msgCap := multiBCBitMsgCap)
    (computable_authGMWBCCap n (ComputableInPolyTime.unary_to_binary.comp hcap)) (.const 1)
      (.const 1))
    (Fin.cases (.hetMultiHybridSim (multiHComPartyPort n) (multiHComBCNetPort n)
      (multiHComBCSubPartyPort n) (multiHComOfEUFCMASubBackPort n) (multiHComOfBCBitOTSubBackPort n)
      (steady_multiHComSlotSims S n t (computable_authGMWCaps_unary n hcap).1))
      fun _ => steadyAdversaryAdmissible_dummy n _)

private theorem authGMWSlots_isPPT : ∀ j : Fin (pairCount n + 2),
    (authGMWWordSlotsOfEUFCMA S n t cap j).IsPPT (authGMWBCSubPartyPort n j)
      (authGMWOfEUFCMASubBackPort n j) :=
  have ⟨hmulti, hpair, _⟩ := computable_authGMWCaps_unary n hcap
  have ⟨certMul⟩ := hComMulWordProtocolOfBitOT_isPPT hpair
  Fin.cases (multiDSWordProtocolOfEUFCMA_isPPT S n t (msgCap := multiBCBitMsgCap)
    (computable_authGMWBCCap n (ComputableInPolyTime.unary_to_binary.comp hcap)) (.const 1)
      fun _ => le_rfl)
    (Fin.cases (multiHComWordProtocolOfEUFCMA_isPPT S n t hmulti) fun e =>
      ⟨certMul.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)⟩)

omit hcap in
private theorem authGMW_subParty : ∀ j : Fin (pairCount n + 2), ComputableInPolyTime
    (fun w => ((authGMWBCSubPartyPort n j).queryDecoder.decode w).1)
    encBits (encFinite (Fin n)) :=
  Fin.cases (WordPort.computable_partyIndex (multiBCInputPort n))
    (Fin.cases (WordPort.computable_partyIndex (multiHComIn n)) fun _ =>
      WordPort.computable_partyIndex hcomMulIn)

private theorem authGMWWordProtocolOfEUFCMA_isPPT :
    (authGMWWordProtocolOfEUFCMA S n t cap).IsPPT (authGMWPartyPort n)
      ((authGMWBCNetPort n).hetMultiNet fun j =>
        (authGMWBCSubPartyPort n j).sum (authGMWOfEUFCMASubBackPort n j)) :=
  have hbin := ComputableInPolyTime.unary_to_binary.comp hcap
  composeHetFamily_isPPT_of_steady (authGMW_subParty n)
    (authGMWHybridWordOfBCCert n hbin) (authGMWHybridWordOfBCCert_growth_replyBound n hbin)
    (authGMWHybridWordOfBCBudget n cap) (computable_authGMWHybridWordOfBCBudget n hbin)
    (isCostBounded_authGMWHybridWordOfBC cap) (authGMWSlots_isPPT S n t hcap)

/-! ### Closeness to the ideal-broadcast protocols under EUF-CMA -/

variable {S t} (eufCma : S.EUFCMA) {D : Finset (Fin n)} (hD : D.card ≤ t ∨ D = Finset.univ)
include eufCma hD

omit hcap in
private theorem close_broadcast_of_eufCma {bcCap msgCap : ℕ → ℕ}
    (hbc : ComputableInPolyTime bcCap encUnary encNat)
    (hmsg : ComputableInPolyTime msgCap encUnary encNat) (Z)
    (hZ : Environment.IsPPT Z (multiBCPartyPort n) (multiDSSigRoutedNetPort n))
    (hcost : HasPolyRequestCost (multiBCPartyPort n) (multiDSSigRoutedNetPort n) Z) :
    Computational.Close
      (exec (multiDSWordProtocolOfEUFCMA S n t bcCap msgCap) (dummyAdversary n _ _) D Z)
      (exec (fMultiBCWord n bcCap msgCap).toProtocol
        (multiDSWordSimOfEUFCMA S n t bcCap msgCap) D Z) :=
  (multiDSWordOfEUFCMA_close_of_card_le S eufCma t hbc hmsg
    (Adversary.isPPT_dummyAdversary n _)
    (steadyAdversaryAdmissible_dummy n _).requestCostBounded D hD hZ hcost).trans
      (Computational.Close.of_eval_eq fun _ _ => by rw [exec_compSim, absorbAdversary_dummy])

private theorem close_multiHCom_of_eufCma {Z}
    (hZ : Environment.IsPPT Z (multiHComPartyPort n)
      ((multiHComPartyPort n).sum (multiHComOfEUFCMACompNetPort n)))
    (hcost : HasPolyRequestCost (multiHComPartyPort n)
      ((multiHComPartyPort n).sum (multiHComOfEUFCMACompNetPort n)) Z) :
    Computational.Close (exec (multiHComWordProtocolOfEUFCMA S n t cap) (dummyAdversary n _ _) D Z)
      (exec (multiHComWordProtocolOfBCBitOT n cap)
        (hetMultiHybridSim (multiHComWordSlotSimsOfEUFCMA S n t cap)) D Z) := by
  have hbin := ComputableInPolyTime.unary_to_binary.comp hcap
  obtain ⟨pc⟩ := hCom2BitOTWordProtocol_isPPT (show ComputableInPolyTime (multiHComPairCap n cap)
    encUnary encUnary by realize_ppt [multiHComPairCap])
  have hpair (e : Fin (pairCount n)) := pc.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)
  have hbcP := WordPort.computable_partyIndex (n := n) (multiBCInputPort n)
  have hhcP := WordPort.computable_partyIndex (n := n) hcomIn
  have hs := steady_multiHComSlotSims S n t hcap
  exact close_composeHetFamily_of_cost D (nq₁ := multiHComOfEUFCMASubBackPort n)
    (WordPort.computable_partyIndex (multiHComIn n)) (Fin.cases (fun _ => hbcP) fun _ _ => hhcP)
    (multiHComHybridWordOfBC_isPPT n hbin) (computable_multiHComHybridWordOfBCBudget n)
    (isCostBounded_multiHComHybridWordOfBC cap)
    (Fin.cases (fun h => absurd h (Nat.lt_irrefl 0)) fun e _ => ⟨hpair e⟩)
    (Fin.cases (fun _ => ((hs 0).isPPT_execMachine hbcP
        (multiHComBCSubFamily_isPPT n hbin 0)).toPackage D)
      fun e _ => ((hs e.succ).isPPT_execMachine hhcP ⟨hpair e⟩).toPackage D) hZ hcost
    (Fin.cases (close_broadcast_of_eufCma n eufCma hD (computable_multiHComBCCap n hbin) (.const 1))
      fun _ _ _ _ => Computational.Close.of_eval_eq fun _ _ => rfl)

private theorem close_authGMW_of_eufCma {Z}
    (hZ : Environment.IsPPT Z (authGMWPartyPort n) (authGMWOfEUFCMARealNetPort n))
    (hcost : HasPolyRequestCost (authGMWPartyPort n) (authGMWOfEUFCMARealNetPort n) Z) :
    Computational.Close (exec (authGMWWordProtocolOfEUFCMA S n t cap) (dummyAdversary n _ _) D Z)
      (exec (authGMWWordProtocolOfBCBitOT n cap)
        (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)) D Z) := by
  have hbin := ComputableInPolyTime.unary_to_binary.comp hcap
  have hmulti := (computable_authGMWCaps_unary n hcap).1
  have hs := steady_authGMWSlotSims S n t hcap
  have hp := authGMW_subParty n
  exact close_composeHetFamily_of_cost D (nq₁ := authGMWOfEUFCMASubBackPort n)
    (WordPort.computable_partyIndex (authGMWInputPort n)) (fun j _ => hp j)
    ⟨authGMWHybridWordOfBCCert n hbin⟩ (computable_authGMWHybridWordOfBCBudget n hbin)
    (isCostBounded_authGMWHybridWordOfBC cap) (fun j _ => authGMWSlots_isPPT S n t hcap j)
    (Fin.cases (fun _ => ((hs 0).isPPT_execMachine (hp 0)
        (authGMWBCSubFamily_isPPT n hbin 0)).toPackage D)
      (Fin.cases (fun _ => ((hs 1).isPPT_execMachine (hp 1)
          (multiHComWordProtocolOfBCBitOT_isPPT n hmulti)).toPackage D)
        fun e _ => ((hs e.succ.succ).isPPT_execMachine (hp e.succ.succ)
          (authGMWSlots_isPPT S n t hcap e.succ.succ)).toPackage D)) hZ hcost
    (Fin.cases (close_broadcast_of_eufCma n eufCma hD (computable_authGMWBCCap n hbin) (.const 1))
      (Fin.cases (fun _ => close_multiHCom_of_eufCma n hmulti eufCma hD) fun _ _ _ _ =>
        Computational.Close.of_eval_eq fun _ _ => rfl))

end Certificates

/-! ### Threshold source profile and uniform emulation -/

/-- Steady adversaries, environments of polynomial request cost over every reply sequence, and
static corruption sets with at most `t` parties or full corruption. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfEUFCMAThresholdSource (n t : ℕ) [NeZero n]
    {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) Q R :=
  (maliciousGMWCircuitFamilySteadyExecCutSource n (authGMWOfEUFCMARealNetPort n) ctl).andTester
    fun _ D _ => D.card ≤ t ∨ D = Finset.univ

section Uniform

variable (S : WordSignatureScheme) (n t : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {Q R : Type} {ctl : WordPort Q R}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) Q R}
include hwIn hC

/-- Uniform strict PPT of the protocol, for every signature scheme and fixed `n ≥ 1` and `t`. -/
theorem maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT :
    (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfEUFCMARealNetPort n)) :=
  maliciousGMWCircuitFamilyComposeProtocol_isPPT n C hwIn hC (authGMWWordProtocolOfEUFCMA_isPPT S n
    t (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC))

private theorem steadyAdversaryAdmissible_maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA :
    SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n)
      (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) :=
  .hybridSim (sfeFamilyPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (.hetMultiHybridSim (authGMWPartyPort n) (authGMWBCNetPort n) (authGMWBCSubPartyPort n)
      (authGMWOfEUFCMASubBackPort n) (authGMWOfBCBitOTSubBackPort n) (steady_authGMWSlotSims S n t
        (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC)))

/-- Uniform strict PPT of the simulator, for every signature scheme and fixed `n ≥ 1` and `t`. -/
theorem maliciousGMWCircuitFamilySimOfEUFCMA_isPPT :
    (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C).IsPPT (sfeFamilyIdealNetPort n)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) :=
  (steadyAdversaryAdmissible_maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t C hwIn
    hC).isPPT_compSim (maliciousGMWCircuitFamilySimOfBCBitOT_isPPT n C hwIn hC)

private theorem absorb_outerHybrid {D : Finset (Fin n)} {Z}
    (hZ : Environment.IsPPT Z (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n))
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) Z) :
    (absorbHybrid D (maliciousGMWCircuitFamilyHybrid n wIn wOut C) Z).IsPPT (authGMWPartyPort n)
        (authGMWOfEUFCMARealNetPort n) ∧
      HasPolyRequestCost (authGMWPartyPort n) (authGMWOfEUFCMARealNetPort n)
        (absorbHybrid D (maliciousGMWCircuitFamilyHybrid n wIn wOut C) Z) := by
  let party := WordPort.computable_partyIndex (n := n) sfeFamilyInputPort
  let unitPort := WordPort.ofDecoder Decoder.unit Decoder.unit
  have hρ := maliciousGMWCircuitFamilyHybrid_isPPT n C hwIn hC
  let ⟨cap, hcap, hreach⟩ := ((hρ.hybridWrap (nq := authGMWOfEUFCMARealNetPort n)).routeCorrupt
    party).replyCapOn_of_cost D Z hcost
  refine ⟨hZ.absorbHybrid_of_reachable party hρ D cap hcap hreach,
    hasPolyRequestCost_link_routeCorrupt D
      (M := fun κ => hybridWrap (maliciousGMWCircuitFamilyHybrid n wIn wOut C κ D))
      (budget := fun p w => (2 * gmwCircuitFamilyCap n wIn wOut C p.secParam + n) *
        (5 * gmwCircuitFamilyCap n wIn wOut C p.secParam + 4 * n + 10) + w.length)
      (by
        have h := (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC).comp
          (encPPTParam_secParam_polyTime n (.fst (encPPTParam n) encBits))
        exact ComputableInPolyTime.polyBounded (by realize_ppt))
      (fun κ q s => by
        refine (isCostBounded_hybridWrap unitPort (authGMWPartyPort n)
          (authGMWOfEUFCMARealNetPort n) _
          (maliciousGMWCircuitFamilyHybrid_isCostBounded n wIn wOut C κ) q s).mono
          (Nat.add_le_add_left ?_ _)
        rcases q with _ | _
        · exact Nat.zero_le _
        · exact le_rfl)
      hcost⟩

variable (ctl) {S t} (eufCma : S.EUFCMA)
include eufCma

/-- Uniform witness under EUF-CMA into `maliciousGMWCircuitFamilyExecCutTarget` (built via
`Computational.Profile.execCut`), with a straight-line simulator fixed before the adversary,
corruption set, environment and sampler. -/
theorem maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma
    (hA : (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A
      (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) := by
  refine maliciousGMWCircuitFamily_execCut_of_witness n
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
    { eligible := ⟨hA.2.isPPT_compSim (maliciousGMWCircuitFamilySimOfEUFCMA_isPPT S n t C hwIn hC),
        trivial⟩
      carry := fun _ _ h => ⟨h.1, trivial⟩
      close := fun D Z hZ => ?_ } fun _ _ h => ⟨h, h.1⟩
  let port := maliciousGMWCircuitFamilyOfEUFCMARealNetPort n
  let B := maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C
  have hZ₁ := hZ.1.absorbAdversary_of_reachable hA.1 D
    ((hA.1.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost D Z hZ.2.1)
  obtain ⟨hE, hEcost⟩ := absorb_outerHybrid n C hwIn hC (D := D) hZ₁
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n) port ctl
      hA.2.requestCostBounded D Z hZ.2.1)
  have hbc := close_authGMW_of_eufCma n
    (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC) eufCma hZ.2.2 hE hEcost
  have hB : (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl).Eligible ctl (compSim B A) :=
    have h := hA.2.compSim
      (steadyAdversaryAdmissible_maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t C hwIn hC)
    ⟨⟨h.steady.choose⟩, h⟩
  have hot := (maliciousGMWCircuitFamilyOfBCBitOT_execCut_admissible_witness_of_syncBarrier
    n C hwIn hC ctl hB).close D Z ⟨hZ.1, hZ.2.1⟩
  refine (Computational.Close.of_eval_eq fun κ z => ?_).trans (hbc.trans
    ((Computational.Close.of_eval_eq fun κ z => ?_).trans (hot.trans
      (Computational.Close.of_eval_eq fun κ z => ?_))))
  · rw [exec_eq_exec_dummy]
    exact congrArg ProbComp.eval (exec_compose_dummy _ _ D _ κ z)
  · rw [exec_compSim]
    exact (eval_exec_compose_hybridSim _ _ _ D _ κ z).symm
  · rw [exec_simOfEUFCMA_eq]

/-- Uniform strict-PPT emulation under EUF-CMA whose ideal target only admits tests keeping the
untruncated ideal execution within `Computational.ExecCap`. -/
theorem maliciousGMWCircuitFamilyOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol := fun _ hA =>
  ⟨_, maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma n C hwIn hC ctl
    eufCma hA⟩

omit eufCma
variable {ctl} (S t) (hA : A.IsPPT (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) ctl)
  (hcost : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) ctl A)
  (D : Finset (Fin n)) {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
include hA hcost

/-- Real execution cap for every signature scheme and corruption set, without `S.EUFCMA`,
`Z.IsPPT`, or steadiness. -/
theorem execCap_maliciousGMWCircuitFamilyProtocolOfEUFCMA_of_cost
    (hZcost : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfEUFCMARealNetPort n))
      ctl (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C) A D Z :=
  execCap_sfeFamily_of_cost n (maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT S n t C hwIn hC)
    hA hcost D hZcost

variable (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
  (hZcost : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
include hZ hZcost

/-- Strict-PPT output law of the untruncated real execution, without EUF-CMA or steadiness. -/
theorem isPPT_real_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C) A D Z κ z) :=
  isPPT_real_exec_sfeFamily_of_cost n
    (maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT S n t C hwIn hC) hA hcost D hZ hZcost

/-- Strict-PPT output law of the untruncated ideal execution, without EUF-CMA or steadiness. -/
theorem isPPT_ideal_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily n wIn wOut C).toProtocol
      (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) D Z κ z) :=
  isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost n C
    (ComputableInPolyTime.unary_to_binary.comp hwIn) hC
    (maliciousGMWCircuitFamilySimOfEUFCMA_isPPT S n t C hwIn hC) hA hcost D hZ hZcost

end Uniform

/-! ### Checked witnesses -/

/-- Three parties, threshold one, and circuits of input width `κ`: the dummy adversary is eligible,
the execution-capped emulation holds, and only corruption sets of two parties are excluded. -/
private example (S : WordSignatureScheme) (eufCma : S.EUFCMA) (wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (3 * κ) (3 * wOut κ))
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    let ctl := maliciousGMWCircuitFamilyOfEUFCMARealNetPort 3
    let src := maliciousGMWCircuitFamilyOfEUFCMAThresholdSource 3 1 ctl
    src.Eligible ctl (dummyAdversary 3 _ _) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl src
        (maliciousGMWCircuitFamilyExecCutTarget 3 (fun κ => κ) wOut C ctl)
        (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 3 1 (fun κ => κ) wOut C)
        (fsfeCircuitFamily 3 (fun κ => κ) wOut C).toProtocol ∧
      ∀ (D : Finset (Fin 3)) Z, HasPolyRequestCost (sfeFamilyPartyPort 3) ctl Z →
        (src.tester (dummyAdversary 3 _ _) D Z ↔ D ≠ {0, 1} ∧ D ≠ {0, 2} ∧ D ≠ {1, 2}) :=
  ⟨maliciousGMWCircuitFamilySteadySource_eligible_dummy 3 (authGMWOfEUFCMARealNetPort 3),
    maliciousGMWCircuitFamilyOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma 3 C .id' hC _
      eufCma, fun D Z hZ => (and_iff_right hZ).trans (by
      change D.card ≤ 1 ∨ D = Finset.univ ↔ _
      revert D
      decide)⟩

/-- One fully corrupted party: there is no honest key to forge and no pair needs OT, so simulation
is exact for every signature scheme, circuit family, adversary and environment. -/
private example (S : WordSignatureScheme) (t : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ) (1 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfEUFCMARealQ 1) (Unit ⊕ AuthGMWOfEUFCMARealR 1) Q R)
    (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 1 t wIn wOut C)
      (fsfeCircuitFamily 1 wIn wOut C).toProtocol A
      (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S 1 t wIn wOut C) A)
      Finset.univ Z κ z = 0 := by
  refine nonpos_iff_eq_zero.mp ((advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add
    S t (.inr rfl) C A Z κ z).trans (le_of_eq ?_))
  rw [advantage, eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_eq_of_le_one le_rfl]
  simp [authGMWEufCmaErr, broadcastEufCmaErr]

/-- Echoing one unbounded reply separates call counts from request cost: this two-call environment
violates `HasPolyRequestCost`, so the source rejects it for every corruption set. Independently, two
corruptions out of three exceed the threshold `t = 1`. -/
private example (A) :
    let ctl := WordPort.ofDecoder Decoder.bits Decoder.bits
    let echo : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool)
        (List Bool) := fun _ _ => queryAdv [] >>= fun r => queryAdv (r ++ r) >>= fun _ => pure true
    let src := maliciousGMWCircuitFamilyOfEUFCMAThresholdSource 3 1 ctl
    (∀ κ z, ProbOracleComp.IsQueryBounded (echo κ z) 2) ∧ (∀ D, ¬ src.tester A D echo) ∧
      ∀ Z, ¬ src.tester A {0, 1} Z := by
  refine ⟨fun κ z => OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.le_succ 1, fun _ =>
    OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.le_refl 1, fun _ => .pure _ _⟩⟩,
    fun D ⟨⟨B, _, hB⟩, _⟩ => ?_, fun Z h => absurd h.2 (by
    change ¬(({0, 1} : Finset (Fin 3)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 3)) = Finset.univ)
    decide)⟩
  have h := OracleComp.IsCostBounded.liftBind_iff.mp (hB 0 [])
  have h := (OracleComp.IsCostBounded.liftBind_iff.mp (h.2 (List.replicate (B (0, [])) true))).1
  change (List.replicate (B (0, [])) true ++ List.replicate (B (0, [])) true).length + 1 ≤ _ at h
  rw [List.length_append, List.length_replicate] at h
  omega

end Cslib.Crypto.Protocols.UC

end
