/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBCBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMARealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.ProtocolPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared `n`-Party Authenticated GMW Layer from EUF-CMA Signatures and Bit OT

Library-original shared authenticated-GMW layer extracted from
`MaliciousGMWCircuitFamilyOfEUFCMA` so both single-round circuit-family malicious GMW and
multi-round `ReactiveSFE.OfEUFCMA` (or any other `fAuthGMWWord`-hybrid protocol) can import it
without pulling in single-round leaf modules (background context: `#1212`, `#5285`, `#5293`, and
`#10521`; no external source endpoint is claimed).

`authGMWWordProtocolOfEUFCMA S n t cap` replaces both ideal broadcasts `fMultiBCWord` of
`authGMWWordProtocolOfBCBitOT n cap` with separate instances of signature-based Dolev–Strong
broadcast [DolevStrong1983], `DolevStrong.multiDSWordProtocolOfEUFCMA`, leaving only local
bidirectional ideal bit OT `fot Bool` and two separate local `fMultiSyncNet` synchronous-network
instances (with per-session round-`0` key registration and independent honest keys). Neither
`fMultiBCWord` nor `fMultiSyncSigWord` remains.

## Main definitions and results

* `MultiHComOfEUFCMASubBackQ`, `MultiHComOfEUFCMASubBackR`, `MultiHComOfEUFCMACompNetQ`,
  `MultiHComOfEUFCMACompNetR`, `AuthGMWOfEUFCMASubBackQ`, `AuthGMWOfEUFCMASubBackR`,
  `AuthGMWOfEUFCMACompNetQ`, `AuthGMWOfEUFCMACompNetR`, `AuthGMWOfEUFCMARealQ`,
  `AuthGMWOfEUFCMARealR`: network query and reply types.
* `multiHComOfEUFCMASubBackPort`, `multiHComOfEUFCMACompNetPort`, `authGMWOfEUFCMASubBackPort`,
  `authGMWOfEUFCMARealNetPort`: word ports for `n ≥ 1`.
* `multiHComWordSlotsOfEUFCMA`, `multiHComWordProtocolOfEUFCMA`, `multiHComWordSlotSimsOfEUFCMA`,
  `authGMWWordSlotsOfEUFCMA`, `authGMWWordProtocolOfEUFCMA`, `authGMWWordSlotSimsOfEUFCMA`:
  commitment-layer and authenticated-GMW slot protocols, composed protocols, and slot simulators.
* `broadcastEufCmaErr`, `multiHComBroadcastEnvOfEUFCMA`, `authGMWSlotEnvOfEUFCMA`,
  `authGMWEufCmaErr`, `advantage_authGMWWordProtocolOfEUFCMA_le_eufCma`: pointwise concrete
  two-forger EUF-CMA bound for replacing both ideal broadcasts (all `n`, `t`, `cap`, unbounded `Z`,
  and `D.card ≤ t ∨ D = Finset.univ`).
* `isQueryBounded_authGMWWordSlotSimsOfEUFCMA`: at most two external calls per activation of
  `hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)`.
* `steadyAdversaryAdmissible_authGMWWordSlotSimsOfEUFCMA`,
  `steadyAdversaryAdmissible_hetMultiHybridSim_authGMWWordSlotSimsOfEUFCMA`:
  `SteadyAdversaryAdmissible` certificates for each slot simulator and for their
  `hetMultiHybridSim` lift, for unary-to-binary polynomial-time `cap`.
* `authGMWWordProtocolOfEUFCMA_isPPT`, `close_authGMWWordProtocolOfEUFCMA_of_eufCma`: uniform
  strict-PPT certificate and computational closeness to `authGMWWordProtocolOfBCBitOT` under
  `S.EUFCMA` for unary-to-unary polynomial-time `cap`.

## Model boundary

* The broadcasts of the authenticated layer and of the commitment layer use independent honest keys.
* The monolithic synchronous barriers `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and
  `MultiHComNetQ.abort` remain.
* Closeness assumes `S.EUFCMA` against uniform strict oracle-PPT forgers
  [GoldwasserMicaliRivest1988], fixed `n ≥ 1` and `t`, `D.card ≤ t ∨ D = Finset.univ`, and
  strict-PPT `HasPolyRequestCost` environments (`#10521`). Neither `Computational.Realizes`, nor
  `Computational.BoundedEmulation`, nor equivalence with interactive Turing machine UC
  [Canetti2020] is claimed.

## References

* [D. Dolev and H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability DolevStrong Turing.MultiTapeTM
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

end Defs

/-! ### Concrete EUF-CMA and query-count bounds -/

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

/-- Pointwise EUF-CMA bound for replacing both ideal broadcasts of `authGMWWordProtocolOfBCBitOT`
by `DolevStrong.multiDSWordProtocolOfEUFCMA`, for every `n`, `t`, `cap`, unbounded environment `Z`,
and static corruption set `D` with `D.card ≤ t ∨ D = Finset.univ`. -/
theorem advantage_authGMWWordProtocolOfEUFCMA_le_eufCma
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfEUFCMARealQ n) (AuthGMWOfEUFCMARealR n)) (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfEUFCMA S n t cap) (authGMWWordProtocolOfBCBitOT n cap)
      (dummyAdversary n _ _) (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)) D Z κ z ≤
      authGMWEufCmaErr S t cap D Z κ z := by
  refine (advantage_composeHetFamily_le_sum _ _ _ _ D Z κ z).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  exact (add_le_add (advantage_broadcast_le_eufCma S t _ hD _ _ κ z)
    (add_le_add (advantage_multiHCom_le_eufCma S t _ hD _ κ z) (Finset.sum_le_sum fun _ _ =>
      (Game.advantage_self _).le))).trans_eq (congrArg _ ((congrArg _ Finset.sum_const_zero).trans
        (add_zero _)))

omit hD
variable (κ : ℕ)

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

/-- Each activation of `hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)` makes at most two
external calls (private coins uncharged), for every `n`, `t`, `cap`, `D`, and `κ`. -/
theorem isQueryBounded_authGMWWordSlotSimsOfEUFCMA (q : AuthGMWOfEUFCMARealQ n)
    (s : (hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
      (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR)
      (authGMWWordSlotSimsOfEUFCMA S n t cap) κ D).State) :
    ProbOracleComp.IsQueryBounded
      (((hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
        (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR)
        (authGMWWordSlotSimsOfEUFCMA S n t cap) κ D).handle q).run s) 2 :=
  have hdummy {X Y : Type} (r) (st : (dummyAdversary n X Y κ D).State) :
      ProbOracleComp.IsQueryBounded (((dummyAdversary n X Y κ D).handle r).run st) 2 :=
    (OracleComp.isCostBounded_run_lift _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono (Nat.le_succ 1))
  isQueryBounded_hetMultiHybridSim (κ := κ) (D := D) (Nat.le_succ 1)
    (Fin.cases (isQueryBounded_multiDSWordSimOfEUFCMA S n t _ _ κ D)
      (Fin.cases (isQueryBounded_hetMultiHybridSim (κ := κ) (D := D) (Nat.le_succ 1)
        (Fin.cases (isQueryBounded_multiDSWordSimOfEUFCMA S n t _ _ κ D) fun _ => hdummy))
        fun _ => hdummy)) q s

end Concrete

/-! ### Uniform strict-PPT and steadiness certificates -/

section Certificates

variable (S : WordSignatureScheme) (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}

private theorem steady_multiHComSlotSims (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∀ j : Fin (pairCount n + 1), SteadyAdversaryAdmissible
    ((multiHComBCSubPartyPort n j).sum (multiHComOfBCBitOTSubBackPort n j))
    ((multiHComBCSubPartyPort n j).sum (multiHComOfEUFCMASubBackPort n j))
    (multiHComWordSlotSimsOfEUFCMA S n t cap j) :=
  Fin.cases (steadyAdversaryAdmissible_multiDSWordSimOfEUFCMA S n t (msgCap := multiHComBCMsgCap)
    (computable_multiHComBCCap n hcap) (.const 1) (.const 1)) fun _ =>
      steadyAdversaryAdmissible_dummy n _

/-- Every slot simulator in `authGMWWordSlotSimsOfEUFCMA S n t cap` is `SteadyAdversaryAdmissible`
for fixed `n ≥ 1`, `t`, and unary-to-binary polynomial-time `cap`. -/
theorem steadyAdversaryAdmissible_authGMWWordSlotSimsOfEUFCMA
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∀ j : Fin (pairCount n + 2), SteadyAdversaryAdmissible
    ((authGMWBCSubPartyPort n j).sum (authGMWOfBCBitOTSubBackPort n j))
    ((authGMWBCSubPartyPort n j).sum (authGMWOfEUFCMASubBackPort n j))
    (authGMWWordSlotSimsOfEUFCMA S n t cap j) :=
  Fin.cases (steadyAdversaryAdmissible_multiDSWordSimOfEUFCMA S n t (msgCap := multiBCBitMsgCap)
    (computable_authGMWBCCap n hcap) (.const 1) (.const 1))
    (Fin.cases (.hetMultiHybridSim (multiHComPartyPort n) (multiHComBCNetPort n)
      (multiHComBCSubPartyPort n) (multiHComOfEUFCMASubBackPort n) (multiHComOfBCBitOTSubBackPort n)
      (steady_multiHComSlotSims S n t (AuthGMWWordState.computable_authGMWMultiCap n hcap)))
      fun _ => steadyAdversaryAdmissible_dummy n _)

/-- The lifted broadcast-layer simulator `hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)`
is `SteadyAdversaryAdmissible` for fixed `n ≥ 1`, `t`, and unary-to-binary polynomial-time `cap`. -/
theorem steadyAdversaryAdmissible_hetMultiHybridSim_authGMWWordSlotSimsOfEUFCMA
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (authGMWOfBCBitOTRealNetPort n) (authGMWOfEUFCMARealNetPort n)
      (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)) :=
  .hetMultiHybridSim (authGMWPartyPort n) (authGMWBCNetPort n) (authGMWBCSubPartyPort n)
    (authGMWOfEUFCMASubBackPort n) (authGMWOfBCBitOTSubBackPort n)
    (steadyAdversaryAdmissible_authGMWWordSlotSimsOfEUFCMA S n t hcap)

variable (hcap : ComputableInPolyTime cap encUnary encUnary)
include hcap

private theorem multiHComWordProtocolOfEUFCMA_isPPT :
    (multiHComWordProtocolOfEUFCMA S n t cap).IsPPT (multiHComPartyPort n)
      (multiHComOfEUFCMACompNetPort n) :=
  isPPT_composeHetFamily_multiHComPairSubsOfBitOT n hcap
    (multiDSWordProtocolOfEUFCMA_isPPT S n t
      (computable_multiHComBCCap n (ComputableInPolyTime.unary_to_binary.comp hcap))
      (msgCap := multiHComBCMsgCap) (.const 1) fun _ => le_rfl)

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

/-- Uniform strict PPT of `authGMWWordProtocolOfEUFCMA S n t cap` for every signature scheme `S`,
fixed `n ≥ 1` and `t`, and unary-to-unary polynomial-time `cap`. -/
theorem authGMWWordProtocolOfEUFCMA_isPPT :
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
  have hs := steady_multiHComSlotSims S n t hbin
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

/-- Computational closeness of `authGMWWordProtocolOfEUFCMA` to `authGMWWordProtocolOfBCBitOT`
(with `hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)`) under `S.EUFCMA`, for fixed
`n ≥ 1` and `t`, unary-to-unary polynomial-time `cap`, static corruption sets with
`D.card ≤ t ∨ D = Finset.univ`, and strict-PPT `HasPolyRequestCost` environments. -/
theorem close_authGMWWordProtocolOfEUFCMA_of_eufCma
    {Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfEUFCMARealQ n) (AuthGMWOfEUFCMARealR n)}
    (hZ : Environment.IsPPT Z (authGMWPartyPort n) (authGMWOfEUFCMARealNetPort n))
    (hcost : HasPolyRequestCost (authGMWPartyPort n) (authGMWOfEUFCMARealNetPort n) Z) :
    Computational.Close (exec (authGMWWordProtocolOfEUFCMA S n t cap) (dummyAdversary n _ _) D Z)
      (exec (authGMWWordProtocolOfBCBitOT n cap)
        (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)) D Z) := by
  have hbin := ComputableInPolyTime.unary_to_binary.comp hcap
  have hmulti := (computable_authGMWCaps_unary n hcap).1
  have hs := steadyAdversaryAdmissible_authGMWWordSlotSimsOfEUFCMA S n t hbin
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

end Cslib.Crypto.Protocols.UC

end
