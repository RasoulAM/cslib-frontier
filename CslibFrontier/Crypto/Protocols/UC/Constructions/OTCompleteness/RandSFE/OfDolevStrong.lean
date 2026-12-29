/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfDolevStrong
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfDolevStrongBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Compose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Randomized Circuit-Family SFE over Threshold Dolev–Strong

Original intermediate step toward `#1212`, `#5285`, and `#10521` (not a registered textbook
endpoint; neither unrestricted `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor
interactive Turing machine UC [Canetti2020] is claimed; `#1212`, `#5285`, `#5293`, and `#10521`
remain open).

This module composes the coin-sharing protocol `randSFEHybrid` with both broadcast-free `n`-party
uniform circuit-family malicious GMW protocols for the deterministic family `xorRandCircuit`,
realizing uniform randomized Boolean circuit-family SFE with abort (`fsfeRandCircuitFamily`)
without an ideal broadcast channel (`fMultiBCWord`) or shared broadcast transcript:

1. **Threshold Dolev–Strong hybrid (`randSFEProtocolOfDolevStrong`).** Composes `randSFEHybrid`
   with `maliciousGMWCircuitFamilyProtocolOfDolevStrong`. Expanding slot `0` leaves local ideal
   `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` as subroutines
   (`eval_exec_randSFEProtocolOfDolevStrong_eq_compose`). The statistical error is call-independent
   (`authGMWWordErr`), and concrete emulation is indexed by `Computational.RuntimeBudget` for both
   uncapped and `Computational.Profile.execCut` targets.
2. **Commitment-free threshold Dolev–Strong and bit-OT hybrid
   (`randSFEProtocolOfDolevStrongBitOT`).** Composes `randSFEHybrid` with
   `maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT`. Expanding both Dolev–Strong slots leaves
   only two separate local instances of `DolevStrong.fMultiSyncSigWord` and local bidirectional
   `fot Bool` as ideal subroutines (`eval_exec_randSFEProtocolOfDolevStrongBitOT_eq_compose`); no
   `fMultiBCWord`, shared broadcast transcript, `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`,
   `fHCom2Word`, or `fMulOTWord` remains.

## External calls, exactness, and `Profile.execCut`

* **Zero external-call overhead.** Each activation of `randSFEHybrid` makes at most one external
  subroutine query (private uniform coin sampling is uncharged by `ProbOracleComp.IsQueryBounded`),
  so absorbing `randSFEHybrid` preserves an external-call bound `q` verbatim. Hence
  `randSFEOfDolevStrongBitOTErr` evaluates `maliciousGMWCircuitFamilyOfDolevStrongBitOTErr` at the
  unchanged call count `q`.
* **Exact full-corruption simulation.** Because both `randSFESimOfDolevStrong` and
  `randSFESimOfDolevStrongBitOT` wrap the honest-party simulator in `fullCorruptionSim`, simulation
  at `Cset = Finset.univ` is exact (`ProbComp.eval` equality, advantage `0`) for every `n`
  (including `n ≥ 2`), every `t`, and every arbitrary circuit family, adversary, and environment.
  For `randSFEProtocolOfDolevStrong`, `Cset = ∅` is also exact; for
  `randSFEProtocolOfDolevStrongBitOT`, `Cset = ∅` retains only `pairCount n` copies of the
  committed-AND term, and `n ≤ 1` (`n = 0` or `n = 1`) is exact for both protocols.
* **Execution caps and output laws.** On `randSFEOfDolevStrongBitOTExecCutThresholdSource`,
  `HasPolyRequestCost` bounds external calls over the support of every uniform strict-PPT sampler
  (`exists_polynomiallyBounded_calls_of_requestCost`), dropping the `z`-uniform polynomial call
  bound from the source profile into `randSFEExecCutTarget`. For both protocols, real-side
  `Computational.ExecCap` and both untruncated closed strict-PPT output laws hold for every `t` and
  every corruption set (dropping both `SteadyAdversaryAdmissible` and the corruption threshold).

## Model boundary

Every result holds in this library's constant-party, single-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model with zero computational hardness
assumptions. The suffix `_of_syncBarrier_of_card_le` marks both the retained synchronous barriers
and the corruption-threshold restriction.

* **Synchronous barriers and local hybrids (`#1212`).** Neither `fMultiBCWord` nor any shared
  broadcast transcript remains, but monolithic synchronous `AuthGMWNetQ.finalizeWire` (direct
  `i ∈ Cset` branching and implicit input-owner relay) and `Finset.Nonempty`-gated synchronous
  `AuthGMWNetQ.abort` remain (plus slot-`1` `MultiHComNetQ.abort` in the bit-OT variant). All
  remaining ideal subroutines are local (simulator-emulated, not global), and point-to-point
  channels in the bit-OT subprotocols are modeled inline.
* **Fixed `(n, t)` and constants (`#1212`, `#5285`).** `n` and `t` are fixed constants, not
  functions of `κ`. Emulation requires `Cset.card ≤ t ∨ Cset = Finset.univ` (at `t = n - 1` for
  `n ≥ 1`, `DolevStrong.card_le_pred_or_eq_univ` covers every subset). Implicit strict-PPT
  constants can be exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`. Ports, profiles,
  strict-PPT certificates, execution caps, output laws, and emulation require `[NeZero n]`;
  expansions, pointwise bounds, exactness, and negligibility hold for all `n : ℕ` (including `0`)
  and arbitrary circuit families.
* **Adversaries and environments (`#5293`, `#10521`).** Source profiles restrict general
  adversaries to `SteadyAdversaryAdmissible` (`dummyAdversary` is eligible). `HasPolyRequestCost`
  bounds total request cost over all reply sequences, excluding reply-feedback environments, and
  `Computational.Close` quantifies over uniform strict-PPT samplers rather than non-uniform advice.
* **Computability.** `randSFEProtocolOfDolevStrong`, `randSFESimOfDolevStrong`,
  `randSFEProtocolOfDolevStrongBitOT`, `randSFESimOfDolevStrongBitOT`, and
  `randSFEOfDolevStrongBitOTThresholdCallSource` are computable (not `noncomputable`); ports,
  errors, and `Computational.Profile` definitions are `noncomputable`.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `RandSFEOfDolevStrongNetQ`, `RandSFEOfDolevStrongNetR`, `randSFEOfDolevStrongNetPort`,
  `randSFEOfDolevStrongRealNetPort`, `randSFEProtocolOfDolevStrong`, `randSFESimOfDolevStrong`,
  `randSFEOfDolevStrongThresholdSource`, `randSFEOfDolevStrongExecCutThresholdSource`: network
  ports, computable protocol and simulator, and threshold UC profiles over Dolev–Strong.
* `RandSFEOfDolevStrongBitOTNetQ`, `RandSFEOfDolevStrongBitOTNetR`,
  `randSFEOfDolevStrongBitOTNetPort`, `randSFEOfDolevStrongBitOTRealNetPort`,
  `randSFEProtocolOfDolevStrongBitOT`, `randSFESimOfDolevStrongBitOT`,
  `randSFEOfDolevStrongBitOTErr`, `randSFEOfDolevStrongBitOTThresholdSource`,
  `randSFEOfDolevStrongBitOTThresholdCallSource`,
  `randSFEOfDolevStrongBitOTExecCutThresholdSource`: commitment-free network ports, computable
  protocol and simulator, external-call-indexed error, and threshold UC profiles over Dolev–Strong
  and ideal bit OT.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `eval_exec_randSFEProtocolOfDolevStrong_eq_compose`,
  `advantage_randSFEOfDolevStrong_compSim_le`,
  `eval_exec_randSFEOfDolevStrong_eq_of_empty_or_univ`,
  `eval_exec_randSFEOfDolevStrong_eq_of_le_one`,
  `randSFEOfDolevStrongThresholdSource_eligible_dummy`,
  `randSFEProtocolOfDolevStrong_isPPT`, `randSFESimOfDolevStrong_isPPT`,
  `randSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le`,
  `randSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le`,
  `randSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le`,
  `randSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le`,
  `execCap_randSFEProtocolOfDolevStrong_of_cost`,
  `isPPT_real_exec_randSFEOfDolevStrong_of_cost`,
  `isPPT_ideal_exec_randSFEOfDolevStrong_of_cost`: threshold Dolev–Strong realization.
* `eval_exec_randSFEProtocolOfDolevStrongBitOT_eq_compose`,
  `advantage_randSFEOfDolevStrongBitOT_compSim_le`,
  `advantage_randSFEOfDolevStrongBitOT_compSim_le_of_exact`,
  `advantage_randSFEOfDolevStrongBitOT_compSim_le_of_empty`,
  `eval_exec_randSFEOfDolevStrongBitOT_eq_of_univ`,
  `eval_exec_randSFEOfDolevStrongBitOT_eq_of_le_one`,
  `negligible_randSFEOfDolevStrongBitOTErr`,
  `randSFEOfDolevStrongBitOTThresholdSource_eligible_dummy`,
  `randSFEProtocolOfDolevStrongBitOT_isPPT`, `randSFESimOfDolevStrongBitOT_isPPT`,
  `randSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`,
  `randSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le`,
  `randSFEOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le`,
  `randSFEOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le`,
  `execCap_randSFEProtocolOfDolevStrongBitOT_of_cost`,
  `isPPT_real_exec_randSFEOfDolevStrongBitOT_of_cost`,
  `isPPT_ideal_exec_randSFEOfDolevStrongBitOT_of_cost`: commitment-free threshold Dolev–Strong and
  bit-OT realization.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1–6.3: UC
  emulation and composition context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  shares; Sections 7.5.3–7.5.4: malicious multi-party security background.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Part 1: Randomized circuit-family SFE over threshold Dolev–Strong -/

section OfDolevStrong

/-- Raw network queries of `randSFEProtocolOfDolevStrong`. -/
abbrev RandSFEOfDolevStrongNetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongRealQ n)

/-- Raw network replies of `randSFEProtocolOfDolevStrong`. -/
abbrev RandSFEOfDolevStrongNetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongRealR n)

/-- Word port of the raw network of `randSFEProtocolOfDolevStrong`. -/
noncomputable abbrev randSFEOfDolevStrongNetPort (n : ℕ) [NeZero n] :
    WordPort (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n)

/-- Word port of the network of `randSFEProtocolOfDolevStrong` behind the corruption router. -/
noncomputable abbrev randSFEOfDolevStrongRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfDolevStrongNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongNetR n)) :=
  WordPort.sum (sfeFamilyPartyPort n) (randSFEOfDolevStrongNetPort n)

/-- Library construction (no cited definition; intermediate step of `#1212`): computable
coin-sharing protocol over threshold Dolev–Strong malicious GMW for `xorRandCircuit`. No
`fMultiBCWord` or shared broadcast transcript remains; local ideal `DolevStrong.fMultiSyncSigWord`,
`fMultiHComWord`, and pairwise `fHComMulWord` plus the synchronous `AuthGMWNetQ.finalizeWire` and
`AuthGMWNetQ.abort` barriers remain. -/
@[expose] def randSFEProtocolOfDolevStrong (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) :=
  compose (randSFEHybrid n wRand)
    (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C))

/-- Library construction (no cited definition; intermediate step of `#1212`): computable
straight-line simulator of `randSFEProtocolOfDolevStrong`. If some party is honest it layers
`randSFEHonestSim` over `maliciousGMWCircuitFamilySimOfDolevStrong`; if all parties are corrupted
it runs the real protocol locally (`fullCorruptionSim`). -/
@[expose] def randSFESimOfDolevStrong (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Adversary n (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfDolevStrongNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongNetR n))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  fullCorruptionSim (randSFEProtocolOfDolevStrong n t wIn wRand wOut C)
    (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (maliciousGMWCircuitFamilySimOfDolevStrong n t (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C))))

/-- Expose the local synchronous signature slot under all three compositions, even above threshold
and for every `n : ℕ` (including `n = 0`). -/
theorem eval_exec_randSFEProtocolOfDolevStrong_eq_compose (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let wAug : ℕ → ℕ := fun κ => wIn κ + wRand κ
    let C' := xorRandCircuit n wIn wRand wOut C
    let cap := gmwCircuitFamilyCap n wAug wOut C'
    (exec (randSFEProtocolOfDolevStrong n t wIn wRand wOut C) A Cset Z κ z).eval =
      (exec (compose (randSFEHybrid n wRand)
        (compose (maliciousGMWCircuitFamilyHybrid n wAug wOut C')
          (composeHetFamily (authGMWHybridWordOfBC n cap)
            (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
              (compose (multiDSHybrid n t (authGMWBCCap n cap) multiBCBitMsgCap)
                (fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol)
              (authGMWSubFamilyWord n cap))))) A Cset Z κ z).eval :=
  eval_exec_randSFECompose_congr A Cset Z κ z
    (eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrong_eq_compose n t
      (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C)
      (dummyAdversary n _ _) Cset _ κ z)

/-- Synchronous-barrier threshold step of `#1212`: call-independent pointwise statistical bound for
every `n : ℕ` (including `n = 0`), threshold `t`, arbitrary circuit family, adversary, and
environment when `Cset.card ≤ t ∨ Cset = Finset.univ`. -/
theorem advantage_randSFEOfDolevStrong_compSim_le (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfDolevStrong n t wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfDolevStrong n t wIn wRand wOut C) A) Cset Z κ z ≤
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C) κ : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    (advantage_compSim_dummy ..).symm.trans_le
      (advantage_maliciousGMWCircuitFamilyOfDolevStrong_compSim_le n t _ wOut _
        (dummyAdversary n _ _) Cset _ κ z hCset)

/-- Exact simulation of `randSFEProtocolOfDolevStrong` when `Cset = ∅ ∨ Cset = Finset.univ`, for
every `n : ℕ` (including `n = 0`), every `t`, and arbitrary circuit family, adversary, and
environment. -/
theorem eval_exec_randSFEOfDolevStrong_eq_of_empty_or_univ (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (randSFEProtocolOfDolevStrong n t wIn wRand wOut C) A Cset Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfDolevStrong n t wIn wRand wOut C) A) Cset Z κ z).eval :=
  eval_exec_randSFECompose_eq C _ _ A Cset Z κ z fun _ => by
    simpa only [exec_compSim, absorbAdversary_dummy] using
      eval_exec_maliciousGMWCircuitFamilyOfDolevStrong_eq_of_empty_or_univ n t
        (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C)
        (dummyAdversary n _ _) Cset _ κ z hCset

/-- Exact simulation of `randSFEProtocolOfDolevStrong` for `n ≤ 1`, for every `t`, corruption set,
arbitrary circuit family, adversary, and environment. -/
theorem eval_exec_randSFEOfDolevStrong_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (randSFEProtocolOfDolevStrong n t wIn wRand wOut C) A Cset Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfDolevStrong n t wIn wRand wOut C) A) Cset Z κ z).eval :=
  eval_exec_randSFEOfDolevStrong_eq_of_empty_or_univ n t wIn wRand wOut C A
    ((card_le_pred_or_eq_univ Cset).imp_left fun h => Finset.card_eq_zero.mp (by omega)) Z κ z

/-- Steady real adversaries and static threshold testers (`Cset.card ≤ t ∨ Cset = Finset.univ`)
for `randSFEProtocolOfDolevStrong` (`#1212`, `#5293`). -/
@[expose] noncomputable def randSFEOfDolevStrongThresholdSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR where
  network := randSFEOfDolevStrongRealNetPort n
  adversary := SteadyAdversaryAdmissible (randSFEOfDolevStrongRealNetPort n) ctl
  tester _ Cset _ := Cset.card ≤ t ∨ Cset = Finset.univ

/-- Strengthen `randSFEOfDolevStrongThresholdSource` with `HasPolyRequestCost` for
`randSFEExecCutTarget` (`#10521`). -/
@[expose] noncomputable def randSFEOfDolevStrongExecCutThresholdSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR :=
  (randSFEOfDolevStrongThresholdSource n t ctl).andTester fun _ _ Z =>
    HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z

/-- `dummyAdversary` is eligible in both threshold profiles of `randSFEProtocolOfDolevStrong`. -/
theorem randSFEOfDolevStrongThresholdSource_eligible_dummy (n t : ℕ) [NeZero n] :
    (randSFEOfDolevStrongThresholdSource n t (randSFEOfDolevStrongRealNetPort n)).Eligible
      (randSFEOfDolevStrongRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

section Uniform

variable {n t : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
include hwIn hwRand hC

/-- `randSFEProtocolOfDolevStrong` is uniform strict PPT for fixed `n ≥ 1` and `t` (implicit
constants can be exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`). -/
theorem randSFEProtocolOfDolevStrong_isPPT :
    (randSFEProtocolOfDolevStrong n t wIn wRand wOut C).IsPPT (sfeFamilyPartyPort n)
      (randSFEOfDolevStrongNetPort n) :=
  randSFEHybrid_isPPT_compose n hwRand (maliciousGMWCircuitFamilyProtocolOfDolevStrong_isPPT n t _
    (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- `randSFESimOfDolevStrong` is uniform strict PPT without a corruption threshold premise. -/
theorem randSFESimOfDolevStrong_isPPT :
    (randSFESimOfDolevStrong n t wIn wRand wOut C).IsPPT (sfeFamilyIdealNetPort n)
      (randSFEOfDolevStrongRealNetPort n) :=
  isPPT_randSFEComposeSim hwIn hwRand
    (maliciousGMWCircuitFamilyProtocolOfDolevStrong_isPPT n t _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))
    (maliciousGMWCircuitFamilySimOfDolevStrong_isPPT n t _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- Synchronous threshold step of `#1212` (uncapped target `#10521`, steady adversaries `#5293`,
not ITM UC [Canetti2020]): `Computational.RuntimeBudget`-indexed concrete witness for
`randSFEProtocolOfDolevStrong` with call-independent error `authGMWWordErr`. -/
theorem randSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR}
    (hA : (randSFEOfDolevStrongThresholdSource n t ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (randSFEOfDolevStrongThresholdSource n t ctl) (fun _ => 0))
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (randSFEProtocolOfDolevStrong n t wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
      (compSim (randSFESimOfDolevStrong n t wIn wRand wOut C) A)
      (fun _ b => b)
      (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ) where
  eligible := ⟨hA.2.isPPT_compSim (randSFESimOfDolevStrong_isPPT (t := t) C hwIn hwRand hC),
    trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_randSFEOfDolevStrong_compSim_le n t wIn wRand wOut C A h.1 Z κ z).trans
      (corruptErr_le_authGMWWordErr _ Cset κ)

/-- Synchronous threshold step of `#1212` and `#10521` (steady adversaries `#5293`,
`HasPolyRequestCost` environments, not ITM UC [Canetti2020]): concrete witness into
`randSFEExecCutTarget` carrying ideal execution caps from request cost. -/
theorem randSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR}
    (hA : (randSFEOfDolevStrongExecCutThresholdSource n t ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (randSFEOfDolevStrongExecCutThresholdSource n t ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (randSFEExecCutTarget n wIn wRand wOut C ctl) (fun _ => 0))
      (randSFEProtocolOfDolevStrong n t wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
      (compSim (randSFESimOfDolevStrong n t wIn wRand wOut C) A)
      (fun _ b => b)
      (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ) := by
  have w := randSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    (t := t) C hwIn hwRand hC hA
  exact ⟨w.eligible, fun _ _ Cset _ _ ⟨⟨_, hc⟩, hr⟩ =>
    ⟨execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded w.eligible.1 Cset hc, hr⟩,
    fun κ b Cset Z draw ⟨⟨hd, _⟩, hr⟩ => w.bound κ b Cset Z draw ⟨hd, hr⟩⟩

/-- Synchronous threshold step of `#1212` (uncapped target `#10521`, steady adversaries `#5293`;
neither `Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]):
asymptotic `Computational.EmulatesOn` of `fsfeRandCircuitFamily` without ideal broadcast. -/
theorem randSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (randSFEOfDolevStrongThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (randSFEProtocolOfDolevStrong n t wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := fun _ hA =>
  ⟨_, (randSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
      (t := t) C hwIn hwRand hC hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_authGMWWordErr n (polynomiallyBounded_randSFECap C hwIn hwRand hC)⟩

/-- Synchronous threshold step of `#1212` and `#10521` (steady adversaries `#5293`,
`HasPolyRequestCost` environments; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): asymptotic `Computational.EmulatesOn`
into `randSFEExecCutTarget`. -/
theorem randSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (randSFEOfDolevStrongExecCutThresholdSource n t ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfDolevStrong n t wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := fun _ hA =>
  ⟨_, (randSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
      (t := t) C hwIn hwRand hC hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_authGMWWordErr n (polynomiallyBounded_randSFECap C hwIn hwRand hC)⟩

/-- Real-side `Computational.ExecCap` of `randSFEProtocolOfDolevStrong` for every `t` and every
corruption set (no steadiness, threshold, or `Environment.IsPPT` premise; `#10521`). -/
theorem execCap_randSFEProtocolOfDolevStrong_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR}
    (hA : A.IsPPT (randSFEOfDolevStrongRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfDolevStrongRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (randSFEOfDolevStrongNetPort n) ctl
      (randSFEProtocolOfDolevStrong n t wIn wRand wOut C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocolOfDolevStrong_isPPT (t := t) C hwIn hwRand hC) hA hcostA Cset Z hZ

/-- Untruncated real output law in `(1^κ, z)` for every `t` and every corruption set (neither
steadiness nor the corruption threshold is needed; `#10521`). -/
theorem isPPT_real_exec_randSFEOfDolevStrong_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR}
    (hA : A.IsPPT (randSFEOfDolevStrongRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfDolevStrongRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z =>
      exec (randSFEProtocolOfDolevStrong n t wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocolOfDolevStrong_isPPT (t := t) C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

/-- Untruncated ideal output law in `(1^κ, z)` for every `t` and every corruption set (absorbing
`A` into `Z`; neither steadiness nor the corruption threshold is needed; `#10521`). -/
theorem isPPT_ideal_exec_randSFEOfDolevStrong_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR}
    (hA : A.IsPPT (randSFEOfDolevStrongRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfDolevStrongRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfDolevStrong n t wIn wRand wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_randSFECompose_of_cost C hwIn hwRand hC
    (randSFESimOfDolevStrong_isPPT (t := t) C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

end Uniform

end OfDolevStrong

/-! ### Part 2: Commitment-free randomized circuit-family SFE over Dolev–Strong and bit OT -/

section OfDolevStrongBitOT

/-- Raw network queries of `randSFEProtocolOfDolevStrongBitOT`. -/
abbrev RandSFEOfDolevStrongBitOTNetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n)

/-- Raw network replies of `randSFEProtocolOfDolevStrongBitOT`. -/
abbrev RandSFEOfDolevStrongBitOTNetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)

/-- Word port of the raw network of `randSFEProtocolOfDolevStrongBitOT`. -/
noncomputable abbrev randSFEOfDolevStrongBitOTNetPort (n : ℕ) [NeZero n] :
    WordPort (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n)

/-- Word port of the network of `randSFEProtocolOfDolevStrongBitOT` behind the corruption router. -/
noncomputable abbrev randSFEOfDolevStrongBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfDolevStrongBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongBitOTNetR n)) :=
  WordPort.sum (sfeFamilyPartyPort n) (randSFEOfDolevStrongBitOTNetPort n)

/-- Library construction (no cited definition; intermediate step of `#1212`): computable
commitment-free coin-sharing protocol over threshold Dolev–Strong and bit-OT malicious GMW for
`xorRandCircuit`. Its only ideal subroutines are two separate local instances of
`DolevStrong.fMultiSyncSigWord` and local bidirectional `fot Bool`; no `fMultiBCWord`, shared
broadcast transcript, `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or
`fMulOTWord` remains. Retains the synchronous `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and
slot-`1` `MultiHComNetQ.abort` barriers. -/
@[expose] def randSFEProtocolOfDolevStrongBitOT (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) :=
  compose (randSFEHybrid n wRand)
    (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C))

/-- Library construction (no cited definition; intermediate step of `#1212`): computable
straight-line simulator of `randSFEProtocolOfDolevStrongBitOT`. If some party is honest it layers
`randSFEHonestSim` over `maliciousGMWCircuitFamilySimOfDolevStrongBitOT`; if all parties are
corrupted it runs the real protocol locally (`fullCorruptionSim`). -/
@[expose] def randSFESimOfDolevStrongBitOT (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Adversary n (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfDolevStrongBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongBitOTNetR n))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  fullCorruptionSim (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C)
    (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t (fun κ => wIn κ + wRand κ)
        wOut (xorRandCircuit n wIn wRand wOut C))))

/-- Statistical error of `randSFEProtocolOfDolevStrongBitOT` when `q` external calls enter the
composition (independent of `t`, and with zero external-call overhead from `randSFEHybrid`). -/
@[expose] noncomputable def randSFEOfDolevStrongBitOTErr (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) (κ q : ℕ) : ℝ≥0 :=
  maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit n wIn wRand wOut C) κ q

/-- Exact dual-slot execution expansion of `randSFEProtocolOfDolevStrongBitOT` exposing both local
`DolevStrong.fMultiSyncSigWord` slots alongside `multiHComPairSubsOfBitOT` and
`hComMulWordProtocolOfBitOT` (over `fot Bool`). Holds for every `n : ℕ` (including `n = 0`), `t`,
corruption set (no threshold premise), and arbitrary circuit family. -/
theorem eval_exec_randSFEProtocolOfDolevStrongBitOT_eq_compose (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let wAug : ℕ → ℕ := fun κ => wIn κ + wRand κ
    let C' := xorRandCircuit n wIn wRand wOut C
    let cap := gmwCircuitFamilyCap n wAug wOut C'
    (exec (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C) A Cset Z κ z).eval =
      (exec (compose (randSFEHybrid n wRand)
        (compose (maliciousGMWCircuitFamilyHybrid n wAug wOut C')
          (composeHetFamily (authGMWHybridWordOfBC n cap)
            (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
              (compose (multiDSHybrid n t (authGMWBCCap n cap) multiBCBitMsgCap)
                (fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol)
              (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
                (composeHetFamily (multiHComHybridWordOfBC n (authGMWMultiCap n cap))
                  (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
                    (compose (multiDSHybrid n t (multiHComBCCap n (authGMWMultiCap n cap))
                        multiHComBCMsgCap)
                      (fMultiSyncSigWord n (t + 1) (multiHComBCCap n (authGMWMultiCap n cap))
                        multiHComBCMsgCap).toProtocol)
                    (multiHComPairSubsOfBitOT n (authGMWMultiCap n cap))))
                fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
                  (pair0 e) (pair1 e) (pair0_ne_pair1 e)))))) A Cset Z κ z).eval :=
  eval_exec_randSFECompose_congr A Cset Z κ z
    (eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_eq_compose n t
      (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C)
      (dummyAdversary n _ _) Cset _ κ z)

/-- Synchronous-barrier commitment-free step of `#1212` (over two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool`; not ITM UC
[Canetti2020]): for every `n : ℕ` (including `n = 0`), `t`, arbitrary circuit family, static
corruption set with `Cset.card ≤ t ∨ Cset = Finset.univ`, and `q`-external-call absorbed
environment (`ProbOracleComp.IsQueryBounded`), the advantage is at most
`randSFEOfDolevStrongBitOTErr n wIn wRand wOut C κ q`. -/
theorem advantage_randSFEOfDolevStrongBitOT_compSim_le (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) A) Cset Z κ z ≤
      randSFEOfDolevStrongBitOTErr n wIn wRand wOut C κ q :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le n t _ wOut _ hCset _ κ q z
      (isExtQueryBounded_absorbHybrid_randSFEHybrid n wRand Cset hq)

/-- Call-independent bound for `randSFEProtocolOfDolevStrongBitOT` when
`Cset.card ≤ t ∨ Cset = Finset.univ` and `Cset` is downward closed (all `n : ℕ`, arbitrary
adversary and environment). -/
theorem advantage_randSFEOfDolevStrongBitOT_compSim_le_of_exact (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le_of_exact n t _ wOut _ hCset
      hdown _ κ z

/-- Threshold-free, call-independent committed-AND bound for `randSFEProtocolOfDolevStrongBitOT` at
`Cset = ∅` (all `n : ℕ`, every `t`, arbitrary adversary and environment). Exact simulation is not
claimed at `Cset = ∅` for `n ≥ 2`. -/
theorem advantage_randSFEOfDolevStrongBitOT_compSim_le_of_empty (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) A) ∅ Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  advantage_randSFECompose_compSim_le C _ _ A ∅ Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le_of_empty_or_univ n t _ wOut _
      (.inl rfl) _ κ z

/-- Exact simulation of `randSFEProtocolOfDolevStrongBitOT` under full corruption (`Finset.univ`)
for every `n : ℕ` (including `n ≥ 2`), every `t`, and arbitrary circuit family, adversary, and
environment, because `randSFESimOfDolevStrongBitOT` runs the real protocol locally via
`fullCorruptionSim`. -/
theorem eval_exec_randSFEOfDolevStrongBitOT_eq_of_univ (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C) A Finset.univ Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) A)
        Finset.univ Z κ z).eval :=
  eval_exec_randSFECompose_eq C _ _ A Finset.univ Z κ z fun h => absurd rfl h

/-- Exact simulation of `randSFEProtocolOfDolevStrongBitOT` for `n ≤ 1`, for every `t`, corruption
set, arbitrary circuit family, adversary, and environment. -/
theorem eval_exec_randSFEOfDolevStrongBitOT_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C) A Cset Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) A) Cset Z κ z).eval :=
  eval_exec_randSFECompose_eq C _ _ A Cset Z κ z fun _ =>
    (eval_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_eq_of_le_one hn t
      (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C) Cset _ κ z)

/-- `randSFEOfDolevStrongBitOTErr` is negligible for every `n : ℕ` (including `n = 0`) whenever
the compiled wire capacity and external-call schedule `q` are polynomially bounded (no uniformity
assumed). -/
theorem negligible_randSFEOfDolevStrongBitOTErr {n : ℕ} {wIn wRand wOut q : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)))
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => randSFEOfDolevStrongBitOTErr n wIn wRand wOut C κ (q κ)) :=
  negligible_maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n _ hcap hq

/-- Uncapped threshold-`t` asymptotic source profile of `randSFEProtocolOfDolevStrongBitOT`:
`SteadyAdversaryAdmissible` adversaries (`#5293`), `Cset.card ≤ t ∨ Cset = Finset.univ`, and a
`z`-uniform polynomial external-call bound unless `Cset` is downward closed (`#10521`). -/
@[expose] noncomputable def randSFEOfDolevStrongBitOTThresholdSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR where
  network := randSFEOfDolevStrongBitOTRealNetPort n
  adversary := SteadyAdversaryAdmissible (randSFEOfDolevStrongBitOTRealNetPort n) ctl
  tester A Cset Z := (Cset.card ≤ t ∨ Cset = Finset.univ) ∧
    ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∃ pZ : Polynomial ℕ, ∀ κ z,
        ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (pZ.eval κ))

/-- Computable external-call-indexed form of `randSFEOfDolevStrongBitOTThresholdSource`
(`ProbOracleComp.IsQueryBounded`, private coins uncharged; `#10521`). -/
@[expose] def randSFEOfDolevStrongBitOTThresholdCallSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR ℕ where
  adversary := (randSFEOfDolevStrongBitOTThresholdSource n t ctl).Eligible ctl
  tester κ q A Cset Z draw := (Cset.card ≤ t ∨ Cset = Finset.univ) ∧
    ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∀ z ∈ (draw κ).eval.support,
        ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q)

/-- Execution-capped threshold-`t` source profile of `randSFEProtocolOfDolevStrongBitOT` for
`randSFEExecCutTarget`: environments satisfy `HasPolyRequestCost` and
`Cset.card ≤ t ∨ Cset = Finset.univ`, with no separate call-bound clause (`#10521`). -/
@[expose] noncomputable def randSFEOfDolevStrongBitOTExecCutThresholdSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR :=
  { randSFEOfDolevStrongBitOTThresholdSource n t ctl with
    tester := fun _ Cset Z =>
      HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z ∧ (Cset.card ≤ t ∨ Cset = Finset.univ) }

/-- `dummyAdversary` is eligible in both threshold profiles of
`randSFEProtocolOfDolevStrongBitOT`. -/
theorem randSFEOfDolevStrongBitOTThresholdSource_eligible_dummy (n t : ℕ) [NeZero n] :
    (randSFEOfDolevStrongBitOTThresholdSource n t
        (randSFEOfDolevStrongBitOTRealNetPort n)).Eligible
      (randSFEOfDolevStrongBitOTRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

section UniformBitOT

variable {n t : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
include hwIn hwRand hC

/-- `randSFEProtocolOfDolevStrongBitOT` is uniform strict PPT for fixed `n ≥ 1` and `t` (implicit
constants can be exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`). -/
theorem randSFEProtocolOfDolevStrongBitOT_isPPT :
    (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C).IsPPT (sfeFamilyPartyPort n)
      (randSFEOfDolevStrongBitOTNetPort n) :=
  randSFEHybrid_isPPT_compose n hwRand
    (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_isPPT n t _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- `randSFESimOfDolevStrongBitOT` is uniform strict PPT without a corruption threshold premise. -/
theorem randSFESimOfDolevStrongBitOT_isPPT :
    (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C).IsPPT (sfeFamilyIdealNetPort n)
      (randSFEOfDolevStrongBitOTRealNetPort n) :=
  isPPT_randSFEComposeSim hwIn hwRand
    (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_isPPT n t _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))
    (maliciousGMWCircuitFamilySimOfDolevStrongBitOT_isPPT n t _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- Synchronous commitment-free threshold step of `#1212` (two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool`; steady adversaries
`#5293`, external-call index, uncapped target `#10521`; not ITM UC [Canetti2020]): concrete
witness pairing every eligible `A` with `compSim (randSFESimOfDolevStrongBitOT …) A`. -/
theorem randSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR}
    (hA : (randSFEOfDolevStrongBitOTThresholdSource n t ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (randSFEOfDolevStrongBitOTThresholdCallSource n t ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
      (compSim (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) A)
      (fun _ q => q) (randSFEOfDolevStrongBitOTErr n wIn wRand wOut C) where
  eligible := ⟨hA.2.isPPT_compSim (randSFESimOfDolevStrongBitOT_isPPT (t := t) C hwIn hwRand hC),
    trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q _ Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.2.elim
      (fun hdown => (advantage_randSFEOfDolevStrongBitOT_compSim_le_of_exact n t wIn wRand wOut C
        A h.1 hdown Z κ z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_randSFEOfDolevStrongBitOT_compSim_le n t wIn wRand wOut C A h.1 Z κ q z
        (hq z hz)

/-- Synchronous commitment-free threshold step of `#1212` (uncapped target `#10521`, steady
adversaries `#5293`; neither `Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC
[Canetti2020]): asymptotic `Computational.EmulatesOn` of `fsfeRandCircuitFamily` over two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool`. -/
theorem randSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (randSFEOfDolevStrongBitOTThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := by
  intro A hA
  have w := randSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    (t := t) C hwIn hwRand hC hA
  have hneg {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :=
    negligible_randSFEOfDolevStrongBitOTErr C (polynomiallyBounded_randSFECap C hwIn hwRand hC) hq
  refine ⟨_, w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hdown | ⟨pZ, hpZ⟩ := hZ.2.2
  · exact negligible_of_le (hneg (.const 0)) fun κ =>
      w.bound κ 0 Cset Z draw ⟨hZ.2.1, .inl hdown⟩
  · exact negligible_of_le (hneg (q := fun κ => pZ.eval κ) (by fun_prop)) fun κ =>
      w.bound κ (pZ.eval κ) Cset Z draw ⟨hZ.2.1, .inr fun z _ => hpZ κ z⟩

/-- Synchronous commitment-free threshold step of `#1212` and `#10521` (two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool`; steady adversaries
`#5293`, `HasPolyRequestCost` environments with no separate call-bound clause; neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]):
asymptotic `Computational.Witness` into `randSFEExecCutTarget`. -/
theorem randSFEOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR}
    (hA : (randSFEOfDolevStrongBitOTExecCutThresholdSource n t ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (randSFEOfDolevStrongBitOTExecCutThresholdSource n t ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
      (compSim (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) A) := by
  have w := randSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    (t := t) C hwIn hwRand hC hA
  refine ⟨w.eligible, fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C
    (computable_wOut_of_code n hC).polynomiallyBounded w.eligible.1 Cset hZ.2.1⟩,
    fun Cset Z hZ draw hdraw => ?_⟩
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n)
      (randSFEOfDolevStrongBitOTRealNetPort n) ctl hA.2.requestCostBounded Cset Z hZ.2.1) hdraw
  exact negligible_of_le (negligible_randSFEOfDolevStrongBitOTErr C
      (polynomiallyBounded_randSFECap C hwIn hwRand hC) hq) fun κ =>
    w.bound κ (q κ) Cset Z draw ⟨hZ.2.2, .inr (hcalls κ)⟩

/-- Synchronous commitment-free threshold step of `#1212` and `#10521` (steady adversaries `#5293`,
`HasPolyRequestCost` environments with no call-bound clause; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): asymptotic `Computational.EmulatesOn`
into `randSFEExecCutTarget`. -/
theorem randSFEOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (randSFEOfDolevStrongBitOTExecCutThresholdSource n t ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := fun _ hA =>
  ⟨_, randSFEOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
    (t := t) C hwIn hwRand hC hA⟩

/-- Real-side `Computational.ExecCap` of `randSFEProtocolOfDolevStrongBitOT` for every `t` and
every corruption set (no steadiness, threshold, or `Environment.IsPPT` premise; `#10521`). -/
theorem execCap_randSFEProtocolOfDolevStrongBitOT_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR}
    (hA : A.IsPPT (randSFEOfDolevStrongBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfDolevStrongBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (randSFEOfDolevStrongBitOTNetPort n) ctl
      (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocolOfDolevStrongBitOT_isPPT (t := t) C hwIn hwRand hC) hA hcostA Cset Z hZ

/-- Untruncated real output law in `(1^κ, z)` for every `t` and every corruption set (neither
steadiness nor the corruption threshold is needed; `#10521`). -/
theorem isPPT_real_exec_randSFEOfDolevStrongBitOT_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR}
    (hA : A.IsPPT (randSFEOfDolevStrongBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfDolevStrongBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z =>
      exec (randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocolOfDolevStrongBitOT_isPPT (t := t) C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

/-- Untruncated ideal output law in `(1^κ, z)` for every `t` and every corruption set (absorbing
`A` into `Z`; neither steadiness nor the corruption threshold is needed; `#10521`). -/
theorem isPPT_ideal_exec_randSFEOfDolevStrongBitOT_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ n) (RandSFEOfDolevStrongBitOTNetR n) AdvQ AdvR}
    (hA : A.IsPPT (randSFEOfDolevStrongBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfDolevStrongBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_randSFECompose_of_cost C hwIn hwRand hC
    (randSFESimOfDolevStrongBitOT_isPPT (t := t) C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

end UniformBitOT

end OfDolevStrongBitOT

end Cslib.Crypto.Protocols.UC
