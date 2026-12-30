/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfBCBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Compose
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized Circuit-Family SFE from EUF-CMA Signatures and Bit OT

Library-original synchronous-barrier intermediate step in the static-corruption, uniform strict-PPT
word-port UC model (background context: `#1212`, `#5285`, and `#10521`; no external source endpoint
is claimed). Neither unrestricted `Computational.Realizes`, nor `Computational.BoundedEmulation`,
nor `Computational.ConcreteEmulates`, nor an OT-only or PKI-free realization, nor equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

This module composes the coin-sharing hybrid `randSFEHybrid` with
`maliciousGMWCircuitFamilyProtocolOfEUFCMA` for the deterministic augmented circuit family
`xorRandCircuit`, emulating uniform randomized Boolean circuit-family SFE with abort
(`fsfeRandCircuitFamily`) without ideal broadcast (`fMultiBCWord`), a shared broadcast transcript,
ideal signatures (`DolevStrong.fMultiSyncSigWord`), or ideal commitments. The straight-line
simulator `randSFESimOfEUFCMA` is fixed before the control port, adversary, corruption set,
environment, and auxiliary-input sampler: it layers `randSFEHonestSim` over
`maliciousGMWCircuitFamilySimOfEUFCMA` when at least one party is honest, and runs the real protocol
locally via `fullCorruptionSim` when `Cset = Finset.univ`.

## External calls, exactness, and `Profile.execCut`

* **Concrete two-forger bounds and zero coin-sharing call overhead.** Each activation of
  `randSFEHybrid` makes at most one external subroutine query (private uniform coin sampling is
  uncharged by `ProbOracleComp.IsQueryBounded`), so absorbing `randSFEHybrid` preserves an
  external-call bound `q` verbatim. Combining with
  `advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma` yields the sum of
  `authGMWEufCmaErr` (two explicit `multiSyncSigForger` success probabilities, each scaled by
  `n - Cset.card`) and the reused ideal-broadcast statistical error
  `randSFEOfBCBitOTErr n wIn wRand wOut C κ (2 * q)`, where the factor `2` accounts for the
  broadcast simulator's overhead of at most two external calls per activation. No redundant error
  alias is introduced.
* **Exact full-corruption simulation.** Because `randSFESimOfEUFCMA` wraps the honest-party
  simulator in `fullCorruptionSim`, simulation at `Cset = Finset.univ` is exact (`ProbComp.eval`
  equality, advantage `0`) for every `n : ℕ` (including `n = 0` and `n ≥ 2`), every `t`, every
  `WordSignatureScheme` (without `WordSignatureScheme.EUFCMA`), and every arbitrary circuit family,
  adversary, and environment. Exactness at `Cset = ∅` is not proved here.
* **Execution-capped emulation and output laws.** Absorbing `randSFEHybrid` preserves both
  `Environment.IsPPT` (via `randSFEHybrid_isPPT` and reachable reply caps from
  `HasPolyRequestCost`) and `HasPolyRequestCost` (via `randSFEHybrid_isCostBounded` and
  `hasPolyRequestCost_link_routeCorrupt`), lifting
  `maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma` into
  `randSFEExecCutTarget` (built via `Computational.Profile.execCut`). Real-side
  `Computational.ExecCap` and both untruncated closed `IsPPT encBool` output laws hold without
  `WordSignatureScheme.EUFCMA`, without `SteadyAdversaryAdmissible`, and for every `Cset`.

## Model boundary

* **Remaining local hybrids and inline channels.** The only ideal subroutines are two separate local
  (non-global, simulator-emulated) instances of `fMultiSyncNet` (opaque-packet synchronous network
  with per-session round-`0` first-write-wins, rogue-key-capable key registration; independent
  honest key tables for the authenticated-GMW and commitment broadcast layers, no joint-state
  merging, and constant 1-bit payload caps `multiBCBitMsgCap` and `multiHComBCMsgCap`) and local
  bidirectional `fot Bool` (nested dynamic-SID sessions per unordered pair, no OT reversal, with
  inline authenticated point-to-point channels in the bit-OT subprotocols). No `fMultiBCWord`,
  shared broadcast transcript, `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, `fHComMulWord`,
  `fHComAndWord`, `fHCom2Word`, or `fMulOTWord` remains.
* **Retained synchronous barriers.** Monolithic synchronous `AuthGMWNetQ.finalizeWire` (branching on
  `i ∈ Cset` with implicit input-owner relay), `Finset.Nonempty`-gated `AuthGMWNetQ.abort`, and
  slot-`1` `MultiHComNetQ.abort` remain, as recorded by the `_of_syncBarrier` suffix.
* **Hardness assumption.** `WordSignatureScheme` bundles strict-PPT key generation and signing,
  deterministic polynomial-time verification, and perfect completeness on arbitrary `List Bool`
  messages. `WordSignatureScheme.EUFCMA` (standard unrestricted-message EUF-CMA against uniform
  strict oracle-PPT forgers) is assumed only by the witness and emulation theorems.
* **Fixed `(n, t)` and corruption threshold.** `n` and `t` are fixed constants, not functions of
  `κ`; implicit polynomial degrees and constants may grow with `n` and `t`. Pointwise bounds and
  full-corruption exactness hold for all `n : ℕ` (including `n = 0`) and arbitrary (possibly
  non-uniform) circuit families; ports, profiles, strict-PPT certificates, execution caps, output
  laws, and emulation require `[NeZero n]` (with no separate computability premise on `wOut`).
  Pointwise bounds and emulation require static corruption `Cset.card ≤ t ∨ Cset = Finset.univ` (at
  `t = n - 1`, `DolevStrong.card_le_pred_or_eq_univ` covers every subset).
* **Adversaries, environments, and UC model (`#5293`, `#10521`).** Single-session, pull-based,
  adversary-scheduled word-port UC model. `randSFEOfEUFCMAThresholdSource` restricts adversaries to
  strict-PPT `SteadyAdversaryAdmissible` (`dummyAdversary` is eligible via
  `maliciousGMWCircuitFamilySteadySource_eligible_dummy`) and environments to strict-PPT
  `HasPolyRequestCost` (total request cost bounded over all reply sequences, excluding
  reply-feedback environments; inline examples check profile non-vacuity and the `#10521`
  echo-doubling separation by reusing `dynDoublingAdv`, `dynFeedbackEnv`, and
  `not_adversaryCap_dynFeedbackEnv`). `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice.
* **Computability.** `randSFEProtocolOfEUFCMA` and `randSFESimOfEUFCMA` are computable; the word
  ports and `randSFEOfEUFCMAThresholdSource` are `noncomputable`.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `RandSFEOfEUFCMANetQ`, `RandSFEOfEUFCMANetR`, `randSFEOfEUFCMANetPort`,
  `randSFEOfEUFCMARealNetPort`: raw and statically routed network types and word ports.
* `randSFEProtocolOfEUFCMA`, `randSFESimOfEUFCMA`: computable coin-sharing protocol and
  straight-line simulator over `maliciousGMWCircuitFamilyProtocolOfEUFCMA`.
* `randSFEOfEUFCMAThresholdSource`: execution-cut threshold source profile combining
  `SteadyAdversaryAdmissible`, `HasPolyRequestCost`, and `Cset.card ≤ t ∨ Cset = Finset.univ`.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `advantage_randSFEOfEUFCMA_compSim_le_eufCma_add`,
  `advantage_randSFEOfEUFCMA_compSim_le_eufCma`, `eval_exec_randSFEOfEUFCMA_eq_of_univ`: concrete
  pointwise two-forger EUF-CMA bounds (without `S.EUFCMA`) and exact full-corruption simulation.
* `randSFEProtocolOfEUFCMA_isPPT`, `randSFESimOfEUFCMA_isPPT`: uniform strict-PPT certificates for
  fixed `n ≥ 1` and `t` (without `S.EUFCMA`).
* `randSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma`,
  `randSFEOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma`: explicit-simulator witness and
  `Computational.EmulatesOn` into `randSFEExecCutTarget` under `S.EUFCMA`.
* `execCap_randSFEProtocolOfEUFCMA_of_cost`, `isPPT_real_exec_randSFEOfEUFCMA_of_cost`,
  `isPPT_ideal_exec_randSFEOfEUFCMA_of_cost`: real-side `Computational.ExecCap` and untruncated
  closed strict-PPT output laws (without `S.EUFCMA`, steadiness, or threshold).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1–6.3: UC
  emulation and composition context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663): authenticated broadcast background.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin-share
  reduction background.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA security background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Ports, protocol, simulator, and threshold source profile -/

/-- Raw network queries of `randSFEProtocolOfEUFCMA`. -/
abbrev RandSFEOfEUFCMANetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealQ n)

/-- Raw network replies of `randSFEProtocolOfEUFCMA`. -/
abbrev RandSFEOfEUFCMANetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n)

/-- Word port of the raw network of `randSFEProtocolOfEUFCMA` (`n ≥ 1`). -/
noncomputable abbrev randSFEOfEUFCMANetPort (n : ℕ) [NeZero n] :
    WordPort (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n)

/-- Statically routed network word port of `randSFEProtocolOfEUFCMA` (`n ≥ 1`). -/
noncomputable abbrev randSFEOfEUFCMARealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfEUFCMANetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfEUFCMANetR n)) :=
  WordPort.sum (sfeFamilyPartyPort n) (randSFEOfEUFCMANetPort n)

/-- Library construction (no cited definition; background context `#1212`): computable coin-sharing
protocol composing `randSFEHybrid` with `maliciousGMWCircuitFamilyProtocolOfEUFCMA` for
`xorRandCircuit`. Its only ideal subroutines are two separate local `fMultiSyncNet` instances
(per-session round-`0` rogue-key-capable key registration, independent honest keys) and local
bidirectional `fot Bool`; no `fMultiBCWord`, shared broadcast transcript,
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or
`fMulOTWord` remains. Retains the synchronous barriers `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort`. -/
@[expose] def randSFEProtocolOfEUFCMA (S : WordSignatureScheme) (n t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) :=
  compose (randSFEHybrid n wRand)
    (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C))

/-- Library construction (no cited definition; background context `#1212`): computable straight-line
simulator of `randSFEProtocolOfEUFCMA` against `fsfeRandCircuitFamily`, fixed before the control
port, adversary, corruption set, environment, and auxiliary-input sampler. Layers
`randSFEHonestSim` over `maliciousGMWCircuitFamilySimOfEUFCMA` when some party is honest, and runs
`randSFEProtocolOfEUFCMA` locally via `fullCorruptionSim` under full corruption. -/
@[expose] def randSFESimOfEUFCMA (S : WordSignatureScheme) (n t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n)
      (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfEUFCMANetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfEUFCMANetR n)) :=
  fullCorruptionSim (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C)
    (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C))))

/-- Execution-cut threshold source profile of `randSFEProtocolOfEUFCMA`:
`SteadyAdversaryAdmissible` adversaries (`#5293`), `HasPolyRequestCost` environments over all reply
sequences (`#10521`), and static corruption sets with `Cset.card ≤ t ∨ Cset = Finset.univ`. -/
@[expose] noncomputable def randSFEOfEUFCMAThresholdSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) AdvQ AdvR :=
  (maliciousGMWCircuitFamilySteadyExecCutSource n
    (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) ctl).andTester
    fun _ Cset _ => Cset.card ≤ t ∨ Cset = Finset.univ

/-! ### Concrete EUF-CMA bounds and exact full-corruption simulation -/

section Concrete

/-- Exact simulation of `randSFEProtocolOfEUFCMA` under full corruption (`Finset.univ`) for every
`WordSignatureScheme` (without `S.EUFCMA`), every `n : ℕ` (including `n = 0` and `n ≥ 2`), every
`t`, and arbitrary circuit family, adversary, and environment, because `randSFESimOfEUFCMA` runs the
real protocol locally via `fullCorruptionSim`. -/
theorem eval_exec_randSFEOfEUFCMA_eq_of_univ (S : WordSignatureScheme) (n t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) AdvQ AdvR)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A Finset.univ Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) Finset.univ Z κ z).eval :=
  eval_exec_randSFECompose_eq C _ _ A Finset.univ Z κ z fun h => absurd rfl h

variable (S : WordSignatureScheme) {n : ℕ} (t : ℕ) {Cset : Finset (Fin n)}
  (hCset : Cset.card ≤ t ∨ Cset = Finset.univ) {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  {AdvQ AdvR : Type}
  (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) AdvQ AdvR)
  (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
  (κ : ℕ) (z : List Bool)
include hCset

/-- Synchronous-barrier intermediate step (pointwise, no `S.EUFCMA` or query bound; retains
`AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and `MultiHComNetQ.abort` over two local
`fMultiSyncNet` instances and local bidirectional `fot Bool`): for every `n : ℕ` (including
`n = 0`), `t`, arbitrary circuit family, unbounded adversary and environment, and static corruption
set with `Cset.card ≤ t ∨ Cset = Finset.univ`, the advantage against `fsfeRandCircuitFamily` is at
most `authGMWEufCmaErr` (two explicit `multiSyncSigForger` success probabilities, each scaled by
`n - Cset.card`) plus the remaining ideal-broadcast and bit-OT gap on `xorRandCircuit`. -/
theorem advantage_randSFEOfEUFCMA_compSim_le_eufCma_add :
    let wAug : ℕ → ℕ := fun κ => wIn κ + wRand κ
    let C' := xorRandCircuit n wIn wRand wOut C
    let E := absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z)
    let B := maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wAug wOut C'
    advantage (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) Cset Z κ z ≤
      authGMWEufCmaErr S t (gmwCircuitFamilyCap n wAug wOut C') Cset
          (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wAug wOut C') E) κ z +
        advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wAug wOut C')
          (fsfeCircuitFamily n wAug wOut C').toProtocol B
          (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wAug wOut C') B) Cset E κ z :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ => by
    have h := advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add S t hCset
      (xorRandCircuit n wIn wRand wOut C) (dummyAdversary n _ _)
      (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z)) κ z
    rw [advantage_compSim_dummy, absorbAdversary_dummy] at h
    refine h.trans_eq (congrArg _ ?_)
    rw [advantage_compSim, absorbAdversary_compSim, absorbAdversary_dummy, ← advantage_compSim]

/-- Synchronous-barrier intermediate step (pointwise, no `S.EUFCMA`; retains
`AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and `MultiHComNetQ.abort` over two local
`fMultiSyncNet` instances and local bidirectional `fot Bool`): when `absorbAdversary Cset A Z κ z`
makes at most `q` external calls (`ProbOracleComp.IsQueryBounded`, private coins uncharged), the
advantage against `fsfeRandCircuitFamily` is at most `authGMWEufCmaErr` plus
`randSFEOfBCBitOTErr n wIn wRand wOut C κ (2 * q)`. Absorbing `randSFEHybrid` adds zero external
calls, while `maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA` contributes at most a factor of `2`. -/
theorem advantage_randSFEOfEUFCMA_compSim_le_eufCma {q : ℕ}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    let wAug : ℕ → ℕ := fun κ => wIn κ + wRand κ
    let C' := xorRandCircuit n wIn wRand wOut C
    advantage (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) Cset Z κ z ≤
      authGMWEufCmaErr S t (gmwCircuitFamilyCap n wAug wOut C') Cset
          (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wAug wOut C')
            (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z))) κ z +
        randSFEOfBCBitOTErr n wIn wRand wOut C κ (2 * q) :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ => by
    have hq' := isExtQueryBounded_absorbHybrid_randSFEHybrid n wRand Cset hq
    have h := advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma S t hCset
      (xorRandCircuit n wIn wRand wOut C) (dummyAdversary n _ _)
      (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z)) κ z
      (by rwa [absorbAdversary_dummy])
    simpa only [advantage_compSim_dummy, absorbAdversary_dummy, randSFEOfBCBitOTErr] using h

end Concrete

/-! ### Uniform strict-PPT certificates, emulation, and execution caps -/

private theorem absorb_randSFEHybrid {n : ℕ} [NeZero n] {wRand : ℕ → ℕ}
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    {Cset : Finset (Fin n)} {Z}
    (hZ : Environment.IsPPT Z (sfeFamilyPartyPort n) (randSFEOfEUFCMARealNetPort n))
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort n) (randSFEOfEUFCMARealNetPort n) Z) :
    (absorbHybrid Cset (randSFEHybrid n wRand) Z).IsPPT (sfeFamilyPartyPort n)
        (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) ∧
      HasPolyRequestCost (sfeFamilyPartyPort n) (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n)
        (absorbHybrid Cset (randSFEHybrid n wRand) Z) := by
  let party := WordPort.computable_partyIndex (n := n) sfeFamilyInputPort
  let nq := maliciousGMWCircuitFamilyOfEUFCMARealNetPort n
  have hρ : (randSFEHybrid n wRand).IsPPT (sfeFamilyPartyPort n)
      (WordPort.ofDecoder Decoder.unit Decoder.unit) (sfeFamilyPartyPort n) :=
    randSFEHybrid_isPPT n hwRand
  obtain ⟨cap, hcap, hreach⟩ :=
    ((hρ.hybridWrap (nq := nq)).routeCorrupt party).replyCapOn_of_cost Cset Z hcost
  refine ⟨hZ.absorbHybrid_of_reachable party hρ Cset cap hcap hreach,
    hasPolyRequestCost_link_routeCorrupt Cset
      (M := fun κ => hybridWrap (randSFEHybrid n wRand κ Cset))
      (budget := fun p w => w.length + wRand p.secParam + 1) ?_ (fun κ q s => ?_) hcost⟩
  · have h := hwRand.comp (encPPTParam_secParam_polyTime n (.fst (encPPTParam n) encBits))
    exact ComputableInPolyTime.polyBounded (by realize_ppt)
  · rcases q with ix | ⟨⟩ | sq
    · exact (congrArg (OracleComp.IsCostBounded _ · _) (hybridWrap_handle_inl _ ix s)).mpr
        (isCostBounded_liftParty nq (randSFEHybrid_isCostBounded n wRand κ Cset (.inl ix) s))
    · exact (congrArg (OracleComp.IsCostBounded _ · _) (hybridWrap_handle_inr_inl _ () s)).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _))
    · exact (congrArg (OracleComp.IsCostBounded _ · _) (hybridWrap_handle_inr_inr _ sq s)).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query _).mono
            (Nat.le_add_right_of_le (Nat.le_add_right _ _))))

section Uniform

variable (S : WordSignatureScheme) (n t : ℕ) [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) AdvQ AdvR}
include hwIn hwRand hC

/-- `randSFEProtocolOfEUFCMA` is uniform strict PPT for every `WordSignatureScheme` (without
`S.EUFCMA`) and fixed `n ≥ 1` and `t`. -/
theorem randSFEProtocolOfEUFCMA_isPPT :
    (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C).IsPPT (sfeFamilyPartyPort n)
      (randSFEOfEUFCMANetPort n) :=
  randSFEHybrid_isPPT_compose n hwRand
    (maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT S n t _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- `randSFESimOfEUFCMA` is uniform strict PPT for every `WordSignatureScheme` (without `S.EUFCMA`
or a corruption-threshold premise) and fixed `n ≥ 1` and `t`. -/
theorem randSFESimOfEUFCMA_isPPT :
    (randSFESimOfEUFCMA S n t wIn wRand wOut C).IsPPT (sfeFamilyIdealNetPort n)
      (randSFEOfEUFCMARealNetPort n) :=
  isPPT_randSFEComposeSim hwIn hwRand
    (maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT S n t _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))
    (maliciousGMWCircuitFamilySimOfEUFCMA_isPPT S n t _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

variable (ctl) {S} (eufCma : S.EUFCMA)
include eufCma

/-- Synchronous-barrier intermediate step (background context: `#1212`, `#5285`, `#10521`; falls
short of `Computational.Realizes`, `Computational.BoundedEmulation`,
`Computational.ConcreteEmulates`, a PKI-free/OT-only protocol, and ITM UC [Canetti2020]): under
`S.EUFCMA`, explicit-simulator `Computational.Witness` for `randSFEProtocolOfEUFCMA` emulating
`fsfeRandCircuitFamily` into `randSFEExecCutTarget` (built via `Computational.Profile.execCut`),
with `randSFESimOfEUFCMA` fixed before `A`, `Cset`, `Z`, and the auxiliary-input sampler. Retains
`AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` over two
separate local `fMultiSyncNet` instances (per-session round-`0` rogue-key-capable key registration,
independent honest keys) and local bidirectional `fot Bool`, for fixed `n ≥ 1` and `t`,
`SteadyAdversaryAdmissible` adversaries (`#5293`), `HasPolyRequestCost` environments (`#10521`), and
static corruption `Cset.card ≤ t ∨ Cset = Finset.univ`. -/
theorem randSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma
    (hA : (randSFEOfEUFCMAThresholdSource n t ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (randSFEOfEUFCMAThresholdSource n t ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
      (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) := by
  rcases hA with ⟨hAppt, hAsteady⟩
  have hS := hAsteady.isPPT_compSim (randSFESimOfEUFCMA_isPPT S n t C hwIn hwRand hC)
  refine ⟨⟨hS, trivial⟩, fun Cset _ ⟨hZppt, hZcost, _⟩ =>
    ⟨hZppt, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded hS Cset hZcost⟩,
    fun Cset Z ⟨hZppt, hZcost, hCset⟩ => ?_⟩
  by_cases huniv : Cset = Finset.univ
  · subst huniv
    exact Computational.Close.of_eval_eq
      (eval_exec_randSFEOfEUFCMA_eq_of_univ S n t wIn wRand wOut C A Z)
  · have hZ₁ := hZppt.absorbAdversary_of_reachable hAppt Cset
      ((hAppt.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost Cset Z hZcost)
    have hcost₁ := hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n)
      (randSFEOfEUFCMARealNetPort n) ctl hAsteady.requestCostBounded Cset Z hZcost
    obtain ⟨hE, hEcost⟩ := absorb_randSFEHybrid hwRand hZ₁ hcost₁
    have hgmw := (maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma
      n (xorRandCircuit n wIn wRand wOut C) (hwIn.unary_add' hwRand)
      (computableInPolyTime_xorRandCircuit n hwIn hwRand hC)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) eufCma
      (maliciousGMWCircuitFamilySteadySource_eligible_dummy n
        (authGMWOfEUFCMARealNetPort n))).close Cset _ ⟨hE, hEcost, hCset⟩
    refine (Computational.Close.of_eval_eq fun κ z => ?_).trans
      (hgmw.trans (Computational.Close.of_eval_eq fun κ z => ?_))
    · rw [exec_eq_exec_dummy]
      exact congrArg ProbComp.eval (exec_compose_dummy _ _ Cset _ κ z)
    · rw [exec_compSim, absorbAdversary_dummy]
      symm
      rw [exec_compSim, randSFESimOfEUFCMA, exec_fullCorruptionSim_of_ne _ _ _ huniv,
        exec_compSim, ← eval_exec_randSFEHonestSim_eq n wIn wRand wOut C huniv,
        randSFEProtocol, ← exec_eq_exec_dummy, eval_exec_compose_hybridSim]

/-- Synchronous-barrier intermediate step (same model boundary as
`randSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma`; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, `Computational.ConcreteEmulates`, nor ITM UC [Canetti2020]):
under `S.EUFCMA`, uniform strict-PPT `Computational.EmulatesOn` of `fsfeRandCircuitFamily` by
`randSFEProtocolOfEUFCMA` into `randSFEExecCutTarget`. -/
theorem randSFEOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (randSFEOfEUFCMAThresholdSource n t ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := fun _ hA =>
  ⟨_, randSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma n t C hwIn hwRand hC ctl eufCma hA⟩

omit eufCma
variable {ctl} (S) (hA : A.IsPPT (randSFEOfEUFCMARealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (randSFEOfEUFCMARealNetPort n) ctl A)
  (Cset : Finset (Fin n))
  {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
include hA hcostA

/-- Real-side `Computational.ExecCap` of `randSFEProtocolOfEUFCMA` for every `WordSignatureScheme`,
fixed `n ≥ 1` and `t`, and every static corruption set, without `S.EUFCMA`,
`SteadyAdversaryAdmissible`, a corruption threshold, or `Environment.IsPPT` (`#10521`). -/
theorem execCap_randSFEProtocolOfEUFCMA_of_cost
    (hZcost : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (randSFEOfEUFCMANetPort n) ctl
      (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A Cset Z :=
  execCap_sfeFamily_of_cost n (randSFEProtocolOfEUFCMA_isPPT S n t C hwIn hwRand hC)
    hA hcostA Cset hZcost

variable (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
  (hZcost : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
include hZ hZcost

/-- Uniform strict-PPT output law of the untruncated real execution in `(1^κ, z)` for every
`WordSignatureScheme`, fixed `n ≥ 1` and `t`, and every static corruption set, without `S.EUFCMA`,
`SteadyAdversaryAdmissible`, or a corruption threshold (`#10521`). -/
theorem isPPT_real_exec_randSFEOfEUFCMA_of_cost :
    IsPPT encBool (fun κ z =>
      exec (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_real_exec_sfeFamily_of_cost n (randSFEProtocolOfEUFCMA_isPPT S n t C hwIn hwRand hC)
    hA hcostA Cset hZ hZcost

/-- Uniform strict-PPT output law of the untruncated ideal execution in `(1^κ, z)` (absorbing `A`
into `Z`) for every `WordSignatureScheme`, fixed `n ≥ 1` and `t`, and every static corruption set,
without `S.EUFCMA`, `SteadyAdversaryAdmissible`, or a corruption threshold (`#10521`). -/
theorem isPPT_ideal_exec_randSFEOfEUFCMA_of_cost :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_randSFECompose_of_cost C hwIn hwRand hC
    (randSFESimOfEUFCMA_isPPT S n t C hwIn hwRand hC) hA hcostA Cset hZ hZcost

end Uniform

/-! ### Checked witnesses -/

/-- Closed profile non-vacuity and threshold boundary at `n = 3`: `dummyAdversary` is eligible, and
the environment that polls party `0` and compares `Option.isSome` against `z.isEmpty` is admitted at
`t = 1` precisely outside the three two-party corruption sets, and at `t = 2` for every subset. -/
private example :
    let pf := sfeFamilyPartyPort 3
    let ctl := randSFEOfEUFCMARealNetPort 3
    let Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _ :=
      fun _ z => (fun r => r.isSome != z.isEmpty) <$> queryParty 0 .query
    (randSFEOfEUFCMAThresholdSource 3 1 ctl).Eligible ctl (dummyAdversary 3 _ _) ∧
      (∀ Cset : Finset (Fin 3),
        (randSFEOfEUFCMAThresholdSource 3 1 ctl).Tests pf ctl (dummyAdversary 3 _ _) Cset Z ↔
          Cset ≠ {0, 1} ∧ Cset ≠ {0, 2} ∧ Cset ≠ {1, 2}) ∧
      ∀ Cset : Finset (Fin 3),
        (randSFEOfEUFCMAThresholdSource 3 2 ctl).Tests pf ctl (dummyAdversary 3 _ _) Cset Z := by
  intro pf ctl Z
  have hdec : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      (pf.replyDecoder.decode p.2).isSome != p.1.aux.isEmpty)
      (encProd encEnvParam encBits) encBool := by
    have := pf.replyDecoder.computableInPolyTime
    realize_ppt
  have hZppt : Z.IsPPT pf ctl :=
    ((IsOraclePPTOn.query_take (Sum.inl () : Unit ⊕ Unit) (.const (pf.query (0, .query)))
        (show ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary by fun_prop)).map_with
      (f := fun e u => (pf.replyDecoder.decode u).isSome != e.aux.isEmpty) hdec).of_eq fun e => by
      dsimp only [Z, queryParty]
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery, Functor.map_map, Functor.map_map]
      rfl
  have hZcost : HasPolyRequestCost pf ctl Z :=
    ⟨fun _ => (pf.query (0, .query)).length + 1, .const _, fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩
  refine ⟨maliciousGMWCircuitFamilySteadySource_eligible_dummy 3 _,
    fun Cset => (and_iff_right hZppt).trans ((and_iff_right hZcost).trans (by
      change Cset.card ≤ 1 ∨ Cset = Finset.univ ↔ _
      revert Cset
      decide)),
    fun Cset => ⟨hZppt, hZcost, DolevStrong.card_le_pred_or_eq_univ Cset⟩⟩

/-- Closed `#10521` echo-doubling separation (reusing `dynEchoBitsPort`, `dynDoublingAdv`,
`dynFeedbackEnv`, and `not_adversaryCap_dynFeedbackEnv`): `Computational.Profile.all` admits
`(A, Z)` and `randSFEOfEUFCMAThresholdSource 3 1` admits `A`, yet both the source and
`randSFEExecCutTarget` (under `compSim (randSFESimOfEUFCMA …) A`) reject `Z` for every `Cset`, and
`{0, 1}` is rejected for every environment. -/
private example :
    let net := randSFEOfEUFCMARealNetPort 3
    let src := randSFEOfEUFCMAThresholdSource 3 1 dynEchoBitsPort
    let A := dynDoublingAdv 3
      (RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfEUFCMANetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfEUFCMANetR 3))
    let Z := dynFeedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Computational.Profile.all net).Eligible dynEchoBitsPort A ∧
      src.Eligible dynEchoBitsPort A ∧
      (∀ Cset, (Computational.Profile.all net).Tests (sfeFamilyPartyPort 3) dynEchoBitsPort
        A Cset Z) ∧
      (∀ Cset, ¬ src.Tests (sfeFamilyPartyPort 3) dynEchoBitsPort A Cset Z) ∧
      (∀ (S : WordSignatureScheme) (wIn wRand wOut : ℕ → ℕ)
        (C : (κ : ℕ) → Circuit Boolean.signature (3 * wIn κ + wRand κ) (3 * wOut κ)) Cset,
        ¬ (randSFEExecCutTarget 3 wIn wRand wOut C dynEchoBitsPort).Tests
          (sfeFamilyPartyPort 3) dynEchoBitsPort
          (compSim (randSFESimOfEUFCMA S 3 1 wIn wRand wOut C) A) Cset Z) ∧
      ∀ Z', ¬ src.tester A {0, 1} Z' := by
  have hA := dynDoublingAdv_isPPT 3 (randSFEOfEUFCMARealNetPort 3)
  have hst := dynDoublingAdv_steady 3 (randSFEOfEUFCMARealNetPort 3)
  refine ⟨⟨hA, trivial⟩, ⟨hA, hst⟩, fun _ => ⟨dynFeedbackEnv_isPPT _, trivial⟩,
    fun Cset ⟨_, hcost, _⟩ => not_adversaryCap_dynFeedbackEnv (sfeFamilyPartyPort 3) _ Cset
      (fun _ _ _ => ⟨_, rfl⟩)
      ((hA.liftAdversary (party := sfeFamilyPartyPort 3)).replyCapOn_of_cost Cset _ hcost),
    fun S wIn wRand wOut C Cset ⟨_, hcap, _⟩ =>
      not_adversaryCap_dynFeedbackEnv (sfeFamilyPartyPort 3) _
        (T := compSim (randSFESimOfEUFCMA S 3 1 wIn wRand wOut C) (dynDoublingAdv 3 _ _))
        Cset (fun _ _ ⟨⟨⟩, sD⟩ => ⟨(PUnit.unit, sD), rfl⟩) hcap,
    fun _ ⟨_, hC⟩ => absurd hC (by
      change ¬(({0, 1} : Finset (Fin 3)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 3)) = Finset.univ)
      decide)⟩

/-- Closed assumption-free witness on a three-party shared-coin circuit with an insecure
always-accepting `WordSignatureScheme` (no `EUFCMA` assumed): real `ExecCap` and both closed
`IsPPT encBool` output laws hold even above threshold at `{0, 1}`, and advantage vanishes at
`Finset.univ`. -/
private example :
    let S : WordSignatureScheme :=
      { keyGen := fun _ => pure ([], []), sign := fun _ _ => pure [], verify := fun _ _ _ => true
        keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
        sign_ppt := (ComputableInPolyTime.const []).isPPTOn
        verify_polyTime := .const true, verify_sign := fun _ _ _ _ _ _ _ => rfl }
    let one : ℕ → ℕ := fun _ => 1
    let C : (κ : ℕ) → Circuit Boolean.signature (3 * one κ + one κ) (3 * one κ) :=
      fun _ => Circuit.wiring Boolean.signature fun _ => (3 : Fin 4)
    let π := randSFEProtocolOfEUFCMA S 3 1 one one one C
    let D := compSim (randSFESimOfEUFCMA S 3 1 one one one C) (dummyAdversary 3 _ _)
    let ideal := (fsfeRandCircuitFamily 3 one one one C).toProtocol
    let ctl := randSFEOfEUFCMARealNetPort 3
    let Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _ :=
      fun _ _ => pure true
    Computational.ExecCap (sfeFamilyPartyPort 3) (randSFEOfEUFCMANetPort 3) ctl
        π (dummyAdversary 3 _ _) {0, 1} Z ∧
      IsPPT encBool (fun κ z => exec π (dummyAdversary 3 _ _) {0, 1} Z κ z) ∧
      IsPPT encBool (fun κ z => exec ideal D {0, 1} Z κ z) ∧
      ∀ Z' κ z, advantage π ideal (dummyAdversary 3 _ _) D Finset.univ Z' κ z = 0 := by
  have hA := Adversary.isPPT_dummyAdversary 3 (randSFEOfEUFCMARealNetPort 3)
  have hcA := (steadyAdversaryAdmissible_dummy 3 (randSFEOfEUFCMARealNetPort 3)).requestCostBounded
  have hZ : Environment.IsPPT (fun _ _ => pure true) (sfeFamilyPartyPort 3)
      (randSFEOfEUFCMARealNetPort 3) := (ComputableInPolyTime.const true).isOraclePPTOn
  have hcZ : HasPolyRequestCost (sfeFamilyPartyPort 3) (randSFEOfEUFCMARealNetPort 3)
      (fun _ _ => pure true) := ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  exact ⟨execCap_randSFEProtocolOfEUFCMA_of_cost _ 3 1 _ h1 h1 (.const _) hA hcA {0, 1} hcZ,
    isPPT_real_exec_randSFEOfEUFCMA_of_cost _ 3 1 _ h1 h1 (.const _) hA hcA {0, 1} hZ hcZ,
    isPPT_ideal_exec_randSFEOfEUFCMA_of_cost _ 3 1 _ h1 h1 (.const _) hA hcA {0, 1} hZ hcZ,
    fun _ _ _ => by rw [advantage, eval_exec_randSFEOfEUFCMA_eq_of_univ, Game.advantage_self]⟩

/-- Zero-party boundary (`n = 0`): every corruption set is `Finset.univ`, so simulation has exact
advantage `0` for every signature scheme, threshold, circuit family, adversary, and environment. -/
private example (S : WordSignatureScheme) (t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (0 * wIn κ + wRand κ) (0 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfEUFCMANetQ 0) (RandSFEOfEUFCMANetR 0) Q R)
    (Cset : Finset (Fin 0)) (Z : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfEUFCMA S 0 t wIn wRand wOut C)
      (fsfeRandCircuitFamily 0 wIn wRand wOut C).toProtocol A
      (compSim (randSFESimOfEUFCMA S 0 t wIn wRand wOut C) A) Cset Z κ z = 0 := by
  rw [Subsingleton.elim Cset Finset.univ, advantage, eval_exec_randSFEOfEUFCMA_eq_of_univ,
    Game.advantage_self]

/-- Conditional `n = 3, t = 1` emulation witness on the concrete three-party shared-coin circuit
(all width and circuit-code computability premises discharged; only `S.EUFCMA` is assumed). -/
private example (S : WordSignatureScheme) (eufCma : S.EUFCMA) :
    let one : ℕ → ℕ := fun _ => 1
    let C : (κ : ℕ) → Circuit Boolean.signature (3 * one κ + one κ) (3 * one κ) :=
      fun _ => Circuit.wiring Boolean.signature fun _ => (3 : Fin 4)
    let ctl := randSFEOfEUFCMARealNetPort 3
    Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl
      (randSFEOfEUFCMAThresholdSource 3 1 ctl)
      (randSFEExecCutTarget 3 one one one C ctl)
      (randSFEProtocolOfEUFCMA S 3 1 one one one C)
      (fsfeRandCircuitFamily 3 one one one C).toProtocol :=
  randSFEOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma 3 1 _
    (.const 1) (.const 1) (.const _) _ eufCma

end Cslib.Crypto.Protocols.UC

end
