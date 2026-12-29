/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBC
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfHCom2OT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Compose
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# Randomized Circuit-Family SFE over Multi-Party Malicious GMW Hybrids

Composes the coin-sharing protocol `randSFEHybrid` (which realizes `fsfeRandCircuitFamily` over
ideal `fsfeCircuitFamily` for `xorRandCircuit`) with three multi-party uniform circuit-family
malicious GMW protocols, reusing the shared composition lemmas
`advantage_randSFECompose_compSim_le`, `polynomiallyBounded_randSFECap`,
`isPPT_randSFEComposeSim`, `isPPT_ideal_exec_randSFECompose_of_cost`, and
`isBounded_randSFEHybrid`:

* `randSFEProtocolOfBC` over local explicit broadcast `fMultiBCWord`, `fMultiHComWord`, and
  pairwise `fHComMulWord` (`maliciousGMWCircuitFamilyProtocolOfBC`, eliminating implicit broadcast).
* `randSFEProtocolOfHCom2` over local pairwise `fHCom2Word` and `fHComMulWord`
  (`maliciousGMWCircuitFamilyProtocolOfHCom2`, eliminating `fMultiHComWord`).
* `randSFEProtocolOfHCom2OT` over local pairwise `fHCom2Word` and local bit OT `fot Bool`
  (`maliciousGMWCircuitFamilyProtocolOfHCom2OT`, eliminating `fMultiHComWord` and `fHComMulWord`).

## Model boundary

Every result is an intermediate step toward `#1212` (supporting `#5285` and `#10521`), neither
unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation`; `#1212`, `#5285`,
`#5293`, and `#10521` remain open. The `_of_syncBarrier` suffix marks stand-ins inherited from the
underlying multi-party malicious GMW protocols:

* Synchronous cross-party `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
  `AuthGMWNetQ.abort` barriers remain in all three constructions (plus synchronous
  `MultiHComNetQ.abort` in the pairwise-commitment hybrids), and all ideal subroutines remain local
  (non-global).
* `randSFEProtocolOfBC` replaces implicit broadcast (`AuthGMWWordState.HybridState.pub`) with
  slot-`0` `fMultiBCWord`. `randSFEProtocolOfHCom2` and `randSFEProtocolOfHCom2OT` retain implicit
  authenticated broadcast transcripts (`AuthGMWWordState.HybridState.pub` and
  `MultiHComHybridWordState.pub`), plus inline authenticated channels in the OT hybrid.
* The party count `n` is a fixed constant (`[NeZero n]` for total word ports and PPT/emulation
  theorems; pointwise bounds and `negligible_randSFEOfHCom2OTErr` hold for all `n : ℕ` and
  arbitrary circuit families), there is one session, corruption is static, and the model is this
  library's pull-based uniform strict-PPT word-port model. No equivalence with interactive Turing
  machine UC [Canetti2020] is claimed.
* Source profiles restrict general adversaries to `SteadyAdversaryAdmissible` (`#5293`); direct
  `dummyAdversary` witnesses need no steadiness premise, and real-side `Computational.ExecCap` plus
  both closed output laws need only `Adversary.IsPPT` and `AdversaryRequestCostBounded`.
* Uncapped targets carry no `Computational.ExecCap`, `Computational.RuntimeBudget` bounds only
  `(Z, draw)` with reply-cap floor `0` (`#10521`, `#11047`), `HasPolyRequestCost` bounds request
  cost over all reply sequences, and `Computational.Close` quantifies over uniform strict-PPT
  samplers. For `randSFEProtocolOfHCom2OT`, the `Computational.Profile.execCut` profile drops the
  explicit call bound via `exists_polynomiallyBounded_calls_of_requestCost` and
  `exists_isQueryBounded_env_advantage_le`.
* `randSFEProtocolOfBC`, `randSFESimOfBC`, `randSFEProtocolOfHCom2`, and `randSFESimOfHCom2` are
  computable; `randSFEProtocolOfHCom2OT`, `randSFESimOfHCom2OT`, word ports, `ℝ≥0` errors, and
  profiles are `noncomputable`, while every strict-PPT certificate gives explicit polynomial-time
  Turing machines and codecs.

## Main definitions

In namespace `Cslib.Crypto.Protocols.UC`:

* `RandSFEOfBCNetQ`, `RandSFEOfBCNetR`, `randSFEOfBCNetPort`, `randSFEOfBCRealNetPort`,
  `randSFEProtocolOfBC`, `randSFESimOfBC`, `randSFEOfBCSource`, `randSFEOfBCRuntimeSource`,
  `randSFEOfBCExecCutSource`: ports, computable protocol and simulator, and UC profiles over
  `fMultiBCWord`, `fMultiHComWord`, and `fHComMulWord`.
* `RandSFEOfHCom2NetQ`, `RandSFEOfHCom2NetR`, `randSFEOfHCom2NetPort`, `randSFEOfHCom2RealNetPort`,
  `randSFEProtocolOfHCom2`, `randSFESimOfHCom2`, `randSFEOfHCom2Source`,
  `randSFEOfHCom2RuntimeSource`, `randSFEOfHCom2ExecCutSource`: ports, computable protocol and
  simulator, and UC profiles over `fHCom2Word` and `fHComMulWord`.
* `RandSFEOfHCom2OTNetQ`, `RandSFEOfHCom2OTNetR`, `randSFEOfHCom2OTNetPort`,
  `randSFEOfHCom2OTRealNetPort`, `randSFEProtocolOfHCom2OT`, `randSFESimOfHCom2OT`,
  `randSFEOfHCom2OTErr`, `randSFEOfHCom2OTSource`, `randSFEOfHCom2OTCallSource`,
  `randSFEOfHCom2OTExecCutSource`: ports, protocol, simulator, call-indexed error, and UC profiles
  over `fHCom2Word` and `fot Bool`.

## Main results

In namespace `Cslib.Crypto.Protocols.UC`:

* `advantage_randSFEOfBC_compSim_le`, `advantage_randSFEOfBC_dummy_le`,
  `randSFEProtocolOfBC_isPPT`, `randSFESimOfBC_isPPT`,
  `randSFEOfBC_dummy_concreteWitness_of_syncBarrier`, `randSFEOfBC_concreteWitness_of_syncBarrier`,
  `randSFEOfBC_emulatesOn_of_syncBarrier`, `randSFEOfBC_execCut_dummy_witness_of_syncBarrier`,
  `randSFEOfBC_execCut_witness_of_syncBarrier`, `randSFEOfBC_emulatesOn_execCut_of_syncBarrier`,
  `execCap_randSFEProtocolOfBC_of_cost`, `isPPT_real_exec_randSFEOfBC_of_cost`,
  `isPPT_ideal_exec_randSFEOfBC_of_cost`: explicit-broadcast realization and output laws.
* `advantage_randSFEOfHCom2_compSim_le`, `advantage_randSFEOfHCom2_dummy_le`,
  `randSFEProtocolOfHCom2_isPPT`, `randSFESimOfHCom2_isPPT`,
  `randSFEOfHCom2_dummy_concreteWitness_of_syncBarrier`,
  `randSFEOfHCom2_concreteWitness_of_syncBarrier`, `randSFEOfHCom2_emulatesOn_of_syncBarrier`,
  `randSFEOfHCom2_execCut_dummy_witness_of_syncBarrier`,
  `randSFEOfHCom2_execCut_witness_of_syncBarrier`,
  `randSFEOfHCom2_emulatesOn_execCut_of_syncBarrier`, `execCap_randSFEProtocolOfHCom2_of_cost`,
  `isPPT_real_exec_randSFEOfHCom2_of_cost`, `isPPT_ideal_exec_randSFEOfHCom2_of_cost`:
  pairwise-commitment realization and output laws.
* `advantage_randSFEOfHCom2OT_compSim_le`, `advantage_randSFEOfHCom2OT_dummy_le`,
  `advantage_randSFEOfHCom2OT_compSim_le_of_exact`, `negligible_randSFEOfHCom2OTErr`,
  `randSFEProtocolOfHCom2OT_isPPT`, `randSFESimOfHCom2OT_isPPT`,
  `randSFEOfHCom2OT_concreteWitness_of_syncBarrier`, `randSFEOfHCom2OT_emulatesOn_of_syncBarrier`,
  `randSFEOfHCom2OT_execCut_dummy_witness_of_syncBarrier`,
  `randSFEOfHCom2OT_execCut_witness_of_syncBarrier`,
  `randSFEOfHCom2OT_emulatesOn_execCut_of_syncBarrier`,
  `execCap_randSFEProtocolOfHCom2OT_of_cost`, `isPPT_real_exec_randSFEOfHCom2OT_of_cost`,
  `isPPT_ideal_exec_randSFEOfHCom2OT_of_cost`: pairwise-commitment and bit-OT realization and
  output laws.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC emulation
  and composition context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  shares; Sections 7.5.2.3–7.5.4: multi-party Boolean-circuit evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Explicit broadcast over `(fMultiBCWord, fMultiHComWord, fHComMulWord)` -/

section OfBC

/-- Raw network queries of `randSFEProtocolOfBC`. -/
abbrev RandSFEOfBCNetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ n)

/-- Raw network replies of `randSFEProtocolOfBC`. -/
abbrev RandSFEOfBCNetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR n)

/-- Word port of the raw network of `randSFEProtocolOfBC`. -/
noncomputable abbrev randSFEOfBCNetPort (n : ℕ) [NeZero n] :
    WordPort (RandSFEOfBCNetQ n) (RandSFEOfBCNetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (maliciousGMWCircuitFamilyOfBCRealNetPort n)

/-- Word port of the network of `randSFEProtocolOfBC` behind the corruption router. -/
noncomputable abbrev randSFEOfBCRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCNetR n)) :=
  WordPort.sum (sfeFamilyPartyPort n) (randSFEOfBCNetPort n)

section DefsBC

variable (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))

/-- Computable coin-sharing protocol over explicit-broadcast malicious GMW (`fMultiBCWord`,
`fMultiHComWord`, pairwise `fHComMulWord`); inherits synchronous barriers (`#1212`). -/
@[expose] def randSFEProtocolOfBC :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCNetQ n) (RandSFEOfBCNetR n) :=
  compose (randSFEHybrid n wRand)
    (maliciousGMWCircuitFamilyProtocolOfBC n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C))

/-- Computable straight-line simulator for `randSFEProtocolOfBC` against `fsfeRandCircuitFamily`
(`#1212`). -/
@[expose] def randSFESimOfBC :
    Adversary n (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCNetR n))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  fullCorruptionSim (randSFEProtocolOfBC n wIn wRand wOut C)
    (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (maliciousGMWCircuitFamilySimOfBC n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C))))

/-- Asymptotic source profile of `randSFEProtocolOfBC` (`SteadyAdversaryAdmissible`, `#5293`). -/
@[expose] noncomputable def randSFEOfBCSource [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCNetQ n) (RandSFEOfBCNetR n) AdvQ AdvR where
  network := randSFEOfBCRealNetPort n
  adversary := SteadyAdversaryAdmissible (randSFEOfBCRealNetPort n) ctl
  tester _ _ _ := True

/-- `RuntimeBudget`-indexed form of `randSFEOfBCSource` with reply-cap floor `0` (`#10521`). -/
@[expose] noncomputable def randSFEOfBCRuntimeSource [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCNetQ n) (RandSFEOfBCNetR n) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
    (randSFEOfBCSource n ctl) (fun _ => 0)

/-- Execution-cut source profile of `randSFEProtocolOfBC` (`HasPolyRequestCost`, `#10521`). -/
@[expose] noncomputable def randSFEOfBCExecCutSource [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCNetQ n) (RandSFEOfBCNetR n) AdvQ AdvR :=
  { randSFEOfBCSource n ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z }

/-- Pointwise `Cset`-dependent advantage bound for `randSFEProtocolOfBC` under any adversary `A`
with `compSim (randSFESimOfBC …) A` (all `n : ℕ`, arbitrary circuit family; vanishes at `∅` and
`Finset.univ`; `#1212`). -/
theorem advantage_randSFEOfBC_compSim_le {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCNetQ n) (RandSFEOfBCNetR n) AdvQ AdvR) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfBC n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfBC n wIn wRand wOut C) A) Cset Z κ z ≤
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C) κ : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfBC_dummy_le n _ wOut _ Cset _ κ z

/-- Pointwise `Cset`-dependent advantage bound for `randSFEProtocolOfBC` with `dummyAdversary`
directly against `randSFESimOfBC` (all `n : ℕ`, arbitrary circuit family; vanishes at `∅` and
`Finset.univ`; `#1212`). -/
theorem advantage_randSFEOfBC_dummy_le (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCNetR n))) (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfBC n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (dummyAdversary n _ _) (randSFESimOfBC n wIn wRand wOut C) Cset Z κ z ≤
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C) κ : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  (advantage_compSim_dummy ..).symm.trans_le
    (advantage_randSFEOfBC_compSim_le n wIn wRand wOut C (dummyAdversary n _ _) Cset Z κ z)

end DefsBC

section EfficientBC

variable {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfBCNetQ n) (RandSFEOfBCNetR n) AdvQ AdvR}
include hwIn hwRand hC

/-- `randSFEProtocolOfBC` is uniform strict PPT. -/
theorem randSFEProtocolOfBC_isPPT :
    (randSFEProtocolOfBC n wIn wRand wOut C).IsPPT (sfeFamilyPartyPort n)
      (randSFEOfBCNetPort n) :=
  randSFEHybrid_isPPT_compose n hwRand (maliciousGMWCircuitFamilyProtocolOfBC_isPPT n _
    (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- `randSFESimOfBC` is uniform strict PPT. -/
theorem randSFESimOfBC_isPPT :
    (randSFESimOfBC n wIn wRand wOut C).IsPPT (sfeFamilyIdealNetPort n)
      (randSFEOfBCRealNetPort n) :=
  isPPT_randSFEComposeSim hwIn hwRand
    (maliciousGMWCircuitFamilyProtocolOfBC_isPPT n _ (hwIn.unary_add' hwRand)
      (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))
    (maliciousGMWCircuitFamilySimOfBC_isPPT n _ (hwIn.unary_add' hwRand)
      (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- Intermediate synchronous-barrier `#1212` step (explicit `fMultiBCWord`, `fMultiHComWord`,
pairwise `fHComMulWord`; uncapped `#10521`): `RuntimeBudget` dummy-adversary witness. -/
theorem randSFEOfBC_dummy_concreteWitness_of_syncBarrier :
    Computational.ConcreteWitness (randSFEOfBCRuntimeSource n (randSFEOfBCRealNetPort n))
      (maliciousGMWCircuitFamilyRuntimeTarget n (randSFEOfBCRealNetPort n))
      (randSFEProtocolOfBC n wIn wRand wOut C) (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (dummyAdversary n _ _) (randSFESimOfBC n wIn wRand wOut C) (fun _ b => b)
      (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ) :=
  ⟨⟨randSFESimOfBC_isPPT C hwIn hwRand hC, trivial⟩, fun _ _ _ _ _ ht => ht,
    fun κ _ Cset Z draw _ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      (advantage_randSFEOfBC_dummy_le n wIn wRand wOut C Cset Z κ z).trans
        (corruptErr_le_authGMWWordErr _ Cset κ)⟩

/-- Intermediate synchronous-barrier `#1212` step (`SteadyAdversaryAdmissible` `#5293`, uncapped
`#10521`): `RuntimeBudget` concrete witness for any eligible adversary `A`. -/
theorem randSFEOfBC_concreteWitness_of_syncBarrier
    (hA : (randSFEOfBCSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness (randSFEOfBCRuntimeSource n ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (randSFEProtocolOfBC n wIn wRand wOut C) (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESimOfBC n wIn wRand wOut C) A) (fun _ b => b)
      (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ) :=
  ⟨⟨hA.2.isPPT_compSim (randSFESimOfBC_isPPT C hwIn hwRand hC), trivial⟩, fun _ _ _ _ _ ht => ht,
    fun κ _ Cset Z draw _ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      (advantage_randSFEOfBC_compSim_le n wIn wRand wOut C A Cset Z κ z).trans
        (corruptErr_le_authGMWWordErr _ Cset κ)⟩

/-- Intermediate synchronous-barrier `#1212` step (explicit `fMultiBCWord`, `fMultiHComWord`,
pairwise `fHComMulWord`; uncapped `#10521`, not ITM UC [Canetti2020]): asymptotic `EmulatesOn`. -/
theorem randSFEOfBC_emulatesOn_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEOfBCSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (randSFEProtocolOfBC n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := fun _ hA =>
  ⟨_, (randSFEOfBC_concreteWitness_of_syncBarrier C hwIn hwRand hC hA).toWitness_runtime
    (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (polynomiallyBounded_randSFECap C hwIn hwRand hC)⟩

/-- Intermediate synchronous-barrier `#1212` step (`HasPolyRequestCost` `#10521`): `dummyAdversary`
witness for `randSFEProtocolOfBC` into `randSFEExecCutTarget`. -/
theorem randSFEOfBC_execCut_dummy_witness_of_syncBarrier :
    Computational.Witness (sfeFamilyPartyPort n) (randSFEOfBCRealNetPort n)
      (randSFEOfBCExecCutSource n (randSFEOfBCRealNetPort n))
      (randSFEExecCutTarget n wIn wRand wOut C (randSFEOfBCRealNetPort n))
      (randSFEProtocolOfBC n wIn wRand wOut C) (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (dummyAdversary n _ _) (randSFESimOfBC n wIn wRand wOut C) :=
  have hw := (randSFEOfBC_dummy_concreteWitness_of_syncBarrier C hwIn hwRand hC).toWitness_runtime
    (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (polynomiallyBounded_randSFECap C hwIn hwRand hC)
  ⟨hw.eligible, fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded hw.eligible.1 Cset hZ.2⟩,
    fun Cset Z hZ => hw.close Cset Z ⟨hZ.1, trivial⟩⟩

/-- Intermediate synchronous-barrier `#1212` step (`SteadyAdversaryAdmissible` `#5293`,
`HasPolyRequestCost` `#10521`): eligible-adversary witness into `randSFEExecCutTarget`. -/
theorem randSFEOfBC_execCut_witness_of_syncBarrier
    (hA : (randSFEOfBCExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl (randSFEOfBCExecCutSource n ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfBC n wIn wRand wOut C) (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESimOfBC n wIn wRand wOut C) A) :=
  have hw := (randSFEOfBC_concreteWitness_of_syncBarrier C hwIn hwRand hC hA).toWitness_runtime
    (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (polynomiallyBounded_randSFECap C hwIn hwRand hC)
  ⟨hw.eligible, fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded hw.eligible.1 Cset hZ.2⟩,
    fun Cset Z hZ => hw.close Cset Z ⟨hZ.1, trivial⟩⟩

/-- Intermediate synchronous-barrier `#1212` step (explicit `fMultiBCWord`, `fMultiHComWord`,
pairwise `fHComMulWord`; `HasPolyRequestCost` `#10521`, not ITM UC [Canetti2020]): `EmulatesOn`
into `randSFEExecCutTarget`. -/
theorem randSFEOfBC_emulatesOn_execCut_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEOfBCExecCutSource n ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfBC n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol :=
  fun _ hA => ⟨_, randSFEOfBC_execCut_witness_of_syncBarrier C hwIn hwRand hC hA⟩

variable (hA : A.IsPPT (randSFEOfBCRealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (randSFEOfBCRealNetPort n) ctl A) (Cset : Finset (Fin n))
  {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
include hA hcostA

/-- Real-side `ExecCap` of `randSFEProtocolOfBC` (no steadiness needed). -/
theorem execCap_randSFEProtocolOfBC_of_cost
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (randSFEOfBCNetPort n) ctl
      (randSFEProtocolOfBC n wIn wRand wOut C) A Cset Z :=
  execCap_sfeFamily_of_cost n (randSFEProtocolOfBC_isPPT C hwIn hwRand hC) hA hcostA Cset hZ

/-- The untruncated real execution of `randSFEProtocolOfBC` is strict PPT (no steadiness). -/
theorem isPPT_real_exec_randSFEOfBC_of_cost (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (randSFEProtocolOfBC n wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_real_exec_sfeFamily_of_cost n (randSFEProtocolOfBC_isPPT C hwIn hwRand hC)
    hA hcostA Cset hZ hcostZ

/-- The untruncated ideal execution with `compSim (randSFESimOfBC …) A` is strict PPT (no
steadiness). -/
theorem isPPT_ideal_exec_randSFEOfBC_of_cost (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfBC n wIn wRand wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_randSFECompose_of_cost C hwIn hwRand hC
    (randSFESimOfBC_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

end EfficientBC

end OfBC

/-! ### Pairwise commitments over `(fHCom2Word, fHComMulWord)` -/

section OfHCom2

/-- Raw network queries of `randSFEProtocolOfHCom2`. -/
abbrev RandSFEOfHCom2NetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealQ n)

/-- Raw network replies of `randSFEProtocolOfHCom2`. -/
abbrev RandSFEOfHCom2NetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealR n)

/-- Word port of the raw network of `randSFEProtocolOfHCom2`. -/
noncomputable abbrev randSFEOfHCom2NetPort (n : ℕ) [NeZero n] :
    WordPort (RandSFEOfHCom2NetQ n) (RandSFEOfHCom2NetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (maliciousGMWCircuitFamilyOfHCom2RealNetPort n)

/-- Word port of the network of `randSFEProtocolOfHCom2` behind the corruption router. -/
noncomputable abbrev randSFEOfHCom2RealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfHCom2NetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfHCom2NetR n)) :=
  WordPort.sum (sfeFamilyPartyPort n) (randSFEOfHCom2NetPort n)

section DefsHCom2

variable (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))

/-- Computable coin-sharing protocol over pairwise `(fHCom2Word, fHComMulWord)` malicious GMW;
inherits synchronous barriers and implicit broadcast transcripts (`#1212`). -/
@[expose] def randSFEProtocolOfHCom2 :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2NetQ n) (RandSFEOfHCom2NetR n) :=
  compose (randSFEHybrid n wRand)
    (maliciousGMWCircuitFamilyProtocolOfHCom2 n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C))

/-- Computable straight-line simulator for `randSFEProtocolOfHCom2` against `fsfeRandCircuitFamily`
(`#1212`). -/
@[expose] def randSFESimOfHCom2 :
    Adversary n (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfHCom2NetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfHCom2NetR n))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  fullCorruptionSim (randSFEProtocolOfHCom2 n wIn wRand wOut C)
    (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (maliciousGMWCircuitFamilySimOfHCom2 n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C))))

/-- Asymptotic source profile of `randSFEProtocolOfHCom2` (`SteadyAdversaryAdmissible`,
`#5293`). -/
@[expose] noncomputable def randSFEOfHCom2Source [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2NetQ n) (RandSFEOfHCom2NetR n) AdvQ AdvR where
  network := randSFEOfHCom2RealNetPort n
  adversary := SteadyAdversaryAdmissible (randSFEOfHCom2RealNetPort n) ctl
  tester _ _ _ := True

/-- `RuntimeBudget`-indexed form of `randSFEOfHCom2Source` with reply-cap floor `0` (`#10521`). -/
@[expose] noncomputable def randSFEOfHCom2RuntimeSource [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2NetQ n) (RandSFEOfHCom2NetR n) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
    (randSFEOfHCom2Source n ctl) (fun _ => 0)

/-- Execution-cut source profile of `randSFEProtocolOfHCom2` (`HasPolyRequestCost`, `#10521`). -/
@[expose] noncomputable def randSFEOfHCom2ExecCutSource [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2NetQ n) (RandSFEOfHCom2NetR n) AdvQ AdvR :=
  { randSFEOfHCom2Source n ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z }

/-- Pointwise `Cset`-dependent advantage bound for `randSFEProtocolOfHCom2` under any adversary `A`
with `compSim (randSFESimOfHCom2 …) A` (all `n : ℕ`, arbitrary circuit family; `#1212`). -/
theorem advantage_randSFEOfHCom2_compSim_le {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2NetQ n) (RandSFEOfHCom2NetR n) AdvQ AdvR) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfHCom2 n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfHCom2 n wIn wRand wOut C) A) Cset Z κ z ≤
      ((n * authGMWMultiCap n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C)) κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
        (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C) κ : ℝ≥0) *
          ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfHCom2_dummy_le n _ wOut _ Cset _ κ z

/-- Pointwise `Cset`-dependent advantage bound for `randSFEProtocolOfHCom2` with `dummyAdversary`
directly against `randSFESimOfHCom2` (all `n : ℕ`, arbitrary circuit family; `#1212`). -/
theorem advantage_randSFEOfHCom2_dummy_le (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfHCom2NetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfHCom2NetR n))) (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfHCom2 n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (dummyAdversary n _ _) (randSFESimOfHCom2 n wIn wRand wOut C) Cset Z κ z ≤
      ((n * authGMWMultiCap n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C)) κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
        (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C) κ : ℝ≥0) *
          ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  (advantage_compSim_dummy ..).symm.trans_le
    (advantage_randSFEOfHCom2_compSim_le n wIn wRand wOut C (dummyAdversary n _ _) Cset Z κ z)

end DefsHCom2

section EfficientHCom2

variable {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfHCom2NetQ n) (RandSFEOfHCom2NetR n) AdvQ AdvR}
include hwIn hwRand hC

/-- `randSFEProtocolOfHCom2` is uniform strict PPT. -/
theorem randSFEProtocolOfHCom2_isPPT :
    (randSFEProtocolOfHCom2 n wIn wRand wOut C).IsPPT (sfeFamilyPartyPort n)
      (randSFEOfHCom2NetPort n) :=
  randSFEHybrid_isPPT_compose n hwRand (maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT n _
    (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- `randSFESimOfHCom2` is uniform strict PPT. -/
theorem randSFESimOfHCom2_isPPT :
    (randSFESimOfHCom2 n wIn wRand wOut C).IsPPT (sfeFamilyIdealNetPort n)
      (randSFEOfHCom2RealNetPort n) :=
  isPPT_randSFEComposeSim hwIn hwRand
    (maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT n _ (hwIn.unary_add' hwRand)
      (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))
    (maliciousGMWCircuitFamilySimOfHCom2_isPPT n _ (hwIn.unary_add' hwRand)
      (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
`fHComMulWord`; uncapped `#10521`): `RuntimeBudget` dummy-adversary witness. -/
theorem randSFEOfHCom2_dummy_concreteWitness_of_syncBarrier :
    Computational.ConcreteWitness (randSFEOfHCom2RuntimeSource n (randSFEOfHCom2RealNetPort n))
      (maliciousGMWCircuitFamilyRuntimeTarget n (randSFEOfHCom2RealNetPort n))
      (randSFEProtocolOfHCom2 n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (dummyAdversary n _ _) (randSFESimOfHCom2 n wIn wRand wOut C) (fun _ b => b)
      (fun κ _ => maliciousGMWCircuitFamilyOfHCom2Err n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C) κ) :=
  ⟨⟨randSFESimOfHCom2_isPPT C hwIn hwRand hC, trivial⟩, fun _ _ _ _ _ ht => ht,
    fun κ _ Cset Z draw _ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      (advantage_randSFEOfHCom2_dummy_le n wIn wRand wOut C Cset Z κ z).trans
        (add_le_add le_rfl (corruptErr_le_authGMWWordErr _ Cset κ))⟩

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (`SteadyAdversaryAdmissible`
`#5293`, uncapped `#10521`): `RuntimeBudget` concrete witness for any eligible adversary `A`. -/
theorem randSFEOfHCom2_concreteWitness_of_syncBarrier
    (hA : (randSFEOfHCom2Source n ctl).Eligible ctl A) :
    Computational.ConcreteWitness (randSFEOfHCom2RuntimeSource n ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (randSFEProtocolOfHCom2 n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESimOfHCom2 n wIn wRand wOut C) A) (fun _ b => b)
      (fun κ _ => maliciousGMWCircuitFamilyOfHCom2Err n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C) κ) :=
  ⟨⟨hA.2.isPPT_compSim (randSFESimOfHCom2_isPPT C hwIn hwRand hC), trivial⟩,
    fun _ _ _ _ _ ht => ht,
    fun κ _ Cset Z draw _ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      (advantage_randSFEOfHCom2_compSim_le n wIn wRand wOut C A Cset Z κ z).trans
        (add_le_add le_rfl (corruptErr_le_authGMWWordErr _ Cset κ))⟩

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
`fHComMulWord`; uncapped `#10521`, not ITM UC [Canetti2020]): asymptotic `EmulatesOn`. -/
theorem randSFEOfHCom2_emulatesOn_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEOfHCom2Source n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (randSFEProtocolOfHCom2 n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := fun _ hA =>
  ⟨_, (randSFEOfHCom2_concreteWitness_of_syncBarrier C hwIn hwRand hC hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_maliciousGMWCircuitFamilyOfHCom2Err n _
      (polynomiallyBounded_randSFECap C hwIn hwRand hC)⟩

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (`HasPolyRequestCost`
`#10521`): `dummyAdversary` witness for `randSFEProtocolOfHCom2` into `randSFEExecCutTarget`. -/
theorem randSFEOfHCom2_execCut_dummy_witness_of_syncBarrier :
    Computational.Witness (sfeFamilyPartyPort n) (randSFEOfHCom2RealNetPort n)
      (randSFEOfHCom2ExecCutSource n (randSFEOfHCom2RealNetPort n))
      (randSFEExecCutTarget n wIn wRand wOut C (randSFEOfHCom2RealNetPort n))
      (randSFEProtocolOfHCom2 n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (dummyAdversary n _ _) (randSFESimOfHCom2 n wIn wRand wOut C) :=
  have hw := (randSFEOfHCom2_dummy_concreteWitness_of_syncBarrier C hwIn hwRand
    hC).toWitness_runtime (.const 0) fun _ _ =>
      negligible_maliciousGMWCircuitFamilyOfHCom2Err n _
        (polynomiallyBounded_randSFECap C hwIn hwRand hC)
  ⟨hw.eligible, fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded hw.eligible.1 Cset hZ.2⟩,
    fun Cset Z hZ => hw.close Cset Z ⟨hZ.1, trivial⟩⟩

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (`SteadyAdversaryAdmissible`
`#5293`, `HasPolyRequestCost` `#10521`): eligible-adversary witness into `randSFEExecCutTarget`. -/
theorem randSFEOfHCom2_execCut_witness_of_syncBarrier
    (hA : (randSFEOfHCom2ExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl (randSFEOfHCom2ExecCutSource n ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfHCom2 n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESimOfHCom2 n wIn wRand wOut C) A) :=
  have hw := (randSFEOfHCom2_concreteWitness_of_syncBarrier C hwIn hwRand hC hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_maliciousGMWCircuitFamilyOfHCom2Err n _
      (polynomiallyBounded_randSFECap C hwIn hwRand hC)
  ⟨hw.eligible, fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded hw.eligible.1 Cset hZ.2⟩,
    fun Cset Z hZ => hw.close Cset Z ⟨hZ.1, trivial⟩⟩

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
`fHComMulWord`; `HasPolyRequestCost` `#10521`, not ITM UC [Canetti2020]): `EmulatesOn` into
`randSFEExecCutTarget`. -/
theorem randSFEOfHCom2_emulatesOn_execCut_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEOfHCom2ExecCutSource n ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfHCom2 n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol :=
  fun _ hA => ⟨_, randSFEOfHCom2_execCut_witness_of_syncBarrier C hwIn hwRand hC hA⟩

variable (hA : A.IsPPT (randSFEOfHCom2RealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (randSFEOfHCom2RealNetPort n) ctl A) (Cset : Finset (Fin n))
  {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
include hA hcostA

/-- Real-side `ExecCap` of `randSFEProtocolOfHCom2` (no steadiness needed). -/
theorem execCap_randSFEProtocolOfHCom2_of_cost
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (randSFEOfHCom2NetPort n) ctl
      (randSFEProtocolOfHCom2 n wIn wRand wOut C) A Cset Z :=
  execCap_sfeFamily_of_cost n (randSFEProtocolOfHCom2_isPPT C hwIn hwRand hC) hA hcostA Cset hZ

/-- The untruncated real execution of `randSFEProtocolOfHCom2` is strict PPT (no steadiness). -/
theorem isPPT_real_exec_randSFEOfHCom2_of_cost (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (randSFEProtocolOfHCom2 n wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_real_exec_sfeFamily_of_cost n (randSFEProtocolOfHCom2_isPPT C hwIn hwRand hC)
    hA hcostA Cset hZ hcostZ

/-- The untruncated ideal execution with `compSim (randSFESimOfHCom2 …) A` is strict PPT (no
steadiness). -/
theorem isPPT_ideal_exec_randSFEOfHCom2_of_cost (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfHCom2 n wIn wRand wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_randSFECompose_of_cost C hwIn hwRand hC
    (randSFESimOfHCom2_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

end EfficientHCom2

end OfHCom2

/-! ### Pairwise commitments and bit OT over `(fHCom2Word, fot Bool)` -/

section OfHCom2OT

/-- Raw network queries of `randSFEProtocolOfHCom2OT`. -/
abbrev RandSFEOfHCom2OTNetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealQ n)

/-- Raw network replies of `randSFEProtocolOfHCom2OT`. -/
abbrev RandSFEOfHCom2OTNetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealR n)

/-- Word port of the raw network of `randSFEProtocolOfHCom2OT`. -/
noncomputable abbrev randSFEOfHCom2OTNetPort (n : ℕ) [NeZero n] :
    WordPort (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n)

/-- Word port of the network of `randSFEProtocolOfHCom2OT` behind the corruption router. -/
noncomputable abbrev randSFEOfHCom2OTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfHCom2OTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfHCom2OTNetR n)) :=
  WordPort.sum (sfeFamilyPartyPort n) (randSFEOfHCom2OTNetPort n)

section DefsHCom2OT

variable (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))

/-- Coin-sharing protocol over pairwise `(fHCom2Word, fot Bool)` malicious GMW; inherits
synchronous barriers, implicit broadcast, and inline authenticated channels (`#1212`). -/
@[expose] noncomputable def randSFEProtocolOfHCom2OT :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) :=
  compose (randSFEHybrid n wRand)
    (maliciousGMWCircuitFamilyProtocolOfHCom2OT n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C))

/-- Straight-line simulator for `randSFEProtocolOfHCom2OT` against `fsfeRandCircuitFamily`
(`#1212`). -/
@[expose] noncomputable def randSFESimOfHCom2OT :
    Adversary n (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfHCom2OTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfHCom2OTNetR n))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  fullCorruptionSim (randSFEProtocolOfHCom2OT n wIn wRand wOut C)
    (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (maliciousGMWCircuitFamilySimOfHCom2OT n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C))))

/-- Statistical error of `randSFEProtocolOfHCom2OT` when `q` calls enter the composition. -/
@[expose] noncomputable def randSFEOfHCom2OTErr (κ q : ℕ) : ℝ≥0 :=
  maliciousGMWCircuitFamilyOfHCom2OTErr n (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit n wIn wRand wOut C) κ (ucAbsorbBound q 2)

/-- Asymptotic source profile of `randSFEProtocolOfHCom2OT` (`SteadyAdversaryAdmissible` `#5293`,
call-bounded unless `Cset` is downward closed `#10521`). -/
@[expose] noncomputable def randSFEOfHCom2OTSource [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) AdvQ AdvR where
  network := randSFEOfHCom2OTRealNetPort n
  adversary := SteadyAdversaryAdmissible (randSFEOfHCom2OTRealNetPort n) ctl
  tester A Cset Z := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∃ pZ, (absorbAdversary Cset A Z).PolyBounded pZ

/-- `randSFEOfHCom2OTSource` indexed by the call count `q : ℕ`. -/
@[expose] noncomputable def randSFEOfHCom2OTCallSource [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) AdvQ AdvR ℕ where
  adversary := (randSFEOfHCom2OTSource n ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- Execution-cut source profile of `randSFEProtocolOfHCom2OT` (`HasPolyRequestCost` only, no
explicit call bound; `#10521`). -/
@[expose] noncomputable def randSFEOfHCom2OTExecCutSource [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) AdvQ AdvR :=
  { randSFEOfHCom2OTSource n ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z }

/-- Pointwise advantage bound for `randSFEProtocolOfHCom2OT` under any adversary `A` and
environment `Z` making `q` calls in total (all `n : ℕ`, arbitrary circuit family; `#1212`). -/
theorem advantage_randSFEOfHCom2OT_compSim_le {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) AdvQ AdvR) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool) (hq : OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (randSFEProtocolOfHCom2OT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfHCom2OT n wIn wRand wOut C) A) Cset Z κ z ≤
      randSFEOfHCom2OTErr n wIn wRand wOut C κ q :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le n _ wOut _ Cset _ κ _ z
      (Machine.isQueryBounded_link (isBounded_routeCorrupt Cset
        (isBounded_hybridWrap (isBounded_randSFEHybrid n wRand κ Cset))) hq)

/-- Pointwise advantage bound for `randSFEProtocolOfHCom2OT` with `dummyAdversary` against
`randSFESimOfHCom2OT` for a `q`-call environment (all `n : ℕ`, arbitrary circuits; `#1212`). -/
theorem advantage_randSFEOfHCom2OT_dummy_le (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfHCom2OTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfHCom2OTNetR n)))
    (κ q : ℕ) (z : List Bool) (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    advantage (randSFEProtocolOfHCom2OT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (dummyAdversary n _ _) (randSFESimOfHCom2OT n wIn wRand wOut C) Cset Z κ z ≤
      randSFEOfHCom2OTErr n wIn wRand wOut C κ q :=
  (advantage_compSim_dummy ..).symm.trans_le
    (advantage_randSFEOfHCom2OT_compSim_le n wIn wRand wOut C (dummyAdversary n _ _) Cset Z κ q z
      (by rwa [absorbAdversary_dummy]))

/-- Call-free pointwise bound for `randSFEProtocolOfHCom2OT` when `Cset` is downward closed
(`#1212`). -/
theorem advantage_randSFEOfHCom2OT_compSim_le_of_exact {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hexact : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfHCom2OT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfHCom2OT n wIn wRand wOut C) A) Cset Z κ z ≤
      authGMWOfHCom2OTBaseErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le_of_exact n _ wOut _ hexact _ κ z

end DefsHCom2OT

/-- `randSFEOfHCom2OTErr` is negligible for polynomially bounded `q` whenever the compiled wire
capacity is polynomially bounded (all `n : ℕ`, including `0`; no uniformity assumed). -/
theorem negligible_randSFEOfHCom2OTErr {n : ℕ} {wIn wRand wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)))
    {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    Negligible (fun κ => randSFEOfHCom2OTErr n wIn wRand wOut C κ (q κ)) := by
  refine negligible_maliciousGMWCircuitFamilyOfHCom2OTErr n _ hcap ?_
  unfold ucAbsorbBound
  fun_prop

section EfficientHCom2OT

variable {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) AdvQ AdvR}
include hwIn hwRand hC

/-- `randSFEProtocolOfHCom2OT` is uniform strict PPT. -/
theorem randSFEProtocolOfHCom2OT_isPPT :
    (randSFEProtocolOfHCom2OT n wIn wRand wOut C).IsPPT (sfeFamilyPartyPort n)
      (randSFEOfHCom2OTNetPort n) :=
  randSFEHybrid_isPPT_compose n hwRand (maliciousGMWCircuitFamilyProtocolOfHCom2OT_isPPT n _
    (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- `randSFESimOfHCom2OT` is uniform strict PPT. -/
theorem randSFESimOfHCom2OT_isPPT :
    (randSFESimOfHCom2OT n wIn wRand wOut C).IsPPT (sfeFamilyIdealNetPort n)
      (randSFEOfHCom2OTRealNetPort n) :=
  isPPT_randSFEComposeSim hwIn hwRand
    (maliciousGMWCircuitFamilyProtocolOfHCom2OT_isPPT n _ (hwIn.unary_add' hwRand)
      (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))
    (maliciousGMWCircuitFamilySimOfHCom2OT_isPPT n _ (hwIn.unary_add' hwRand)
      (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
`fot Bool`; uncapped `#10521`): call-indexed `ConcreteWitness` for any eligible adversary `A`. -/
theorem randSFEOfHCom2OT_concreteWitness_of_syncBarrier
    (hA : (randSFEOfHCom2OTSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness (randSFEOfHCom2OTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (randSFEProtocolOfHCom2OT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESimOfHCom2OT n wIn wRand wOut C) A)
      (fun _ q => q) (randSFEOfHCom2OTErr n wIn wRand wOut C) where
  eligible := ⟨hA.2.isPPT_compSim (randSFESimOfHCom2OT_isPPT C hwIn hwRand hC), trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hexact => (advantage_randSFEOfHCom2OT_compSim_le_of_exact n wIn wRand wOut C A hexact Z
        κ z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_randSFEOfHCom2OT_compSim_le n wIn wRand wOut C A Cset Z κ q z (hq z hz)

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
`fot Bool`; uncapped `#10521`, not ITM UC [Canetti2020]): asymptotic `EmulatesOn`. -/
theorem randSFEOfHCom2OT_emulatesOn_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEOfHCom2OTSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (randSFEProtocolOfHCom2OT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := fun _ hA =>
  ⟨_, (randSFEOfHCom2OT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA).toWitness
    PolynomiallyBounded id (fun _ _ h _ => ⟨h.1, trivial⟩)
    (fun _ _ hZ _ _ => hZ.2.elim
      (fun hexact => ⟨fun _ => 0, .const 0, .of_forall fun _ => .inl hexact⟩)
      fun ⟨pZ, hpZ⟩ => ⟨fun κ => pZ.eval κ, by fun_prop,
        .of_forall fun κ => .inr fun z _ => hpZ κ z⟩)
    fun _ => negligible_randSFEOfHCom2OTErr C (polynomiallyBounded_randSFECap C hwIn hwRand hC)⟩

private theorem close_randSFEOfHCom2OT_dummy_of_cost (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfHCom2OTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfHCom2OTNetR n))}
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) (randSFEOfHCom2OTRealNetPort n) Z) :
    Computational.Close
      (exec (randSFEProtocolOfHCom2OT n wIn wRand wOut C) (dummyAdversary n _ _) Cset Z)
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (randSFESimOfHCom2OT n wIn wRand wOut C) Cset Z) := by
  intro draw hdraw
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost hcostZ hdraw
  refine negligible_of_le (negligible_randSFEOfHCom2OTErr C
    (polynomiallyBounded_randSFECap C hwIn hwRand hC) hq) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  obtain ⟨prog, hprog, hle⟩ :=
    exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ (hcalls κ z hz)
  exact hle.trans (advantage_randSFEOfHCom2OT_dummy_le n wIn wRand wOut C Cset
    (fun _ _ => prog) κ (q κ) z hprog)

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (`HasPolyRequestCost`
`#10521`, call bound dropped via `exists_isQueryBounded_env_advantage_le`): `dummyAdversary`
witness into `randSFEExecCutTarget`. -/
theorem randSFEOfHCom2OT_execCut_dummy_witness_of_syncBarrier :
    Computational.Witness (sfeFamilyPartyPort n) (randSFEOfHCom2OTRealNetPort n)
      (randSFEOfHCom2OTExecCutSource n (randSFEOfHCom2OTRealNetPort n))
      (randSFEExecCutTarget n wIn wRand wOut C (randSFEOfHCom2OTRealNetPort n))
      (randSFEProtocolOfHCom2OT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (dummyAdversary n _ _) (randSFESimOfHCom2OT n wIn wRand wOut C) :=
  have hS := randSFESimOfHCom2OT_isPPT C hwIn hwRand hC
  ⟨⟨hS, trivial⟩,
    fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded hS Cset hZ.2⟩,
    fun Cset _ hZ => close_randSFEOfHCom2OT_dummy_of_cost C hwIn hwRand hC Cset hZ.2⟩

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (`SteadyAdversaryAdmissible`
`#5293`, `HasPolyRequestCost` `#10521`, no explicit call bound): eligible-adversary witness into
`randSFEExecCutTarget`. -/
theorem randSFEOfHCom2OT_execCut_witness_of_syncBarrier
    (hA : (randSFEOfHCom2OTExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl (randSFEOfHCom2OTExecCutSource n ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfHCom2OT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESimOfHCom2OT n wIn wRand wOut C) A) :=
  have hS := hA.2.isPPT_compSim (randSFESimOfHCom2OT_isPPT C hwIn hwRand hC)
  ⟨⟨hS, trivial⟩,
    fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded hS Cset hZ.2⟩,
    fun Cset Z hZ =>
      (Computational.Close.of_eval_eq fun _ _ =>
        congrArg ProbComp.eval (exec_eq_exec_dummy ..)).trans
        ((close_randSFEOfHCom2OT_dummy_of_cost C hwIn hwRand hC Cset
          (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n)
            (randSFEOfHCom2OTRealNetPort n) ctl hA.2.requestCostBounded Cset Z hZ.2)).trans
          (Computational.Close.of_eval_eq fun _ _ =>
            congrArg ProbComp.eval (exec_compSim ..).symm))⟩

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
`fot Bool`; `HasPolyRequestCost` `#10521`, no explicit call bound, not ITM UC [Canetti2020]):
`EmulatesOn` into `randSFEExecCutTarget`. -/
theorem randSFEOfHCom2OT_emulatesOn_execCut_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEOfHCom2OTExecCutSource n ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfHCom2OT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol :=
  fun _ hA => ⟨_, randSFEOfHCom2OT_execCut_witness_of_syncBarrier C hwIn hwRand hC hA⟩

variable (hA : A.IsPPT (randSFEOfHCom2OTRealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (randSFEOfHCom2OTRealNetPort n) ctl A)
  (Cset : Finset (Fin n))
  {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
include hA hcostA

/-- Real-side `ExecCap` of `randSFEProtocolOfHCom2OT` (no steadiness needed). -/
theorem execCap_randSFEProtocolOfHCom2OT_of_cost
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (randSFEOfHCom2OTNetPort n) ctl
      (randSFEProtocolOfHCom2OT n wIn wRand wOut C) A Cset Z :=
  execCap_sfeFamily_of_cost n (randSFEProtocolOfHCom2OT_isPPT C hwIn hwRand hC) hA hcostA Cset hZ

/-- The untruncated real execution of `randSFEProtocolOfHCom2OT` is strict PPT (no steadiness). -/
theorem isPPT_real_exec_randSFEOfHCom2OT_of_cost (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (randSFEProtocolOfHCom2OT n wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_real_exec_sfeFamily_of_cost n (randSFEProtocolOfHCom2OT_isPPT C hwIn hwRand hC)
    hA hcostA Cset hZ hcostZ

/-- The untruncated ideal execution with `compSim (randSFESimOfHCom2OT …) A` is strict PPT (no
steadiness). -/
theorem isPPT_ideal_exec_randSFEOfHCom2OT_of_cost (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfHCom2OT n wIn wRand wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_randSFECompose_of_cost C hwIn hwRand hC
    (randSFESimOfHCom2OT_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

end EfficientHCom2OT

end OfHCom2OT

end Cslib.Crypto.Protocols.UC

end

/-! ### Checked non-vacuity, boundary, and separation witnesses -/

namespace Cslib.Crypto.Protocols.UC

section BoundaryWitnesses

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM Computational
open scoped NNReal

private abbrev WIn := SFEInput (List Bool)
private abbrev WOut := SFEOutput (List Bool)
private abbrev wGrow (κ : ℕ) : ℕ := κ + 1

private theorem hwGrow : ComputableInPolyTime wGrow encUnary encUnary := by realize_ppt [wGrow]

private def growCoin3 (κ : ℕ) : Circuit Boolean.signature (3 * wGrow κ + wGrow κ) (3 * wGrow κ) :=
  Circuit.wiring _ fun j =>
    ⟨3 * (κ + 1) + j.val % (κ + 1), Nat.add_lt_add_left (Nat.mod_lt _ (Nat.succ_pos κ)) _⟩

private abbrev wF3 := (fsfeRandCircuitFamily 3 wGrow wGrow wGrow growCoin3).toProtocol

private theorem hGrowCode :
    ComputableInPolyTime (fun κ => (growCoin3 κ).code) encUnary Boolean.encCode :=
  (show ComputableInPolyTime (fun κ : ℕ => (([] : List (Boolean.Op × List ℕ)),
      (List.range (3 * wGrow κ)).map fun j => 3 * (κ + 1) + j % (κ + 1)))
      encUnary Boolean.encCode by realize_ppt [wGrow]).of_enc_eq fun _ =>
    congrArg Boolean.encCode (Circuit.code_wiring_eq_map fun _ => rfl)

private def mpScaleEnv {Q R : Type} (q : Q) : Environment 3 WIn WOut Q R := fun κ z => do
  let _ ← queryParty (AdvQ := Q) (AdvR := R) (0 : Fin 3) (.input (List.replicate (κ + 1) true ++ z))
  let _ ← queryAdv (n := 3) (In := WIn) (Out := WOut) (AdvR := R) q
  pure true

private theorem computable_partyInput0 {γ : Type} {encIn : γ ↪ List Bool} {v : γ → List Bool}
    (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun x => (sfeFamilyPartyPort 3).query ((0 : Fin 3), .input (v x)))
      encIn encBits :=
  ((ComputableInPolyTime.const (0 : Fin 3)).prod
    (((ComputableInPolyTime.optionSome encBits).comp hv).of_enc_eq
      (encD := sfeFamilyInputPort.query) (g := fun x => SFEInput.input (v x))
      fun _ => rfl)).encoding_comp

private theorem mpScaleEnv_isPPT {Q R : Type} (ctl : WordPort Q R) (q : Q) :
    (mpScaleEnv (R := R) q).IsPPT (sfeFamilyPartyPort 3) ctl := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 3) ctl
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun e : EnvParam =>
      List.replicate (e.secParam + 1) true ++ e.aux) encEnvParam encBits := by realize_ppt
  have hq0 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_partyInput0 hv) hlim
  have hq1 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (ctl.query q)) hlim
  exact (hq0.seq (hq1.map (.const true))).congr fun _ _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [mpScaleEnv, queryParty, queryAdv, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        WordInterface.lowerQuery, map_eq_bind_pure_comp, iE, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

private theorem mpScaleEnv_cost {Q R : Type} (ctl : WordPort Q R) (q : Q) :
    HasPolyRequestCost (sfeFamilyPartyPort 3) ctl (mpScaleEnv (R := R) q) := by
  have _ := computable_partyInput0 (show ComputableInPolyTime (fun p : ℕ × List Bool =>
      List.replicate (p.1 + 1) true ++ p.2) (encProd encUnary encBits) encBits by realize_ppt)
  exact ⟨fun p => (((sfeFamilyPartyPort 3).query
      ((0 : Fin 3), .input (List.replicate (p.1 + 1) true ++ p.2))).length + 1) +
      (((ctl.query q).length + 1) + 0),
    by realize_ppt, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

-- 1. `OfBC` and `OfHCom2` at `n = 3`: `RuntimeBudget` inhabitation with scaling `1 ^ κ` sampler
-- (direct dummy and composed-simulator concrete bounds) and zero-state budget rejection.
private example (Cset : Finset (Fin 3)) :
    let draw : Sampler := fun κ => pure (encUnary κ)
    let p1 := randSFEOfBCRealNetPort 3
    let p2 := randSFEOfHCom2RealNetPort 3
    let Z1 := mpScaleEnv (R := RoutedNetR WOut (RandSFEOfBCNetR 3)) (.inr (.inl ()))
    let Z2 := mpScaleEnv (R := RoutedNetR WOut (RandSFEOfHCom2NetR 3)) (.inr (.inl ()))
    let C' := xorRandCircuit 3 wGrow wGrow wGrow growCoin3
    let z0 : RuntimeBudget := ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩
    ¬ (randSFEOfBCRuntimeSource 3 p1).tester 0 z0 (dummyAdversary 3 _ _) Cset Z1 draw ∧
      ¬ (randSFEOfHCom2RuntimeSource 3 p2).tester 0 z0 (dummyAdversary 3 _ _) Cset Z2 draw ∧
      (∃ b, RuntimeBudget.IsPolynomial b ∧ ∀ κ, let D := dummyAdversary 3 _ _
        (randSFEOfBCRuntimeSource 3 p1).tester κ (b κ) D Cset Z1 draw ∧
        Game.advantage (sampled (exec (randSFEProtocolOfBC 3 _ _ _ growCoin3) D Cset Z1) draw κ)
          (sampled (exec wF3 (randSFESimOfBC 3 _ _ _ growCoin3) Cset Z1) draw κ) ≤
          authGMWWordErr 3 (gmwCircuitFamilyCap 3 _ _ C') κ) ∧
      (∃ b, RuntimeBudget.IsPolynomial b ∧ ∀ κ, let D := dummyAdversary 3 _ _
        (randSFEOfHCom2RuntimeSource 3 p2).tester κ (b κ) D Cset Z2 draw ∧
        Game.advantage (sampled (exec (randSFEProtocolOfHCom2 3 _ _ _ growCoin3) D Cset Z2) draw κ)
          (sampled (exec wF3 (compSim (randSFESimOfHCom2 3 _ _ _ growCoin3) D) Cset Z2) draw κ) ≤
          maliciousGMWCircuitFamilyOfHCom2Err 3 _ _ C' κ) := by
  intro draw p1 p2 Z1 Z2 C' z0
  have hd : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨b1, hp1, _, hr1⟩ := exists_polyRuntimeSchedule (mpScaleEnv_isPPT p1 _) hd _ (.const 0)
  obtain ⟨b2, hp2, _, hr2⟩ := exists_polyRuntimeSchedule (mpScaleEnv_isPPT p2 _) hd _ (.const 0)
  have w1 := randSFEOfBC_dummy_concreteWitness_of_syncBarrier growCoin3 hwGrow hwGrow hGrowCode
  have w2 := randSFEOfHCom2_concreteWitness_of_syncBarrier growCoin3 hwGrow hwGrow hGrowCode
    ⟨Adversary.isPPT_dummyAdversary 3 p2, steadyAdversaryAdmissible_dummy 3 p2⟩
  exact ⟨fun ⟨_, _, h, _⟩ => not_withinEnvControlTime_zero_states h,
    fun ⟨_, _, h, _⟩ => not_withinEnvControlTime_zero_states h,
    ⟨b1, hp1, fun κ => ⟨⟨trivial, Nat.zero_le _, hr1 κ⟩,
      w1.bound κ (b1 κ) Cset Z1 draw ⟨trivial, Nat.zero_le _, hr1 κ⟩⟩⟩,
    ⟨b2, hp2, fun κ => ⟨⟨trivial, Nat.zero_le _, hr2 κ⟩,
      w2.bound κ (b2 κ) Cset Z2 draw ⟨trivial, Nat.zero_le _, hr2 κ⟩⟩⟩⟩

-- 2. `OfHCom2OT` call-source sharpness (`{0, 1}` admitted at `q = 0`, `{1, 2}` rejected at `q = 0`
-- and admitted at `q = 2`) plus `n = 3` non-downward-closed `execCut` and closed real `IsPPT`.
private example :
    let port := randSFEOfHCom2OTRealNetPort 3
    let D := dummyAdversary 3 (RoutedNetQ 3 WIn (RandSFEOfHCom2OTNetQ 3))
      (RoutedNetR WOut (RandSFEOfHCom2OTNetR 3))
    let Z := mpScaleEnv (R := RoutedNetR WOut (RandSFEOfHCom2OTNetR 3))
      (.inr (.inl ()) : RoutedNetQ 3 WIn (RandSFEOfHCom2OTNetQ 3))
    let draw : Sampler := fun _ => pure []
    (randSFEOfHCom2OTCallSource 3 port).tester 0 0 D {0, 1} Z draw ∧
      ¬ (randSFEOfHCom2OTCallSource 3 port).tester 0 0 D {1, 2} Z draw ∧
      (randSFEOfHCom2OTCallSource 3 port).tester 0 2 D {1, 2} Z draw ∧
      (randSFEExecCutTarget 3 _ _ _ growCoin3 port).Tests (sfeFamilyPartyPort 3) port
        (randSFESimOfHCom2OT 3 _ _ _ growCoin3) {1, 2} Z ∧
      IsPPT encBool (fun κ z =>
        exec (randSFEProtocolOfHCom2OT 3 _ _ _ growCoin3) D {1, 2} Z κ z) := by
  intro port D Z draw
  have hZ := mpScaleEnv_isPPT port (.inr (.inl ()))
  have hZc := mpScaleEnv_cost port (.inr (.inl ()))
  have hdw := randSFEOfHCom2OT_execCut_dummy_witness_of_syncBarrier growCoin3 hwGrow hwGrow
    hGrowCode
  refine ⟨Or.inl (by decide), ?_, Or.inr fun _ _ => ?_, hdw.carry {1, 2} Z ⟨hZ, hZc⟩,
    isPPT_real_exec_randSFEOfHCom2OT_of_cost growCoin3 hwGrow hwGrow hGrowCode
      (Adversary.isPPT_dummyAdversary 3 _) (steadyAdversaryAdmissible_dummy 3 _).requestCostBounded
      {1, 2} hZ hZc⟩
  · rintro (hdown | hq)
    · exact absurd (hdown 0 1 (by decide) (by decide)) (by decide)
    · have h0 := hq [] (by simp [draw])
      rw [absorbAdversary_dummy] at h0
      have := (OracleComp.IsCostBounded.liftBind_iff.mp h0).1
      omega
  · rw [absorbAdversary_dummy]
    exact (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

-- 3. Boundary values: `n = 0` and empty/full corruption exact zero advantage, plus `OfHCom2OT`
-- negligibility at `n = 0` and on an arbitrary non-uniform selector family at `n = 2`.
private example (κ : ℕ) (z : List Bool) (sel : ℕ → Bool)
    (Zbc0 : Environment 0 WIn WOut _ _) (Zhc0 : Environment 0 WIn WOut _ _)
    (Zbc3 : Environment 3 WIn WOut _ _) :
    let C0 : (κ : ℕ) → Circuit Boolean.signature (0 * 0 + 1) (0 * 0) :=
      fun _ => Circuit.wiring _ Fin.elim0
    let Csel : (κ : ℕ) → Circuit Boolean.signature (2 * 0 + 2) (2 * 1) := fun κ =>
      Circuit.wiring _ fun _ => if sel κ then 0 else 1
    let F0 := (fsfeRandCircuitFamily 0 (fun _ => 0) (fun _ => 1) (fun _ => 0) C0).toProtocol
    advantage (randSFEProtocolOfBC 0 _ _ _ C0) F0 (dummyAdversary 0 _ _)
        (randSFESimOfBC 0 _ _ _ C0) ∅ Zbc0 κ z = 0 ∧
      advantage (randSFEProtocolOfHCom2 0 _ _ _ C0) F0 (dummyAdversary 0 _ _)
        (randSFESimOfHCom2 0 _ _ _ C0) ∅ Zhc0 κ z = 0 ∧
      advantage (randSFEProtocolOfBC 3 _ _ _ growCoin3) wF3 (dummyAdversary 3 _ _)
        (randSFESimOfBC 3 _ _ _ growCoin3) ∅ Zbc3 κ z = 0 ∧
      advantage (randSFEProtocolOfBC 3 _ _ _ growCoin3) wF3 (dummyAdversary 3 _ _)
        (compSim (randSFESimOfBC 3 _ _ _ growCoin3) (dummyAdversary 3 _ _))
        Finset.univ Zbc3 κ z = 0 ∧
      Negligible (fun κ => randSFEOfHCom2OTErr 0 (fun _ => 0) (fun _ => 1) (fun _ => 0) C0 κ κ) ∧
      Negligible (fun κ =>
        randSFEOfHCom2OTErr 2 (fun _ => 0) (fun _ => 2) (fun _ => 1) Csel κ (κ + 1)) := by
  intro C0 Csel F0
  refine ⟨le_antisymm (by simpa using advantage_randSFEOfBC_dummy_le 0 _ _ _ C0 ∅ Zbc0 κ z) zero_le,
    le_antisymm (by simpa using advantage_randSFEOfHCom2_dummy_le 0 _ _ _ C0 ∅ Zhc0 κ z) zero_le,
    le_antisymm (by simpa using advantage_randSFEOfBC_dummy_le 3 _ _ _ growCoin3 ∅ Zbc3 κ z)
      zero_le,
    le_antisymm (by simpa using advantage_randSFEOfBC_compSim_le 3 _ _ _ growCoin3
                      (dummyAdversary 3 _ _) Finset.univ Zbc3 κ z) zero_le,
    negligible_randSFEOfHCom2OTErr C0 ((PolynomiallyBounded.const 5).mono_of_le fun _ => ?_)
      (by fun_prop),
    negligible_randSFEOfHCom2OTErr Csel ((PolynomiallyBounded.const 63).mono_of_le fun _ => ?_)
      (by fun_prop)⟩
  all_goals rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit]
  all_goals exact le_rfl

private abbrev wMsgPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits

private noncomputable def stashAdv {Q R : Type} (net : WordPort Q R) (q : Q) :
    Adversary 3 (List Bool) (List Bool) Q R := fun _ _ =>
  ⟨List Bool, pure [], fun _ st => (fun r => (st, net.reply r)) <$> queryNet q⟩

private theorem stashAdv_isPPT {Q R : Type} (net : WordPort Q R) (q : Q) :
    (stashAdv net q).IsPPT net wMsgPort := by
  let iN := WordInterface.net net
  let eH := encHandlerCall (encPPTParam 3) (encFinite (WordInterface.net wMsgPort).Channel) encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := 3)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := eH) (query := fun _ => q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by realize_ppt [eH, encHandlerCall])
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun _ => by
      dsimp only [wordHandle, stashAdv, StateT.run]
      rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun p _ => bound p
    growth_poly := hbound.comp
      (ComputableInPolyTime.fst (encPPTParam 3) encBits).polyBounded_length
    preserve := fun p _ _ _ hy => ?_ }⟩
  dsimp only [wordHandle, stashAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
  obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q hr
  exact (List.take_of_length_le hu ▸ hle p q u).trans (Nat.le_add_left _ _)

private theorem not_steady_stashAdv {Q R : Type} (net : WordPort Q R) (q : Q)
    {f : ℕ → R} (hf : Function.Injective f) :
    ¬ SteadyAdversaryAdmissible net wMsgPort (stashAdv net q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (stashAdv net q 0 ∅).State := ([] : List Bool)
  let req : (WordInterface.net wMsgPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem
    (f := fun k => (cert.codec 0 ∅).enc (net.reply (f k)))
    (fun _ _ h => hf (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let lim := (net.reply (f k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (net.reply (f k))) ∈ OracleComp.support
      (wordHandle (stashAdv net q) (WordInterface.net net) (WordInterface.net wMsgPort)
        cert.codec ⟨0, lim, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [stashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨f k,
      (WordInterface.net net).mem_support_lowerWith_query q (f k) lim le_rfl, rfl⟩
  exact (cert.preserve ⟨0, lim, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ lim []) _)

-- 4. Steadiness separation: `stashAdv` is rejected by all three source profiles yet accepted by
-- the steadiness-free `ExecCap` and closed ideal-execution `IsPPT` laws.
private example (Cset : Finset (Fin 3)) :
    let A1 := stashAdv (randSFEOfBCRealNetPort 3) (.inl (1, .query))
    let A2 := stashAdv (randSFEOfHCom2RealNetPort 3) (.inl (1, .query))
    let A3 := stashAdv (randSFEOfHCom2OTRealNetPort 3) (.inl (1, .query))
    let Z := mpScaleEnv (R := List Bool) []
    ¬ (randSFEOfBCSource 3 wMsgPort).Eligible wMsgPort A1 ∧
      ¬ (randSFEOfHCom2Source 3 wMsgPort).Eligible wMsgPort A2 ∧
      ¬ (randSFEOfHCom2OTSource 3 wMsgPort).Eligible wMsgPort A3 ∧
      ExecCap (sfeFamilyPartyPort 3) (randSFEOfBCNetPort 3) wMsgPort
        (randSFEProtocolOfBC 3 _ _ _ growCoin3) A1 Cset Z ∧
      ExecCap (sfeFamilyPartyPort 3) (randSFEOfHCom2NetPort 3) wMsgPort
        (randSFEProtocolOfHCom2 3 _ _ _ growCoin3) A2 Cset Z ∧
      ExecCap (sfeFamilyPartyPort 3) (randSFEOfHCom2OTNetPort 3) wMsgPort
        (randSFEProtocolOfHCom2OT 3 _ _ _ growCoin3) A3 Cset Z ∧
      IsPPT encBool (fun κ z =>
        exec wF3 (compSim (randSFESimOfHCom2OT 3 _ _ _ growCoin3) A3) Cset Z κ z) := by
  intro A1 A2 A3 Z
  have hinj {R' : Type} : Function.Injective
      (fun k : ℕ => (.inl (some (.output (encUnary k))) : RoutedNetR WOut R')) :=
    fun _ _ h => encUnary.injective (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj h)))
  have hc {Q R : Type} (net : WordPort Q R) (q : Q) :
      AdversaryRequestCostBounded net wMsgPort (stashAdv net q) :=
    ⟨fun _ _ => (net.query q).length + 1, .const _, fun _ _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩
  have hZc := mpScaleEnv_cost wMsgPort []
  exact ⟨fun h => not_steady_stashAdv _ _ hinj h.2, fun h => not_steady_stashAdv _ _ hinj h.2,
    fun h => not_steady_stashAdv _ _ hinj h.2,
    execCap_randSFEProtocolOfBC_of_cost growCoin3 hwGrow hwGrow hGrowCode
      (stashAdv_isPPT _ _) (hc _ _) Cset hZc,
    execCap_randSFEProtocolOfHCom2_of_cost growCoin3 hwGrow hwGrow hGrowCode
      (stashAdv_isPPT _ _) (hc _ _) Cset hZc,
    execCap_randSFEProtocolOfHCom2OT_of_cost growCoin3 hwGrow hwGrow hGrowCode
      (stashAdv_isPPT _ _) (hc _ _) Cset hZc,
    isPPT_ideal_exec_randSFEOfHCom2OT_of_cost growCoin3 hwGrow hwGrow hGrowCode
      (stashAdv_isPPT _ _) (hc _ _) Cset (mpScaleEnv_isPPT wMsgPort []) hZc⟩

end BoundaryWitnesses

end Cslib.Crypto.Protocols.UC
