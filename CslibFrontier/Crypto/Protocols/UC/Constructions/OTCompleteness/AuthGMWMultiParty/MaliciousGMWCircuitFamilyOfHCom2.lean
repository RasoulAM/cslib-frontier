/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Compose
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2ExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Uniform Circuit-Family `n`-Party Malicious GMW over `(fHCom2Word, fHComMulWord)`

Composes the uniform circuit-family `fAuthGMWWord`-hybrid protocol
`Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybrid` with the word-state
`fAuthGMWWord`-of-`(fHCom2Word, fHComMulWord)` realization
`Cslib.Crypto.Protocols.UC.authGMWWordProtocolOfHCom2` instantiated at the circuit-family size
capacity `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyCap`, realizing
`Cslib.Crypto.Protocols.UC.fsfeCircuitFamily` directly over pairwise `fHCom2Word` and
pairwise `fHComMulWord` sessions (eliminating both `fAuthGMWWord` and `fMultiHComWord`).

Unlike fixed-circuit instances, every strict-PPT, concrete-budget, asymptotic-emulation, and
`Profile.execCut` result here holds uniformly across any polynomial-time computable Boolean circuit
family `C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)` (from unary `κ` to
`Boolean.encCode`, with unary polynomial-time input width `wIn : ℕ → ℕ`).

## Model boundaries

Every construction lies in this library's static-corruption, fixed-rank (`n ≥ 1`, `[NeZero n]`),
pull-based word-port UC model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`), not interactive Turing
machine UC ([Canetti2020]). Concretely:

* **Unary party-index and fixed-`n` routing:** `sfeFamilyPartyPort`, `sfeBackPort`, and
  `authGMWOfHCom2RealNetPort` encode party indices `Fin n` and corruption sets `Finset (Fin n)` for
  a fixed party count `n ≥ 1` (`[NeZero n]`) outside the security parameter `κ`.
* **Synchronous-barrier and implicit-broadcast stand-ins (`_of_syncBarrier`):** the witness and
  emulation theorems carry `_of_syncBarrier` (and `_admissible_of_syncBarrier`) because the
  composed protocol inherits the synchronous-barrier and implicit-broadcast hybrid-protocol
  handlers and shared public transcripts of `authGMWHybridWord` (`AuthGMWNetQ.finalizeWire`,
  `Finset.Nonempty`-gated `AuthGMWNetQ.abort`, cross-party checks, and `AuthGMWHybridState.pub`)
  and `multiHComHybridWord` (implicit authenticated broadcast via `MultiHComHybridWordState.pub`
  and `C.Nonempty`-gated synchronous `MultiHComNetQ.abort` /
  `MultiHComHybridWordState.setAbortAll`), not an explicit `fbc` subroutine.
* **Adversary admissibility:** `maliciousGMWCircuitFamilyOfHCom2Source` and
  `maliciousGMWCircuitFamilyOfHCom2RuntimeSource` gate real-world adversaries by
  `SteadyAdversaryAdmissible` because `authGMWWordSimOfHCom2` embeds `multiHComSimWord`. Under
  `Profile.execCut`, protocol execution-cap lifting and closed real-world execution PPT require
  only strict PPT plus `AdversaryRequestCostBounded`
  (`execCap_maliciousGMWCircuitFamilyProtocolOfHCom2_of_cost`,
  `isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2`), while `SteadyAdversaryAdmissible` remains on
  the simulator-composition side where `A` is composed with `maliciousGMWCircuitFamilySimOfHCom2`.
* **Noncomputable ports and profiles:** `maliciousGMWCircuitFamilyOfHCom2RealNetPort` and the UC
  profiles are marked `noncomputable` because `authGMWOfHCom2RealNetPort` wraps noncomputable
  inner subprotocol word ports, even though every PPT witness uses explicit polynomial-time Turing
  codecs and runtime bounds.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2RealNetPort`: statically routed
  real-world network word port for `maliciousGMWCircuitFamilyProtocolOfHCom2`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyProtocolOfHCom2`: `n`-party uniform
  circuit-family malicious GMW protocol over `(fHCom2Word, fHComMulWord)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimOfHCom2`: composed simulator combining
  `maliciousGMWCircuitFamilySim`, `UC.hybridSim`, `authGMWSimWord`, and `authGMWWordSimOfHCom2`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2Err`: explicit negligible
  distinguishing-advantage bound summing the `authGMWWordProtocolOfHCom2` commitment error and the
  `authGMWWordProtocol` statistical error at capacity `gmwCircuitFamilyCap`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2Source`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2RuntimeSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2ExecCutSource`: asymptotic,
  concrete-budget, and `Profile.execCut` UC profiles over
  `maliciousGMWCircuitFamilyOfHCom2RealNetPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimOfHCom2_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2`: uniform
  strict-PPT closure for the composed protocol, dummy simulator, and composed
  `SteadyAdversaryAdmissible` simulators across `(hwIn, hC)`.
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWCircuitFamilyOfHCom2_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWCircuitFamilyOfHCom2_compSim_le`,
  `Cslib.Crypto.Protocols.UC.negligible_maliciousGMWCircuitFamilyOfHCom2Err`: pointwise advantage
  and `Negligible` error bounds.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2_dummy_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2_emulatesOn_admissible_of_syncBarrier`:
  concrete and asymptotic emulation of `fsfeCircuitFamily` by
  `maliciousGMWCircuitFamilyProtocolOfHCom2`.
* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMWCircuitFamilyProtocolOfHCom2_of_cost`,
  `UC.maliciousGMWCircuitFamilyOfHCom2_execCut_dummy_witness_of_syncBarrier`,
  `UC.maliciousGMWCircuitFamilyOfHCom2_execCut_admissible_witness_of_syncBarrier`,
  `UC.maliciousGMWCircuitFamilyOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMWCircuitFamilyOfHCom2`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2`: `Profile.execCut`
  execution-cap lifting, emulation, and closed ideal/real execution PPT.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC composition and emulation.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]:
  multi-party Boolean-circuit evaluation over authenticated shares.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Sections 7.5.2.3–7.5.4: multi-party circuit evaluation and malicious security background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, composed protocol, simulator, error bound, and UC profiles -/

/-- Statically routed real-world network word port of `maliciousGMWCircuitFamilyProtocolOfHCom2`
for fixed `n ≥ 1` (`[NeZero n]`), pairing `sfeFamilyPartyPort n` with the outer `Unit` hybrid
channel and `authGMWOfHCom2RealNetPort n`. -/
noncomputable abbrev maliciousGMWCircuitFamilyOfHCom2RealNetPort (n : ℕ) [NeZero n] :=
  maliciousGMWCircuitFamilyComposeRealNetPort n (authGMWOfHCom2RealNetPort n)

/-- Uniform circuit-family `n`-party malicious GMW protocol over `(fHCom2Word, fHComMulWord)`,
composing `maliciousGMWCircuitFamilyHybrid n wIn wOut C` with
`authGMWWordProtocolOfHCom2 n (gmwCircuitFamilyCap n wIn wOut C)`. -/
@[expose] def maliciousGMWCircuitFamilyProtocolOfHCom2 (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) :=
  maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C (authGMWWordProtocolOfHCom2 n)

/-- Composed simulator for `maliciousGMWCircuitFamilyProtocolOfHCom2` against `fsfeCircuitFamily`,
layering `maliciousGMWCircuitFamilySim` over `UC.hybridSim` of `compSim (authGMWSimWord n cap)`
with `authGMWWordSimOfHCom2 n cap` at capacity `cap = gmwCircuitFamilyCap`. -/
@[expose] def maliciousGMWCircuitFamilySimOfHCom2 (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Adversary n (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealR n))
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n) :=
  maliciousGMWCircuitFamilyComposeSim n wIn wOut C fun cap =>
    UC.compSim (authGMWSimWord n cap) (authGMWWordSimOfHCom2 n cap)

/-- Distinguishing-advantage error bound of `maliciousGMWCircuitFamilyProtocolOfHCom2` against
`fsfeCircuitFamily`, summing the `authGMWWordProtocolOfHCom2` statistical commitment error and the
`authGMWWordProtocol` statistical error at `gmwCircuitFamilyCap n wIn wOut C`. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfHCom2Err (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ : ℕ) : ℝ≥0 :=
  ((n * authGMWMultiCap n (gmwCircuitFamilyCap n wIn wOut C) κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
    authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C) κ

/-- Asymptotic computational UC source for `maliciousGMWCircuitFamilyProtocolOfHCom2` over
`maliciousGMWCircuitFamilyOfHCom2RealNetPort n`, gating real-world adversaries by
`SteadyAdversaryAdmissible`. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfHCom2Source (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR :=
  maliciousGMWCircuitFamilySteadySource n (authGMWOfHCom2RealNetPort n) ctl

/-- Concrete `RuntimeBudget`-indexed computational UC source for
`maliciousGMWCircuitFamilyProtocolOfHCom2` over `maliciousGMWCircuitFamilyOfHCom2RealNetPort n` with
reply-cap floor `0`. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfHCom2RuntimeSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR
      Computational.RuntimeBudget :=
  maliciousGMWCircuitFamilySteadyRuntimeSource n (authGMWOfHCom2RealNetPort n) ctl

/-- Hardened `Profile.execCut` UC source for `maliciousGMWCircuitFamilyProtocolOfHCom2` over
`maliciousGMWCircuitFamilyOfHCom2RealNetPort n`, enforcing polynomial-time request-cost bounds on
environments. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfHCom2ExecCutSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR :=
  maliciousGMWCircuitFamilySteadyExecCutSource n (authGMWOfHCom2RealNetPort n) ctl

/-- `dummyAdversary` is eligible in `maliciousGMWCircuitFamilyOfHCom2Source` over
`maliciousGMWCircuitFamilyOfHCom2RealNetPort n`. -/
theorem maliciousGMWCircuitFamilyOfHCom2Source_eligible_dummy (n : ℕ) [NeZero n] :
    (maliciousGMWCircuitFamilyOfHCom2Source n
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort n)).Eligible
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) (dummyAdversary n _ _) :=
  maliciousGMWCircuitFamilySteadySource_eligible_dummy n (authGMWOfHCom2RealNetPort n)

private def ofHCom2Spec (n : ℕ) [NeZero n] :
    MaliciousGMWCircuitFamilySteadySpec n (authGMWOfHCom2CompNetPort n)
      (authGMWWordProtocolOfHCom2 n)
      (fun cap => UC.compSim (authGMWSimWord n cap) (authGMWWordSimOfHCom2 n cap))
      (fun cap κ => ((n * authGMWMultiCap n cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
        authGMWWordErr n cap κ) where
  sim_isPPT hcap := authGMWSimWordOfHCom2_isPPT n (ComputableInPolyTime.unary_to_binary.comp hcap)
  advantage_le cap Cset Z κ z :=
    (advantage_authGMWWordProtocolOfHCom2_fAuthGMWWord_compSim_le n cap (dummyAdversary n _ _)
      Cset Z κ z).trans (add_le_add le_rfl (corruptErr_le_authGMWWordErr cap Cset κ))

/-! ### Statistical advantage bounds and negligibility -/

/-- Pointwise distinguishing-advantage bound for `maliciousGMWCircuitFamilyProtocolOfHCom2` with
the dummy adversary against `fsfeCircuitFamily` with `maliciousGMWCircuitFamilySimOfHCom2`. -/
theorem advantage_maliciousGMWCircuitFamilyOfHCom2_dummy_le (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealR n)))
    (κ : ℕ) (z : List Bool) :
    UC.advantage (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) Cset Z κ z ≤
      ((n * authGMWMultiCap n (gmwCircuitFamilyCap n wIn wOut C) κ : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
        (gmwCircuitFamilyCap n wIn wOut C κ : ℝ≥0) *
          ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  (advantage_maliciousGMWCircuitFamilyCompose_dummy_eq n wIn wOut C _ _ Cset Z κ z).trans_le
    (advantage_authGMWWordProtocolOfHCom2_fAuthGMWWord_compSim_le n _ (dummyAdversary n _ _)
      Cset _ κ z)

/-- Pointwise distinguishing-advantage bound for `maliciousGMWCircuitFamilyProtocolOfHCom2` with
any (possibly unbounded) real-world adversary `A` and composed simulator
`compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A`, preserving the tighter
`Cset`-dependent bound of `advantage_maliciousGMWCircuitFamilyOfHCom2_dummy_le` (whose `authGMW`
term vanishes at `Cset = ∅` and `Cset = Finset.univ`). -/
theorem advantage_maliciousGMWCircuitFamilyOfHCom2_compSim_le (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    UC.advantage (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        A (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A) Cset Z κ z ≤
      ((n * authGMWMultiCap n (gmwCircuitFamilyCap n wIn wOut C) κ : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
        (gmwCircuitFamilyCap n wIn wOut C κ : ℝ≥0) *
          ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  (UC.advantage_compSim ..).trans_le
    (advantage_maliciousGMWCircuitFamilyOfHCom2_dummy_le n wIn wOut C Cset _ κ z)

/-- The distinguishing error `maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C` is `Negligible`
whenever `gmwCircuitFamilyCap n wIn wOut C` is `PolynomiallyBounded`. -/
theorem negligible_maliciousGMWCircuitFamilyOfHCom2Err (n : ℕ) {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n wIn wOut C)) :
    Negligible (maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C) :=
  (negligible_authGMWOfHCom2_err n hcap).add (negligible_authGMWWordErr n hcap)

/-! ### Uniform strict PPT for the composed protocol and simulators -/

section Uniform

variable (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR}
include hwIn hC

/-- **Uniform strict-PPT theorem for `maliciousGMWCircuitFamilyProtocolOfHCom2`:** for every fixed
`n ≥ 1` (`[NeZero n]`), uniform polynomial-time `wIn : ℕ → ℕ`, and uniform polynomial-time circuit
family `C`, `maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C` satisfies `Protocol.IsPPT`
against `(sfeFamilyPartyPort n, WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
(authGMWOfHCom2RealNetPort n))`. -/
theorem maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT :
    (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfHCom2RealNetPort n)) :=
  maliciousGMWCircuitFamilyComposeProtocol_isPPT n C hwIn hC
    (authGMWWordProtocolOfHCom2_isPPT n (computableInPolyTime_gmwCircuitFamilyCap n hwIn hC))

/-- **Uniform strict-PPT dummy simulator:** `maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C`
satisfies `Adversary.IsPPT` over `sfeFamilyIdealNetPort n` and
`maliciousGMWCircuitFamilyOfHCom2RealNetPort n`, reusing `authGMWSimWordOfHCom2_isPPT` and
`maliciousGMWCircuitFamilyComposeSim_isPPT`. -/
theorem maliciousGMWCircuitFamilySimOfHCom2_isPPT :
    (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort n) (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) :=
  maliciousGMWCircuitFamilyComposeSim_isPPT n C hwIn hC
    (authGMWSimWordOfHCom2_isPPT n (computableInPolyTime_gmwCircuitFamilyCap n hwIn hC))

/-- Every `SteadyAdversaryAdmissible` real-world adversary `A` over
`maliciousGMWCircuitFamilyOfHCom2RealNetPort n` compiles via
`maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C` to a uniform strict-PPT simulator against
`sfeFamilyIdealNetPort n` (via `SteadyAdversaryAdmissible.isPPT_compSim`). -/
theorem isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2
    (hA : SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) ctl A) :
    (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort n) ctl :=
  hA.isPPT_compSim (maliciousGMWCircuitFamilySimOfHCom2_isPPT n C hwIn hC)

/-! ### Concrete `RuntimeBudget` and asymptotic `EmulatesOn` realizations -/

/-- Intermediate step of `#1212` (fixed `n ≥ 1`, static-corruption, pull-based word-port UC over
pairwise `(fHCom2Word, fHComMulWord)` with synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts inherited from `authGMWHybridWord` and `multiHComHybridWord`, not
`BoundedEmulation` or ITM UC `[Canetti2020]`, `#5293`, `#10521`): concrete
`RuntimeBudget`-indexed dummy-adversary witness for `maliciousGMWCircuitFamilyProtocolOfHCom2`
against `fsfeCircuitFamily` (uniform in `(hwIn, hC)`). -/
theorem maliciousGMWCircuitFamilyOfHCom2_dummy_concreteWitness_of_syncBarrier :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfHCom2RuntimeSource n
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort n))
      (maliciousGMWCircuitFamilyRuntimeTarget n
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C)
      (fun _ b => b) (fun κ _ => maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C κ) :=
  (ofHCom2Spec n).dummy_concreteWitness C hwIn hC

/-- Intermediate step of `#1212` (fixed `n ≥ 1`, static-corruption, pull-based word-port UC over
pairwise `(fHCom2Word, fHComMulWord)` with synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts inherited from `authGMWHybridWord` and `multiHComHybridWord`; restricted to
`SteadyAdversaryAdmissible` `#5293` and uncapped environments `#10521`, not `BoundedEmulation` or
ITM UC `[Canetti2020]`): concrete `RuntimeBudget`-indexed witness for
`maliciousGMWCircuitFamilyProtocolOfHCom2` against `fsfeCircuitFamily`. -/
theorem maliciousGMWCircuitFamilyOfHCom2_concreteWitness_of_syncBarrier
    (hA : (maliciousGMWCircuitFamilyOfHCom2Source n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfHCom2RuntimeSource n ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A)
      (fun _ b => b) (fun κ _ => maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C κ) :=
  (ofHCom2Spec n).concreteWitness C hwIn hC ctl hA

/-- Intermediate step of `#1212` (not `BoundedEmulation`, unrestricted `Computational.Realizes`, or
ITM UC `[Canetti2020]`): **uniform concrete `Computational.ConcreteEmulates` of
`fsfeCircuitFamily` over `(fHCom2Word, fHComMulWord)`** across fixed `n ≥ 1`, uniform circuit
family `(hwIn, hC)`, and control port `ctl`, subject to `SteadyAdversaryAdmissible` (`#5293`),
synchronous-barrier and implicit-broadcast hybrid handlers/transcripts (`authGMWHybridWord`,
`multiHComHybridWord`), and uncapped runtime-budget environments (`#10521`), with error
`maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C`. -/
theorem maliciousGMWCircuitFamilyOfHCom2_concreteEmulates_of_syncBarrier :
    Computational.ConcreteEmulates
      (maliciousGMWCircuitFamilyOfHCom2RuntimeSource n ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ b => b) (fun κ _ => maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C κ) :=
  (ofHCom2Spec n).concreteEmulates C hwIn hC ctl

/-- Intermediate step of `#1212` (fixed `n ≥ 1`, static-corruption, pull-based word-port UC over
pairwise `(fHCom2Word, fHComMulWord)` with synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts inherited from `authGMWHybridWord` and `multiHComHybridWord` and uncapped
`Profile.all` `#10521`, not `BoundedEmulation` or ITM UC `[Canetti2020]`): asymptotic
dummy-adversary witness for `maliciousGMWCircuitFamilyProtocolOfHCom2` emulating `fsfeCircuitFamily`
over `maliciousGMWCircuitFamilyOfHCom2RealNetPort n`. -/
theorem maliciousGMWCircuitFamilyOfHCom2_dummy_witness_of_syncBarrier :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort n)
      (maliciousGMWCircuitFamilyOfHCom2Source n (maliciousGMWCircuitFamilyOfHCom2RealNetPort n))
      (maliciousGMWCircuitFamilyTarget n _ _)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) :=
  (ofHCom2Spec n).dummy_witness C hwIn hC (negligible_maliciousGMWCircuitFamilyOfHCom2Err n C)

/-- Intermediate step of `#1212` (fixed `n ≥ 1`, static-corruption, pull-based word-port UC over
pairwise `(fHCom2Word, fHComMulWord)` with synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts inherited from `authGMWHybridWord` and `multiHComHybridWord`; restricted to
`SteadyAdversaryAdmissible` `#5293` and uncapped `Profile.all` `#10521`, not `BoundedEmulation` or
ITM UC `[Canetti2020]`): asymptotic emulation witness for `maliciousGMWCircuitFamilyProtocolOfHCom2`
against `fsfeCircuitFamily`. -/
theorem maliciousGMWCircuitFamilyOfHCom2_witness_of_syncBarrier
    (hA : (maliciousGMWCircuitFamilyOfHCom2Source n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2Source n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A) :=
  (ofHCom2Spec n).witness C hwIn hC ctl (negligible_maliciousGMWCircuitFamilyOfHCom2Err n C) hA

/-- Intermediate step of `#1212` (not unrestricted `Computational.Realizes`, `BoundedEmulation`, or
ITM UC `[Canetti2020]`): **uniform asymptotic `Computational.EmulatesOn` of `fsfeCircuitFamily`
directly over `(fHCom2Word, fHComMulWord)`** under `maliciousGMWCircuitFamilyOfHCom2Source` and
`maliciousGMWCircuitFamilyTarget` across all uniform circuit families `(hwIn, hC)`, subject to
fixed `n ≥ 1`, static corruption, synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts (`authGMWHybridWord`, `multiHComHybridWord`), `SteadyAdversaryAdmissible`
(`#5293`), and uncapped environments (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfHCom2_emulatesOn_admissible_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2Source n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  (ofHCom2Spec n).emulatesOn C hwIn hC ctl (negligible_maliciousGMWCircuitFamilyOfHCom2Err n C)

/-! ### `Profile.execCut` execution-cap lifting, emulation, and closed execution PPT -/

/-- Intermediate step of `#1212` (fixed `n ≥ 1`, static-corruption, pull-based word-port UC over
pairwise `(fHCom2Word, fHComMulWord)` with synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts inherited from `authGMWHybridWord` and `multiHComHybridWord`,
`SteadyAdversaryAdmissible` `#5293`, and uniform `HasPolyRequestCost` environments `#10521`, not
`BoundedEmulation` or ITM UC `[Canetti2020]`): `Profile.execCut` dummy-adversary witness for
`maliciousGMWCircuitFamilyProtocolOfHCom2` against `fsfeCircuitFamily`. -/
theorem maliciousGMWCircuitFamilyOfHCom2_execCut_dummy_witness_of_syncBarrier :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort n)
      (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort n))
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) :=
  (ofHCom2Spec n).execCut_dummy_witness C hwIn hC
    (negligible_maliciousGMWCircuitFamilyOfHCom2Err n C)

/-- Intermediate step of `#1212` (fixed `n ≥ 1`, static-corruption, pull-based word-port UC over
pairwise `(fHCom2Word, fHComMulWord)` with synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts inherited from `authGMWHybridWord` and `multiHComHybridWord`,
`SteadyAdversaryAdmissible` `#5293`, and uniform `HasPolyRequestCost` environments `#10521`, not
`BoundedEmulation` or ITM UC `[Canetti2020]`): `Profile.execCut` emulation witness for
`maliciousGMWCircuitFamilyProtocolOfHCom2` against `fsfeCircuitFamily`. -/
theorem maliciousGMWCircuitFamilyOfHCom2_execCut_admissible_witness_of_syncBarrier
    (hA : (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A) :=
  (ofHCom2Spec n).execCut_witness C hwIn hC ctl
    (negligible_maliciousGMWCircuitFamilyOfHCom2Err n C) hA

/-- Intermediate step of `#1212` (not unrestricted `Computational.Realizes`, `BoundedEmulation`, or
ITM UC `[Canetti2020]`): **uniform `Profile.execCut` `Computational.EmulatesOn`** of
`fsfeCircuitFamily` under `maliciousGMWCircuitFamilyOfHCom2ExecCutSource` and
`maliciousGMWCircuitFamilyExecCutTarget` across every uniform circuit family `(hwIn, hC)`, subject
to fixed `n ≥ 1`, static corruption, synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts (`authGMWHybridWord`, `multiHComHybridWord`), `SteadyAdversaryAdmissible`
(`#5293`), and uniform `HasPolyRequestCost` environments (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  (ofHCom2Spec n).emulatesOn_execCut C hwIn hC ctl
    (negligible_maliciousGMWCircuitFamilyOfHCom2Err n C)

/-- Closed ideal-world execution of `fsfeCircuitFamily` with the composed simulator
`compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A` is `IsPPT encBool` (`#10521`,
`#5293`) for every `SteadyAdversaryAdmissible` adversary `A` and every `execCut`-tested strict-PPT
environment `Z` (`HasPolyRequestCost`). -/
theorem isPPT_ideal_exec_maliciousGMWCircuitFamilyOfHCom2
    (hA : (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n ctl).Eligible ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n ctl).Tests (sfeFamilyPartyPort n) ctl A
      Cset Z) :
    IsPPT encBool (fun κ z =>
      UC.exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost n C
    (ComputableInPolyTime.unary_to_binary.comp hwIn) hC
    (maliciousGMWCircuitFamilySimOfHCom2_isPPT n C hwIn hC)
    hA.1 hA.2.requestCostBounded Cset hZ.1 hZ.2

variable (hA : A.IsPPT (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) ctl A)
  (Cset : Finset (Fin n))
include hA hcostA

/-- Lift `maliciousGMWCircuitFamilyProtocolOfHCom2`'s execution cap over any strict-PPT,
cost-bounded adversary `A` (`AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible`)
and any polynomial-time request-cost bounded environment `Z`. -/
theorem execCap_maliciousGMWCircuitFamilyProtocolOfHCom2_of_cost
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfHCom2RealNetPort n))
      ctl (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C) A Cset Z :=
  execCap_sfeFamily_of_cost n (maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT n C hwIn hC)
    hA hcostA Cset hZ

/-- Closed real-world execution of `maliciousGMWCircuitFamilyProtocolOfHCom2` with any strict-PPT,
cost-bounded adversary `A` (`AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible`,
`#5293`) and any `HasPolyRequestCost` strict-PPT environment `Z` (`#10521`) is `IsPPT encBool`. -/
theorem isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool
      (fun κ z => UC.exec (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C) A Cset Z κ z) :=
  isPPT_real_exec_sfeFamily_of_cost n (maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT n C hwIn hC)
    hA hcostA Cset hZ hcostZ

end Uniform

end Cslib.Crypto.Protocols.UC

end
