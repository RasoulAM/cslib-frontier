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
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Simulator
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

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
  and unconditional synchronous `MultiHComNetQ.abort` / `MultiHComHybridWordState.setAbortAll`),
  not an explicit `fbc` subroutine.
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

open Cslib.Circuits Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, composed protocol, simulator, error bound, and UC profiles -/

/-- Statically routed real-world network word port of `maliciousGMWCircuitFamilyProtocolOfHCom2`
for fixed `n ≥ 1` (`[NeZero n]`), pairing `sfeFamilyPartyPort n` with the outer `Unit` hybrid
channel and `authGMWOfHCom2RealNetPort n`. -/
noncomputable abbrev maliciousGMWCircuitFamilyOfHCom2RealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealR n)) :=
  WordPort.sum (sfeFamilyPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfHCom2RealNetPort n))

/-- Uniform circuit-family `n`-party malicious GMW protocol over `(fHCom2Word, fHComMulWord)`,
composing `maliciousGMWCircuitFamilyHybrid n wIn wOut C` with
`authGMWWordProtocolOfHCom2 n (gmwCircuitFamilyCap n wIn wOut C)`. -/
@[expose] def maliciousGMWCircuitFamilyProtocolOfHCom2 (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) :=
  UC.compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
    (authGMWWordProtocolOfHCom2 n (gmwCircuitFamilyCap n wIn wOut C))

/-- Composed simulator for `maliciousGMWCircuitFamilyProtocolOfHCom2` against `fsfeCircuitFamily`,
layering `maliciousGMWCircuitFamilySim` over `UC.hybridSim` of `compSim (authGMWSimWord n cap)`
with `authGMWWordSimOfHCom2 n cap` at capacity `cap = gmwCircuitFamilyCap`. -/
@[expose] def maliciousGMWCircuitFamilySimOfHCom2 (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Adversary n
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealR n))
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n) :=
  UC.compSim (maliciousGMWCircuitFamilySim n wIn wOut C)
    (UC.hybridSim
      (UC.compSim (authGMWSimWord n (gmwCircuitFamilyCap n wIn wOut C))
        (authGMWWordSimOfHCom2 n (gmwCircuitFamilyCap n wIn wOut C))))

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
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR where
  network := maliciousGMWCircuitFamilyOfHCom2RealNetPort n
  adversary := SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) ctl
  tester _ _ _ := True

/-- Concrete `RuntimeBudget`-indexed computational UC source for
`maliciousGMWCircuitFamilyProtocolOfHCom2` over `maliciousGMWCircuitFamilyOfHCom2RealNetPort n` with
reply-cap floor `0`. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfHCom2RuntimeSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
    (maliciousGMWCircuitFamilyOfHCom2Source n ctl) (fun _ => 0)

/-- Hardened `Profile.execCut` UC source for `maliciousGMWCircuitFamilyProtocolOfHCom2` over
`maliciousGMWCircuitFamilyOfHCom2RealNetPort n`, enforcing polynomial-time request-cost bounds on
environments. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfHCom2ExecCutSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR :=
  { maliciousGMWCircuitFamilyOfHCom2Source n ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z }

/-- `dummyAdversary` is eligible in `maliciousGMWCircuitFamilyOfHCom2Source` over
`maliciousGMWCircuitFamilyOfHCom2RealNetPort n`. -/
theorem maliciousGMWCircuitFamilyOfHCom2Source_eligible_dummy (n : ℕ) [NeZero n] :
    (maliciousGMWCircuitFamilyOfHCom2Source n
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort n)).Eligible
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n (maliciousGMWCircuitFamilyOfHCom2RealNetPort n),
    steadyAdversaryAdmissible_dummy n (maliciousGMWCircuitFamilyOfHCom2RealNetPort n)⟩

/-! ### Uniform strict PPT for the composed protocol and simulators -/

/-- **Uniform strict-PPT theorem for `maliciousGMWCircuitFamilyProtocolOfHCom2`:** for every fixed
`n ≥ 1` (`[NeZero n]`), uniform polynomial-time `wIn : ℕ → ℕ`, and uniform polynomial-time circuit
family `C`, `maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C` satisfies `Protocol.IsPPT`
against `(sfeFamilyPartyPort n, WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
(authGMWOfHCom2RealNetPort n))`. -/
theorem maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfHCom2RealNetPort n)) := by
  let hcapBin := computableInPolyTime_gmwCircuitFamilyCap n hwIn hC
  let hcapUn := computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC
  let nq := authGMWOfHCom2RealNetPort n
  let a := (maliciousGMWCircuitFamilyHybridCert n C hwIn hC).hybridWrap (nq := nq)
  have hD : Protocol.IsPPT
      (fun κ Cset => UC.corruptRouter Cset
        (authGMWWordProtocolOfHCom2 n (gmwCircuitFamilyCap n wIn wOut C) κ Cset))
      (authGMWPartyPort n) nq :=
    (authGMWWordProtocolOfHCom2_isPPT n hcapBin).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort n))
  refine a.isPPT_comp_of_steady_cost hD (fun p b w => ?_)
    (fun p w =>
      (2 * gmwCircuitFamilyCap n wIn wOut C p.secParam + n) *
        (5 * gmwCircuitFamilyCap n wIn wOut C p.secParam + 4 * n + 10) +
      ((nq.query (nq.queryDecoder.decode w.tail)).length + 1)) ?_ fun p req st => ?_
  · simp [a, PPTCertificate.hybridWrap, PPTCertificate.hybridWrapWith,
      PPTCertificate.hybridWrapWithEquiv, growth_maliciousGMWCircuitFamilyHybridCert]
  · have hq := nq.queryDecoder.computableInPolyTime.encoding_comp
    have hκ := encPPTParam_secParam_polyTime n .id'
    have hM := hcapUn.comp hκ
    realize_ppt
  · rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
    · dsimp only [maliciousGMWCircuitFamilyHybrid] at st ⊢
      have hp : OracleComp.IsCostBounded
          (WordInterface.protocol (authGMWPartyPort n) nq).requestCost
          (UC.liftParty (NetQ := AuthGMWOfHCom2RealQ n) (NetR := AuthGMWOfHCom2RealR n)
            ((maliciousGMWCircuitFamilyHybridHandle n wIn wOut C p.secParam
              (.inl ((sfeFamilyPartyPort n).queryDecoder.decode w))).run st))
          ((2 * gmwCircuitFamilyCap n wIn wOut C p.secParam + n) *
            (5 * gmwCircuitFamilyCap n wIn wOut C p.secParam + 4 * n + 10)) :=
        isCostBounded_liftParty nq
          (maliciousGMWCircuitFamilyHybrid_isCostBounded n wIn wOut C p.secParam
            (.inl ((sfeFamilyPartyPort n).queryDecoder.decode w)) st)
      exact hp.mono (Nat.le_add_right _ _)
    · change OracleComp.IsCostBounded
        (WordInterface.protocol (authGMWPartyPort n) nq).requestCost
        ((UC.hybridWrap (NQ := AuthGMWOfHCom2RealQ n) (NR := AuthGMWOfHCom2RealR n)
          (maliciousGMWCircuitFamilyHybrid n wIn wOut C p.secParam p.corrupted)).handle
          (.inr (Decoder.sum Decoder.unit nq.queryDecoder |>.decode w)) |>.run st) _
      dsimp only [UC.hybridWrap, UC.hybridWrapWith, Decoder.sum]
      cases w.headD false
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [maliciousGMWCircuitFamilyHybrid] at st ⊢
        change OracleComp.IsCostBounded _
          (UC.liftParty (NetQ := AuthGMWOfHCom2RealQ n) (NetR := AuthGMWOfHCom2RealR n)
            ((fun x : Unit × (Fin n → Bool) => (Sum.inl x.1, x.2)) <$>
              ((maliciousGMWCircuitFamilyHybridHandle n wIn wOut C p.secParam
                (.inr (Decoder.unit.decode w.tail))).run st))) _
        rw [UC.liftParty, OracleComp.interpret_map, OracleComp.isCostBounded_map_iff]
        exact (isCostBounded_liftParty nq
          (maliciousGMWCircuitFamilyHybrid_isCostBounded n wIn wOut C p.secParam
            (.inr (Decoder.unit.decode w.tail)) st)).mono (Nat.le_add_right _ _)
      · simp only [↓reduceIte]
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query (spec := probOracleSpec _)
            (cost := (WordInterface.protocol (authGMWPartyPort n) nq).requestCost)
            (.inr (.inr (nq.queryDecoder.decode w.tail))))).mono (Nat.le_add_left _ _)

/-- **Uniform strict-PPT dummy simulator:** `maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C`
satisfies `Adversary.IsPPT` over `sfeFamilyIdealNetPort n` and
`maliciousGMWCircuitFamilyOfHCom2RealNetPort n`, reusing
`steadyAdversaryAdmissible_authGMWWordSimOfHCom2`, `isPPT_compSim_authGMWSimWord`,
`Adversary.IsPPT.hybridSim`, and `isPPT_compSim_maliciousGMWCircuitFamilySim`. -/
theorem maliciousGMWCircuitFamilySimOfHCom2_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort n) (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) := by
  let hcapBin := computableInPolyTime_gmwCircuitFamilyCap n hwIn hC
  have hSub : (UC.compSim (authGMWSimWord n (gmwCircuitFamilyCap n wIn wOut C))
      (authGMWWordSimOfHCom2 n (gmwCircuitFamilyCap n wIn wOut C))).IsPPT
      (authGMWIdealNetPort n) (authGMWOfHCom2RealNetPort n) :=
    isPPT_compSim_authGMWSimWord n hcapBin
      (steadyAdversaryAdmissible_authGMWWordSimOfHCom2 n hcapBin)
  exact isPPT_compSim_maliciousGMWCircuitFamilySim n C hwIn hC
    (maliciousGMWCircuitFamilyOfHCom2RealNetPort n)
    (hSub.hybridSim (sfeFamilyPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit))

/-- Every `SteadyAdversaryAdmissible` real-world adversary `A` over
`maliciousGMWCircuitFamilyOfHCom2RealNetPort n` compiles via
`maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C` to a uniform strict-PPT simulator against
`sfeFamilyIdealNetPort n` (via `SteadyAdversaryAdmissible.isPPT_compSim`). -/
theorem isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2 (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) ctl A) :
    (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort n) ctl :=
  hA.isPPT_compSim (maliciousGMWCircuitFamilySimOfHCom2_isPPT n C hwIn hC)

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
          ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  let cap := gmwCircuitFamilyCap n wIn wOut C
  let S_hcom2 := authGMWWordSimOfHCom2 n cap
  let S_auth := authGMWSimWord n cap
  let ρ := maliciousGMWCircuitFamilyHybrid n wIn wOut C
  let Z' := UC.absorbHybrid Cset ρ Z
  have h1 : UC.advantage (UC.compose ρ (authGMWWordProtocolOfHCom2 n cap))
      (UC.compose ρ (authGMWWordProtocol n cap)) (dummyAdversary n _ _) (UC.hybridSim S_hcom2)
      Cset Z κ z ≤
      ((n * authGMWMultiCap n cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
    rw [UC.advantage_compose]
    simpa [UC.advantage, UC.exec_compSim, UC.absorbAdversary_dummy] using
      advantage_authGMWWordProtocolOfHCom2_compSim_le n cap (dummyAdversary n _ _) Cset Z' κ z
  have h2 : UC.advantage (UC.compose ρ (authGMWWordProtocol n cap))
      (UC.compose ρ (fAuthGMWWord n cap).toProtocol)
      (UC.hybridSim S_hcom2) (UC.hybridSim (UC.compSim S_auth S_hcom2)) Cset Z κ z ≤
      (cap κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
    rw [UC.advantage, UC.eval_exec_compose_hybridSim, UC.eval_exec_compose_hybridSim]
    exact advantage_authGMWWord_compSim_le n cap S_hcom2 Cset Z' κ z
  have h3 : (UC.exec (fsfeCircuitFamily n wIn wOut C).toProtocol
      (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) Cset Z κ z).eval =
      (UC.exec (UC.compose ρ (fAuthGMWWord n cap).toProtocol)
        (UC.hybridSim (UC.compSim S_auth S_hcom2)) Cset Z κ z).eval :=
    (eval_exec_maliciousGMWCircuitFamily_compSim_eq n wIn wOut C
      (UC.hybridSim (UC.compSim S_auth S_hcom2)) Cset Z κ z).symm
  calc UC.advantage (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) Cset Z κ z
      = UC.advantage (UC.compose ρ (authGMWWordProtocolOfHCom2 n cap))
          (UC.compose ρ (fAuthGMWWord n cap).toProtocol)
          (dummyAdversary n _ _) (UC.hybridSim (UC.compSim S_auth S_hcom2)) Cset Z κ z := by
        simp only [UC.advantage, maliciousGMWCircuitFamilyProtocolOfHCom2, h3]
        rfl
    _ ≤ UC.advantage (UC.compose ρ (authGMWWordProtocolOfHCom2 n cap))
          (UC.compose ρ (authGMWWordProtocol n cap))
          (dummyAdversary n _ _) (UC.hybridSim S_hcom2) Cset Z κ z +
        UC.advantage (UC.compose ρ (authGMWWordProtocol n cap))
          (UC.compose ρ (fAuthGMWWord n cap).toProtocol)
          (UC.hybridSim S_hcom2) (UC.hybridSim (UC.compSim S_auth S_hcom2)) Cset Z κ z :=
        UC.advantage_triangle _ _ _ _ _ _ Cset Z κ z
    _ ≤ _ := add_le_add h1 h2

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
          ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [UC.advantage_compSim]
  exact advantage_maliciousGMWCircuitFamilyOfHCom2_dummy_le n wIn wOut C Cset
    (UC.absorbAdversary Cset A Z) κ z

/-- The distinguishing error `maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C` is `Negligible`
whenever `gmwCircuitFamilyCap n wIn wOut C` is `PolynomiallyBounded`. -/
theorem negligible_maliciousGMWCircuitFamilyOfHCom2Err (n : ℕ) {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n wIn wOut C)) :
    Negligible (maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C) :=
  (negligible_authGMWOfHCom2_err n hcap).add (negligible_authGMWWordErr n hcap)

/-! ### Concrete `RuntimeBudget` and asymptotic `EmulatesOn` realizations -/

/-- Intermediate step of `#1212` (fixed `n ≥ 1`, static-corruption, pull-based word-port UC over
pairwise `(fHCom2Word, fHComMulWord)` with synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts inherited from `authGMWHybridWord` and `multiHComHybridWord`, not
`BoundedEmulation` or ITM UC `[Canetti2020]`, `#5293`, `#10521`): concrete
`RuntimeBudget`-indexed dummy-adversary witness for `maliciousGMWCircuitFamilyProtocolOfHCom2`
against `fsfeCircuitFamily` (uniform in `(hwIn, hC)`). -/
theorem maliciousGMWCircuitFamilyOfHCom2_dummy_concreteWitness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfHCom2RuntimeSource n
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort n))
      (maliciousGMWCircuitFamilyRuntimeTarget n
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C)
      (fun _ b => b) (fun κ _ => maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C κ) where
  eligible := ⟨maliciousGMWCircuitFamilySimOfHCom2_isPPT n C hwIn hC, trivial⟩
  carry _ _ _ _ _ hZ := ⟨hZ.1, Nat.zero_le _, hZ.2.2⟩
  bound κ _ Cset Z draw _ :=
    Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z =>
      (advantage_maliciousGMWCircuitFamilyOfHCom2_dummy_le n wIn wOut C Cset Z κ z).trans
        (add_le_add le_rfl (corruptErr_le_authGMWWordErr _ Cset κ))

/-- Intermediate step of `#1212` (fixed `n ≥ 1`, static-corruption, pull-based word-port UC over
pairwise `(fHCom2Word, fHComMulWord)` with synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts inherited from `authGMWHybridWord` and `multiHComHybridWord`; restricted to
`SteadyAdversaryAdmissible` `#5293` and uncapped environments `#10521`, not `BoundedEmulation` or
ITM UC `[Canetti2020]`): concrete `RuntimeBudget`-indexed witness for
`maliciousGMWCircuitFamilyProtocolOfHCom2` against `fsfeCircuitFamily`. -/
theorem maliciousGMWCircuitFamilyOfHCom2_concreteWitness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyOfHCom2Source n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfHCom2RuntimeSource n ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A)
      (fun _ b => b) (fun κ _ => maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C κ) where
  eligible := ⟨isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2 n C hwIn hC ctl hA.2, trivial⟩
  carry _ _ _ _ _ hZ := ⟨hZ.1, Nat.zero_le _, hZ.2.2⟩
  bound κ _ Cset Z draw _ :=
    Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z =>
      (advantage_maliciousGMWCircuitFamilyOfHCom2_compSim_le n wIn wOut C A Cset Z κ z).trans
        (add_le_add le_rfl (corruptErr_le_authGMWWordErr _ Cset κ))

/-- Intermediate step of `#1212` (not `BoundedEmulation`, unrestricted `Computational.Realizes`, or
ITM UC `[Canetti2020]`): **uniform concrete `Computational.ConcreteEmulates` of
`fsfeCircuitFamily` over `(fHCom2Word, fHComMulWord)`** across fixed `n ≥ 1`, uniform circuit
family `(hwIn, hC)`, and control port `ctl`, subject to `SteadyAdversaryAdmissible` (`#5293`),
synchronous-barrier and implicit-broadcast hybrid handlers/transcripts (`authGMWHybridWord`,
`multiHComHybridWord`), and uncapped runtime-budget environments (`#10521`), with error
`maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C`. -/
theorem maliciousGMWCircuitFamilyOfHCom2_concreteEmulates_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (maliciousGMWCircuitFamilyOfHCom2RuntimeSource n ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ b => b) (fun κ _ => maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C κ) :=
  fun _ hA => ⟨UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) _,
    maliciousGMWCircuitFamilyOfHCom2_concreteWitness_of_syncBarrier n C hwIn hC ctl hA⟩

/-- Intermediate step of `#1212` (fixed `n ≥ 1`, static-corruption, pull-based word-port UC over
pairwise `(fHCom2Word, fHComMulWord)` with synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts inherited from `authGMWHybridWord` and `multiHComHybridWord` and uncapped
`Profile.all` `#10521`, not `BoundedEmulation` or ITM UC `[Canetti2020]`): asymptotic
dummy-adversary witness for `maliciousGMWCircuitFamilyProtocolOfHCom2` emulating `fsfeCircuitFamily`
over `maliciousGMWCircuitFamilyOfHCom2RealNetPort n`. -/
theorem maliciousGMWCircuitFamilyOfHCom2_dummy_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort n)
      (maliciousGMWCircuitFamilyOfHCom2Source n (maliciousGMWCircuitFamilyOfHCom2RealNetPort n))
      (maliciousGMWCircuitFamilyTarget n
        (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealQ n))
        (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealR n)))
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) :=
  (maliciousGMWCircuitFamilyOfHCom2_dummy_concreteWitness_of_syncBarrier n C hwIn
    hC).toWitness_runtime (.const 0) fun _ _ =>
      negligible_maliciousGMWCircuitFamilyOfHCom2Err n C
        (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC)

/-- Intermediate step of `#1212` (fixed `n ≥ 1`, static-corruption, pull-based word-port UC over
pairwise `(fHCom2Word, fHComMulWord)` with synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts inherited from `authGMWHybridWord` and `multiHComHybridWord`; restricted to
`SteadyAdversaryAdmissible` `#5293` and uncapped `Profile.all` `#10521`, not `BoundedEmulation` or
ITM UC `[Canetti2020]`): asymptotic emulation witness for `maliciousGMWCircuitFamilyProtocolOfHCom2`
against `fsfeCircuitFamily`. -/
theorem maliciousGMWCircuitFamilyOfHCom2_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyOfHCom2Source n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2Source n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A) :=
  (maliciousGMWCircuitFamilyOfHCom2_concreteWitness_of_syncBarrier n C hwIn hC ctl
    hA).toWitness_runtime (.const 0) fun _ _ =>
      negligible_maliciousGMWCircuitFamilyOfHCom2Err n C
        (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC)

/-- Intermediate step of `#1212` (not unrestricted `Computational.Realizes`, `BoundedEmulation`, or
ITM UC `[Canetti2020]`): **uniform asymptotic `Computational.EmulatesOn` of `fsfeCircuitFamily`
directly over `(fHCom2Word, fHComMulWord)`** under `maliciousGMWCircuitFamilyOfHCom2Source` and
`maliciousGMWCircuitFamilyTarget` across all uniform circuit families `(hwIn, hC)`, subject to
fixed `n ≥ 1`, static corruption, synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts (`authGMWHybridWord`, `multiHComHybridWord`), `SteadyAdversaryAdmissible`
(`#5293`), and uncapped environments (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfHCom2_emulatesOn_admissible_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2Source n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  (maliciousGMWCircuitFamilyOfHCom2_concreteEmulates_of_syncBarrier n C hwIn hC
    ctl).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_maliciousGMWCircuitFamilyOfHCom2Err n C
        (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC)

/-! ### `Profile.execCut` execution-cap lifting, emulation, and closed execution PPT -/

/-- Lift `maliciousGMWCircuitFamilyProtocolOfHCom2`'s execution cap over any strict-PPT,
cost-bounded adversary `A` (`AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible`)
and any polynomial-time request-cost bounded environment `Z`. -/
theorem execCap_maliciousGMWCircuitFamilyProtocolOfHCom2_of_cost (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfHCom2RealNetPort n)) ctl
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C) A Cset Z := by
  let hP := maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT n C hwIn hC
  exact ⟨(hA.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost Cset Z hZ,
    (hP.corruptRouter (WordPort.computable_partyIndex sfeFamilyInputPort)).replyCapOn_of_cost
      Cset _
      (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n)
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) ctl hcostA Cset Z hZ)⟩

/-- Intermediate step of `#1212` (fixed `n ≥ 1`, static-corruption, pull-based word-port UC over
pairwise `(fHCom2Word, fHComMulWord)` with synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts inherited from `authGMWHybridWord` and `multiHComHybridWord`,
`SteadyAdversaryAdmissible` `#5293`, and uniform `HasPolyRequestCost` environments `#10521`, not
`BoundedEmulation` or ITM UC `[Canetti2020]`): `Profile.execCut` dummy-adversary witness for
`maliciousGMWCircuitFamilyProtocolOfHCom2` against `fsfeCircuitFamily`. -/
theorem maliciousGMWCircuitFamilyOfHCom2_execCut_dummy_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort n)
      (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort n))
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) where
  eligible := ⟨maliciousGMWCircuitFamilySimOfHCom2_isPPT n C hwIn hC, trivial⟩
  carry Cset Z hZ :=
    (Computational.Profile.tests_execCut_iff (sfeFamilyPartyPort n) (sfeBackPort n)
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) (fsfeCircuitFamily n wIn wOut C).toProtocol
        (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) Cset Z).mpr
      ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost n C (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
        (maliciousGMWCircuitFamilySimOfHCom2_isPPT n C hwIn hC) Cset hZ.2⟩
  close Cset Z hZ :=
    (maliciousGMWCircuitFamilyOfHCom2_dummy_witness_of_syncBarrier n C hwIn hC).close
      Cset Z ⟨hZ.1, trivial⟩

/-- Intermediate step of `#1212` (fixed `n ≥ 1`, static-corruption, pull-based word-port UC over
pairwise `(fHCom2Word, fHComMulWord)` with synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts inherited from `authGMWHybridWord` and `multiHComHybridWord`,
`SteadyAdversaryAdmissible` `#5293`, and uniform `HasPolyRequestCost` environments `#10521`, not
`BoundedEmulation` or ITM UC `[Canetti2020]`): `Profile.execCut` emulation witness for
`maliciousGMWCircuitFamilyProtocolOfHCom2` against `fsfeCircuitFamily`. -/
theorem maliciousGMWCircuitFamilyOfHCom2_execCut_admissible_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A) where
  eligible := ⟨isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2 n C hwIn hC ctl hA.2, trivial⟩
  carry Cset Z hZ :=
    (Computational.Profile.tests_execCut_iff (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A) Cset Z).mpr
      ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost n C (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
        (isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2 n C hwIn hC ctl hA.2) Cset hZ.2⟩
  close Cset Z hZ :=
    (maliciousGMWCircuitFamilyOfHCom2_witness_of_syncBarrier n C hwIn hC ctl hA).close
      Cset Z ⟨hZ.1, trivial⟩

/-- Intermediate step of `#1212` (not unrestricted `Computational.Realizes`, `BoundedEmulation`, or
ITM UC `[Canetti2020]`): **uniform `Profile.execCut` `Computational.EmulatesOn`** of
`fsfeCircuitFamily` under `maliciousGMWCircuitFamilyOfHCom2ExecCutSource` and
`maliciousGMWCircuitFamilyExecCutTarget` across every uniform circuit family `(hwIn, hC)`, subject
to fixed `n ≥ 1`, static corruption, synchronous-barrier and implicit-broadcast hybrid
handlers/transcripts (`authGMWHybridWord`, `multiHComHybridWord`), `SteadyAdversaryAdmissible`
(`#5293`), and uniform `HasPolyRequestCost` environments (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  fun _ hA =>
    ⟨_, maliciousGMWCircuitFamilyOfHCom2_execCut_admissible_witness_of_syncBarrier n C hwIn hC ctl
      hA⟩

/-- Closed ideal-world execution of `fsfeCircuitFamily` with the composed simulator
`compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A` is `IsPPT encBool` (`#10521`,
`#5293`) for every `SteadyAdversaryAdmissible` adversary `A` and every `execCut`-tested strict-PPT
environment `Z` (`HasPolyRequestCost`). -/
theorem isPPT_ideal_exec_maliciousGMWCircuitFamilyOfHCom2 (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n ctl).Eligible ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n ctl).Tests (sfeFamilyPartyPort n) ctl A
      Cset Z) :
    IsPPT encBool (fun κ z =>
      UC.exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A) Cset Z κ z) := by
  have hwIn' : ComputableInPolyTime wIn encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hwIn
  have hS : (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort n) ctl :=
    isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2 n C hwIn hC ctl hA.2
  have hcaps := execCap_fsfeCircuitFamily_of_cost n C
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC) hS Cset hZ.2
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (fsfeCircuitFamily_isPPT n C hwIn' hC).toProtocol hS hZ.1 Cset hcaps.1 hcaps.2

/-- Closed real-world execution of `maliciousGMWCircuitFamilyProtocolOfHCom2` with any strict-PPT,
cost-bounded adversary `A` (`AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible`,
`#5293`) and any `HasPolyRequestCost` strict-PPT environment `Z` (`#10521`) is `IsPPT encBool`. -/
theorem isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2 (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool
      (fun κ z => UC.exec (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMWCircuitFamilyProtocolOfHCom2_of_cost n C hwIn hC ctl hA
    hcostA Cset Z hcostZ
  isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT n C hwIn hC) hA hZ Cset hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
