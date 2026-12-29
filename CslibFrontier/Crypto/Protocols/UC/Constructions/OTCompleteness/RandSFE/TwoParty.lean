/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2CircuitFamilyOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2CircuitFamilyOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2CircuitFamilyOfHComAnd
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Compose
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Two-Party Randomized Circuit-Family SFE over Malicious GMW Hybrids

Composes the exact coin-sharing protocol `randSFEHybrid 2 wRand` with all three two-party uniform
circuit-family malicious GMW protocols for the augmented deterministic family
`xorRandCircuit 2 wIn wRand wOut C`:

* `maliciousGMW2CircuitFamilyProtocolOfBitOT`, whose only ideal subroutine is local bit OT
  `fot Bool` (including its party-swapped embedding);
* `maliciousGMW2CircuitFamilyProtocolOfHCom2`, over ideal homomorphic commitments `fHCom2Word`
  and string OT `fMulOTWord`;
* `maliciousGMW2CircuitFamilyProtocolOfHComAnd`, over ideal committed AND `fHComAndWord` and
  string OT `fMulOTWord`.

Every composite protocol emulates `fsfeRandCircuitFamily 2 wIn wRand wOut C`, uniform randomized
two-party Boolean circuit-family SFE with abort, for all four static corruption sets (`∅`, `{0}`,
`{1}`, and `{0, 1}`). When both parties are corrupted (`Cset = Finset.univ`), `fullCorruptionSim`
runs the real protocol locally and the simulation error is `0`.

## Model boundary

Every result is an intermediate step toward `#1212` (supporting `#5285`, `#5293`, `#10521`, and
`#11047`), neither unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation`;
no equivalence with interactive Turing machine UC [Canetti2020] is claimed. The suffix
`_of_syncBarrier` marks the stand-ins inherited from the underlying two-party malicious GMW
protocols, documented in their respective modules:

* `authGMW2HybridWord` retains a monolithic `AGMWNetQ.finalizeWire` activation and an
  `AGMWNetQ.abort` gated on `Cset.Nonempty`.
* The remaining ideal hybrids are `fot Bool` (bit-OT endpoint), `(fHCom2Word, fMulOTWord)`
  (homomorphic-commitment endpoint), and `(fHComAndWord, fMulOTWord)` (committed-AND endpoint), with
  authenticated point-to-point channels inline and adversary-supplied challenge bit lists.
* Corruption is static for fixed `n = 2` in a single session over the pull-based uniform strict-PPT
  word-port model. No computational hardness assumption is used.
* Source profiles restrict general adversaries to `SteadyAdversaryAdmissible` (`#5293`); pointwise
  bounds hold for arbitrary (possibly unbounded) adversaries, and execution caps and closed output
  laws require only strict PPT and `AdversaryRequestCostBounded`.
* `Profile.execCut` profiles require `HasPolyRequestCost` of the environment (`#10521`);
  `Computational.ConcreteProfile.ofRuntime` bounds only the environment and sampler with reply-cap
  floor `0` (`#11047`), and `Computational.Close` quantifies over uniform strict-PPT samplers.
* `randSFE2ProtocolOfHCom2`, `randSFE2SimOfHCom2`, `randSFE2ProtocolOfHComAnd`, and
  `randSFE2SimOfHComAnd` are computable; the bit-OT protocol and simulator, network ports, error
  schedules, and source profiles inherit `noncomputable` from their underlying modules and `ℝ≥0`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFE2ProtocolOfBitOT`,
  `Cslib.Crypto.Protocols.UC.randSFE2SimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfBitOTErr`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfBitOTSource`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfBitOTCallSource`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfBitOTExecCutSource`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfBitOTExecCutCallSource`: bit-OT endpoint.
* `Cslib.Crypto.Protocols.UC.randSFE2ProtocolOfHCom2`,
  `Cslib.Crypto.Protocols.UC.randSFE2SimOfHCom2`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHCom2Err`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHCom2Source`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHCom2RuntimeSource`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHCom2ExecCutSource`: `(fHCom2Word, fMulOTWord)` endpoint.
* `Cslib.Crypto.Protocols.UC.randSFE2ProtocolOfHComAnd`,
  `Cslib.Crypto.Protocols.UC.randSFE2SimOfHComAnd`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHComAndErr`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHComAndSource`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHComAndRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHComAndExecCutSource`: `(fHComAndWord, fMulOTWord)`
  endpoint.

## Main results

* Strict-PPT certificates (`*_isPPT`), pointwise advantage bounds (`advantage_*_compSim_le*`),
  negligibility (`negligible_*Err`), and exact zero-error equality for OfHComAnd when both
  parties share corruption status (`eval_exec_randSFE2OfHComAnd_compSim_eq`).
* Concrete witnesses (`*_concreteWitness_of_syncBarrier`,
  `*_execCut_concreteWitness_of_syncBarrier`) and asymptotic emulation
  (`*_emulatesOn_of_syncBarrier`, `*_emulatesOn_execCut_of_syncBarrier`).
* Real-side execution caps (`execCap_*_of_cost`) and strict-PPT closed output laws
  (`isPPT_real_exec_*_of_cost`, `isPPT_ideal_exec_*_of_cost`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: composition and
  emulation context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  shares reducing randomized to deterministic functionalities.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared runtime-witness helpers -/

private abbrev SFE2IdealQ : Type := RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2)
private abbrev SFE2IdealR : Type := RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)

private theorem randSFE2_runtime_witness_of_le {NQ NR AdvQ AdvR : Type}
    {wIn wRand wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {ctl : WordPort AdvQ AdvR}
    {π : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR}
    {S : Adversary 2
      (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool)) NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) NR))
      SFE2IdealQ SFE2IdealR}
    {err : ℕ → ℝ≥0}
    (src : Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) NR) AdvQ AdvR)
    (hS : S.IsPPT (sfeFamilyIdealNetPort 2) src.network)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) NR) AdvQ AdvR}
    (hsteady : SteadyAdversaryAdmissible src.network ctl A)
    (hbound : ∀ Cset Z κ z, advantage (compose (randSFEHybrid 2 wRand) π)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol A (compSim S A) Cset Z κ z ≤ err κ) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl src (fun _ => 0))
      (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl)
      (compose (randSFEHybrid 2 wRand) π)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
      A (compSim S A) (fun _ b => b) (fun κ _ => err κ) where
  eligible := ⟨hsteady.isPPT_compSim hS, trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ Cset Z draw _ :=
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => hbound Cset Z κ z

private theorem randSFE2_execCut_witness_of_le {NQ NR AdvQ AdvR : Type}
    {wIn wRand wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {ctl : WordPort AdvQ AdvR}
    {π : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR}
    {S : Adversary 2
      (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool)) NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) NR))
      SFE2IdealQ SFE2IdealR}
    {err : ℕ → ℝ≥0}
    (src : Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) NR) AdvQ AdvR)
    (hS : S.IsPPT (sfeFamilyIdealNetPort 2) src.network)
    (htester : ∀ A Cset Z, src.tester A Cset Z → HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) NR) AdvQ AdvR}
    (hsteady : SteadyAdversaryAdmissible src.network ctl A)
    (hbound : ∀ Cset Z κ z, advantage (compose (randSFEHybrid 2 wRand) π)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol A (compSim S A) Cset Z κ z ≤ err κ) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl src (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl
        (randSFEExecCutTarget 2 wIn wRand wOut C ctl) (fun _ => 0))
      (compose (randSFEHybrid 2 wRand) π)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
      A (compSim S A) (fun _ b => b) (fun κ _ => err κ) :=
  let hSA := hsteady.isPPT_compSim hS
  { eligible := ⟨hSA, trivial⟩
    carry := fun _ _ Cset _ _ h => ⟨execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code 2 hC).polynomiallyBounded hSA Cset (htester A Cset _ h.1), h.2⟩
    bound := fun κ _ Cset Z draw _ =>
      Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => hbound Cset Z κ z }

/-! ### Endpoint 1: two-party randomized SFE over ideal bit OT -/

/-- Raw network queries of `randSFE2ProtocolOfBitOT`. -/
abbrev RandSFE2OfBitOTNetQ : Type :=
  Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetQ

/-- Raw network replies of `randSFE2ProtocolOfBitOT`. -/
abbrev RandSFE2OfBitOTNetR : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetR

/-- Word port of the raw network of `randSFE2ProtocolOfBitOT`. -/
noncomputable abbrev randSFE2OfBitOTNetPort :
    WordPort RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    maliciousGMW2CircuitFamilyOfBitOTRealNetPort

/-- Word port of the network of `randSFE2ProtocolOfBitOT` behind the corruption router. -/
noncomputable abbrev randSFE2OfBitOTRealNetPort :
    WordPort (RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfBitOTNetQ)
      (RoutedNetR (SFEOutput (List Bool)) RandSFE2OfBitOTNetR) :=
  WordPort.sum (sfeFamilyPartyPort 2) randSFE2OfBitOTNetPort

/-- Coin-sharing protocol over two-party malicious GMW for `xorRandCircuit`, with local ideal bit
OT `fot Bool` as its sole ideal subroutine (`#1212`). Inherits `_of_syncBarrier` stand-ins. -/
@[expose] noncomputable def randSFE2ProtocolOfBitOT (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) :
    Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR :=
  compose (randSFEHybrid 2 wRand)
    (maliciousGMW2CircuitFamilyProtocolOfBitOT (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C))

/-- Simulator of `randSFE2ProtocolOfBitOT`: layers `randSFEHonestSim` over
`maliciousGMW2CircuitFamilyDummySimOfBitOT` when some party is honest, and runs the real protocol
locally when both parties are corrupted. -/
@[expose] noncomputable def randSFE2SimOfBitOT (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) :
    Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfBitOTNetQ)
      (RoutedNetR (SFEOutput (List Bool)) RandSFE2OfBitOTNetR)
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)) :=
  fullCorruptionSim (randSFE2ProtocolOfBitOT wIn wRand wOut C)
    (compSim (randSFEHonestSim 2 wIn wRand)
      (hybridSim (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))))

/-- Statistical error of `randSFE2ProtocolOfBitOT` when `q` external calls enter the composition:
`randSFEHybrid` makes at most one external subroutine call per activation and private coins are
uncharged by `ProbOracleComp.IsQueryBounded`. -/
@[expose] noncomputable def randSFE2OfBitOTErr (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ q : ℕ) : ℝ≥0 :=
  maliciousGMW2CircuitFamilyOfBitOTErr (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit 2 wIn wRand wOut C) κ q

/-- Asymptotic source profile of `randSFE2ProtocolOfBitOT`: `SteadyAdversaryAdmissible`
adversaries (`#5293`), and a polynomial external-call bound at `Cset = {1}` (`#10521`). -/
@[expose] noncomputable def randSFE2OfBitOTSource {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR where
  network := randSFE2OfBitOTRealNetPort
  adversary := SteadyAdversaryAdmissible randSFE2OfBitOTRealNetPort ctl
  tester A Cset Z := ((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset) ∨
    ∃ pZ : Polynomial ℕ,
      ∀ κ z, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (pZ.eval κ)

/-- `randSFE2OfBitOTSource` indexed by the external-call bound at `Cset = {1}`. -/
@[expose] noncomputable def randSFE2OfBitOTCallSource {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR ℕ where
  adversary := (randSFE2OfBitOTSource ctl).Eligible ctl
  tester κ q A Cset Z draw := ((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- Execution-capped source profile of `randSFE2ProtocolOfBitOT` (`#10521`). -/
@[expose] noncomputable def randSFE2OfBitOTExecCutSource {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR :=
  { randSFE2OfBitOTSource ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z }

/-- `randSFE2OfBitOTCallSource` restricted to `HasPolyRequestCost` environments (`#10521`). -/
@[expose] noncomputable def randSFE2OfBitOTExecCutCallSource {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR ℕ :=
  { randSFE2OfBitOTCallSource ctl with
    tester := fun κ q A Cset Z draw =>
      (randSFE2OfBitOTExecCutSource ctl).Tests (sfeFamilyPartyPort 2) ctl A Cset Z ∧
        (randSFE2OfBitOTCallSource ctl).tester κ q A Cset Z draw }

/-- Pointwise distinguishing advantage bound for `randSFE2ProtocolOfBitOT` under an external-call
bound `q` (private coins are free). -/
theorem advantage_randSFE2OfBitOT_compSim_le (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (randSFE2ProtocolOfBitOT wIn wRand wOut C)
        (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol A
        (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A) Cset Z κ z ≤
      randSFE2OfBitOTErr wIn wRand wOut C κ q :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMW2CircuitFamilyOfBitOT_dummy_le _ wOut _ Cset _ κ q z
      (isExtQueryBounded_absorbHybrid_randSFEHybrid 2 wRand Cset hq)

/-- Call-independent pointwise bound for `randSFE2ProtocolOfBitOT` unless `Cset = {1}`. -/
theorem advantage_randSFE2OfBitOT_compSim_le_of_exact (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR)
    {Cset : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFE2ProtocolOfBitOT wIn wRand wOut C)
        (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol A
        (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A) Cset Z κ z ≤
      authGMW2OfBitOTErr (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C)) κ :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ => by
    rw [← advantage_compSim_dummy]
    exact advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_exact _ wOut _
      (dummyAdversary 2 _ _) hC _ κ z

/-- When both parties share corruption status (`∅` or `{0, 1}`), only the committed-AND soundness
term remains (without a call bound). -/
theorem advantage_randSFE2OfBitOT_compSim_le_of_iff (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR)
    {Cset : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFE2ProtocolOfBitOT wIn wRand wOut C)
        (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol A
        (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A) Cset Z κ z ≤
      (mulExtCap (authGMW2MulCap (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ => by
    rw [← advantage_compSim_dummy]
    exact advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_iff _ wOut _
      (dummyAdversary 2 _ _) hC _ κ z

section BitOTEfficient

variable {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}

/-- `randSFE2OfBitOTErr` is negligible for polynomially bounded capacity and call schedules. -/
theorem negligible_randSFE2OfBitOTErr
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C)))
    {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    Negligible (fun κ => randSFE2OfBitOTErr wIn wRand wOut C κ (q κ)) :=
  negligible_maliciousGMW2CircuitFamilyOfBitOTErr _ hcap hq

include hwIn hwRand hC

/-- `randSFE2ProtocolOfBitOT` is uniform strict PPT. -/
theorem randSFE2ProtocolOfBitOT_isPPT :
    (randSFE2ProtocolOfBitOT wIn wRand wOut C).IsPPT
      (sfeFamilyPartyPort 2) randSFE2OfBitOTNetPort :=
  randSFEHybrid_isPPT_compose 2 hwRand (maliciousGMW2CircuitFamilyProtocolOfBitOT_isPPT _
    (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit 2 hwIn hwRand hC))

/-- `randSFE2SimOfBitOT` is uniform strict PPT. -/
theorem randSFE2SimOfBitOT_isPPT :
    (randSFE2SimOfBitOT wIn wRand wOut C).IsPPT
      (sfeFamilyIdealNetPort 2) randSFE2OfBitOTRealNetPort :=
  isPPT_randSFEComposeSim hwIn hwRand
    (maliciousGMW2CircuitFamilyProtocolOfBitOT_isPPT _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit 2 hwIn hwRand hC))
    (maliciousGMW2CircuitFamilyDummySimOfBitOT_isPPT _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit 2 hwIn hwRand hC))

/-- Intermediate synchronous-barrier step toward `#1212`: call-indexed `ConcreteWitness` for
`randSFE2ProtocolOfBitOT`. -/
theorem randSFE2OfBitOT_concreteWitness_of_syncBarrier
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR}
    (hA : (randSFE2OfBitOTSource ctl).Eligible ctl A) :
    Computational.ConcreteWitness (randSFE2OfBitOTCallSource ctl)
      (maliciousGMWCircuitFamilyCallTarget 2 ctl)
      (randSFE2ProtocolOfBitOT wIn wRand wOut C)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
      A (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A)
      (fun _ q => q) (randSFE2OfBitOTErr wIn wRand wOut C) where
  eligible := ⟨hA.2.isPPT_compSim (randSFE2SimOfBitOT_isPPT C hwIn hwRand hC), trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hexact => (advantage_randSFE2OfBitOT_compSim_le_of_exact wIn wRand wOut C A hexact Z
        κ z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_randSFE2OfBitOT_compSim_le wIn wRand wOut C A Cset Z κ q z (hq z hz)

/-- Intermediate synchronous-barrier step toward `#1212`: asymptotic `EmulatesOn` for
`randSFE2ProtocolOfBitOT` into the uncapped target. -/
theorem randSFE2OfBitOT_emulatesOn_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfBitOTSource ctl)
      (maliciousGMWCircuitFamilyTarget 2 AdvQ AdvR)
      (randSFE2ProtocolOfBitOT wIn wRand wOut C)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol := by
  intro A hA
  have w := randSFE2OfBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hC
  refine ⟨_, w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hexact | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (negligible_randSFE2OfBitOTErr C hcap (.const 0)) fun κ =>
      w.bound κ 0 Cset Z draw (.inl hexact)
  · exact negligible_of_le (negligible_randSFE2OfBitOTErr C hcap (by fun_prop)) fun κ =>
      w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)

/-- Real-side `ExecCap` for `randSFE2ProtocolOfBitOT`. -/
theorem execCap_randSFE2ProtocolOfBitOT_of_cost
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR}
    (hA : A.IsPPT randSFE2OfBitOTRealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded randSFE2OfBitOTRealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort 2) randSFE2OfBitOTNetPort ctl
      (randSFE2ProtocolOfBitOT wIn wRand wOut C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFE2ProtocolOfBitOT_isPPT C hwIn hwRand hC) hA hcostA Cset Z hZ

/-- Intermediate synchronous-barrier step toward `#1212`: call-indexed `ConcreteWitness` for
`randSFE2ProtocolOfBitOT` into the execution-capped target (`#10521`). -/
theorem randSFE2OfBitOT_execCut_concreteWitness_of_syncBarrier
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR}
    (hA : (randSFE2OfBitOTExecCutSource ctl).Eligible ctl A) :
    Computational.ConcreteWitness (randSFE2OfBitOTExecCutCallSource ctl)
      (randSFEExecCutCallTarget 2 wIn wRand wOut C ctl)
      (randSFE2ProtocolOfBitOT wIn wRand wOut C)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
      A (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A)
      (fun _ q => q) (randSFE2OfBitOTErr wIn wRand wOut C) :=
  let hS := hA.2.isPPT_compSim (randSFE2SimOfBitOT_isPPT C hwIn hwRand hC)
  { eligible := ⟨hS, trivial⟩
    carry := fun _ _ Cset _ _ h => ⟨h.1.1, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code 2 hC).polynomiallyBounded hS Cset h.1.2⟩
    bound := fun κ q Cset Z draw h =>
      (randSFE2OfBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA).bound
        κ q Cset Z draw h.2 }

/-- Intermediate synchronous-barrier step toward `#1212`: asymptotic `EmulatesOn` for
`randSFE2ProtocolOfBitOT` into the execution-capped target (`#10521`). -/
theorem randSFE2OfBitOT_emulatesOn_execCut_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfBitOTExecCutSource ctl)
      (randSFEExecCutTarget 2 wIn wRand wOut C ctl)
      (randSFE2ProtocolOfBitOT wIn wRand wOut C)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol := by
  intro A hA
  have w := randSFE2OfBitOT_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hC
  refine ⟨_, w.eligible, fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code 2 hC).polynomiallyBounded w.eligible.1 Cset hZ.2⟩,
    fun Cset Z hZ draw hdraw => ?_⟩
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort 2) randSFE2OfBitOTRealNetPort
      ctl hA.2.requestCostBounded Cset Z hZ.2) hdraw
  exact negligible_of_le (negligible_randSFE2OfBitOTErr C hcap hq) fun κ =>
    w.bound κ (q κ) Cset Z draw ⟨hZ, .inr (hcalls κ)⟩

/-- Untruncated real-execution strict-PPT output law for `randSFE2ProtocolOfBitOT`. -/
theorem isPPT_real_exec_randSFE2OfBitOT_of_cost
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR}
    (hA : A.IsPPT randSFE2OfBitOTRealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded randSFE2OfBitOTRealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (randSFE2ProtocolOfBitOT wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFE2ProtocolOfBitOT_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

/-- Untruncated ideal-execution strict-PPT output law for `randSFE2ProtocolOfBitOT`. -/
theorem isPPT_ideal_exec_randSFE2OfBitOT_of_cost
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR}
    (hA : A.IsPPT randSFE2OfBitOTRealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded randSFE2OfBitOTRealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
      (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_randSFECompose_of_cost C hwIn hwRand hC
    (randSFE2SimOfBitOT_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

end BitOTEfficient

/-! ### Endpoint 2: two-party randomized SFE over homomorphic commitments and string OT -/

/-- Raw network queries of `randSFE2ProtocolOfHCom2`. -/
abbrev RandSFE2OfHCom2NetQ : Type :=
  Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetQ

/-- Raw network replies of `randSFE2ProtocolOfHCom2`. -/
abbrev RandSFE2OfHCom2NetR : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetR

/-- Word port of the raw network of `randSFE2ProtocolOfHCom2`. -/
noncomputable abbrev randSFE2OfHCom2NetPort :
    WordPort RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    maliciousGMW2CircuitFamilyOfHCom2RealNetPort

/-- Word port of the network of `randSFE2ProtocolOfHCom2` behind the corruption router. -/
noncomputable abbrev randSFE2OfHCom2RealNetPort :
    WordPort (RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHCom2NetQ)
      (RoutedNetR (SFEOutput (List Bool)) RandSFE2OfHCom2NetR) :=
  WordPort.sum (sfeFamilyPartyPort 2) randSFE2OfHCom2NetPort

/-- Coin-sharing protocol over two-party malicious GMW for `xorRandCircuit`, over ideal
`fHCom2Word` and `fMulOTWord` (`#1212`). Inherits `_of_syncBarrier` stand-ins. -/
@[expose] def randSFE2ProtocolOfHCom2 (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) :
    Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR :=
  compose (randSFEHybrid 2 wRand)
    (maliciousGMW2CircuitFamilyProtocolOfHCom2 (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C))

/-- Simulator of `randSFE2ProtocolOfHCom2`. -/
@[expose] def randSFE2SimOfHCom2 (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) :
    Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHCom2NetQ)
      (RoutedNetR (SFEOutput (List Bool)) RandSFE2OfHCom2NetR)
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)) :=
  fullCorruptionSim (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
    (compSim (randSFEHonestSim 2 wIn wRand)
      (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))))

/-- Call-independent statistical error of `randSFE2ProtocolOfHCom2`. -/
@[expose] noncomputable def randSFE2OfHCom2Err (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) (κ : ℕ) : ℝ≥0 :=
  maliciousGMW2CircuitFamilyOfHCom2Err (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit 2 wIn wRand wOut C) κ

/-- Asymptotic source profile of `randSFE2ProtocolOfHCom2`: `SteadyAdversaryAdmissible`
adversaries (`#5293`) and unrestricted strict-PPT environments. -/
@[expose] noncomputable def randSFE2OfHCom2Source {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR where
  network := randSFE2OfHCom2RealNetPort
  adversary := SteadyAdversaryAdmissible randSFE2OfHCom2RealNetPort ctl
  tester _ _ _ := True

/-- `randSFE2OfHCom2Source` indexed by `Computational.RuntimeBudget` with reply-cap floor `0`
(`#11047`). -/
@[expose] noncomputable def randSFE2OfHCom2RuntimeSource {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl
    (randSFE2OfHCom2Source ctl) (fun _ => 0)

/-- Execution-capped source profile of `randSFE2ProtocolOfHCom2` (`#10521`). -/
@[expose] noncomputable def randSFE2OfHCom2ExecCutSource {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR :=
  { randSFE2OfHCom2Source ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z }

/-- Call-independent pointwise distinguishing advantage bound for `randSFE2ProtocolOfHCom2`. -/
theorem advantage_randSFE2OfHCom2_compSim_le (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
        (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol A
        (compSim (randSFE2SimOfHCom2 wIn wRand wOut C) A) Cset Z κ z ≤
      randSFE2OfHCom2Err wIn wRand wOut C κ :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMW2CircuitFamilyOfHCom2_dummy_le _ wOut _ Cset _ κ z

/-- When both parties share corruption status (`∅` or `{0, 1}`), only the committed-AND soundness
term remains for `randSFE2ProtocolOfHCom2`. -/
theorem advantage_randSFE2OfHCom2_compSim_le_of_iff (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR)
    {Cset : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
        (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol A
        (compSim (randSFE2SimOfHCom2 wIn wRand wOut C) A) Cset Z κ z ≤
      (mulExtCap (authGMW2MulCap (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ => by
    rw [← advantage_compSim_dummy]
    exact advantage_maliciousGMW2CircuitFamilyOfHCom2_compSim_le_of_iff _ wOut _
      (dummyAdversary 2 _ _) hC _ κ z

section HCom2Efficient

variable {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}

/-- `randSFE2OfHCom2Err` is negligible for polynomially bounded capacity schedules. -/
theorem negligible_randSFE2OfHCom2Err
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C))) :
    Negligible (randSFE2OfHCom2Err wIn wRand wOut C) :=
  negligible_maliciousGMW2CircuitFamilyOfHCom2Err _ hcap

include hwIn hwRand hC

/-- `randSFE2ProtocolOfHCom2` is uniform strict PPT. -/
theorem randSFE2ProtocolOfHCom2_isPPT :
    (randSFE2ProtocolOfHCom2 wIn wRand wOut C).IsPPT
      (sfeFamilyPartyPort 2) randSFE2OfHCom2NetPort :=
  randSFEHybrid_isPPT_compose 2 hwRand (maliciousGMW2CircuitFamilyProtocolOfHCom2_isPPT _
    (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit 2 hwIn hwRand hC))

/-- `randSFE2SimOfHCom2` is uniform strict PPT. -/
theorem randSFE2SimOfHCom2_isPPT :
    (randSFE2SimOfHCom2 wIn wRand wOut C).IsPPT
      (sfeFamilyIdealNetPort 2) randSFE2OfHCom2RealNetPort :=
  isPPT_randSFEComposeSim hwIn hwRand
    (maliciousGMW2CircuitFamilyProtocolOfHCom2_isPPT _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit 2 hwIn hwRand hC))
    (maliciousGMW2CircuitFamilyDummySimOfHCom2_isPPT _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit 2 hwIn hwRand hC))

/-- Intermediate synchronous-barrier step toward `#1212`: `RuntimeBudget`-indexed
`ConcreteWitness` for `randSFE2ProtocolOfHCom2`. -/
theorem randSFE2OfHCom2_concreteWitness_of_syncBarrier
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR}
    (hA : (randSFE2OfHCom2Source ctl).Eligible ctl A) :
    Computational.ConcreteWitness (randSFE2OfHCom2RuntimeSource ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl)
      (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
      A (compSim (randSFE2SimOfHCom2 wIn wRand wOut C) A)
      (fun _ b => b) (fun κ _ => randSFE2OfHCom2Err wIn wRand wOut C κ) :=
  randSFE2_runtime_witness_of_le C (randSFE2OfHCom2Source ctl)
    (randSFE2SimOfHCom2_isPPT C hwIn hwRand hC) hA.2
    (advantage_randSFE2OfHCom2_compSim_le wIn wRand wOut C A)

/-- Intermediate synchronous-barrier step toward `#1212`: asymptotic `EmulatesOn` for
`randSFE2ProtocolOfHCom2` into the uncapped target. -/
theorem randSFE2OfHCom2_emulatesOn_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHCom2Source ctl)
      (maliciousGMWCircuitFamilyTarget 2 AdvQ AdvR)
      (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol :=
  fun _ hA => ⟨_, (randSFE2OfHCom2_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
    ).toWitness_runtime (.const 0) fun _ _ =>
      negligible_randSFE2OfHCom2Err C
        (polynomiallyBounded_randSFECap C hwIn hwRand hC)⟩

/-- Real-side `ExecCap` for `randSFE2ProtocolOfHCom2`. -/
theorem execCap_randSFE2ProtocolOfHCom2_of_cost
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR}
    (hA : A.IsPPT randSFE2OfHCom2RealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded randSFE2OfHCom2RealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort 2) randSFE2OfHCom2NetPort ctl
      (randSFE2ProtocolOfHCom2 wIn wRand wOut C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFE2ProtocolOfHCom2_isPPT C hwIn hwRand hC) hA hcostA Cset Z hZ

/-- Intermediate synchronous-barrier step toward `#1212`: `RuntimeBudget`-indexed
`ConcreteWitness` for `randSFE2ProtocolOfHCom2` into the execution-capped target (`#10521`). -/
theorem randSFE2OfHCom2_execCut_concreteWitness_of_syncBarrier
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR}
    (hA : (randSFE2OfHCom2ExecCutSource ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl
        (randSFE2OfHCom2ExecCutSource ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl
        (randSFEExecCutTarget 2 wIn wRand wOut C ctl) (fun _ => 0))
      (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
      A (compSim (randSFE2SimOfHCom2 wIn wRand wOut C) A)
      (fun _ b => b) (fun κ _ => randSFE2OfHCom2Err wIn wRand wOut C κ) :=
  randSFE2_execCut_witness_of_le C hC (randSFE2OfHCom2ExecCutSource ctl)
    (randSFE2SimOfHCom2_isPPT C hwIn hwRand hC) (fun _ _ _ h => h) hA.2
    (advantage_randSFE2OfHCom2_compSim_le wIn wRand wOut C A)

/-- Intermediate synchronous-barrier step toward `#1212`: asymptotic `EmulatesOn` for
`randSFE2ProtocolOfHCom2` into the execution-capped target (`#10521`). -/
theorem randSFE2OfHCom2_emulatesOn_execCut_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHCom2ExecCutSource ctl)
      (randSFEExecCutTarget 2 wIn wRand wOut C ctl)
      (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol :=
  fun _ hA => ⟨_, (randSFE2OfHCom2_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
    ).toWitness_runtime (.const 0) fun _ _ =>
      negligible_randSFE2OfHCom2Err C
        (polynomiallyBounded_randSFECap C hwIn hwRand hC)⟩

/-- Untruncated real-execution strict-PPT output law for `randSFE2ProtocolOfHCom2`. -/
theorem isPPT_real_exec_randSFE2OfHCom2_of_cost
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR}
    (hA : A.IsPPT randSFE2OfHCom2RealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded randSFE2OfHCom2RealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (randSFE2ProtocolOfHCom2 wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFE2ProtocolOfHCom2_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

/-- Untruncated ideal-execution strict-PPT output law for `randSFE2ProtocolOfHCom2`. -/
theorem isPPT_ideal_exec_randSFE2OfHCom2_of_cost
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR}
    (hA : A.IsPPT randSFE2OfHCom2RealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded randSFE2OfHCom2RealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
      (compSim (randSFE2SimOfHCom2 wIn wRand wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_randSFECompose_of_cost C hwIn hwRand hC
    (randSFE2SimOfHCom2_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

end HCom2Efficient

/-! ### Endpoint 3: two-party randomized SFE over committed AND and string OT -/

/-- Raw network queries of `randSFE2ProtocolOfHComAnd`. -/
abbrev RandSFE2OfHComAndNetQ : Type :=
  Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetQ

/-- Raw network replies of `randSFE2ProtocolOfHComAnd`. -/
abbrev RandSFE2OfHComAndNetR : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetR

/-- Word port of the raw network of `randSFE2ProtocolOfHComAnd`. -/
noncomputable abbrev randSFE2OfHComAndNetPort :
    WordPort RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    maliciousGMW2CircuitFamilyOfHComAndRealNetPort

/-- Word port of the network of `randSFE2ProtocolOfHComAnd` behind the corruption router. -/
noncomputable abbrev randSFE2OfHComAndRealNetPort :
    WordPort (RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHComAndNetQ)
      (RoutedNetR (SFEOutput (List Bool)) RandSFE2OfHComAndNetR) :=
  WordPort.sum (sfeFamilyPartyPort 2) randSFE2OfHComAndNetPort

/-- Coin-sharing protocol over two-party malicious GMW for `xorRandCircuit`, over ideal
`fHComAndWord` and `fMulOTWord` (`#1212`). Inherits `_of_syncBarrier` stand-ins. -/
@[expose] def randSFE2ProtocolOfHComAnd (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) :
    Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR :=
  compose (randSFEHybrid 2 wRand)
    (maliciousGMW2CircuitFamilyProtocolOfHComAnd (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C))

/-- Simulator of `randSFE2ProtocolOfHComAnd`. -/
@[expose] def randSFE2SimOfHComAnd (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) :
    Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHComAndNetQ)
      (RoutedNetR (SFEOutput (List Bool)) RandSFE2OfHComAndNetR)
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)) :=
  fullCorruptionSim (randSFE2ProtocolOfHComAnd wIn wRand wOut C)
    (compSim (randSFEHonestSim 2 wIn wRand)
      (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))))

/-- Call-independent statistical error of `randSFE2ProtocolOfHComAnd`. -/
@[expose] noncomputable def randSFE2OfHComAndErr (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) (κ : ℕ) : ℝ≥0 :=
  maliciousGMW2CircuitFamilyOfHComAndErr (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit 2 wIn wRand wOut C) κ

/-- Asymptotic source profile of `randSFE2ProtocolOfHComAnd`: `SteadyAdversaryAdmissible`
adversaries (`#5293`) and unrestricted strict-PPT environments. -/
@[expose] noncomputable def randSFE2OfHComAndSource {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR where
  network := randSFE2OfHComAndRealNetPort
  adversary := SteadyAdversaryAdmissible randSFE2OfHComAndRealNetPort ctl
  tester _ _ _ := True

/-- `randSFE2OfHComAndSource` indexed by `Computational.RuntimeBudget` with reply-cap floor `0`
(`#11047`). -/
@[expose] noncomputable def randSFE2OfHComAndRuntimeSource {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl
    (randSFE2OfHComAndSource ctl) (fun _ => 0)

/-- Execution-capped source profile of `randSFE2ProtocolOfHComAnd` (`#10521`). -/
@[expose] noncomputable def randSFE2OfHComAndExecCutSource {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR :=
  { randSFE2OfHComAndSource ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z }

/-- Exact zero-error execution equality for `randSFE2ProtocolOfHComAnd` when both parties share
corruption status (`∅` or `{0, 1}`). -/
theorem eval_exec_randSFE2OfHComAnd_compSim_eq (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR)
    {Cset : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (randSFE2ProtocolOfHComAnd wIn wRand wOut C) A Cset Z κ z).eval =
      (exec (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
        (compSim (randSFE2SimOfHComAnd wIn wRand wOut C) A) Cset Z κ z).eval :=
  eval_exec_randSFECompose_eq C _ _ A Cset Z κ z fun _ =>
    eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_eq _ wOut _ hC _ κ z

/-- Call-independent pointwise distinguishing advantage bound for `randSFE2ProtocolOfHComAnd`. -/
theorem advantage_randSFE2OfHComAnd_compSim_le (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFE2ProtocolOfHComAnd wIn wRand wOut C)
        (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol A
        (compSim (randSFE2SimOfHComAnd wIn wRand wOut C) A) Cset Z κ z ≤
      randSFE2OfHComAndErr wIn wRand wOut C κ :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMW2CircuitFamilyOfHComAnd_dummy_le _ wOut _ Cset _ κ z

section HComAndEfficient

variable {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}

/-- `randSFE2OfHComAndErr` is negligible for polynomially bounded capacity schedules. -/
theorem negligible_randSFE2OfHComAndErr
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C))) :
    Negligible (randSFE2OfHComAndErr wIn wRand wOut C) :=
  negligible_maliciousGMW2CircuitFamilyOfHComAndErr _ hcap

include hwIn hwRand hC

/-- `randSFE2ProtocolOfHComAnd` is uniform strict PPT. -/
theorem randSFE2ProtocolOfHComAnd_isPPT :
    (randSFE2ProtocolOfHComAnd wIn wRand wOut C).IsPPT
      (sfeFamilyPartyPort 2) randSFE2OfHComAndNetPort :=
  randSFEHybrid_isPPT_compose 2 hwRand (maliciousGMW2CircuitFamilyProtocolOfHComAnd_isPPT _
    (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit 2 hwIn hwRand hC))

/-- `randSFE2SimOfHComAnd` is uniform strict PPT. -/
theorem randSFE2SimOfHComAnd_isPPT :
    (randSFE2SimOfHComAnd wIn wRand wOut C).IsPPT
      (sfeFamilyIdealNetPort 2) randSFE2OfHComAndRealNetPort :=
  isPPT_randSFEComposeSim hwIn hwRand
    (maliciousGMW2CircuitFamilyProtocolOfHComAnd_isPPT _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit 2 hwIn hwRand hC))
    (maliciousGMW2CircuitFamilyDummySimOfHComAnd_isPPT _
      (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit 2 hwIn hwRand hC))

/-- Intermediate synchronous-barrier step toward `#1212`: `RuntimeBudget`-indexed
`ConcreteWitness` for `randSFE2ProtocolOfHComAnd`. -/
theorem randSFE2OfHComAnd_concreteWitness_of_syncBarrier
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR}
    (hA : (randSFE2OfHComAndSource ctl).Eligible ctl A) :
    Computational.ConcreteWitness (randSFE2OfHComAndRuntimeSource ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl)
      (randSFE2ProtocolOfHComAnd wIn wRand wOut C)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
      A (compSim (randSFE2SimOfHComAnd wIn wRand wOut C) A)
      (fun _ b => b) (fun κ _ => randSFE2OfHComAndErr wIn wRand wOut C κ) :=
  randSFE2_runtime_witness_of_le C (randSFE2OfHComAndSource ctl)
    (randSFE2SimOfHComAnd_isPPT C hwIn hwRand hC) hA.2
    (advantage_randSFE2OfHComAnd_compSim_le wIn wRand wOut C A)

/-- Intermediate synchronous-barrier step toward `#1212`: asymptotic `EmulatesOn` for
`randSFE2ProtocolOfHComAnd` into the uncapped target. -/
theorem randSFE2OfHComAnd_emulatesOn_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHComAndSource ctl)
      (maliciousGMWCircuitFamilyTarget 2 AdvQ AdvR)
      (randSFE2ProtocolOfHComAnd wIn wRand wOut C)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol :=
  fun _ hA => ⟨_, (randSFE2OfHComAnd_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
    ).toWitness_runtime (.const 0) fun _ _ =>
      negligible_randSFE2OfHComAndErr C
        (polynomiallyBounded_randSFECap C hwIn hwRand hC)⟩

/-- Real-side `ExecCap` for `randSFE2ProtocolOfHComAnd`. -/
theorem execCap_randSFE2ProtocolOfHComAnd_of_cost
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR}
    (hA : A.IsPPT randSFE2OfHComAndRealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded randSFE2OfHComAndRealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort 2) randSFE2OfHComAndNetPort ctl
      (randSFE2ProtocolOfHComAnd wIn wRand wOut C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFE2ProtocolOfHComAnd_isPPT C hwIn hwRand hC) hA hcostA Cset Z hZ

/-- Intermediate synchronous-barrier step toward `#1212`: `RuntimeBudget`-indexed
`ConcreteWitness` for `randSFE2ProtocolOfHComAnd` into the execution-capped target (`#10521`). -/
theorem randSFE2OfHComAnd_execCut_concreteWitness_of_syncBarrier
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR}
    (hA : (randSFE2OfHComAndExecCutSource ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl
        (randSFE2OfHComAndExecCutSource ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl
        (randSFEExecCutTarget 2 wIn wRand wOut C ctl) (fun _ => 0))
      (randSFE2ProtocolOfHComAnd wIn wRand wOut C)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
      A (compSim (randSFE2SimOfHComAnd wIn wRand wOut C) A)
      (fun _ b => b) (fun κ _ => randSFE2OfHComAndErr wIn wRand wOut C κ) :=
  randSFE2_execCut_witness_of_le C hC (randSFE2OfHComAndExecCutSource ctl)
    (randSFE2SimOfHComAnd_isPPT C hwIn hwRand hC) (fun _ _ _ h => h) hA.2
    (advantage_randSFE2OfHComAnd_compSim_le wIn wRand wOut C A)

/-- Intermediate synchronous-barrier step toward `#1212`: asymptotic `EmulatesOn` for
`randSFE2ProtocolOfHComAnd` into the execution-capped target (`#10521`). -/
theorem randSFE2OfHComAnd_emulatesOn_execCut_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHComAndExecCutSource ctl)
      (randSFEExecCutTarget 2 wIn wRand wOut C ctl)
      (randSFE2ProtocolOfHComAnd wIn wRand wOut C)
      (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol :=
  fun _ hA => ⟨_, (randSFE2OfHComAnd_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
    ).toWitness_runtime (.const 0) fun _ _ =>
      negligible_randSFE2OfHComAndErr C
        (polynomiallyBounded_randSFECap C hwIn hwRand hC)⟩

/-- Untruncated real-execution strict-PPT output law for `randSFE2ProtocolOfHComAnd`. -/
theorem isPPT_real_exec_randSFE2OfHComAnd_of_cost
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR}
    (hA : A.IsPPT randSFE2OfHComAndRealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded randSFE2OfHComAndRealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (randSFE2ProtocolOfHComAnd wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFE2ProtocolOfHComAnd_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

/-- Untruncated ideal-execution strict-PPT output law for `randSFE2ProtocolOfHComAnd`. -/
theorem isPPT_ideal_exec_randSFE2OfHComAnd_of_cost
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR}
    (hA : A.IsPPT randSFE2OfHComAndRealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded randSFE2OfHComAndRealNetPort ctl A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
      (compSim (randSFE2SimOfHComAnd wIn wRand wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_randSFECompose_of_cost C hwIn hwRand hC
    (randSFE2SimOfHComAnd_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

end HComAndEfficient

end Cslib.Crypto.Protocols.UC
