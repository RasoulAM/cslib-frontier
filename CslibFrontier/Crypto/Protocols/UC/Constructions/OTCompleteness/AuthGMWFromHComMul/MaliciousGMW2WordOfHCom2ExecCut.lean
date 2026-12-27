/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2WordOfHCom2
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete

/-!
# Execution-Capped Emulation for Two-Party Malicious GMW over `(fHCom2Word, fMulOTWord)`

`AuthGMWFromHComMul.MaliciousGMW2WordOfHCom2` emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2WordProtocolOfHCom2 wIn wOut C`
directly over `fHCom2Word` and `fMulOTWord` into the uncapped target `maliciousGMWAuthTarget`, which
imposes no `Computational.ExecCap` on the untruncated ideal execution (`#10521`). This module
restates the emulation into the existing `Computational.Profile.execCut` target
`maliciousGMWAuthExecCutTarget` and certifies that both untruncated closed executions have uniform
strict-PPT output laws (`#1212`).

## Where the caps come from

* **Ideal `ProtocolCap`.** At fixed `(wIn, wOut, C)`, every reply of
  `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` has bounded encoded length
  (`fsfe_circuitFunctionality_isReplyBounded`), so `Computational.ProtocolCap` holds for every
  simulator and every environment without a request-cost assumption on the simulator.
* **`AdversaryCap`.** A strict-PPT certificate bounds a reply only relative to the request and the
  stored state, so an environment feeding replies back as requests can double their length in each
  round. The source profile `maliciousGMW2WordOfHCom2ExecCutSource` therefore restricts environments
  to those whose total `WordInterface.requestCost` on
  `WordInterface.exec (sfePartyPort 2 wIn wOut) control` is bounded by a polynomial-time computable
  (unary-encoded, hence polynomially bounded) function of `(1^κ, z)`. That condition depends only on
  the environment and mentions neither the adversary, simulator, protocol, nor corruption set. Under
  it `execCap_fsfe_circuitFunctionality_of_cost` (in `MaliciousGMW.Realize`) gives full
  `Computational.ExecCap` for every strict-PPT simulator.
* **Real `ProtocolCap`.** On the real side, `fHCom2Word` echoes queried slot indices and index
  lists, so `execCap_maliciousGMW2WordProtocolOfHCom2_of_cost` transports the environment's
  request-cost bound through any `AdversaryRequestCostBounded` strict-PPT adversary (via
  `hasPolyRequestCost_absorbAdversary`, without requiring `SteadyAdversaryAdmissible`) and applies
  `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `maliciousGMW2WordProtocolOfHCom2_isPPT_of_fixedFinite`.

Where `maliciousGMWAuthExecCutSource` requires a global `Machine.IsReplyBounded` bound on the
adversary, `maliciousGMW2WordOfHCom2ExecCutSource` retains `SteadyAdversaryAdmissible` (which
`dummyAdversary` satisfies) and bounds the environment instead. The simulators
`maliciousGMW2WordDummySimOfHCom2 wIn wOut C` and
`compSim (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) A` are unchanged from
`AuthGMWFromHComMul.MaliciousGMW2WordOfHCom2`, so the pointwise distinguishing advantage remains
bounded by `hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C))` (tightening to
`mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ * 2⁻¹ ^ κ` when
`(0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset`, with negligibility given by
`negligible_maliciousGMW2WordOfHCom2Err`).

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, fixed-circuit, single-session,
static-corruption (`Cset ∈ {∅, {0}, {1}, {0, 1}}`), pull-based, uniform strict-PPT word-port UC
model, with zero computational hardness assumptions. No equivalence with interactive Turing machine
UC [Canetti2020] is claimed. The remaining restrictions are:

* **Synchronous barrier (`_of_syncBarrier`).** Replacing `fAuthGMW` by
  `authGMW2WordProtocolOfHCom2` inherits `authGMW2HybridWord`'s monolithic `AGMWNetQ.finalizeWire`
  activation and `Finset.Nonempty`-gated `AGMWNetQ.abort` stand-ins. The witnesses and emulation
  theorem carry the `_of_syncBarrier` suffix.
* **Ideal hybrids (`#1212`).** `fHCom2Word` (at capacity
  `extCap (mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)))`) and `fMulOTWord` (at string width
  `mulOTLen`) remain ideal functionalities, and inside `hComMulWordProtocolOfHCom2`,
  `comAndHybridWord` retains the authenticated proof-announcement check of
  `ComAndNetQ.sendChallenge` while challenge deliveries accept adversary-supplied bit lists.
* **Fixed instance (`#5285`).** `(wIn, wOut, C)` is fixed outside `Protocol.IsPPT` and
  `Adversary.IsPPT`, so strict PPT is uniform in `κ` (and `z` for closed executions) rather than
  `poly(wIn, wOut, |C|)` across growing circuit families.
* **Adversaries (`#5293`).** `maliciousGMW2WordOfHCom2ExecCutSource` restricts general adversaries
  to `SteadyAdversaryAdmissible`, inherited from `maliciousGMW2WordOfHCom2Source`
  (`execCap_maliciousGMW2WordProtocolOfHCom2_of_cost` requires only `AdversaryRequestCostBounded`).
* **Environments (`#10521`).** The unary `WordInterface.requestCost` bound holds over every sequence
  of oracle replies, not only reachable ones, excluding some strict-PPT environments admitted by
  `maliciousGMW2WordOfHCom2Source`.
* **Auxiliary input and noncomputable ports.** `Computational.Close` quantifies over uniform
  strict-PPT auxiliary-input samplers rather than non-uniform advice.
  `maliciousGMW2WordOfHCom2ExecCutSource` is `noncomputable` because
  `maliciousGMW2WordOfHCom2RealNetPort` is `noncomputable` (via `hComMulOfHCom2RealNetPort`), while
  the underlying protocol and dummy simulator remain computable.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2ExecCutSource`:
  `maliciousGMW2WordOfHCom2Source` extended with a polynomial-time computable unary
  `WordInterface.requestCost` bound on the environment.

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMW2WordProtocolOfHCom2_of_cost`: real-side
  execution cap (reusing `Cslib.Crypto.Protocols.UC.execCap_fsfe_circuitFunctionality_of_cost` from
  `MaliciousGMW.Realize` on the ideal side).
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2_execCut_admissible_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier`:
  witnesses and emulation into `maliciousGMWAuthExecCutTarget`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMW2WordOfHCom2_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMW2WordOfHCom2_execCut`: uniform closed
  strict-PPT output laws of the untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface extended by `fHCom2Word`.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  and §23.5.7 (pp. 1043–1044, 1056): ideal SFE and 1-out-of-2 oblivious transfer specifications.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source profile -/

/-- Library definition (no cited definition): `maliciousGMW2WordOfHCom2Source wIn wOut control`
restricted to environments whose total `WordInterface.requestCost` on
`WordInterface.exec (sfePartyPort 2 wIn wOut) control` is at most a polynomial-time computable
unary-encoded (hence polynomially bounded) function of `(1^κ, z)`, whatever replies they receive
(`#10521`). The condition mentions neither the adversary, simulator, protocol, nor corruption set.
-/
@[expose] noncomputable def maliciousGMW2WordOfHCom2ExecCutSource (wIn wOut : ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R :=
  { maliciousGMW2WordOfHCom2Source wIn wOut control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and an environment of polynomially bounded unary-computable
`WordInterface.requestCost`, the untruncated real execution of
`maliciousGMW2WordProtocolOfHCom2 wIn wOut C` at fixed `(wIn, wOut, C)` carries full
`Computational.ExecCap` (`#10521`, `#5285`). -/
theorem execCap_maliciousGMW2WordProtocolOfHCom2_of_cost (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfHCom2RealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfHCom2RealNetPort wIn wOut) control A) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort 2 wIn wOut) maliciousGMW2WordOfHCom2CompNetPort control
      (maliciousGMW2WordProtocolOfHCom2 wIn wOut C) A Cset Z :=
  ⟨(hA.liftAdversary (party := sfePartyPort 2 wIn wOut)).replyCapOn_of_cost Cset Z hcost,
    ((maliciousGMW2WordProtocolOfHCom2_isPPT_of_fixedFinite wIn wOut C).corruptRouter
      (WordPort.computable_partyIndex (sfeInputPort wIn wOut))).replyCapOn_of_cost Cset _
      (hasPolyRequestCost_absorbAdversary (sfePartyPort 2 wIn wOut)
        (maliciousGMW2WordOfHCom2RealNetPort wIn wOut) control hcostA Cset Z hcost)⟩

/-! ### Emulation into the execution-capped target -/

/-- Intermediate synchronous-barrier step of `#1212` (restrictions as in the module docstring: ideal
`fHCom2Word` and `fMulOTWord`, fixed `(wIn, wOut, C)` `#5285`, environment `requestCost` bound
`#10521`; neither `Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC
[Canetti2020]): `maliciousGMW2WordDummySimOfHCom2 wIn wOut C` simulates `dummyAdversary` across all
four static corruption sets and carries full `Computational.ExecCap` into
`maliciousGMWAuthExecCutTarget 2 wIn wOut C`. -/
theorem maliciousGMW2WordOfHCom2_execCut_dummy_witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Computational.Witness (sfePartyPort 2 wIn wOut)
      (maliciousGMW2WordOfHCom2RealNetPort wIn wOut)
      (maliciousGMW2WordOfHCom2ExecCutSource wIn wOut
        (maliciousGMW2WordOfHCom2RealNetPort wIn wOut))
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C (maliciousGMW2WordOfHCom2RealNetPort wIn wOut))
      (maliciousGMW2WordProtocolOfHCom2 wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) where
  eligible := ⟨maliciousGMW2WordDummySimOfHCom2_isPPT_of_fixedFinite wIn wOut C, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C
    (maliciousGMW2WordDummySimOfHCom2_isPPT_of_fixedFinite wIn wOut C) Cset Z hZ.2⟩
  close Cset Z hZ :=
    (maliciousGMW2WordOfHCom2DummyWitness_of_syncBarrier C).close Cset Z ⟨hZ.1, trivial⟩

/-- Intermediate synchronous-barrier step of `#1212` (restrictions as in the module docstring: ideal
`fHCom2Word` and `fMulOTWord`, fixed `(wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible` `#5293`,
environment `requestCost` bound `#10521`; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]):
`compSim (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) A` simulates every
`maliciousGMW2WordOfHCom2ExecCutSource`-eligible adversary `A` across all four static corruption
sets and carries full `Computational.ExecCap` into
`maliciousGMWAuthExecCutTarget 2 wIn wOut C control`. -/
theorem maliciousGMW2WordOfHCom2_execCut_admissible_witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R}
    (hA : (maliciousGMW2WordOfHCom2ExecCutSource wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfHCom2ExecCutSource wIn wOut control)
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2WordProtocolOfHCom2 wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) A) where
  eligible := ⟨isPPT_compSim_maliciousGMW2WordSimOfHCom2_of_fixedFinite wIn wOut C hA.2, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C
    (isPPT_compSim_maliciousGMW2WordSimOfHCom2_of_fixedFinite wIn wOut C hA.2) Cset Z hZ.2⟩
  close Cset Z hZ := (maliciousGMW2WordOfHCom2Witness_of_syncBarrier C control hA).close
    Cset Z ⟨hZ.1, trivial⟩

/-- Intermediate synchronous-barrier step of `#1212` (restrictions as in the module docstring: ideal
`fHCom2Word` and `fMulOTWord`, fixed `(wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible` `#5293`,
environment `requestCost` bound `#10521`; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2WordProtocolOfHCom2 wIn wOut C`
directly over `(fHCom2Word, fMulOTWord)` into `maliciousGMWAuthExecCutTarget 2 wIn wOut C control`,
across all four static corruption sets `Cset ∈ {∅, {0}, {1}, {0, 1}}` and every control port. -/
theorem maliciousGMW2WordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfHCom2ExecCutSource wIn wOut control)
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2WordProtocolOfHCom2 wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol :=
  fun _ hA =>
    ⟨_, maliciousGMW2WordOfHCom2_execCut_admissible_witness_of_syncBarrier C control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- Under `maliciousGMW2WordOfHCom2ExecCutSource`, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated ideal execution of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with
`compSim (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) A`, at fixed `(wIn, wOut, C)`
(`#10521`, `#5285`, `#5293`). -/
theorem isPPT_ideal_exec_maliciousGMW2WordOfHCom2_execCut (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R}
    (hA : (maliciousGMW2WordOfHCom2ExecCutSource wIn wOut control).Eligible control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : (maliciousGMW2WordOfHCom2ExecCutSource wIn wOut control).Tests
      (sfePartyPort 2 wIn wOut) control A Cset Z) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (compSim (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) A) Cset Z κ z) :=
  (maliciousGMW2WordOfHCom2_execCut_admissible_witness_of_syncBarrier C control hA).isPPT_ideal_exec
    rfl (fun h => ((Computational.Profile.tests_execCut_iff (sfePartyPort 2 wIn wOut)
      (sfeBackPort 2) control (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      _ Cset Z).mp h).2)
    (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 wIn wOut C).toProtocol hZ

/-- Under `maliciousGMW2WordOfHCom2ExecCutSource`, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of
`maliciousGMW2WordProtocolOfHCom2 wIn wOut C` with `A`, at fixed `(wIn, wOut, C)`
(`#10521`, `#5285`, `#5293`). -/
theorem isPPT_real_exec_maliciousGMW2WordOfHCom2_execCut (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R}
    (hA : (maliciousGMW2WordOfHCom2ExecCutSource wIn wOut control).Eligible control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : (maliciousGMW2WordOfHCom2ExecCutSource wIn wOut control).Tests
      (sfePartyPort 2 wIn wOut) control A Cset Z) :
    IsPPT encBool (fun κ z => exec (maliciousGMW2WordProtocolOfHCom2 wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMW2WordProtocolOfHCom2_of_cost wIn wOut C hA.1
    hA.2.requestCostBounded Cset Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (maliciousGMW2WordProtocolOfHCom2_isPPT_of_fixedFinite wIn wOut C) hA.1 hZ.1 Cset
    hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
