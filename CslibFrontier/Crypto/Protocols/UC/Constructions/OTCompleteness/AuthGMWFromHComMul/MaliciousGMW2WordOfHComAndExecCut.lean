/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2WordOfHComAnd
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete

/-!
# Execution-Capped Emulation for Two-Party Malicious GMW over `(fHComAndWord, fMulOTWord)`

`AuthGMWFromHComMul.MaliciousGMW2WordOfHComAnd` emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2WordProtocolOfHComAnd wIn wOut C`
directly over ideal `fHComAndWord` and `fMulOTWord` into the uncapped target
`maliciousGMWAuthTarget`, which imposes no `Computational.ExecCap` on the untruncated ideal
execution (`#10521`). This module restates the asymptotic emulation into the existing
`Computational.Profile.execCut` target `maliciousGMWAuthExecCutTarget` (publicly re-exported from
`MaliciousGMW.Realize`) and certifies that both untruncated closed executions have uniform
strict-PPT output laws (`#1212`).

## Where the caps come from

* **Ideal `Computational.ProtocolCap` and `Computational.ExecCap`.** At fixed `(wIn, wOut, C)`,
  every reply of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` has bounded encoded length
  (`fsfe_circuitFunctionality_isReplyBounded`), so `Computational.ProtocolCap` holds for every
  simulator and every environment without a request-cost assumption on the simulator. Reused
  `execCap_fsfe_circuitFunctionality_of_cost` (in `MaliciousGMW.Realize`) yields full ideal-side
  `Computational.ExecCap` for every strict-PPT simulator against any environment with a
  polynomial-time computable unary `WordInterface.requestCost` bound.
* **`Computational.AdversaryCap`.** A strict-PPT certificate bounds a reply only relative to the
  incoming request and stored state, so an environment feeding replies back as requests can double
  their length in each round. The source profile `maliciousGMW2WordOfHComAndExecCutSource` therefore
  restricts environments to those whose total `WordInterface.requestCost` on
  `WordInterface.exec (sfePartyPort 2 wIn wOut) control` is bounded by a polynomial-time computable
  unary-encoded (hence polynomially bounded) function of `(1^κ, z)` (definitionally equal to
  `HasPolyRequestCost`, written out inline so `UC.PPT.Concrete` stays a private import). That
  condition depends only on the environment and mentions neither the adversary, simulator, protocol,
  circuit, nor corruption set.
* **Real `Computational.ExecCap`.** On the real side, `fHComAndWord` echoes queried slot indices,
  index lists (via `HComAndOutput.openedLin`), and stored AND-slot operand indices, so
  `execCap_maliciousGMW2WordProtocolOfHComAnd_of_cost` transports the environment's request-cost
  bound through any `AdversaryRequestCostBounded` strict-PPT adversary (requiring neither
  `SteadyAdversaryAdmissible` nor `Environment.IsPPT`) by applying `execCap_sfeProtocol_of_cost` (in
  `MaliciousGMW.Realize`) to `maliciousGMW2WordProtocolOfHComAnd_isPPT_of_fixedFinite`. Because
  `gmwCap 2 wIn wOut C` is constant in `κ`, no capacity-schedule or computability hypothesis is
  needed.
* **Closed strict-PPT output laws.** Both `isPPT_ideal_exec_maliciousGMW2WordOfHComAnd_execCut` and
  `isPPT_real_exec_maliciousGMW2WordOfHComAnd_execCut` apply `isPPT_exec_of_reachable` and require
  only `Adversary.IsPPT` and `AdversaryRequestCostBounded` on the adversary (not
  `SteadyAdversaryAdmissible`). On the ideal side, rewriting along `exec_compSim` absorbs `A` into
  `Z` via `Environment.IsPPT.absorbAdversary_of_reachable` and `hasPolyRequestCost_absorbAdversary`,
  then applies `execCap_fsfe_circuitFunctionality_of_cost` and `isPPT_exec_of_reachable` to
  `maliciousGMW2WordDummySimOfHComAnd wIn wOut C`, so the composed simulator itself need not be
  strict PPT.

Where `maliciousGMWAuthExecCutSource` requires a global `Machine.IsReplyBounded` bound on the
adversary, `maliciousGMW2WordOfHComAndExecCutSource` retains `SteadyAdversaryAdmissible` (which
`dummyAdversary` satisfies definitionally via `maliciousGMW2WordOfHComAndSource_eligible_dummy`) and
bounds the environment instead. The protocol and simulators
`maliciousGMW2WordDummySimOfHComAnd wIn wOut C` and
`compSim (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) A` are unchanged from
`AuthGMWFromHComMul.MaliciousGMW2WordOfHComAnd`, so the pointwise distinguishing advantage remains
at most `authGMW2MulCap (gmwCap 2 wIn wOut C) κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` (where
`authGMW2MulCap (gmwCap 2 wIn wOut C) κ = 6 * gmwCapVal 2 wIn wOut C + 1` is constant in `κ`), with
exact zero-error execution equality against `dummyAdversary` when
`(0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset` (`eval_exec_maliciousGMW2WordProtocolOfHComAnd_eq`).

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, fixed-circuit, single-session,
static-corruption (`Cset ∈ {∅, {0}, {1}, {0, 1}}`), pull-based, uniform strict-PPT word-port UC
model, with zero computational hardness assumptions. No equivalence with interactive Turing machine
UC [Canetti2020] is claimed. The remaining restrictions are:

* **Synchronous barrier (`_of_syncBarrier`).** Replacing `fAuthGMW` by
  `authGMW2WordProtocolOfHComAnd` inherits `authGMW2HybridWord`'s monolithic
  `AGMWNetQ.finalizeWire` activation (reading both honest parties' uncommunicated wire-command
  lists, skipping corrupted parties, and marking honest ready logs in one step) and
  `Finset.Nonempty`-gated `AGMWNetQ.abort`. The witnesses and emulation theorem carry the
  `_of_syncBarrier` suffix.
* **Ideal hybrids and outer channel (`#1212`).** `fHComAndWord` (at extended capacity
  `mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C))` on session `0`) and `fMulOTWord` (at string
  width `mulOTLen` on session `1`) remain ideal functionalities. Inside `hComMulWordProtocol`,
  `MulNetQ.respondChal1` and `MulNetQ.respondChal2` accept adversary-supplied bit lists, and
  `MulNetQ.abortParty` may selectively abort an undelivered requested multiplication session per
  party (including at `Cset = ∅`). Realizing both hybrids down to bit oblivious transfer is handled
  separately (`#1212`).
* **Fixed instance (`#5285`).** `(wIn, wOut, C)` and constant `gmwCap 2 wIn wOut C` are fixed
  outside `Protocol.IsPPT` and `Adversary.IsPPT`, so strict PPT is uniform in `κ` (and `z` for
  closed executions) rather than polynomial in `(wIn, wOut, |C|)` across growing circuit families.
* **Adversaries (`#5293`).** `maliciousGMW2WordOfHComAndExecCutSource` retains
  `SteadyAdversaryAdmissible` from `maliciousGMW2WordOfHComAndSource` so that
  `isPPT_compSim_maliciousGMW2WordSimOfHComAnd_of_fixedFinite` certifies target eligibility of
  `compSim (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) A`: the inner `hComMulSimWord` returns
  stored challenge bit lists of unbounded length on arbitrary off-trace states (length
  `mulCheckReps κ = κ + 1` when freshly sampled in `HComMulSimWord.Internal.simSendChal1Word`), so
  neither `Machine.IsReplyBounded` nor `AdversaryRequestCostBounded.isPPT_compSim_of_linearReply`
  applies. By contrast, `execCap_maliciousGMW2WordProtocolOfHComAnd_of_cost`,
  `isPPT_ideal_exec_maliciousGMW2WordOfHComAnd_execCut`, and
  `isPPT_real_exec_maliciousGMW2WordOfHComAnd_execCut` drop `SteadyAdversaryAdmissible` and require
  only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (and the dummy witness takes no
  steadiness premise).
* **Environments and concrete emulation (`#10521`, `#11047`).** The unary
  `WordInterface.requestCost` bound holds over every sequence of oracle replies, not only reachable
  ones, excluding reply-feedback strict-PPT environments admitted by
  `maliciousGMW2WordOfHComAndSource`. Uncapped `Computational.RuntimeBudget`-indexed concrete
  emulation (`maliciousGMW2WordOfHComAnd_concreteWitness_of_syncBarrier` and
  `maliciousGMW2WordOfHComAnd_concreteEmulates_of_syncBarrier`, with reply-cap floor `0`) stays in
  `AuthGMWFromHComMul.MaliciousGMW2WordOfHComAnd`, matching sibling execution-cut modules.
* **Auxiliary input and noncomputable ports.** `Computational.Close` quantifies over uniform
  strict-PPT auxiliary-input samplers rather than non-uniform advice.
  `maliciousGMW2WordOfHComAndExecCutSource` is `noncomputable` because
  `maliciousGMW2WordOfHComAndRealNetPort` is `noncomputable` (via
  `HComMulSimWord.hcomMulRealNetPort`), while `maliciousGMW2WordProtocolOfHComAnd` and
  `maliciousGMW2WordDummySimOfHComAnd` remain computable.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHComAndExecCutSource`:
  `maliciousGMW2WordOfHComAndSource` restricted to environments with a polynomial-time computable
  unary `WordInterface.requestCost` bound (pairing with
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthExecCutTarget` from `MaliciousGMW.Realize`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `execCap_maliciousGMW2WordProtocolOfHComAnd_of_cost`: real-side execution cap requiring only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` (reusing
  `execCap_fsfe_circuitFunctionality_of_cost` from `MaliciousGMW.Realize` on the ideal side).
* `maliciousGMW2WordOfHComAnd_execCut_dummy_witness_of_syncBarrier`,
  `maliciousGMW2WordOfHComAnd_execCut_admissible_witness_of_syncBarrier`,
  `maliciousGMW2WordOfHComAnd_emulatesOn_execCut_admissible_of_syncBarrier`: witnesses and emulation
  into `maliciousGMWAuthExecCutTarget`.
* `isPPT_ideal_exec_maliciousGMW2WordOfHComAnd_execCut`,
  `isPPT_real_exec_maliciousGMW2WordOfHComAnd_execCut`: uniform closed strict-PPT output laws of the
  untruncated ideal and real executions, requiring only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` on the adversary.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization and
  composition in the hybrid model, adapted here to this library's word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source profile -/

/-- Library definition (no cited definition): `maliciousGMW2WordOfHComAndSource wIn wOut control`
restricted to environments whose total `WordInterface.requestCost` on
`WordInterface.exec (sfePartyPort 2 wIn wOut) control` is at most a polynomial-time computable
unary-encoded (hence polynomially bounded) function of `(1^κ, z)`, whatever replies they receive
(`#10521`, `#5293`). The condition mentions neither the adversary, simulator, protocol, circuit, nor
corruption set; `maliciousGMW2WordOfHComAndSource_eligible_dummy` establishes `dummyAdversary`
eligibility definitionally. -/
@[expose] noncomputable def maliciousGMW2WordOfHComAndExecCutSource (wIn wOut : ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R :=
  { maliciousGMW2WordOfHComAndSource wIn wOut control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor `Environment.IsPPT`) and an environment of polynomially bounded
unary-computable `WordInterface.requestCost`, the untruncated real execution of
`maliciousGMW2WordProtocolOfHComAnd wIn wOut C` at fixed `(wIn, wOut, C)` carries full
`Computational.ExecCap` across every static corruption set (`#10521`, `#5285`, `#5293`). -/
theorem execCap_maliciousGMW2WordProtocolOfHComAnd_of_cost (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfHComAndRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfHComAndRealNetPort wIn wOut) control A) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort 2 wIn wOut) maliciousGMW2WordOfHComAndCompNetPort control
      (maliciousGMW2WordProtocolOfHComAnd wIn wOut C) A Cset Z :=
  execCap_sfeProtocol_of_cost 2 wIn wOut
    (maliciousGMW2WordProtocolOfHComAnd_isPPT_of_fixedFinite wIn wOut C) hA hcostA Cset Z hcost

/-! ### Emulation into the execution-capped target -/

/-- Intermediate synchronous-barrier step of `#1212` (restrictions as in the module docstring: ideal
`fHComAndWord` and `fMulOTWord`, fixed `(wIn, wOut, C)` `#5285`, and uniform polynomial-time unary
environment `WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]):
`maliciousGMW2WordDummySimOfHComAnd wIn wOut C` simulates `dummyAdversary` across all four static
corruption sets and carries full `Computational.ExecCap` into
`maliciousGMWAuthExecCutTarget 2 wIn wOut C`. No `SteadyAdversaryAdmissible` premise is required. -/
theorem maliciousGMW2WordOfHComAnd_execCut_dummy_witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Computational.Witness (sfePartyPort 2 wIn wOut)
      (maliciousGMW2WordOfHComAndRealNetPort wIn wOut)
      (maliciousGMW2WordOfHComAndExecCutSource wIn wOut
        (maliciousGMW2WordOfHComAndRealNetPort wIn wOut))
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C
        (maliciousGMW2WordOfHComAndRealNetPort wIn wOut))
      (maliciousGMW2WordProtocolOfHComAnd wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) where
  eligible := ⟨maliciousGMW2WordDummySimOfHComAnd_isPPT_of_fixedFinite wIn wOut C, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C
    (maliciousGMW2WordDummySimOfHComAnd_isPPT_of_fixedFinite wIn wOut C) Cset Z hZ.2⟩
  close Cset Z hZ :=
    (maliciousGMW2WordOfHComAndDummyWitness_of_syncBarrier C).close Cset Z ⟨hZ.1, trivial⟩

/-- Intermediate synchronous-barrier step of `#1212` (restrictions as in the module docstring: ideal
`fHComAndWord` and `fMulOTWord`, fixed `(wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible`
`#5293`, and uniform polynomial-time unary environment `WordInterface.requestCost` bound `#10521`;
neither `Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]):
`compSim (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) A` simulates every
`maliciousGMW2WordOfHComAndExecCutSource`-eligible adversary `A` across all four static corruption
sets and carries full `Computational.ExecCap` into
`maliciousGMWAuthExecCutTarget 2 wIn wOut C control`. -/
theorem maliciousGMW2WordOfHComAnd_execCut_admissible_witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R}
    (hA : (maliciousGMW2WordOfHComAndExecCutSource wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfHComAndExecCutSource wIn wOut control)
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2WordProtocolOfHComAnd wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) A) where
  eligible := ⟨isPPT_compSim_maliciousGMW2WordSimOfHComAnd_of_fixedFinite wIn wOut C hA.2, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C
    (isPPT_compSim_maliciousGMW2WordSimOfHComAnd_of_fixedFinite wIn wOut C hA.2) Cset Z hZ.2⟩
  close Cset Z hZ :=
    (maliciousGMW2WordOfHComAndWitness_of_syncBarrier C control hA).close Cset Z ⟨hZ.1, trivial⟩

/-- Intermediate synchronous-barrier step of `#1212` (restrictions as in the module docstring: ideal
`fHComAndWord` and `fMulOTWord`, fixed `(wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible`
`#5293`, and uniform polynomial-time unary environment `WordInterface.requestCost` bound `#10521`;
neither `Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]):
uniform strict-PPT emulation of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by
`maliciousGMW2WordProtocolOfHComAnd wIn wOut C` directly over `(fHComAndWord, fMulOTWord)` into
`maliciousGMWAuthExecCutTarget 2 wIn wOut C control`, across all four static corruption sets
`Cset ∈ {∅, {0}, {1}, {0, 1}}` and every control port. -/
theorem maliciousGMW2WordOfHComAnd_emulatesOn_execCut_admissible_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfHComAndExecCutSource wIn wOut control)
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2WordProtocolOfHComAnd wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol :=
  fun _ hA =>
    ⟨_, maliciousGMW2WordOfHComAnd_execCut_admissible_witness_of_syncBarrier C control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and any `maliciousGMW2WordOfHComAndExecCutSource`-admitted environment
`Z`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated
ideal execution of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with
`compSim (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) A`, at fixed `(wIn, wOut, C)` and every
static corruption set (`#1212`, `#10521`, `#5285`, `#5293`; not ITM UC [Canetti2020]). Absorbs `A`
into `Z` along `exec_compSim` so the composed simulator itself need not be strict PPT. -/
theorem isPPT_ideal_exec_maliciousGMW2WordOfHComAnd_execCut (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfHComAndRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfHComAndRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : (maliciousGMW2WordOfHComAndExecCutSource wIn wOut control).Tests
      (sfePartyPort 2 wIn wOut) control A Cset Z) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (compSim (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) A) Cset Z κ z) := by
  have hS := maliciousGMW2WordDummySimOfHComAnd_isPPT_of_fixedFinite wIn wOut C
  have hcaps := execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C hS Cset
    (absorbAdversary Cset A Z)
    (hasPolyRequestCost_absorbAdversary (sfePartyPort 2 wIn wOut)
      (maliciousGMW2WordOfHComAndRealNetPort wIn wOut) control hcostA Cset Z hZ.2)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 wIn wOut C).toProtocol hS
    (hZ.1.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfePartyPort 2 wIn wOut)).replyCapOn_of_cost Cset Z hZ.2))
    Cset hcaps.1 hcaps.2

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and any `maliciousGMW2WordOfHComAndExecCutSource`-admitted environment
`Z`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated
real execution of `maliciousGMW2WordProtocolOfHComAnd wIn wOut C` with `A`, at fixed
`(wIn, wOut, C)` and every static corruption set (`#1212`, `#10521`, `#5285`, `#5293`; not ITM UC
[Canetti2020]). -/
theorem isPPT_real_exec_maliciousGMW2WordOfHComAnd_execCut (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfHComAndRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfHComAndRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : (maliciousGMW2WordOfHComAndExecCutSource wIn wOut control).Tests
      (sfePartyPort 2 wIn wOut) control A Cset Z) :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMW2WordProtocolOfHComAnd wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMW2WordProtocolOfHComAnd_of_cost wIn wOut C hA hcostA Cset Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (maliciousGMW2WordProtocolOfHComAnd_isPPT_of_fixedFinite wIn wOut C) hA hZ.1 Cset
    hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
