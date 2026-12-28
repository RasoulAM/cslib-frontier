/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMWWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap

/-!
# Execution-Capped UC Emulation for Two-Party Malicious GMW over `fHComMulWord`

Original library hardening module (no cited external theorem endpoint; intermediate step toward
`#1212` and `#10521`). `AuthGMWFromHComMul.MaliciousGMWWordRealize` emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2WordProtocol wIn wOut C` directly
over ideal `fHComMulWord (authGMW2MulCap (gmwCap 2 wIn wOut C))` into the uncapped target
`maliciousGMWAuthTarget`, which imposes no `Computational.ExecCap` on the untruncated ideal
execution (`#10521`). This module restates both the concrete `Computational.RuntimeBudget`-indexed
and asymptotic emulation steps into the existing `Computational.Profile.execCut` target
`maliciousGMWAuthExecCutTarget` (publicly re-exported from `MaliciousGMW.Realize`), supplies
steadiness-free ideal and real `Computational.ExecCap` bounds, and certifies that both untruncated
closed executions have uniform strict-PPT output laws without `SteadyAdversaryAdmissible`.

## Where the caps and output laws come from

* **Ideal `ProtocolCap` and `ExecCap`.** At fixed `(wIn, wOut, C)`, every reply of
  `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` has bounded encoded length
  (`fsfe_circuitFunctionality_isReplyBounded`, via `length_sfePartyPort_reply_le` and
  `length_sfeBackPort_reply_le`), so `Computational.ProtocolCap` holds for every simulator and every
  environment without any request-cost assumption on the simulator. For a strict-PPT simulator such
  as `maliciousGMW2WordDummySim wIn wOut C`, `execCap_fsfe_circuitFunctionality_of_cost` (reused
  from `MaliciousGMW.Realize`) yields full `Computational.ExecCap`. For the right-associated
  composed simulator combining `maliciousGMWAuthSim 2 wIn wOut C` with
  `compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A` via `compSim` of
  `AuthGMWFromHComMul.MaliciousGMWWordRealize`, `execCap_maliciousGMW2WordSim_compSim_of_cost` drops
  `SteadyAdversaryAdmissible` by applying `Computational.adversaryCap_compSim_of_cost` to the inner
  `hybridSim` of `authGMW2SimWord` and lifting through `Computational.adversaryCap_compSim` using
  `maliciousGMWAuthSim_isReplyBounded`.
* **Environment restriction (`AdversaryCap`).** A strict-PPT certificate bounds a reply only
  relative to the incoming request and stored state, so an environment feeding replies back as
  requests can double their length in each round. `maliciousGMW2WordExecCutSource` therefore asks
  for a uniform polynomial-time computable unary-encoded bound on the environment's total
  `WordInterface.requestCost` over `WordInterface.exec (sfePartyPort 2 wIn wOut) control`
  (definitionally equal to `HasPolyRequestCost`, written out inline so
  `CslibFrontier.Crypto.Protocols.UC.PPT.Concrete` stays outside the public imports, matching
  `MaliciousGMW.Realize`, `MaliciousGMW2WordOfHCom2ExecCut`, and `MaliciousGMW2WordOfBitOTExecCut`).
  The condition depends on the environment alone and mentions neither the adversary, simulator,
  protocol, circuit, nor corruption set.
* **Real `ExecCap`.** Even at fixed capacity `gmwCap 2 wIn wOut C`, `agmwRealNetPort` carries
  `HComMulOutput` and `HComMulBackR` replies (such as `openedLin` lists and `mulStatus` specs) whose
  lengths depend on queries and state, so `execCap_maliciousGMW2WordProtocol_of_cost` delegates to
  `execCap_sfeProtocol_of_cost` with `maliciousGMW2WordProtocol_isPPT_of_fixedFinite`, transporting
  the environment's request-cost bound through any strict-PPT `AdversaryRequestCostBounded`
  adversary without requiring `SteadyAdversaryAdmissible` or `Environment.IsPPT`.
* **Closed strict-PPT output laws.** `isPPT_real_exec_maliciousGMW2Word_of_cost` applies
  `isPPT_exec_of_reachable` directly. `isPPT_ideal_exec_maliciousGMW2Word_of_cost` reassociates the
  right-associated composed simulator onto `maliciousGMW2WordDummySim wIn wOut C` with `A` absorbed
  into `Z` via `exec_compSim` and `absorbAdversary_compSim`, certifies the absorbed environment with
  `Environment.IsPPT.absorbAdversary_of_reachable` and `hasPolyRequestCost_absorbAdversary`, and
  applies `isPPT_exec_of_reachable` to `maliciousGMW2WordDummySim_isPPT_of_fixedFinite`. Neither
  theorem requires `SteadyAdversaryAdmissible`, because the composed simulator itself need not be
  strict PPT. (The same `exec_compSim` and `absorbAdversary_compSim` rewrite transfers the ideal
  output law to the left-associated `compSim (maliciousGMW2WordDummySim wIn wOut C) A`, and the
  direct dummy simulator `maliciousGMW2WordDummySim wIn wOut C` follows via
  `Computational.Witness.isPPT_ideal_exec` on
  `maliciousGMW2Word_execCut_dummy_witness_of_syncBarrier`.)

The protocol, simulators, and exact zero-error execution identities
`eval_exec_maliciousGMW2Word_dummy_eq` and `eval_exec_maliciousGMW2Word_eq` are unchanged from
`AuthGMWFromHComMul.MaliciousGMWWordRealize`: the concrete theorems retain identity budget map,
reply-cap floor `0`, and exact error `0` across all four static corruption sets
`Cset ∈ {∅, {0}, {1}, {0, 1}}`. Only the admitted environments and the obligations on the ideal side
differ.

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, fixed-circuit, single-session,
static-corruption (`Cset : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model, with
zero computational hardness assumptions. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed. The remaining restrictions are:

* **Synchronous barriers (`#1212`).** The `_of_syncBarrier` suffix marks the stand-ins inherited
  from `authGMW2HybridWord`: monolithic `AGMWNetQ.finalizeWire` (reading both parties'
  uncommunicated wire-command lists, short-circuiting `i ∈ Cset`, and atomically marking honest
  ready logs via `agmwSetReadyWord`) and `Finset.Nonempty`-gated synchronous `AGMWNetQ.abort` via
  `agmwSetAbortWord` (with zero `fHComMulWord` calls).
* **Hybrid model (`#1212`).** `fHComMulWord (authGMW2MulCap (gmwCap 2 wIn wOut C))` remains an ideal
  hybrid functionality, not realized from bit OT.
* **Fixed instance (`#5285`).** `(wIn, wOut, C)` and constant `gmwCap 2 wIn wOut C` are fixed
  outside `Protocol.IsPPT`, `Adversary.IsPPT`, and `IsPPT`. Strict PPT is uniform in `κ` (and `z`
  for closed executions), not polynomial in `(wIn, wOut, |C|)` across growing circuit families, and
  the outer hybrid and simulator certificates use fixed-instance `IsOraclePPTOn.finite_cases`
  witnesses (`maliciousGMW2WordProtocol_isPPT_of_fixedFinite`,
  `maliciousGMW2WordDummySim_isPPT_of_fixedFinite`,
  `isPPT_compSim_maliciousGMW2WordSim_of_fixedFinite`).
* **Adversaries (`#5293`).** `maliciousGMW2WordExecCutSource` retains `SteadyAdversaryAdmissible`
  from `maliciousGMW2WordSource` (so `maliciousGMW2WordSource_eligible_dummy` establishes
  `dummyAdversary` eligibility definitionally) to discharge target eligibility in the general
  witness and emulation theorems via `isPPT_compSim_maliciousGMW2WordSim_of_fixedFinite`. The
  standalone execution-cap theorems and both closed `IsPPT` output laws require only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` (implied by
  `SteadyAdversaryAdmissible.requestCostBounded`).
* **Environments and `RuntimeBudget` scope (`#10521`, `#11047`).** The unary
  `WordInterface.requestCost` bound holds over every sequence of oracle replies, not only reachable
  ones, excluding reply-feedback strict-PPT environments admitted by `maliciousGMW2WordSource`.
  `Computational.ConcreteProfile.ofRuntime` bounds only the environment and auxiliary-input sampler
  at `κ` (reply-cap floor `0`, identity budget map), not the adversary or simulator, while carrying
  the uniform request-cost bound (and, on the target, `Computational.ExecCap`) inside its tester.
* **Auxiliary input and computability.** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice. `maliciousGMW2WordExecCutSource`,
  `maliciousGMW2WordExecCutRuntimeSource`, `maliciousGMW2WordProtocol`, and
  `maliciousGMW2WordDummySim` are all computable (inheriting from `maliciousGMW2WordSource` and
  `maliciousGMW2WordRealNetPort`).

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `maliciousGMW2WordExecCutSource`: `maliciousGMW2WordSource` restricted to environments with a
  uniform polynomial-time computable unary `WordInterface.requestCost` bound (paired with
  `maliciousGMWAuthExecCutTarget`, re-exported from `MaliciousGMW.Realize`).
* `maliciousGMW2WordExecCutRuntimeSource`: `Computational.RuntimeBudget`-indexed form of
  `maliciousGMW2WordExecCutSource` with reply-cap floor `0`.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `execCap_maliciousGMW2WordSim_compSim_of_cost`: steadiness-free ideal-side `Computational.ExecCap`
  for the right-associated composed simulator (complementing reused
  `execCap_fsfe_circuitFunctionality_of_cost` from `MaliciousGMW.Realize`).
* `execCap_maliciousGMW2WordProtocol_of_cost`: steadiness-free real-side `Computational.ExecCap` for
  `maliciousGMW2WordProtocol` (via `execCap_sfeProtocol_of_cost`).
* `maliciousGMW2Word_execCut_concreteWitness_of_syncBarrier`,
  `maliciousGMW2Word_execCut_concreteEmulates_of_syncBarrier`: concrete `RuntimeBudget`-indexed
  witness and emulation into `Computational.ConcreteProfile.ofRuntime` of
  `maliciousGMWAuthExecCutTarget` with exact error `0`.
* `maliciousGMW2Word_execCut_dummy_witness_of_syncBarrier`,
  `maliciousGMW2Word_execCut_admissible_witness_of_syncBarrier`,
  `maliciousGMW2Word_emulatesOn_execCut_admissible_of_syncBarrier`: asymptotic witnesses and
  `Computational.EmulatesOn` into `maliciousGMWAuthExecCutTarget`.
* `isPPT_ideal_exec_maliciousGMW2Word_of_cost`, `isPPT_real_exec_maliciousGMW2Word_of_cost`: uniform
  closed strict-PPT output laws of the untruncated ideal and real executions without
  `SteadyAdversaryAdmissible`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], ePrint 2000/067 (rev. Feb 11,
  2020), Section 4, Section 6.1 (pp. 58-62, Theorem 22 and Corollaries 23-24), and
  Section 7.1.1 (p. 74): static-corruption UC realization and hybrid composition, adapted here to
  this library's word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 (pp. 708-728) treat malicious security via the GMW
  zero-knowledge compiler (this construction instead evaluates Boolean circuits via committed
  authenticated shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source profiles -/

/-- Library definition (no cited definition): `maliciousGMW2WordSource wIn wOut control` restricted
to environments whose total `WordInterface.requestCost` on
`WordInterface.exec (sfePartyPort 2 wIn wOut) control` is at most a polynomial-time computable
unary-encoded function of `(1^κ, z)`, whatever replies they receive (`#10521`, `#5293`). The tester
mentions neither the adversary, simulator, protocol, circuit, nor corruption set;
`maliciousGMW2WordSource_eligible_dummy` gives `dummyAdversary` eligibility definitionally. -/
@[expose] def maliciousGMW2WordExecCutSource (wIn wOut : ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R :=
  { maliciousGMW2WordSource wIn wOut control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z)) }

/-- Library definition (no cited definition): concrete `Computational.RuntimeBudget`-indexed form of
`maliciousGMW2WordExecCutSource wIn wOut control` with reply-cap floor `0` (`#10521`, `#11047`). -/
@[expose] def maliciousGMW2WordExecCutRuntimeSource (wIn wOut : ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
    (maliciousGMW2WordExecCutSource wIn wOut control) (fun _ => 0)

/-! ### Steadiness-free execution caps -/

/-- Steadiness-free ideal-side execution cap (`#10521`, `#5285`, `#5293`): for every strict-PPT,
`AdversaryRequestCostBounded` adversary `A` (without `SteadyAdversaryAdmissible`) and every
environment `Z` with a polynomial-time computable unary `WordInterface.requestCost` bound (without
`Environment.IsPPT`), the right-associated composed simulator of `maliciousGMW2WordProtocol` carries
full `Computational.ExecCap` against `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` at fixed
`(wIn, wOut, C)`. -/
theorem execCap_maliciousGMW2WordSim_compSim_of_cost (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : A.IsPPT (maliciousGMW2WordRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded (maliciousGMW2WordRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort 2 wIn wOut) (sfeBackPort 2) control
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (compSim (maliciousGMWAuthSim 2 wIn wOut C)
        (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A)) Cset Z := by
  have hInner := Adversary.IsPPT.hybridSim (sfePartyPort 2 wIn wOut)
    (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (authGMW2SimWord_isPPT (cap := gmwCap 2 wIn wOut C) (.const (gmwCapVal 2 wIn wOut C)))
  exact ⟨Computational.adversaryCap_compSim (maliciousGMWAuthSim_isReplyBounded 2 wIn wOut C)
      (Computational.adversaryCap_compSim_of_cost (sfePartyPort 2 wIn wOut)
        (maliciousGMW2WordRealNetPort wIn wOut) (gmwAuthRealNetPort 2 wIn wOut) control
        hInner hA hcostA Cset Z hcost),
    Computational.ReplyCap.of_global _ Cset
      (fsfe_circuitFunctionality_isReplyBounded 2 wIn wOut C).routeCorrupt⟩

/-- Steadiness-free real-side execution cap (`#10521`, `#5285`, `#5293`): for every strict-PPT,
`AdversaryRequestCostBounded` adversary `A` (without `SteadyAdversaryAdmissible`) and every
environment `Z` with a polynomial-time computable unary `WordInterface.requestCost` bound (without
`Environment.IsPPT`), the untruncated real execution of `maliciousGMW2WordProtocol wIn wOut C` at
fixed `(wIn, wOut, C)` carries full `Computational.ExecCap`. -/
theorem execCap_maliciousGMW2WordProtocol_of_cost (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : A.IsPPT (maliciousGMW2WordRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded (maliciousGMW2WordRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort 2 wIn wOut) maliciousGMW2WordCompNetPort control
      (maliciousGMW2WordProtocol wIn wOut C) A Cset Z :=
  execCap_sfeProtocol_of_cost 2 wIn wOut
    (maliciousGMW2WordProtocol_isPPT_of_fixedFinite wIn wOut C) hA hcostA Cset Z hcost

/-! ### Concrete and asymptotic emulation into the execution-capped target -/

/-- Synchronous-barrier hybrid-model step of `#1212` (ideal `fHComMulWord`, fixed `(wIn, wOut, C)`
`#5285`, `SteadyAdversaryAdmissible` `#5293`, unary environment `WordInterface.requestCost` bound
`#10521`, `RuntimeBudget` bounding only `(Z, draw)` `#11047`; not ITM UC [Canetti2020]):
`Computational.ConcreteWitness` pairing any `maliciousGMW2WordExecCutSource`-eligible adversary `A`
with the composed simulator into `Computational.ConcreteProfile.ofRuntime` of
`maliciousGMWAuthExecCutTarget`, with identity budget map, reply-cap floor `0`, and exact error
`0`. -/
theorem maliciousGMW2Word_execCut_concreteWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : (maliciousGMW2WordExecCutSource wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness
      (maliciousGMW2WordExecCutRuntimeSource wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
        (maliciousGMWAuthExecCutTarget 2 wIn wOut C control) (fun _ => 0))
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim 2 wIn wOut C)
        (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A))
      (fun _ b => b) (fun _ _ => 0) :=
  let w := maliciousGMW2Word_concreteWitness_of_syncBarrier C control hA
  { eligible := w.eligible
    carry := fun _ _ Cset Z _ h =>
      ⟨execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C w.eligible.1 Cset Z h.1, h.2⟩
    bound := fun κ b Cset Z draw h => w.bound κ b Cset Z draw ⟨trivial, h.2⟩ }

/-- Synchronous-barrier hybrid-model step of `#1212` (ideal `fHComMulWord`, fixed `(wIn, wOut, C)`
`#5285`, `SteadyAdversaryAdmissible` `#5293`, unary environment `WordInterface.requestCost` bound
`#10521`, `RuntimeBudget` bounding only `(Z, draw)` `#11047`; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): `Computational.ConcreteEmulates` of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2WordProtocol wIn wOut C` into
`Computational.ConcreteProfile.ofRuntime` of `maliciousGMWAuthExecCutTarget`, with identity budget
map, reply-cap floor `0`, and exact error `0`. -/
theorem maliciousGMW2Word_execCut_concreteEmulates_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMW2WordExecCutRuntimeSource wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
        (maliciousGMWAuthExecCutTarget 2 wIn wOut C control) (fun _ => 0))
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, maliciousGMW2Word_execCut_concreteWitness_of_syncBarrier C control hA⟩

/-- Synchronous-barrier hybrid-model step of `#1212` (ideal `fHComMulWord`, fixed `(wIn, wOut, C)`
`#5285`, unary environment `WordInterface.requestCost` bound `#10521`; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): `maliciousGMW2WordDummySim wIn wOut C`
simulates `dummyAdversary` directly across all four static corruption sets and carries full
`Computational.ExecCap` into `maliciousGMWAuthExecCutTarget`. No `SteadyAdversaryAdmissible`
premise is required. -/
theorem maliciousGMW2Word_execCut_dummy_witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Computational.Witness (sfePartyPort 2 wIn wOut) (maliciousGMW2WordRealNetPort wIn wOut)
      (maliciousGMW2WordExecCutSource wIn wOut (maliciousGMW2WordRealNetPort wIn wOut))
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C (maliciousGMW2WordRealNetPort wIn wOut))
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2WordDummySim wIn wOut C) :=
  let w := maliciousGMW2WordDummyWitness_of_syncBarrier C
  w.mono id (fun _ _ hZ => ⟨hZ.1, trivial⟩) fun Cset Z hZ _ =>
    ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C w.eligible.1 Cset Z hZ.2⟩

/-- Synchronous-barrier hybrid-model step of `#1212` (ideal `fHComMulWord`, fixed `(wIn, wOut, C)`
`#5285`, `SteadyAdversaryAdmissible` `#5293`, unary environment `WordInterface.requestCost` bound
`#10521`; neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]): the composed simulator
simulates every `maliciousGMW2WordExecCutSource`-eligible adversary `A` across all four static
corruption sets and carries full `Computational.ExecCap` into `maliciousGMWAuthExecCutTarget`. -/
theorem maliciousGMW2Word_execCut_admissible_witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : (maliciousGMW2WordExecCutSource wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordExecCutSource wIn wOut control)
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim 2 wIn wOut C)
        (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A)) :=
  (maliciousGMW2Word_execCut_concreteWitness_of_syncBarrier C control hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_zero

/-- Synchronous-barrier hybrid-model step of `#1212` (ideal `fHComMulWord`, fixed `(wIn, wOut, C)`
`#5285`, `SteadyAdversaryAdmissible` `#5293`, unary environment `WordInterface.requestCost` bound
`#10521`; neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor ITM UC
[Canetti2020]): uniform strict-PPT emulation of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by
`maliciousGMW2WordProtocol wIn wOut C` into `maliciousGMWAuthExecCutTarget`, for every fixed `wIn`,
`wOut`, and Boolean circuit `C`, every static corruption set, and every control port. Unlike
`maliciousGMW2Word_emulatesOn_admissible_of_syncBarrier`, the simulator must keep the untruncated
ideal execution within `Computational.ExecCap`. -/
theorem maliciousGMW2Word_emulatesOn_execCut_admissible_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordExecCutSource wIn wOut control)
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol :=
  fun _ hA => ⟨_, maliciousGMW2Word_execCut_admissible_witness_of_syncBarrier C control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT, `AdversaryRequestCostBounded` adversary `A` (without
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated ideal execution of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with the right-associated composed simulator of
`maliciousGMW2WordProtocol`, at fixed `(wIn, wOut, C)` and every static corruption set (`#1212`,
`#5285`, `#5293`, `#10521`; not ITM UC [Canetti2020]). Reassociates along `exec_compSim` and
`absorbAdversary_compSim` to absorb `A` into `Z` via
`Environment.IsPPT.absorbAdversary_of_reachable`, so the composed simulator itself need not be
strict PPT. Covers every `maliciousGMW2WordExecCutSource`-admitted pair via
`SteadyAdversaryAdmissible.requestCostBounded`. -/
theorem isPPT_ideal_exec_maliciousGMW2Word_of_cost (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : A.IsPPT (maliciousGMW2WordRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded (maliciousGMW2WordRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort 2 wIn wOut) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (compSim (maliciousGMWAuthSim 2 wIn wOut C)
        (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A)) Cset Z κ z) := by
  have hS := maliciousGMW2WordDummySim_isPPT_of_fixedFinite wIn wOut C
  have hZA := hZ.absorbAdversary_of_reachable hA Cset
    ((hA.liftAdversary (party := sfePartyPort 2 wIn wOut)).replyCapOn_of_cost Cset Z hcost)
  have hcaps := execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C hS Cset
    (absorbAdversary Cset A Z)
    (hasPolyRequestCost_absorbAdversary (sfePartyPort 2 wIn wOut)
      (maliciousGMW2WordRealNetPort wIn wOut) control hcostA Cset Z hcost)
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 wIn wOut C).toProtocol hS hZA Cset
    hcaps.1 hcaps.2).congr fun κ z => by
      simp only [maliciousGMW2WordDummySim, exec_compSim, absorbAdversary_compSim]

/-- For every strict-PPT, `AdversaryRequestCostBounded` adversary `A` (without
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of
`maliciousGMW2WordProtocol wIn wOut C` with `A`, at fixed `(wIn, wOut, C)` and every static
corruption set (`#1212`, `#5285`, `#5293`, `#10521`; not ITM UC [Canetti2020]). Covers every
`maliciousGMW2WordExecCutSource`-admitted pair via `SteadyAdversaryAdmissible.requestCostBounded`.
-/
theorem isPPT_real_exec_maliciousGMW2Word_of_cost (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : A.IsPPT (maliciousGMW2WordRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded (maliciousGMW2WordRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort 2 wIn wOut) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (maliciousGMW2WordProtocol wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMW2WordProtocol_of_cost wIn wOut C hA hcostA Cset Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (maliciousGMW2WordProtocol_isPPT_of_fixedFinite wIn wOut C) hA hZ Cset hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
