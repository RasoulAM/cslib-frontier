/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap

/-!
# Execution-Capped UC Emulation for `n`-Party Malicious GMW over `(fMultiHComWord, fHComMulWord)`

Original library hardening module (no cited external theorem endpoint; intermediate step toward
`#1212` and `#10521`). `AuthGMWMultiParty.MaliciousGMWWordRealize` emulates
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWWordProtocol n wIn wOut C` over
ideal `fMultiHComWord` and pairwise `fHComMulWord` sessions into the uncapped target
`maliciousGMWAuthTarget`, which imposes no `Computational.ExecCap` on the untruncated ideal
execution (`#10521`). This module restates both the concrete `Computational.RuntimeBudget`-indexed
and asymptotic emulation steps into the existing `Computational.Profile.execCut` target
`maliciousGMWAuthExecCutTarget` (publicly re-exported from `MaliciousGMW.Realize`), supplies
steadiness-free ideal and real `Computational.ExecCap` bounds, and certifies that both untruncated
closed executions have uniform strict-PPT output laws without `SteadyAdversaryAdmissible`.

## Where the caps and output laws come from

* **Ideal `ProtocolCap` and `ExecCap`.** At fixed `(n, wIn, wOut, C)`, every reply of
  `fsfe (MPC.circuitFunctionality n wIn wOut C)` has bounded encoded length
  (`fsfe_circuitFunctionality_isReplyBounded`, via `length_sfePartyPort_reply_le` and
  `length_sfeBackPort_reply_le`), so `Computational.ProtocolCap` holds for every simulator and every
  environment without any request-cost assumption on the simulator. For a strict-PPT simulator such
  as `maliciousGMWWordDummySim n wIn wOut C`, `execCap_fsfe_circuitFunctionality_of_cost` (reused
  from `MaliciousGMW.Realize`) gives full `Computational.ExecCap`. For the right-associated
  composed simulator combining `maliciousGMWAuthSim n wIn wOut C` with
  `compSim (hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))) A` via `compSim`
  of `AuthGMWMultiParty.MaliciousGMWWordRealize`, `execCap_maliciousGMWWordSim_compSim_of_cost`
  drops `SteadyAdversaryAdmissible` by applying `Computational.adversaryCap_compSim_of_cost` to the
  inner `hybridSim` of `authGMWSimWord` and lifting through `Computational.adversaryCap_compSim`
  using `maliciousGMWAuthSim_isReplyBounded`.
* **Environment restriction (`AdversaryCap`).** A strict-PPT certificate bounds a reply only
  relative to the incoming request and stored state, so an environment feeding replies back as
  requests can double their length in each round. `maliciousGMWWordExecCutSource` therefore asks for
  a uniform polynomial-time computable unary-encoded bound on the environment's total
  `WordInterface.requestCost` over `WordInterface.exec (sfePartyPort n wIn wOut) control`
  (definitionally equal to `HasPolyRequestCost`, written out inline so
  `CslibFrontier.Crypto.Protocols.UC.PPT.Concrete` stays outside the public imports, matching
  `MaliciousGMW.Realize`, `AuthGMWExecCut`, and `MaliciousGMWWordOfHCom2ExecCut`). The condition
  depends on the environment alone and mentions neither the adversary, simulator, protocol, circuit,
  nor corruption set.
* **Real `ExecCap`.** Even at fixed capacity `gmwCap n wIn wOut C`, session-`0` `fMultiHComWord`
  echoes queried slot-index lists in `MultiHComOutput.openedLin` (and `fHComMulWord` replies depend
  on queries and state), so `execCap_maliciousGMWWordProtocol_of_cost` delegates to
  `execCap_sfeProtocol_of_cost` with `maliciousGMWWordProtocol_isPPT_of_fixedFinite`, transporting
  the environment's request-cost bound through any strict-PPT `AdversaryRequestCostBounded`
  adversary without requiring `SteadyAdversaryAdmissible` or `Environment.IsPPT`.
* **Closed strict-PPT output laws.** `isPPT_real_exec_maliciousGMWWord_of_cost` applies
  `isPPT_exec_of_reachable` directly. `isPPT_ideal_exec_maliciousGMWWord_of_cost` reassociates the
  right-associated composed simulator onto `maliciousGMWWordDummySim n wIn wOut C` with `A`
  absorbed into `Z` via `exec_compSim` and `absorbAdversary_compSim`, certifies the absorbed
  environment with `Environment.IsPPT.absorbAdversary_of_reachable` and
  `hasPolyRequestCost_absorbAdversary`, and applies `isPPT_exec_of_reachable` to
  `maliciousGMWWordDummySim_isPPT_of_fixedFinite`. Neither theorem requires
  `SteadyAdversaryAdmissible`, because the composed simulator itself need not be strict PPT. (The
  same `exec_compSim` and `absorbAdversary_compSim` rewrite transfers the ideal output law to the
  left-associated `compSim (maliciousGMWWordDummySim n wIn wOut C) A`, and the direct dummy
  simulator `maliciousGMWWordDummySim n wIn wOut C` follows via
  `Computational.Witness.isPPT_ideal_exec` on
  `maliciousGMWWord_execCut_dummy_witness_of_syncBarrier`.)

The protocol, simulators, and statistical error bounds are unchanged from
`AuthGMWMultiParty.MaliciousGMWWordRealize`: pointwise advantage is at most
`gmwCapVal n wIn wOut C * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` (vanishing at
`Cset = ∅` and `Cset = Finset.univ`, hence for `n = 1`), and the concrete theorems use
`authGMWWordErr n (gmwCap n wIn wOut C) κ` with identity budget map and reply-cap floor `0`. Only
the admitted environments and the obligations on the ideal side differ.

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, fixed-circuit, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model, with no computational hardness
assumption. No equivalence with interactive Turing machine UC [Canetti2020] is claimed. The
remaining restrictions are:

* **Synchronous barriers (`#1212`).** The `_of_syncBarrier` suffix marks the stand-ins inherited
  from `authGMWHybridWord`: monolithic `AuthGMWNetQ.finalizeWire` (branching on `i ∈ Cset`,
  inspecting multiple parties' states, and implicitly relaying the input owner's `mpGMWPairLinIn`
  check), `Finset.Nonempty`-gated synchronous `AuthGMWNetQ.abort` (a no-op at `Cset = ∅`), and the
  shared write-once public transcript (as in `AuthGMWHybridState.pub`).
* **Hybrid model (`#1212`).** The protocol runs over ideal
  `authGMWSubFamilyWord n (gmwCap n wIn wOut C)` sessions (one `fMultiHComWord` and `pairCount n`
  pairwise `fHComMulWord` instances), not realizations of them.
* **Fixed instance (`#5285`).** `(n, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed
  outside `Protocol.IsPPT`, `Adversary.IsPPT`, and `IsPPT`, with `[NeZero n]` (at `n = 0` no total
  party `WordPort` exists; at `n = 1`, `pairCount 1 = 0`). Strict PPT is uniform in `κ` (and `z` for
  closed executions), not across growing `n` or growing circuit families, and the outer hybrid and
  simulator certificates use fixed-instance `IsOraclePPTOn.finite_cases` witnesses
  (`maliciousGMWWordProtocol_isPPT_of_fixedFinite`,
  `maliciousGMWWordDummySim_isPPT_of_fixedFinite`,
  `isPPT_compSim_maliciousGMWWordSim_of_fixedFinite`).
* **Adversaries (`#5293`).** `maliciousGMWWordExecCutSource` retains `SteadyAdversaryAdmissible`
  from `maliciousGMWWordSource` (so `maliciousGMWWordSource_eligible_dummy` establishes
  `dummyAdversary` eligibility definitionally) to discharge target eligibility in the general
  witness and emulation theorems via `isPPT_compSim_maliciousGMWWordSim_of_fixedFinite`. The
  standalone execution-cap theorems and both closed `IsPPT` output laws require only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` (implied by
  `SteadyAdversaryAdmissible.requestCostBounded`).
* **Environments and `RuntimeBudget` scope (`#10521`, `#11047`).** The unary
  `WordInterface.requestCost` bound holds over every sequence of oracle replies, not only reachable
  ones, excluding reply-feedback strict-PPT environments admitted by `maliciousGMWWordSource`.
  `Computational.ConcreteProfile.ofRuntime` bounds only the environment and auxiliary-input sampler
  at `κ` (reply-cap floor `0`, identity budget map), not the adversary or simulator, while carrying
  the uniform request-cost bound (and, on the target, `Computational.ExecCap`) inside its tester.
* **Auxiliary input and computability.** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice. `maliciousGMWWordExecCutSource` and
  `maliciousGMWWordExecCutRuntimeSource` are `noncomputable` (inheriting from
  `maliciousGMWWordSource` and `maliciousGMWWordRealNetPort`), whereas `maliciousGMWWordProtocol`
  and `maliciousGMWWordDummySim` remain computable.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `maliciousGMWWordExecCutSource`: `maliciousGMWWordSource` restricted to environments with a
  uniform polynomial-time computable unary `WordInterface.requestCost` bound (paired with
  `maliciousGMWAuthExecCutTarget`, re-exported from `MaliciousGMW.Realize`).
* `maliciousGMWWordExecCutRuntimeSource`: `Computational.RuntimeBudget`-indexed form of
  `maliciousGMWWordExecCutSource` with reply-cap floor `0`.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `execCap_maliciousGMWWordSim_compSim_of_cost`: steadiness-free ideal-side `Computational.ExecCap`
  for the right-associated composed simulator (complementing reused
  `execCap_fsfe_circuitFunctionality_of_cost` from `MaliciousGMW.Realize`).
* `execCap_maliciousGMWWordProtocol_of_cost`: steadiness-free real-side `Computational.ExecCap` for
  `maliciousGMWWordProtocol` (via `execCap_sfeProtocol_of_cost`).
* `maliciousGMWWord_execCut_concreteWitness_of_syncBarrier`,
  `maliciousGMWWord_execCut_concreteEmulates_of_syncBarrier`: concrete `RuntimeBudget`-indexed
  witness and emulation into `Computational.ConcreteProfile.ofRuntime` of
  `maliciousGMWAuthExecCutTarget` with error `authGMWWordErr n (gmwCap n wIn wOut C)`.
* `maliciousGMWWord_execCut_dummy_witness_of_syncBarrier`,
  `maliciousGMWWord_execCut_admissible_witness_of_syncBarrier`,
  `maliciousGMWWord_emulatesOn_execCut_admissible_of_syncBarrier`: asymptotic witnesses and
  `Computational.EmulatesOn` into `maliciousGMWAuthExecCutTarget`.
* `isPPT_ideal_exec_maliciousGMWWord_of_cost`, `isPPT_real_exec_maliciousGMWWord_of_cost`: uniform
  closed strict-PPT output laws of the untruncated ideal and real executions without
  `SteadyAdversaryAdmissible`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], ePrint 2000/067 (rev. Feb 11,
  2020), Section 4, Section 6.1 (pp. 58-62, Theorem 22 and Corollaries 23-24), and
  Section 7.1.1 (p. 74): static-corruption UC realization and hybrid composition, adapted here
  to this library's word-port framework.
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

/-- Library definition (no cited definition): `maliciousGMWWordSource n wIn wOut control` restricted
to environments whose total `WordInterface.requestCost` on
`WordInterface.exec (sfePartyPort n wIn wOut) control` is at most a polynomial-time computable
unary-encoded function of `(1^κ, z)`, whatever replies they receive (`#10521`, `#5293`). The tester
mentions neither the adversary, simulator, protocol, circuit, nor corruption set;
`maliciousGMWWordSource_eligible_dummy` gives `dummyAdversary` eligibility definitionally. -/
@[expose] noncomputable def maliciousGMWWordExecCutSource (n wIn wOut : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R :=
  { maliciousGMWWordSource n wIn wOut control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z)) }

/-- Library definition (no cited definition): concrete `Computational.RuntimeBudget`-indexed form of
`maliciousGMWWordExecCutSource n wIn wOut control` with reply-cap floor `0` (`#10521`, `#11047`). -/
@[expose] noncomputable def maliciousGMWWordExecCutRuntimeSource (n wIn wOut : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
    (maliciousGMWWordExecCutSource n wIn wOut control) (fun _ => 0)

/-! ### Steadiness-free execution caps -/

/-- Steadiness-free ideal-side execution cap (`#10521`, `#5285`, `#5293`): for every strict-PPT,
`AdversaryRequestCostBounded` adversary `A` (without `SteadyAdversaryAdmissible`) and every
environment `Z` with a polynomial-time computable unary `WordInterface.requestCost` bound (without
`Environment.IsPPT`), the right-associated composed simulator of `maliciousGMWWordProtocol` carries
full `Computational.ExecCap` against `fsfe (MPC.circuitFunctionality n wIn wOut C)` at fixed
`(n, wIn, wOut, C)`. -/
theorem execCap_maliciousGMWWordSim_compSim_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWWordRealNetPort n wIn wOut) control A)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort n wIn wOut) (sfeBackPort n) control
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (compSim (maliciousGMWAuthSim n wIn wOut C)
        (compSim (hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))) A)) Cset Z := by
  have hInner := Adversary.IsPPT.hybridSim (sfePartyPort n wIn wOut)
    (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (authGMWSimWord_isPPT n (cap := gmwCap n wIn wOut C) (.const (gmwCapVal n wIn wOut C)))
  exact ⟨Computational.adversaryCap_compSim (maliciousGMWAuthSim_isReplyBounded n wIn wOut C)
      (Computational.adversaryCap_compSim_of_cost (sfePartyPort n wIn wOut)
        (maliciousGMWWordRealNetPort n wIn wOut) (gmwAuthRealNetPort n wIn wOut) control
        hInner hA hcostA Cset Z hcost),
    Computational.ReplyCap.of_global _ Cset
      (fsfe_circuitFunctionality_isReplyBounded n wIn wOut C).routeCorrupt⟩

/-- Steadiness-free real-side execution cap (`#10521`, `#5285`, `#5293`): for every strict-PPT,
`AdversaryRequestCostBounded` adversary `A` (without `SteadyAdversaryAdmissible`) and every
environment `Z` with a polynomial-time computable unary `WordInterface.requestCost` bound (without
`Environment.IsPPT`), the untruncated real execution of `maliciousGMWWordProtocol n wIn wOut C` at
fixed `(n, wIn, wOut, C)` carries full `Computational.ExecCap`. -/
theorem execCap_maliciousGMWWordProtocol_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWWordRealNetPort n wIn wOut) control A)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort n wIn wOut) (maliciousGMWWordNetPort n) control
      (maliciousGMWWordProtocol n wIn wOut C) A Cset Z :=
  execCap_sfeProtocol_of_cost n wIn wOut
    (maliciousGMWWordProtocol_isPPT_of_fixedFinite n wIn wOut C) hA hcostA Cset Z hcost

/-! ### Concrete and asymptotic emulation into the execution-capped target -/

/-- Synchronous-barrier hybrid-model step of `#1212` (ideal `fMultiHComWord` and pairwise
`fHComMulWord`, fixed `(n, wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible` `#5293`, unary
environment `WordInterface.requestCost` bound `#10521`, `RuntimeBudget` bounding only `(Z, draw)`
`#11047`; not ITM UC [Canetti2020]): `Computational.ConcreteWitness` pairing any
`maliciousGMWWordExecCutSource`-eligible adversary `A` with the composed simulator into
`Computational.ConcreteProfile.ofRuntime` of `maliciousGMWAuthExecCutTarget`, with identity budget
map, reply-cap floor `0`, and statistical error `authGMWWordErr n (gmwCap n wIn wOut C) κ`. -/
theorem maliciousGMWWord_execCut_concreteWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R}
    (hA : (maliciousGMWWordExecCutSource n wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness
      (maliciousGMWWordExecCutRuntimeSource n wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthExecCutTarget n wIn wOut C control) (fun _ => 0))
      (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim n wIn wOut C)
        (compSim (hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))) A))
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) :=
  let w := maliciousGMWWord_concreteWitness_of_syncBarrier n wIn wOut C control hA
  { eligible := w.eligible
    carry := fun _ _ Cset Z _ h =>
      ⟨execCap_maliciousGMWWordSim_compSim_of_cost n wIn wOut C hA.1 hA.2.requestCostBounded
        Cset Z h.1, h.2⟩
    bound := fun κ b Cset Z draw h => w.bound κ b Cset Z draw ⟨trivial, h.2⟩ }

/-- Synchronous-barrier hybrid-model step of `#1212` (ideal `fMultiHComWord` and pairwise
`fHComMulWord`, fixed `(n, wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible` `#5293`, unary
environment `WordInterface.requestCost` bound `#10521`, `RuntimeBudget` bounding only `(Z, draw)`
`#11047`; neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]):
`Computational.ConcreteEmulates` of `fsfe (MPC.circuitFunctionality n wIn wOut C)` by
`maliciousGMWWordProtocol n wIn wOut C` into `Computational.ConcreteProfile.ofRuntime` of
`maliciousGMWAuthExecCutTarget`, with identity budget map, reply-cap floor `0`, and statistical
error `authGMWWordErr n (gmwCap n wIn wOut C) κ`. -/
theorem maliciousGMWWord_execCut_concreteEmulates_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMWWordExecCutRuntimeSource n wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthExecCutTarget n wIn wOut C control) (fun _ => 0))
      (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) :=
  fun _ hA => ⟨_, maliciousGMWWord_execCut_concreteWitness_of_syncBarrier n wIn wOut C control hA⟩

/-- Synchronous-barrier hybrid-model step of `#1212` (ideal `fMultiHComWord` and pairwise
`fHComMulWord`, fixed `(n, wIn, wOut, C)` `#5285`, unary environment `WordInterface.requestCost`
bound `#10521`; neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]):
`maliciousGMWWordDummySim n wIn wOut C` simulates `dummyAdversary` directly for every static
corruption set and carries full `Computational.ExecCap` into `maliciousGMWAuthExecCutTarget`. No
`SteadyAdversaryAdmissible` premise is required. -/
theorem maliciousGMWWord_execCut_dummy_witness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut) (maliciousGMWWordRealNetPort n wIn wOut)
      (maliciousGMWWordExecCutSource n wIn wOut (maliciousGMWWordRealNetPort n wIn wOut))
      (maliciousGMWAuthExecCutTarget n wIn wOut C (maliciousGMWWordRealNetPort n wIn wOut))
      (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordDummySim n wIn wOut C) :=
  let w := maliciousGMWWordDummyWitness_of_syncBarrier n wIn wOut C
  w.mono id (fun _ _ hZ => ⟨hZ.1, trivial⟩) fun Cset Z hZ _ =>
    ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C w.eligible.1 Cset Z hZ.2⟩

/-- Synchronous-barrier hybrid-model step of `#1212` (ideal `fMultiHComWord` and pairwise
`fHComMulWord`, fixed `(n, wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible` `#5293`, unary
environment `WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]): the composed simulator simulates every
`maliciousGMWWordExecCutSource`-eligible adversary `A` for every static corruption set and carries
full `Computational.ExecCap` into `maliciousGMWAuthExecCutTarget`. -/
theorem maliciousGMWWord_execCut_admissible_witness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R}
    (hA : (maliciousGMWWordExecCutSource n wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordExecCutSource n wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim n wIn wOut C)
        (compSim (hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))) A)) :=
  (maliciousGMWWord_execCut_concreteWitness_of_syncBarrier n wIn wOut C control
    hA).toWitness_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))

/-- Synchronous-barrier hybrid-model step of `#1212` (ideal `fMultiHComWord` and pairwise
`fHComMulWord`, fixed `(n, wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible` `#5293`, unary
environment `WordInterface.requestCost` bound `#10521`; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWWordProtocol n wIn wOut C` into
`maliciousGMWAuthExecCutTarget`, for every fixed `n ≥ 1`, `wIn`, `wOut`, and Boolean circuit `C`,
every static corruption set, and every control port. Unlike
`maliciousGMWWord_emulatesOn_admissible_of_syncBarrier`, the simulator must keep the untruncated
ideal execution within `Computational.ExecCap`. -/
theorem maliciousGMWWord_emulatesOn_execCut_admissible_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordExecCutSource n wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA =>
    ⟨_, maliciousGMWWord_execCut_admissible_witness_of_syncBarrier n wIn wOut C control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT, `AdversaryRequestCostBounded` adversary `A` (without
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated ideal execution of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` with the right-associated composed simulator of
`maliciousGMWWordProtocol`, at fixed `(n, wIn, wOut, C)` and every static corruption set (`#1212`,
`#5285`, `#5293`, `#10521`; not ITM UC [Canetti2020]). Reassociates along `exec_compSim` and
`absorbAdversary_compSim` to absorb `A` into `Z` via
`Environment.IsPPT.absorbAdversary_of_reachable`, so the composed simulator itself need not be
strict PPT. Covers every `maliciousGMWWordExecCutSource`-admitted pair via
`SteadyAdversaryAdmissible.requestCostBounded`. -/
theorem isPPT_ideal_exec_maliciousGMWWord_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWWordRealNetPort n wIn wOut) control A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort n wIn wOut) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (compSim (maliciousGMWAuthSim n wIn wOut C)
        (compSim (hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))) A)) Cset Z κ z) := by
  have hS := maliciousGMWWordDummySim_isPPT_of_fixedFinite n wIn wOut C
  have hZA := hZ.absorbAdversary_of_reachable hA Cset
    ((hA.liftAdversary (party := sfePartyPort n wIn wOut)).replyCapOn_of_cost Cset Z hcost)
  have hcaps := execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C hS Cset
    (absorbAdversary Cset A Z)
    (hasPolyRequestCost_absorbAdversary (sfePartyPort n wIn wOut)
      (maliciousGMWWordRealNetPort n wIn wOut) control hcostA Cset Z hcost)
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite n wIn wOut C).toProtocol hS hZA Cset
    hcaps.1 hcaps.2).congr fun κ z => by
      simp only [maliciousGMWWordDummySim, exec_compSim, absorbAdversary_compSim]

/-- For every strict-PPT, `AdversaryRequestCostBounded` adversary `A` (without
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of
`maliciousGMWWordProtocol n wIn wOut C` with `A`, at fixed `(n, wIn, wOut, C)` and every static
corruption set (`#1212`, `#5285`, `#5293`, `#10521`; not ITM UC [Canetti2020]). Covers every
`maliciousGMWWordExecCutSource`-admitted pair via `SteadyAdversaryAdmissible.requestCostBounded`. -/
theorem isPPT_real_exec_maliciousGMWWord_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWWordRealNetPort n wIn wOut) control A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort n wIn wOut) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (maliciousGMWWordProtocol n wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMWWordProtocol_of_cost n wIn wOut C hA hcostA Cset Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (maliciousGMWWordProtocol_isPPT_of_fixedFinite n wIn wOut C) hA hZ Cset hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
