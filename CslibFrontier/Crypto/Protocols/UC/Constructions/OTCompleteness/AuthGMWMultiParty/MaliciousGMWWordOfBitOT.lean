/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# `n`-Party Malicious GMW over Bit OT Alone

Intermediate step toward `#1212`. The outer malicious-GMW hybrid
`maliciousGMWAuthHybrid n wIn wOut C` evaluates a fixed Boolean circuit `C` among `n` parties with
calls to the authenticated-GMW functionality. This module answers those calls with
`authGMWWordProtocolOfBitOT n (gmwCap n wIn wOut C)` and proves that the composite
`maliciousGMWWordProtocolOfBitOT n wIn wOut C` emulates
`fsfe (MPC.circuitFunctionality n wIn wOut C)`. Its only ideal subroutine is local 1-out-of-2 bit
oblivious transfer `fot Bool` (in both directions between each unordered pair of parties): no ideal
authenticated-GMW, multi-party commitment, pairwise homomorphic commitment,
committed-multiplication, committed-AND, or string-OT functionality remains.

The straight-line simulator `maliciousGMWWordSimOfBitOT n wIn wOut C` lifts
`authGMWWordSimOfBitOT n (gmwCap n wIn wOut C)` past the outer network via `hybridSim` and runs it
on top of `maliciousGMWAuthSim n wIn wOut C`. It is fixed before the corruption set, the
environment, and the auxiliary-input sampler.

## Error and call budgets

The outer step is exact (`eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq`), so the statistical
error is that of `authGMWWordProtocolOfBitOT` at the constant capacity `gmwCap n wIn wOut C`.

* If the corruption set `Cset` is downward closed (`∀ i j, i < j → j ∈ Cset → i ∈ Cset`, e.g. `∅`,
  `{0}`, `{0, 1}`, or `Finset.univ`), the string-OT term vanishes and the bound is
  `authGMWOfBitOTBaseErr n (gmwCap n wIn wOut C) κ` for every environment and adversary, with no
  call bound. This is not exact simulation for `n ≥ 1`: the bound vanishes at `n = 0`, while for
  every `n ≥ 1` it is strictly positive because `gmwCapVal n wIn wOut C ≥ 2` keeps the session-`0`
  multi-party commitment term positive (and for `n ≥ 2` the pairwise commitment term
  `authGMWBitOTComErr n κ` and multiplication terms are positive as well).
* Otherwise the string-OT sessions add an error that grows with the number of calls. Absorbing the
  outer hybrid (call budget `gmwHybridBudget n wIn wOut C`) maps `q` combined environment and
  adversary calls to `ucAbsorbBound q (gmwHybridBudget n wIn wOut C)` calls entering
  `authGMWWordProtocolOfBitOT`, which gives `maliciousGMWWordOfBitOTErr n wIn wOut C κ q`.

## Call bounds and request-cost bounds

Two separate conditions on the interaction appear below, and neither implies the other on its own.

* The *call bound* `Environment.PolyBounded (absorbAdversary Cset A Z)` counts every
  `OracleComp.IsQueryBounded` step *including private samples*, uniformly in `z`, and ignores
  request lengths. It is used only to apply the statistical error bound when `Cset` is not downward
  closed.
* The *request-cost bound* `HasPolyRequestCost` charges each external query its encoded request
  length plus one, charges private samples nothing, and may depend on `(κ, z)`. It is used for
  `Computational.ExecCap` and the closed strict-PPT output laws (`#10521`). A strict-PPT certificate
  bounds a reply only relative to the request and the stored state, so an environment that feeds
  replies back as requests can double their length in every round.

`execCap_maliciousGMWWordProtocolOfBitOT_of_cost`,
`isPPT_ideal_exec_maliciousGMWWordOfBitOT_of_cost`, and
`isPPT_real_exec_maliciousGMWWordOfBitOT_of_cost` therefore require only `Adversary.IsPPT` and
`AdversaryRequestCostBounded` on the adversary (plus `Environment.IsPPT` for the two output laws)
and `HasPolyRequestCost` on the environment, with neither `SteadyAdversaryAdmissible` nor a call
bound. On the ideal side, `exec_compSim` absorbs the adversary into the environment via
`Environment.IsPPT.absorbAdversary_of_reachable` and `hasPolyRequestCost_absorbAdversary`, so
`compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A` itself need not be strict PPT. Every
`SteadyAdversaryAdmissible` adversary satisfies `AdversaryRequestCostBounded` via
`SteadyAdversaryAdmissible.requestCostBounded`.

Matching `maliciousGMWWordOfHCom2OTExecCutSource`, the execution-capped source profile
`maliciousGMWWordOfBitOTExecCutSource` retains the tester of `maliciousGMWWordOfBitOTSource` and
conjoins `HasPolyRequestCost` on the environment. Whether closeness into
`maliciousGMWAuthExecCutTarget` holds without the `Environment.PolyBounded` clause is not proved
here.

## Model boundary

Every result is an intermediate step toward `#1212`, not a registered textbook endpoint and not
unrestricted `Computational.Realizes` or `Computational.BoundedEmulation`. The model is this
library's constant-party, fixed-circuit, single-session, static-corruption, pull-based, uniform
strict-PPT word-port UC model, with no computational hardness assumption. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed. The definitions live in a `noncomputable`
section and are not executable Lean programs. Efficiency is stated by the Turing-machine strict-PPT
certificates (`Protocol.IsPPT`, `Adversary.IsPPT`, and `IsPPT`).

* **Synchronous barriers and implicit broadcast (`#1212`).** The suffix `_of_syncBarrier` marks the
  stand-ins inherited from `authGMWHybridWord` (monolithic `AuthGMWNetQ.finalizeWire` and
  `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers, direct corruption-set branching, implicit
  relay of the input owner's `mpGMWPairLinIn` check, and a shared write-once public transcript
  `AuthGMWHybridState.pub`) and from `multiHComHybridWord` (implicit non-equivocating authenticated
  broadcast `MultiHComHybridWordState.pub` and `Cset.Nonempty`-gated synchronous abort via
  `MultiHComNetQ.abort` and `MultiHComHybridWordState.setAbortAll`, no-op when `Cset = ∅`).
  Realizing the subroutines over bit OT removes none of these.
* **Hybrid functionality and inline channels (`#1212`).** The only ideal subroutine is local
  (non-global) `fot Bool`, in nested dynamic-SID sessions beneath each unordered pair
  `(pair0 e, pair1 e)`. Both directions occur: `pair0 e → pair1 e`, and `pair1 e → pair0 e` through
  the party-swapped `(fot Bool).embedPair 1 0 _` in `hCom2BitOTWordProtocol` (no OT reversal). The
  authenticated point-to-point channels of `hComHybrid0Word` and `stringOTHybrid` and the
  authenticated proof announcement of `comAndHybridWord` are modeled inline, and challenge
  deliveries accept adversary-supplied bit lists, as described in
  `AuthGMWMultiParty.AuthGMWWordOfBitOT`.
* **Fixed instance (`#5285`).** `(n, wIn, wOut, C)` is constant, not a function of `κ`, and the
  outer certificates use finite-table computability, so no running time uniform in `|C|` is claimed.
  The strict-PPT theorems carry the suffix `_of_fixedFinite`. Ports, profiles, strict-PPT theorems,
  execution caps, and output laws need `[NeZero n]`. The pointwise bounds and negligibility include
  `n = 0`.
* **Adversaries (`#5293`).** The source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible` so that `compSim` preserves `Adversary.IsPPT` for target eligibility.
  `dummyAdversary` satisfies this restriction. The real-side execution cap and both closed output
  laws require only `Adversary.IsPPT` and `AdversaryRequestCostBounded`. The pointwise bounds hold
  for arbitrary, possibly unbounded, adversaries.
* **Environments (`#10521`).** `maliciousGMWWordOfBitOTSource` requires a polynomial call bound when
  `Cset` is not downward closed. `maliciousGMWWordOfBitOTExecCutSource` also requires
  `HasPolyRequestCost`, on every sequence of replies and not only on reachable ones.
* **Targets (`#10521`).** `maliciousGMWAuthTarget` and the reused `maliciousGMWWordCallTarget`
  impose no `Computational.ExecCap`. The `_execCut_` theorems target the existing
  `Computational.Profile.execCut` profile `maliciousGMWAuthExecCutTarget`, which does.
* **Auxiliary input.** `Computational.Close` ranges over uniform strict-PPT samplers, not
  non-uniform advice. The pointwise bounds cover every auxiliary input.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocolOfBitOT`: the composed bit-OT-hybrid protocol.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOTNetPort`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOTRealNetPort`: its unrouted and routed network
  ports.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordSimOfBitOT`: the composed straight-line simulator.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOTErr`: the call-indexed statistical error.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOTSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOTCallSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOTExecCutSource`: asymptotic, call-indexed, and
  execution-capped source profiles (reusing `Cslib.Crypto.Protocols.UC.maliciousGMWWordCallTarget`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthTarget`, and
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthExecCutTarget` as targets).

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocolOfBitOT_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordSimOfBitOT_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWWordSimOfBitOT_of_fixedFinite`: strict-PPT
  certificates.
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWWordOfBitOT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWWordOfBitOT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.negligible_maliciousGMWWordOfBitOTErr`: pointwise distinguishing
  advantage bounds and negligibility.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOTSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOT_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOT_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOTWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOTDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOT_emulatesOn_admissible_of_syncBarrier`:
  call-indexed and asymptotic emulation.
* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMWWordProtocolOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOT_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOT_execCut_admissible_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier`:
  the real-side execution cap and emulation into the execution-capped target (reusing
  `Cslib.Crypto.Protocols.UC.execCap_fsfe_circuitFunctionality_of_cost` on the ideal side).
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMWWordOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMWWordOfBitOT_of_cost`: strict-PPT output
  laws of the untruncated closed executions under `AdversaryRequestCostBounded`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background. This construction instead evaluates circuits on committed authenticated
  shares.
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and error bound -/

/-- Unrouted network port of `maliciousGMWWordProtocolOfBitOT n wIn wOut C` (`[NeZero n]`): the
trivial `Unit` network port of `maliciousGMWAuthHybrid` beside `authGMWOfBitOTRealNetPort n`. -/
abbrev maliciousGMWWordOfBitOTNetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfBitOTRealNetPort n)

/-- Statically routed real-world network port of `maliciousGMWWordProtocolOfBitOT n wIn wOut C`
(`[NeZero n]`). -/
abbrev maliciousGMWWordOfBitOTRealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfBitOTRealR n)) :=
  WordPort.sum (sfePartyPort n wIn wOut) (maliciousGMWWordOfBitOTNetPort n)

/-- Library construction (no cited definition): `n`-party malicious GMW word-state protocol for the
fixed circuit `C` whose only ideal subroutine is local pairwise `fot Bool` (in both directions,
including `(fot Bool).embedPair 1 0 _`), namely `maliciousGMWAuthHybrid n wIn wOut C` with its
authenticated-GMW calls answered by `authGMWWordProtocolOfBitOT n (gmwCap n wIn wOut C)`. It
inherits the synchronous-barrier and implicit-broadcast stand-ins of `authGMWHybridWord` and
`multiHComHybridWord` (`#1212`, `#5285`). -/
@[expose] def maliciousGMWWordProtocolOfBitOT (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWWordProtocolOfBitOT n (gmwCap n wIn wOut C))

/-- Library construction (no cited definition): straight-line dummy-adversary simulator for
`maliciousGMWWordProtocolOfBitOT n wIn wOut C` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`. -/
@[expose] def maliciousGMWWordSimOfBitOT (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Adversary n
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfBitOTRealR n))
      (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) :=
  compSim (maliciousGMWAuthSim n wIn wOut C)
    (hybridSim (authGMWWordSimOfBitOT n (gmwCap n wIn wOut C)))

/-- Statistical error of `maliciousGMWWordProtocolOfBitOT n wIn wOut C` when `q` calls enter the
composition: the error of `authGMWWordProtocolOfBitOT` at capacity `gmwCap n wIn wOut C`, after
absorbing `maliciousGMWAuthHybrid` (call budget `gmwHybridBudget n wIn wOut C`). -/
@[expose] def maliciousGMWWordOfBitOTErr (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfBitOTErr n (gmwCap n wIn wOut C) κ
    (ucAbsorbBound q (gmwHybridBudget n wIn wOut C))

/-! ### Source profiles -/

/-- Library construction (no cited definition): real-world profile of
`maliciousGMWWordProtocolOfBitOT` over control port `control`. Adversaries are
`SteadyAdversaryAdmissible` (`#5293`). Environments are unrestricted beyond strict PPT when `Cset`
is downward closed, and otherwise `absorbAdversary Cset A Z` must make polynomially many calls
(`#10521`). -/
@[expose] def maliciousGMWWordOfBitOTSource (n wIn wOut : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R where
  network := maliciousGMWWordOfBitOTRealNetPort n wIn wOut
  adversary := SteadyAdversaryAdmissible (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) control
  tester A Cset Z := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∃ pZ, (absorbAdversary Cset A Z).PolyBounded pZ

/-- `maliciousGMWWordOfBitOTSource n wIn wOut control` indexed by the total number `q` of calls of
`absorbAdversary Cset A Z` when `Cset` is not downward closed. -/
@[expose] def maliciousGMWWordOfBitOTCallSource (n wIn wOut : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R ℕ where
  adversary := (maliciousGMWWordOfBitOTSource n wIn wOut control).Eligible control
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- Library construction (no cited definition): `maliciousGMWWordOfBitOTSource n wIn wOut control`
restricted to environments with `HasPolyRequestCost`, a polynomial-time unary bound on their total
`WordInterface.requestCost` over every sequence of replies (`#10521`). The retained tester keeps the
downward-closed or `Environment.PolyBounded` condition because `WordInterface.requestCost` does not
charge private samples and may depend on `z`. The added condition mentions neither the adversary,
the simulator, the protocol, nor the corruption set. -/
@[expose] def maliciousGMWWordOfBitOTExecCutSource (n wIn wOut : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R :=
  (maliciousGMWWordOfBitOTSource n wIn wOut control).andTester fun _ _ Z =>
    HasPolyRequestCost (sfePartyPort n wIn wOut) control Z

/-- `dummyAdversary` is eligible for `maliciousGMWWordOfBitOTSource` (and definitionally for
`maliciousGMWWordOfBitOTExecCutSource`) at the routed real-network port. -/
theorem maliciousGMWWordOfBitOTSource_eligible_dummy (n wIn wOut : ℕ) [NeZero n] :
    (maliciousGMWWordOfBitOTSource n wIn wOut
        (maliciousGMWWordOfBitOTRealNetPort n wIn wOut)).Eligible
      (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n (maliciousGMWWordOfBitOTRealNetPort n wIn wOut),
    steadyAdversaryAdmissible_dummy n (maliciousGMWWordOfBitOTRealNetPort n wIn wOut)⟩

/-! ### Fixed-circuit strict-PPT certificates -/

/-- Intermediate step toward `#1212` for a fixed instance (`#5285`): `(n, wIn, wOut, C)` is fixed
outside `Protocol.IsPPT`, so no running time uniform in `|C|` is claimed.
`maliciousGMWWordProtocolOfBitOT n wIn wOut C` is uniform strict PPT over
`(sfePartyPort n wIn wOut, maliciousGMWWordOfBitOTNetPort n)` for every fixed `n ≥ 1`. -/
theorem maliciousGMWWordProtocolOfBitOT_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordProtocolOfBitOT n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (maliciousGMWWordOfBitOTNetPort n) :=
  maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite n wIn wOut C
    (authGMWWordProtocolOfBitOT_isPPT n (.const (gmwCapVal n wIn wOut C)))

/-- Intermediate step toward `#1212` for a fixed instance (`#5285`): `(n, wIn, wOut, C)` is fixed
outside `Adversary.IsPPT`, so no running time uniform in `|C|` is claimed.
`maliciousGMWWordSimOfBitOT n wIn wOut C` is uniform strict PPT over
`(gmwAuthIdealNetPort n wIn wOut, maliciousGMWWordOfBitOTRealNetPort n wIn wOut)` for every fixed
`n ≥ 1`. -/
theorem maliciousGMWWordSimOfBitOT_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordSimOfBitOT n wIn wOut C).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) :=
  isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite n wIn wOut C
    (maliciousGMWWordOfBitOTRealNetPort n wIn wOut)
    (Adversary.IsPPT.hybridSim (sfePartyPort n wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWWordSimOfBitOT_isPPT n (cap := gmwCap n wIn wOut C)
        (.const (gmwCapVal n wIn wOut C))))

/-- Intermediate step toward `#1212` for a fixed instance (`#5285`) and `SteadyAdversaryAdmissible`
adversaries (`#5293`): every such adversary on `maliciousGMWWordOfBitOTRealNetPort n wIn wOut`
compiles via `maliciousGMWWordSimOfBitOT n wIn wOut C` to a uniform strict-PPT adversary on
`gmwAuthIdealNetPort n wIn wOut`. -/
theorem isPPT_compSim_maliciousGMWWordSimOfBitOT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R}
    (hA : SteadyAdversaryAdmissible
      (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) control A) :
    (compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) control :=
  hA.isPPT_compSim (maliciousGMWWordSimOfBitOT_isPPT_of_fixedFinite n wIn wOut C)

/-! ### Pointwise statistical bounds and negligibility -/

private theorem advantage_maliciousGMWWordOfBitOT_compSim_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfBitOT n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A) Cset Z κ z =
      advantage (authGMWWordProtocolOfBitOT n (gmwCap n wIn wOut C))
        (fAuthGMWWord n (gmwCap n wIn wOut C)).toProtocol (dummyAdversary n _ _)
        (compSim (authGMWWordSimOfBitOT n (gmwCap n wIn wOut C)) (dummyAdversary n _ _)) Cset
        (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C) (absorbAdversary Cset A Z))
        κ z := by
  rw [advantage_compSim, advantage_compSim_dummy, advantage, advantage,
    maliciousGMWWordProtocolOfBitOT, exec_compose_dummy, maliciousGMWWordSimOfBitOT,
    eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq]

/-- Intermediate `#1212` step (for the synchronous-barrier and implicit-broadcast protocol over
local ideal `fot Bool` described in the module docstring, not ITM UC [Canetti2020]): for an
arbitrary, possibly unbounded, adversary `A` and an environment `Z` that together make at most `q`
calls, the distinguishing advantage between `maliciousGMWWordProtocolOfBitOT n wIn wOut C` with `A`
and `fsfe (MPC.circuitFunctionality n wIn wOut C)` with
`compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A` is at most
`maliciousGMWWordOfBitOTErr n wIn wOut C κ q`, for every corruption set and every `n` (including
`n = 0`). -/
theorem advantage_maliciousGMWWordOfBitOT_compSim_le (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ q : ℕ) (z : List Bool)
    (hq : OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (maliciousGMWWordProtocolOfBitOT n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A) Cset Z κ z ≤
      maliciousGMWWordOfBitOTErr n wIn wOut C κ q := by
  rw [advantage_maliciousGMWWordOfBitOT_compSim_eq]
  refine advantage_authGMWWordProtocolOfBitOT_compSim_le n (gmwCap n wIn wOut C) _ Cset _ κ _ z ?_
  rw [absorbAdversary_dummy]
  exact isQueryBounded_absorbHybrid_maliciousGMWAuthHybrid n wIn wOut C Cset _ hq

/-- Intermediate `#1212` step (same model boundary as
`advantage_maliciousGMWWordOfBitOT_compSim_le`): whenever `Cset` is downward closed
(`∀ i j, i < j → j ∈ Cset → i ∈ Cset`), the string-OT error term vanishes and the bound
`authGMWOfBitOTBaseErr n (gmwCap n wIn wOut C) κ` holds for every adversary and environment, with no
call bound. That base bound is `0` at `n = 0` and strictly positive for every `n ≥ 1`. -/
theorem advantage_maliciousGMWWordOfBitOT_compSim_le_of_exact (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R)
    {Cset : Finset (Fin n)} (hC : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfBitOT n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCap n wIn wOut C) κ := by
  rw [advantage_maliciousGMWWordOfBitOT_compSim_eq]
  exact advantage_authGMWWordProtocolOfBitOT_compSim_le_of_exact n (gmwCap n wIn wOut C) _ hC _ κ z

/-- `maliciousGMWWordOfBitOTErr n wIn wOut C κ (q κ)` is negligible for every fixed
`(n, wIn, wOut, C)` (including `n = 0`) and every polynomially bounded call schedule `q`. -/
theorem negligible_maliciousGMWWordOfBitOTErr (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {q : ℕ → ℕ}
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => maliciousGMWWordOfBitOTErr n wIn wOut C κ (q κ)) :=
  negligible_authGMWOfBitOTErr n (.const (gmwCapVal n wIn wOut C))
    (by
      unfold ucAbsorbBound
      fun_prop)

/-! ### Concrete and asymptotic emulation -/

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over local ideal pairwise
`fot Bool` alone (fixed instance `#5285`, `SteadyAdversaryAdmissible` source `#5293`, call bound
unless `Cset` is downward closed, uncapped target `#10521`, not ITM UC [Canetti2020]): call-indexed
`Computational.ConcreteWitness` pairing every eligible adversary `A` with
`compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A`, with error
`maliciousGMWWordOfBitOTErr n wIn wOut C κ q`. -/
theorem maliciousGMWWordOfBitOT_concreteWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R}
    (hA : (maliciousGMWWordOfBitOTSource n wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness (maliciousGMWWordOfBitOTCallSource n wIn wOut control)
      (maliciousGMWWordCallTarget n wIn wOut control)
      (maliciousGMWWordProtocolOfBitOT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A) (fun _ q => q)
      (maliciousGMWWordOfBitOTErr n wIn wOut C) where
  eligible := ⟨isPPT_compSim_maliciousGMWWordSimOfBitOT_of_fixedFinite n wIn wOut C hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hC => (advantage_maliciousGMWWordOfBitOT_compSim_le_of_exact n wIn wOut C A hC Z κ
        z).trans (add_le_add_right (le_add_of_nonneg_right zero_le) _))
      fun hq => advantage_maliciousGMWWordOfBitOT_compSim_le n wIn wOut C A Cset Z κ q z (hq z hz)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over local ideal pairwise
`fot Bool` alone (fixed instance `#5285`, `SteadyAdversaryAdmissible` source `#5293`, call bound
unless `Cset` is downward closed, uncapped target `#10521`, not ITM UC [Canetti2020]):
`maliciousGMWWordProtocolOfBitOT n wIn wOut C` concretely emulates
`fsfe (MPC.circuitFunctionality n wIn wOut C)` over any control port, with call-indexed error
`maliciousGMWWordOfBitOTErr n wIn wOut C`. -/
theorem maliciousGMWWordOfBitOT_concreteEmulates_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (maliciousGMWWordOfBitOTCallSource n wIn wOut control)
      (maliciousGMWWordCallTarget n wIn wOut control)
      (maliciousGMWWordProtocolOfBitOT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol (fun _ q => q)
      (maliciousGMWWordOfBitOTErr n wIn wOut C) :=
  fun _ hA => ⟨_, maliciousGMWWordOfBitOT_concreteWitness_of_syncBarrier n wIn wOut C control hA⟩

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over local ideal pairwise
`fot Bool` alone (fixed instance `#5285`, `SteadyAdversaryAdmissible` source `#5293`, polynomial
call bound unless `Cset` is downward closed, uncapped target `#10521`, not ITM UC [Canetti2020]):
asymptotic strict-PPT `Computational.Witness` pairing every eligible adversary `A` with
`compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A`. -/
theorem maliciousGMWWordOfBitOTWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R}
    (hA : (maliciousGMWWordOfBitOTSource n wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfBitOTSource n wIn wOut control) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfBitOT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A) := by
  have w := maliciousGMWWordOfBitOT_concreteWitness_of_syncBarrier n wIn wOut C control hA
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hC | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (negligible_maliciousGMWWordOfBitOTErr n wIn wOut C (.const 0))
      fun κ => w.bound κ 0 Cset Z draw (.inl hC)
  · exact negligible_of_le (negligible_maliciousGMWWordOfBitOTErr n wIn wOut C (by fun_prop))
      fun κ => w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over local ideal pairwise
`fot Bool` alone (fixed instance `#5285`, polynomial call bound unless `Cset` is downward closed,
uncapped target `#10521`, not ITM UC [Canetti2020]): against `dummyAdversary`, the simulator
`maliciousGMWWordSimOfBitOT n wIn wOut C` itself is an asymptotic strict-PPT `Computational.Witness`
for every static corruption set. -/
theorem maliciousGMWWordOfBitOTDummyWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfBitOTRealNetPort n wIn wOut)
      (maliciousGMWWordOfBitOTSource n wIn wOut (maliciousGMWWordOfBitOTRealNetPort n wIn wOut))
      (maliciousGMWAuthTarget n wIn wOut _ _)
      (maliciousGMWWordProtocolOfBitOT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordSimOfBitOT n wIn wOut C) :=
  have w := maliciousGMWWordOfBitOTWitness_of_syncBarrier n wIn wOut C
    (maliciousGMWWordOfBitOTRealNetPort n wIn wOut)
    (maliciousGMWWordOfBitOTSource_eligible_dummy n wIn wOut)
  ⟨⟨maliciousGMWWordSimOfBitOT_isPPT_of_fixedFinite n wIn wOut C, trivial⟩,
    fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ =>
      (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
        rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over local ideal pairwise
`fot Bool` alone (fixed instance `#5285`, `SteadyAdversaryAdmissible` source `#5293`, polynomial
call bound unless `Cset` is downward closed, uncapped target `#10521`, neither unrestricted
`Computational.Realizes` nor ITM UC [Canetti2020]): asymptotic uniform strict-PPT emulation of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWWordProtocolOfBitOT n wIn wOut C`,
for every fixed `n ≥ 1`, `wIn`, `wOut`, and Boolean circuit `C`, every static corruption set, and
every control port. -/
theorem maliciousGMWWordOfBitOT_emulatesOn_admissible_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfBitOTSource n wIn wOut control) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfBitOT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA => ⟨_, maliciousGMWWordOfBitOTWitness_of_syncBarrier n wIn wOut C control hA⟩

/-! ### Emulation into the execution-capped target -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary and an environment of polynomially
bounded request cost, the untruncated real execution of
`maliciousGMWWordProtocolOfBitOT n wIn wOut C` at fixed `(n, wIn, wOut, C)` carries the full
`Computational.ExecCap` (`#10521`, `#5285`). Neither `SteadyAdversaryAdmissible`,
`Environment.IsPPT`, nor a call bound is required. -/
theorem execCap_maliciousGMWWordProtocolOfBitOT_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : HasPolyRequestCost (sfePartyPort n wIn wOut) control Z) :
    Computational.ExecCap (sfePartyPort n wIn wOut) (maliciousGMWWordOfBitOTNetPort n) control
      (maliciousGMWWordProtocolOfBitOT n wIn wOut C) A Cset Z :=
  execCap_sfeProtocol_of_cost n wIn wOut
    (maliciousGMWWordProtocolOfBitOT_isPPT_of_fixedFinite n wIn wOut C) hA hcostA Cset Z hcost

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over local ideal pairwise
`fot Bool` alone (restrictions as in the module docstring, neither `Computational.BoundedEmulation`
nor ITM UC [Canetti2020]): `maliciousGMWWordSimOfBitOT n wIn wOut C` simulates `dummyAdversary` for
every static corruption set and carries the full `Computational.ExecCap` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)` (`#10521`). -/
theorem maliciousGMWWordOfBitOT_execCut_dummy_witness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfBitOTRealNetPort n wIn wOut)
      (maliciousGMWWordOfBitOTExecCutSource n wIn wOut
        (maliciousGMWWordOfBitOTRealNetPort n wIn wOut))
      (maliciousGMWAuthExecCutTarget n wIn wOut C (maliciousGMWWordOfBitOTRealNetPort n wIn wOut))
      (maliciousGMWWordProtocolOfBitOT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordSimOfBitOT n wIn wOut C) where
  eligible := ⟨maliciousGMWWordSimOfBitOT_isPPT_of_fixedFinite n wIn wOut C, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C
    (maliciousGMWWordSimOfBitOT_isPPT_of_fixedFinite n wIn wOut C) Cset Z hZ.2.2⟩
  close Cset Z hZ := (maliciousGMWWordOfBitOTDummyWitness_of_syncBarrier n wIn wOut C).close Cset
    Z ⟨hZ.1, hZ.2.1⟩

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over local ideal pairwise
`fot Bool` alone (restrictions as in the module docstring, `SteadyAdversaryAdmissible` source
`#5293`, neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]):
`compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A` simulates every eligible adversary `A` and
carries the full `Computational.ExecCap` against `fsfe (MPC.circuitFunctionality n wIn wOut C)`
(`#10521`). -/
theorem maliciousGMWWordOfBitOT_execCut_admissible_witness_of_syncBarrier (n wIn wOut : ℕ)
    [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R}
    (hA : (maliciousGMWWordOfBitOTExecCutSource n wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfBitOTExecCutSource n wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfBitOT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A) where
  eligible := ⟨isPPT_compSim_maliciousGMWWordSimOfBitOT_of_fixedFinite n wIn wOut C hA.2, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C
    (isPPT_compSim_maliciousGMWWordSimOfBitOT_of_fixedFinite n wIn wOut C hA.2) Cset Z hZ.2.2⟩
  close Cset Z hZ := (maliciousGMWWordOfBitOTWitness_of_syncBarrier n wIn wOut C control hA).close
    Cset Z ⟨hZ.1, hZ.2.1⟩

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over local ideal pairwise
`fot Bool` alone (fixed instance `#5285`, `SteadyAdversaryAdmissible` source `#5293`, polynomial
call bound unless `Cset` is downward closed, environment request-cost bound `#10521`, neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWWordProtocolOfBitOT n wIn wOut C`
into the execution-capped target. In contrast to
`maliciousGMWWordOfBitOT_emulatesOn_admissible_of_syncBarrier`, the simulator must keep the
untruncated ideal execution within `Computational.ExecCap`. -/
theorem maliciousGMWWordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier (n wIn wOut : ℕ)
    [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfBitOTExecCutSource n wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfBitOT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA =>
    ⟨_, maliciousGMWWordOfBitOT_execCut_admissible_witness_of_syncBarrier n wIn wOut C control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For a strict-PPT, `AdversaryRequestCostBounded` adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `fsfe (MPC.circuitFunctionality n wIn wOut C)` with
`compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A`, at fixed `(n, wIn, wOut, C)` (`#10521`,
`#5285`). Neither `SteadyAdversaryAdmissible` nor a call bound is required, because `A` is absorbed
into `Z` along `exec_compSim`. In particular, this covers every test accepted by
`maliciousGMWWordOfBitOTExecCutSource` via `SteadyAdversaryAdmissible.requestCostBounded`. -/
theorem isPPT_ideal_exec_maliciousGMWWordOfBitOT_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort n wIn wOut) control)
    (hcost : HasPolyRequestCost (sfePartyPort n wIn wOut) control Z) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (compSim (maliciousGMWWordSimOfBitOT n wIn wOut C) A) Cset Z κ z) := by
  have hS := maliciousGMWWordSimOfBitOT_isPPT_of_fixedFinite n wIn wOut C
  have hcaps := execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C hS Cset
    (absorbAdversary Cset A Z)
    (hasPolyRequestCost_absorbAdversary (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) control hcostA Cset Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite n wIn wOut C).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfePartyPort n wIn wOut)).replyCapOn_of_cost Cset Z hcost))
    Cset hcaps.1 hcaps.2

/-- For a strict-PPT, `AdversaryRequestCostBounded` adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `maliciousGMWWordProtocolOfBitOT n wIn wOut C` with
`A`, at fixed `(n, wIn, wOut, C)` (`#10521`, `#5285`). Neither `SteadyAdversaryAdmissible` nor a
call bound is required, so this covers every test accepted by
`maliciousGMWWordOfBitOTExecCutSource` via `SteadyAdversaryAdmissible.requestCostBounded`. -/
theorem isPPT_real_exec_maliciousGMWWordOfBitOT_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfBitOTRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort n wIn wOut) control)
    (hcost : HasPolyRequestCost (sfePartyPort n wIn wOut) control Z) :
    IsPPT encBool
      (fun κ z => exec (maliciousGMWWordProtocolOfBitOT n wIn wOut C) A Cset Z κ z) :=
  have hcaps :=
    execCap_maliciousGMWWordProtocolOfBitOT_of_cost n wIn wOut C hA hcostA Cset Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (maliciousGMWWordProtocolOfBitOT_isPPT_of_fixedFinite n wIn wOut C) hA hZ Cset
    hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end

end
