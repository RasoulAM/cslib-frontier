/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2OT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# `n`-Party Malicious GMW over `(fHCom2Word, fot Bool)`

Intermediate step toward `#1212`. The outer malicious-GMW hybrid
`maliciousGMWAuthHybrid n wIn wOut C` evaluates a fixed Boolean circuit `C` among `n` parties with
calls to the authenticated-GMW functionality. This module answers those calls with
`authGMWWordProtocolOfHCom2OT n (gmwCap n wIn wOut C)` and proves that the composite
`maliciousGMWWordProtocolOfHCom2OT n wIn wOut C` emulates
`fsfe (MPC.circuitFunctionality n wIn wOut C)`. Its only ideal subroutines are the pairwise
homomorphic commitment `fHCom2Word` and pairwise bit oblivious transfer `fot Bool`: no ideal
authenticated-GMW, multi-party commitment, committed-multiplication, committed-AND, or string-OT
functionality remains.

The straight-line simulator `maliciousGMWWordSimOfHCom2OT n wIn wOut C` lifts
`authGMWWordSimOfHCom2OT n (gmwCap n wIn wOut C)` past the outer network via `hybridSim` and runs it
on top of `maliciousGMWAuthSim n wIn wOut C`. It is fixed before the corruption set, the
environment, and the auxiliary-input sampler.

## Error and call budgets

The outer step is exact (`eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq`), so the statistical
error is that of `authGMWWordProtocolOfHCom2OT` at the constant capacity `gmwCap n wIn wOut C`.

* If the corruption set `Cset` is downward closed (`∀ i j, i < j → j ∈ Cset → i ∈ Cset`, e.g. `∅`,
  `{0}`, `{0, 1}`, or `Finset.univ`), the bound is
  `authGMWOfHCom2OTBaseErr n (gmwCap n wIn wOut C) κ` for every environment and adversary, with no
  call bound. This is a bound without a string-OT term, not exact simulation: it is positive for
  `n ≥ 2`.
* Otherwise the string-OT sessions add an error that grows with the number of calls. Absorbing the
  outer hybrid (call budget `gmwHybridBudget n wIn wOut C`) maps `q` combined environment and
  adversary calls to `ucAbsorbBound q (gmwHybridBudget n wIn wOut C)` calls entering
  `authGMWWordProtocolOfHCom2OT`, which gives `maliciousGMWWordOfHCom2OTErr n wIn wOut C κ q`.

## Call bounds and request-cost bounds

Two separate conditions on the interaction appear below, and neither implies the other.

* The *call bound* `Environment.PolyBounded (absorbAdversary Cset A Z)` counts every oracle call
  *including private samples*, but not the lengths of the requests. It is needed only for the
  statistical error, and only when `Cset` is not downward closed.
* The *request-cost bound* `HasPolyRequestCost` charges each call its request length plus one and
  charges private samples nothing. It is needed only for `Computational.ExecCap` (`#10521`). A
  strict-PPT certificate bounds a reply only relative to the request and the stored state, so an
  environment that feeds replies back as requests can double their length in every round.

`execCap_maliciousGMWWordProtocolOfHCom2OT_of_cost` therefore uses the request-cost bound and an
`AdversaryRequestCostBounded` strict-PPT adversary, and neither `SteadyAdversaryAdmissible` nor a
call bound. The execution-capped emulation keeps both conditions of
`maliciousGMWWordOfHCom2OTSource` and adds the request-cost bound on the environment.

## Model boundary

Every result is an intermediate step toward `#1212`, not a registered textbook endpoint and not
unrestricted `Computational.Realizes` or `Computational.BoundedEmulation`. The model is this
library's constant-party, fixed-circuit, single-session, static-corruption, pull-based, uniform
strict-PPT word-port UC model, with no computational hardness assumption. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

* **Synchronous barriers and implicit broadcast (`#1212`).** The suffix `_of_syncBarrier` marks the
  stand-ins inherited from `authGMWHybridWord` (monolithic `AuthGMWNetQ.finalizeWire` and
  `AuthGMWNetQ.abort` steps, branching on the corruption set, implicit relay of the input owner's
  linear-opening check, and a shared write-once public transcript) and from `multiHComHybridWord`
  (implicit non-equivocating broadcast and unconditional synchronous abort).
* **Hybrid functionalities (`#1212`).** `fHCom2Word` and `fot Bool` are ideal and local to each
  pairwise session. Authenticated channels inside the string-OT and committed-AND layers are
  modelled inline, as described in `AuthGMWMultiParty.AuthGMWWordOfHCom2OT`.
* **Fixed instance (`#5285`).** `(n, wIn, wOut, C)` is constant, not a function of `κ`, and the
  outer certificates use finite-table computability, so no running time uniform in `|C|` is claimed.
  The strict-PPT theorems carry the suffix `_of_fixedFinite`. Ports, profiles, and strict-PPT
  theorems need `[NeZero n]`; the pointwise bounds include `n = 0`.
* **Adversaries (`#5293`).** The source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible`, which `dummyAdversary` satisfies. The pointwise bounds hold for
  arbitrary, possibly unbounded, adversaries.
* **Environments (`#10521`).** `maliciousGMWWordOfHCom2OTSource` requires a polynomial call bound
  when `Cset` is not downward closed. `maliciousGMWWordOfHCom2OTExecCutSource` also requires the
  request-cost bound, on every sequence of replies and not only on reachable ones.
* **Targets (`#10521`).** `maliciousGMWAuthTarget` imposes no `Computational.ExecCap`. The
  `_execCut_` theorems replace it by `maliciousGMWAuthExecCutTarget`, which does.
* **Auxiliary input.** `Computational.Close` ranges over uniform strict-PPT samplers, not
  non-uniform advice. The pointwise bounds cover every auxiliary input.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocolOfHCom2OT`: the composed protocol.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OTNetPort`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OTRealNetPort`: its unrouted and routed network
  ports.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordSimOfHCom2OT`: the composed straight-line simulator.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OTErr`: the call-indexed statistical error.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OTSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OTCallSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordCallTarget`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OTExecCutSource`: asymptotic, call-indexed, and
  execution-capped profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocolOfHCom2OT_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordSimOfHCom2OT_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWWordSimOfHCom2OT_of_fixedFinite`: strict-PPT
  certificates.
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWWordOfHCom2OT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWWordOfHCom2OT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.negligible_maliciousGMWWordOfHCom2OTErr`: pointwise distinguishing
  advantage bounds and negligibility.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OT_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OT_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OTWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OTDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OT_emulatesOn_admissible_of_syncBarrier`:
  call-indexed and asymptotic emulation.
* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMWWordProtocolOfHCom2OT_of_cost`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OT_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OT_execCut_admissible_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2OT_emulatesOn_execCut_admissible_of_syncBarrier`
  (the real-side execution cap and emulation into the execution-capped target).
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMWWordOfHCom2OT_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMWWordOfHCom2OT_of_cost`: strict-PPT output
  laws of the untruncated closed executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; this construction instead evaluates circuits on committed authenticated
  shares.
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and error bound -/

/-- Unrouted network port of `maliciousGMWWordProtocolOfHCom2OT n wIn wOut C` (`[NeZero n]`): the
trivial `Unit` network port of `maliciousGMWAuthHybrid` beside `authGMWOfHCom2OTRealNetPort n`. -/
abbrev maliciousGMWWordOfHCom2OTNetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfHCom2OTRealNetPort n)

/-- Statically routed real-world network port of `maliciousGMWWordProtocolOfHCom2OT n wIn wOut C`
(`[NeZero n]`). -/
abbrev maliciousGMWWordOfHCom2OTRealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfHCom2OTRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfHCom2OTRealR n)) :=
  WordPort.sum (sfePartyPort n wIn wOut) (maliciousGMWWordOfHCom2OTNetPort n)

/-- Library construction (no cited definition): `n`-party malicious GMW word-state protocol for the
fixed circuit `C` over pairwise `fHCom2Word` and `fot Bool`, namely
`maliciousGMWAuthHybrid n wIn wOut C` with its authenticated-GMW calls answered by
`authGMWWordProtocolOfHCom2OT n (gmwCap n wIn wOut C)`. It inherits the synchronous-barrier and
implicit-broadcast stand-ins of `authGMWHybridWord` and `multiHComHybridWord` (`#1212`, `#5285`). -/
@[expose] def maliciousGMWWordProtocolOfHCom2OT (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWWordProtocolOfHCom2OT n (gmwCap n wIn wOut C))

/-- Library construction (no cited definition): straight-line dummy-adversary simulator for
`maliciousGMWWordProtocolOfHCom2OT n wIn wOut C` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`. -/
@[expose] def maliciousGMWWordSimOfHCom2OT (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Adversary n
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfHCom2OTRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfHCom2OTRealR n))
      (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) :=
  compSim (maliciousGMWAuthSim n wIn wOut C)
    (hybridSim (authGMWWordSimOfHCom2OT n (gmwCap n wIn wOut C)))

/-- Statistical error of `maliciousGMWWordProtocolOfHCom2OT n wIn wOut C` when `q` calls enter the
composition: the error of `authGMWWordProtocolOfHCom2OT` at capacity `gmwCap n wIn wOut C`, after
absorbing `maliciousGMWAuthHybrid` (call budget `gmwHybridBudget n wIn wOut C`). -/
@[expose] def maliciousGMWWordOfHCom2OTErr (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfHCom2OTErr n (gmwCap n wIn wOut C) κ
    (ucAbsorbBound q (gmwHybridBudget n wIn wOut C))

/-! ### Source and target profiles -/

/-- Library construction (no cited definition): real-world profile of
`maliciousGMWWordProtocolOfHCom2OT` over control port `control`. Adversaries are
`SteadyAdversaryAdmissible` (`#5293`). Environments are unrestricted beyond strict PPT when `Cset`
is downward closed, and otherwise `absorbAdversary Cset A Z` must make polynomially many calls
(`#10521`). -/
@[expose] def maliciousGMWWordOfHCom2OTSource (n wIn wOut : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R where
  network := maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut
  adversary := SteadyAdversaryAdmissible (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut) control
  tester A Cset Z := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∃ pZ, (absorbAdversary Cset A Z).PolyBounded pZ

/-- `maliciousGMWWordOfHCom2OTSource n wIn wOut control` indexed by the total number `q` of calls of
`absorbAdversary Cset A Z` when `Cset` is not downward closed. -/
@[expose] def maliciousGMWWordOfHCom2OTCallSource (n wIn wOut : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R ℕ where
  adversary := (maliciousGMWWordOfHCom2OTSource n wIn wOut control).Eligible control
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- `maliciousGMWAuthTarget n wIn wOut Q R` over control port `control`, with a trivial call index
and no `Computational.ExecCap` bound (`#10521`). -/
@[expose] def maliciousGMWWordCallTarget (n wIn wOut : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) Q R ℕ where
  adversary := (maliciousGMWAuthTarget n wIn wOut Q R).Eligible control
  tester _ _ _ _ _ _ := True

/-- Library construction (no cited definition): `maliciousGMWWordOfHCom2OTSource n wIn wOut control`
restricted to environments with a polynomial-time unary bound on their total
`WordInterface.requestCost`, whatever replies they receive (`#10521`). The added condition mentions
neither the adversary, the simulator, the protocol, nor the corruption set. -/
@[expose] def maliciousGMWWordOfHCom2OTExecCutSource (n wIn wOut : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R :=
  (maliciousGMWWordOfHCom2OTSource n wIn wOut control).andTester fun _ _ Z =>
    HasPolyRequestCost (sfePartyPort n wIn wOut) control Z

/-- `dummyAdversary` is eligible for `maliciousGMWWordOfHCom2OTSource` at the routed real-network
port. -/
theorem maliciousGMWWordOfHCom2OTSource_eligible_dummy (n wIn wOut : ℕ) [NeZero n] :
    (maliciousGMWWordOfHCom2OTSource n wIn wOut
        (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut)).Eligible
      (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut),
    steadyAdversaryAdmissible_dummy n (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut)⟩

/-! ### Fixed-circuit strict-PPT certificates -/

/-- Intermediate step toward `#1212` for a fixed instance (`#5285`): `(n, wIn, wOut, C)` is fixed
outside `Protocol.IsPPT`, so no running time uniform in `|C|` is claimed.
`maliciousGMWWordProtocolOfHCom2OT n wIn wOut C` is uniform strict PPT over
`(sfePartyPort n wIn wOut, maliciousGMWWordOfHCom2OTNetPort n)` for every fixed `n ≥ 1`. -/
theorem maliciousGMWWordProtocolOfHCom2OT_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (maliciousGMWWordOfHCom2OTNetPort n) :=
  maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite n wIn wOut C
    (authGMWWordProtocolOfHCom2OT_isPPT n (.const (gmwCapVal n wIn wOut C)))

/-- Intermediate step toward `#1212` for a fixed instance (`#5285`): `(n, wIn, wOut, C)` is fixed
outside `Adversary.IsPPT`, so no running time uniform in `|C|` is claimed.
`maliciousGMWWordSimOfHCom2OT n wIn wOut C` is uniform strict PPT over
`(gmwAuthIdealNetPort n wIn wOut, maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut)` for every fixed
`n ≥ 1`. -/
theorem maliciousGMWWordSimOfHCom2OT_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordSimOfHCom2OT n wIn wOut C).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut) :=
  isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite n wIn wOut C
    (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut)
    (Adversary.IsPPT.hybridSim (sfePartyPort n wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWWordSimOfHCom2OT_isPPT n (cap := gmwCap n wIn wOut C)
        (.const (gmwCapVal n wIn wOut C))))

/-- Intermediate step toward `#1212` for a fixed instance (`#5285`) and `SteadyAdversaryAdmissible`
adversaries (`#5293`): every such adversary on `maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut`
compiles via `maliciousGMWWordSimOfHCom2OT n wIn wOut C` to a uniform strict-PPT adversary on
`gmwAuthIdealNetPort n wIn wOut`. -/
theorem isPPT_compSim_maliciousGMWWordSimOfHCom2OT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R}
    (hA : SteadyAdversaryAdmissible
      (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut) control A) :
    (compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) control :=
  hA.isPPT_compSim (maliciousGMWWordSimOfHCom2OT_isPPT_of_fixedFinite n wIn wOut C)

/-! ### Pointwise statistical bounds and negligibility -/

private theorem advantage_maliciousGMWWordOfHCom2OT_compSim_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A) Cset Z κ z =
      advantage (authGMWWordProtocolOfHCom2OT n (gmwCap n wIn wOut C))
        (fAuthGMWWord n (gmwCap n wIn wOut C)).toProtocol (dummyAdversary n _ _)
        (compSim (authGMWWordSimOfHCom2OT n (gmwCap n wIn wOut C)) (dummyAdversary n _ _)) Cset
        (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C) (absorbAdversary Cset A Z))
        κ z := by
  rw [advantage_compSim, advantage_compSim_dummy, advantage, advantage,
    maliciousGMWWordProtocolOfHCom2OT, exec_compose_dummy, maliciousGMWWordSimOfHCom2OT,
    eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq]

/-- Intermediate `#1212` step (for the synchronous-barrier and implicit-broadcast protocol described
in the module docstring; not ITM UC [Canetti2020]): for an arbitrary, possibly unbounded, adversary
`A` and an environment `Z` that together make at most `q` calls, the distinguishing advantage
between `maliciousGMWWordProtocolOfHCom2OT n wIn wOut C` with `A` and
`fsfe (MPC.circuitFunctionality n wIn wOut C)` with
`compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A` is at most
`maliciousGMWWordOfHCom2OTErr n wIn wOut C κ q`, for every corruption set and every `n` (including
`n = 0`). -/
theorem advantage_maliciousGMWWordOfHCom2OT_compSim_le (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ q : ℕ) (z : List Bool)
    (hq : OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A) Cset Z κ z ≤
      maliciousGMWWordOfHCom2OTErr n wIn wOut C κ q := by
  rw [advantage_maliciousGMWWordOfHCom2OT_compSim_eq]
  refine advantage_authGMWWordProtocolOfHCom2OT_compSim_le n (gmwCap n wIn wOut C) _ Cset _ κ _ z ?_
  rw [absorbAdversary_dummy]
  exact isQueryBounded_absorbHybrid_maliciousGMWAuthHybrid n wIn wOut C Cset _ hq

/-- Intermediate `#1212` step (same model boundary as
`advantage_maliciousGMWWordOfHCom2OT_compSim_le`): whenever `Cset` is downward closed
(`∀ i j, i < j → j ∈ Cset → i ∈ Cset`), the string-OT error term vanishes and the bound
`authGMWOfHCom2OTBaseErr n (gmwCap n wIn wOut C) κ` holds for every adversary and environment, with
no call bound. -/
theorem advantage_maliciousGMWWordOfHCom2OT_compSim_le_of_exact (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R)
    {Cset : Finset (Fin n)} (hC : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A) Cset Z κ z ≤
      authGMWOfHCom2OTBaseErr n (gmwCap n wIn wOut C) κ := by
  rw [advantage_maliciousGMWWordOfHCom2OT_compSim_eq]
  exact advantage_authGMWWordProtocolOfHCom2OT_compSim_le_of_exact n (gmwCap n wIn wOut C) _ hC _
    κ z

/-- `maliciousGMWWordOfHCom2OTErr n wIn wOut C κ (q κ)` is negligible for every fixed
`(n, wIn, wOut, C)` and every polynomially bounded call schedule `q`. -/
theorem negligible_maliciousGMWWordOfHCom2OTErr (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {q : ℕ → ℕ}
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => maliciousGMWWordOfHCom2OTErr n wIn wOut C κ (q κ)) :=
  negligible_authGMWOfHCom2OTErr n (.const (gmwCapVal n wIn wOut C))
    (by
      unfold ucAbsorbBound
      fun_prop)

/-! ### Concrete and asymptotic emulation -/

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over ideal pairwise
`fHCom2Word` and `fot Bool` (fixed instance `#5285`, `SteadyAdversaryAdmissible` source `#5293`,
call bound unless `Cset` is downward closed, uncapped target `#10521`; not ITM UC [Canetti2020]):
call-indexed `Computational.ConcreteWitness` pairing every eligible adversary `A` with
`compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A`, with error
`maliciousGMWWordOfHCom2OTErr n wIn wOut C κ q`. -/
theorem maliciousGMWWordOfHCom2OT_concreteWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R}
    (hA : (maliciousGMWWordOfHCom2OTSource n wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness (maliciousGMWWordOfHCom2OTCallSource n wIn wOut control)
      (maliciousGMWWordCallTarget n wIn wOut control)
      (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A) (fun _ q => q)
      (maliciousGMWWordOfHCom2OTErr n wIn wOut C) where
  eligible := ⟨isPPT_compSim_maliciousGMWWordSimOfHCom2OT_of_fixedFinite n wIn wOut C hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hC => (advantage_maliciousGMWWordOfHCom2OT_compSim_le_of_exact n wIn wOut C A hC Z κ
        z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_maliciousGMWWordOfHCom2OT_compSim_le n wIn wOut C A Cset Z κ q z (hq z hz)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over ideal pairwise
`fHCom2Word` and `fot Bool` (fixed instance `#5285`, `SteadyAdversaryAdmissible` source `#5293`,
call bound unless `Cset` is downward closed, uncapped target `#10521`; not ITM UC [Canetti2020]):
`maliciousGMWWordProtocolOfHCom2OT n wIn wOut C` concretely emulates
`fsfe (MPC.circuitFunctionality n wIn wOut C)` over any control port, with call-indexed error
`maliciousGMWWordOfHCom2OTErr n wIn wOut C`. -/
theorem maliciousGMWWordOfHCom2OT_concreteEmulates_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (maliciousGMWWordOfHCom2OTCallSource n wIn wOut control)
      (maliciousGMWWordCallTarget n wIn wOut control)
      (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol (fun _ q => q)
      (maliciousGMWWordOfHCom2OTErr n wIn wOut C) :=
  fun _ hA => ⟨_, maliciousGMWWordOfHCom2OT_concreteWitness_of_syncBarrier n wIn wOut C control hA⟩

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over ideal pairwise
`fHCom2Word` and `fot Bool` (fixed instance `#5285`, `SteadyAdversaryAdmissible` source `#5293`,
polynomial call bound unless `Cset` is downward closed, uncapped target `#10521`; not ITM UC
[Canetti2020]): asymptotic strict-PPT `Computational.Witness` pairing every eligible adversary `A`
with `compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A`. -/
theorem maliciousGMWWordOfHCom2OTWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R}
    (hA : (maliciousGMWWordOfHCom2OTSource n wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfHCom2OTSource n wIn wOut control) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A) := by
  have w := maliciousGMWWordOfHCom2OT_concreteWitness_of_syncBarrier n wIn wOut C control hA
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hC | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (negligible_maliciousGMWWordOfHCom2OTErr n wIn wOut C (.const 0))
      fun κ => w.bound κ 0 Cset Z draw (.inl hC)
  · exact negligible_of_le (negligible_maliciousGMWWordOfHCom2OTErr n wIn wOut C (by fun_prop))
      fun κ => w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over ideal pairwise
`fHCom2Word` and `fot Bool` (fixed instance `#5285`, polynomial call bound unless `Cset` is downward
closed, uncapped target `#10521`; not ITM UC [Canetti2020]): against `dummyAdversary`, the simulator
`maliciousGMWWordSimOfHCom2OT n wIn wOut C` itself is an asymptotic strict-PPT
`Computational.Witness` for every static corruption set. -/
theorem maliciousGMWWordOfHCom2OTDummyWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut)
      (maliciousGMWWordOfHCom2OTSource n wIn wOut (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut))
      (maliciousGMWAuthTarget n wIn wOut _ _)
      (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordSimOfHCom2OT n wIn wOut C) :=
  have w := maliciousGMWWordOfHCom2OTWitness_of_syncBarrier n wIn wOut C
    (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut)
    (maliciousGMWWordOfHCom2OTSource_eligible_dummy n wIn wOut)
  ⟨⟨maliciousGMWWordSimOfHCom2OT_isPPT_of_fixedFinite n wIn wOut C, trivial⟩,
    fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ =>
      (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
        rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over ideal pairwise
`fHCom2Word` and `fot Bool` (fixed instance `#5285`, `SteadyAdversaryAdmissible` source `#5293`,
polynomial call bound unless `Cset` is downward closed, uncapped target `#10521`; neither
unrestricted `Computational.Realizes` nor ITM UC [Canetti2020]): asymptotic uniform strict-PPT
emulation of `fsfe (MPC.circuitFunctionality n wIn wOut C)` by
`maliciousGMWWordProtocolOfHCom2OT n wIn wOut C`, for every fixed `n ≥ 1`, `wIn`, `wOut`, and
Boolean circuit `C`, every static corruption set, and every control port. -/
theorem maliciousGMWWordOfHCom2OT_emulatesOn_admissible_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfHCom2OTSource n wIn wOut control) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA => ⟨_, maliciousGMWWordOfHCom2OTWitness_of_syncBarrier n wIn wOut C control hA⟩

/-! ### Emulation into the execution-capped target -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary and an environment of polynomially
bounded request cost, the untruncated real execution of
`maliciousGMWWordProtocolOfHCom2OT n wIn wOut C` at fixed `(n, wIn, wOut, C)` carries the full
`Computational.ExecCap` (`#10521`, `#5285`). Neither `SteadyAdversaryAdmissible` nor a call bound is
required. -/
theorem execCap_maliciousGMWWordProtocolOfHCom2OT_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : HasPolyRequestCost (sfePartyPort n wIn wOut) control Z) :
    Computational.ExecCap (sfePartyPort n wIn wOut) (maliciousGMWWordOfHCom2OTNetPort n) control
      (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C) A Cset Z :=
  execCap_sfeProtocol_of_cost n wIn wOut
    (maliciousGMWWordProtocolOfHCom2OT_isPPT_of_fixedFinite n wIn wOut C) hA hcostA Cset Z hcost

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over ideal pairwise
`fHCom2Word` and `fot Bool` (restrictions as in the module docstring; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): `maliciousGMWWordSimOfHCom2OT n wIn wOut
C` simulates `dummyAdversary` for every static corruption set and carries the full
`Computational.ExecCap` against `fsfe (MPC.circuitFunctionality n wIn wOut C)` (`#10521`). -/
theorem maliciousGMWWordOfHCom2OT_execCut_dummy_witness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut)
      (maliciousGMWWordOfHCom2OTExecCutSource n wIn wOut
        (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut))
      (maliciousGMWAuthExecCutTarget n wIn wOut C (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut))
      (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordSimOfHCom2OT n wIn wOut C) where
  eligible := ⟨maliciousGMWWordSimOfHCom2OT_isPPT_of_fixedFinite n wIn wOut C, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C
    (maliciousGMWWordSimOfHCom2OT_isPPT_of_fixedFinite n wIn wOut C) Cset Z hZ.2.2⟩
  close Cset Z hZ := (maliciousGMWWordOfHCom2OTDummyWitness_of_syncBarrier n wIn wOut C).close Cset
    Z ⟨hZ.1, hZ.2.1⟩

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over ideal pairwise
`fHCom2Word` and `fot Bool` (restrictions as in the module docstring, `SteadyAdversaryAdmissible`
source `#5293`; neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]):
`compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A` simulates every eligible adversary `A` and
carries the full `Computational.ExecCap` against `fsfe (MPC.circuitFunctionality n wIn wOut C)`
(`#10521`). -/
theorem maliciousGMWWordOfHCom2OT_execCut_admissible_witness_of_syncBarrier (n wIn wOut : ℕ)
    [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R}
    (hA : (maliciousGMWWordOfHCom2OTExecCutSource n wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfHCom2OTExecCutSource n wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A) where
  eligible := ⟨isPPT_compSim_maliciousGMWWordSimOfHCom2OT_of_fixedFinite n wIn wOut C hA.2, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C
    (isPPT_compSim_maliciousGMWWordSimOfHCom2OT_of_fixedFinite n wIn wOut C hA.2) Cset Z hZ.2.2⟩
  close Cset Z hZ := (maliciousGMWWordOfHCom2OTWitness_of_syncBarrier n wIn wOut C control hA).close
    Cset Z ⟨hZ.1, hZ.2.1⟩

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` over ideal pairwise
`fHCom2Word` and `fot Bool` (fixed instance `#5285`, `SteadyAdversaryAdmissible` source `#5293`,
polynomial call bound unless `Cset` is downward closed, environment request-cost bound `#10521`;
neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWWordProtocolOfHCom2OT n wIn wOut C`
into the execution-capped target. In contrast to
`maliciousGMWWordOfHCom2OT_emulatesOn_admissible_of_syncBarrier`, the simulator must keep the
untruncated ideal execution within `Computational.ExecCap`. -/
theorem maliciousGMWWordOfHCom2OT_emulatesOn_execCut_admissible_of_syncBarrier (n wIn wOut : ℕ)
    [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfHCom2OTExecCutSource n wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA =>
    ⟨_, maliciousGMWWordOfHCom2OT_execCut_admissible_witness_of_syncBarrier n wIn wOut C control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For a `SteadyAdversaryAdmissible` adversary `A` (`#5293`) and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `fsfe (MPC.circuitFunctionality n wIn wOut C)` with
`compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A`, at fixed `(n, wIn, wOut, C)` (`#10521`,
`#5285`). No call bound is required, so this covers every test admitted by
`maliciousGMWWordOfHCom2OTExecCutSource`. -/
theorem isPPT_ideal_exec_maliciousGMWWordOfHCom2OT_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R}
    (hA : SteadyAdversaryAdmissible (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut) control A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort n wIn wOut) control)
    (hcost : HasPolyRequestCost (sfePartyPort n wIn wOut) control Z) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (compSim (maliciousGMWWordSimOfHCom2OT n wIn wOut C) A) Cset Z κ z) :=
  have hS := isPPT_compSim_maliciousGMWWordSimOfHCom2OT_of_fixedFinite n wIn wOut C hA
  have hcaps := execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C hS Cset Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite n wIn wOut C).toProtocol hS hZ Cset
    hcaps.1 hcaps.2

/-- For a strict-PPT, `AdversaryRequestCostBounded` adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `maliciousGMWWordProtocolOfHCom2OT n wIn wOut C`
with `A`, at fixed `(n, wIn, wOut, C)` (`#10521`, `#5285`). Neither `SteadyAdversaryAdmissible` nor
a call bound is required, so this covers every test admitted by
`maliciousGMWWordOfHCom2OTExecCutSource`. -/
theorem isPPT_real_exec_maliciousGMWWordOfHCom2OT_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfHCom2OTRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort n wIn wOut) control)
    (hcost : HasPolyRequestCost (sfePartyPort n wIn wOut) control Z) :
    IsPPT encBool
      (fun κ z => exec (maliciousGMWWordProtocolOfHCom2OT n wIn wOut C) A Cset Z κ z) :=
  have hcaps :=
    execCap_maliciousGMWWordProtocolOfHCom2OT_of_cost n wIn wOut C hA hcostA Cset Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (maliciousGMWWordProtocolOfHCom2OT_isPPT_of_fixedFinite n wIn wOut C) hA hZ Cset
    hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end

end
