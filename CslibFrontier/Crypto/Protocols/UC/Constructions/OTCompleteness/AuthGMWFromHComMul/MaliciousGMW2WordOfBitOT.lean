/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Two-party malicious GMW over bit oblivious transfer alone

Intermediate step toward `#1212`. The outer malicious-GMW hybrid
`maliciousGMWAuthHybrid 2 wIn wOut C` evaluates a fixed two-party Boolean circuit `C` with calls to
the authenticated-GMW functionality. This module answers those calls with
`authGMW2WordProtocolOfBitOT (gmwCap 2 wIn wOut C)`, whose sole ideal subroutine is 1-out-of-2 bit
OT `fot Bool` (including the party-swapped `(fot Bool).embedPair 1 0 _`), and proves that the
composite `maliciousGMW2WordProtocolOfBitOT wIn wOut C` emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)`. No ideal commitment, committed-multiplication,
authenticated-GMW, or string-OT functionality remains.

The straight-line simulator `maliciousGMW2WordDummySimOfBitOT wIn wOut C` lifts
`authGMW2WordSimOfBitOT (gmwCap 2 wIn wOut C)` past the outer network via `hybridSim` and composes
it on top of `maliciousGMWAuthSim 2 wIn wOut C`. It is chosen independently of the corruption set,
the environment, or the auxiliary-input sampler.

## Error and call budgets

The outer step is exact (`exec_maliciousGMWAuth_eq`), so the statistical error is the error of
`authGMW2WordProtocolOfBitOT` at the constant capacity `gmwCap 2 wIn wOut C`.

* When `(0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset`, i.e. `Cset ∈ {∅, {0}, {0, 1}}`, the bound is
  `authGMW2OfBitOTErr (gmwCap 2 wIn wOut C) κ` with no call bound. For `Cset ∈ {∅, {0, 1}}` it
  tightens to `mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ * 2⁻¹ ^ κ`. These bounds are
  strictly positive because `authGMW2MulCap cap κ = 6 * cap κ + 1`; no exact simulation is claimed.
* When `Cset = {1}`, the string-OT sessions add an error that grows with the number of calls.
  Absorbing `maliciousGMWAuthHybrid` (call budget `gmwHybridBudget 2 wIn wOut C`) maps `q` combined
  environment-and-adversary calls to `ucAbsorbBound q (gmwHybridBudget 2 wIn wOut C)` calls entering
  `authGMW2WordProtocolOfBitOT`. `Environment.IsPPT` does not bound that count in an untruncated
  execution (`#10521`), so `Cset = {1}` carries an explicit polynomial call-bound condition.

## Model boundary

Every result is an intermediate step toward `#1212`, not a registered textbook endpoint and not
unrestricted `Computational.Realizes`. The model is this library's two-party, fixed-circuit,
single-session, static-corruption, pull-based, uniform strict-PPT word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean` and `PPT.lean`), with no computational
hardness assumption. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Fixed circuit (`#5285`).** `(wIn, wOut, C)` is fixed outside `Protocol.IsPPT` and
  `Adversary.IsPPT`. The outer certificates `maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite`
  and `isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite` use finite-table computability, so no
  runtime uniform in `|C|` is claimed. The strict-PPT theorems carry the suffix `_of_fixedFinite`.
* **Synchronous barrier.** `authGMW2WordProtocolOfBitOT` keeps the monolithic
  `AGMWNetQ.finalizeWire` activation of `authGMW2HybridWord`, which reads both honest parties'
  uncommunicated wire-command lists, skips the check for corrupted parties, and marks the honest
  ready logs in one step; its `AGMWNetQ.abort` command is gated on the corruption set being
  nonempty. Emulation and witness theorems that inherit it carry the suffix `_of_syncBarrier`.
* **Hybrid functionalities.** The only remaining ideal subroutine is `fot Bool` (across nested
  dynamic-SID sessions, plus its party-swapped embedding). Authenticated channels and the challenge
  deliveries of the committed-AND and committed-multiplication layers are modelled inline, as
  described in `AuthGMWFromHComMul.AuthGMW2WordOfBitOT`.
* **Adversaries.** `maliciousGMW2WordOfBitOTSource` restricts general adversaries to
  `SteadyAdversaryAdmissible` (`#5293`); `dummyAdversary` satisfies the restriction
  unconditionally. The pointwise bounds hold for arbitrary, possibly unbounded, adversaries and
  environments.
* **Environments.** Unrestricted beyond strict PPT for every corruption set except `{1}`, where the
  interaction `absorbAdversary Cset A Z` must make polynomially many calls (`#10521`).
* **Uncapped target.** `maliciousGMWAuthTarget` has no `Computational.ExecCap` bound (`#10521`), so
  strict PPT of the closed ideal execution is not stated here.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordProtocolOfBitOT`: the composed bit-OT-hybrid protocol.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOTCompNetPort`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOTRealNetPort`: its unrouted and routed network
  ports.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordDummySimOfBitOT`: the composed straight-line
  simulator.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOTErr`: the call-indexed statistical error.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOTSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOTCallSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOTCallTarget`: asymptotic and call-indexed
  profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordProtocolOfBitOT_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMW2WordSimOfBitOT_of_fixedFinite`: strict-PPT
  certificates.
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2WordOfBitOT_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2WordOfBitOT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2WordOfBitOT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2WordOfBitOT_compSim_le_of_iff`: pointwise
  distinguishing advantage bounds.
* `Cslib.Crypto.Protocols.UC.negligible_maliciousGMW2WordOfBitOTErr`: negligibility for polynomially
  bounded call schedules.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOT_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOT_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOTWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOTDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOT_emulatesOn_of_syncBarrier`: concrete and
  asymptotic emulation for all four static corruption sets.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  and §23.5.7 (pp. 1043–1044, 1056): ideal SFE and 1-out-of-2 oblivious transfer specifications.
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and error bound -/

/-- Unrouted network queries of `maliciousGMW2WordProtocolOfBitOT`: outer `Unit` trigger channel
beside the routed network queries of `authGMW2WordProtocolOfBitOT`. -/
abbrev MaliciousGMW2OfBitOTNetQ : Type :=
  Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ

/-- Unrouted network replies of `maliciousGMW2WordProtocolOfBitOT`. -/
abbrev MaliciousGMW2OfBitOTNetR : Type :=
  Unit ⊕ RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR

/-- Unrouted network port of `maliciousGMW2WordProtocolOfBitOT`. -/
abbrev maliciousGMW2WordOfBitOTCompNetPort :
    WordPort MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) authGMW2OfBitOTRealNetPort

/-- Statically routed real-world network port of `maliciousGMW2WordProtocolOfBitOT wIn wOut`. -/
abbrev maliciousGMW2WordOfBitOTRealNetPort (wIn wOut : ℕ) :
    WordPort (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfBitOTNetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfBitOTNetR) :=
  WordPort.sum (sfePartyPort 2 wIn wOut) maliciousGMW2WordOfBitOTCompNetPort

/-- Two-party malicious GMW word-state protocol over ideal `fot Bool` alone (including
`(fot Bool).embedPair 1 0 _`): `maliciousGMWAuthHybrid 2 wIn wOut C` with its authenticated-GMW
calls answered by `authGMW2WordProtocolOfBitOT (gmwCap 2 wIn wOut C)`. -/
@[expose] def maliciousGMW2WordProtocolOfBitOT (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Protocol 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR :=
  compose (maliciousGMWAuthHybrid 2 wIn wOut C)
    (authGMW2WordProtocolOfBitOT (gmwCap 2 wIn wOut C))

/-- Straight-line dummy-adversary simulator for `maliciousGMW2WordProtocolOfBitOT wIn wOut C`
against `fsfe (MPC.circuitFunctionality 2 wIn wOut C)`: the bit-OT authenticated-GMW simulator,
lifted past the outer network, runs on top of `maliciousGMWAuthSim 2 wIn wOut C`. -/
@[expose] def maliciousGMW2WordDummySimOfBitOT (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Adversary 2
      (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfBitOTNetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfBitOTNetR)
      (GMWAuthIdealQ 2 wIn) (GMWAuthIdealR 2 wOut) :=
  compSim (maliciousGMWAuthSim 2 wIn wOut C)
    (hybridSim (authGMW2WordSimOfBitOT (gmwCap 2 wIn wOut C)))

/-- Statistical error of `maliciousGMW2WordProtocolOfBitOT wIn wOut C` when `q` calls enter the
composition: the error of `authGMW2WordProtocolOfBitOT` at capacity `gmwCap 2 wIn wOut C`, after
absorbing `maliciousGMWAuthHybrid` (budget `gmwHybridBudget 2 wIn wOut C`). -/
@[expose] def maliciousGMW2WordOfBitOTErr (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (κ q : ℕ) : ℝ≥0 :=
  authGMW2OfBitOTTotalErr (gmwCap 2 wIn wOut C) κ
    (ucAbsorbBound q (gmwHybridBudget 2 wIn wOut C))

/-! ### Source and target profiles -/

/-- Real-world profile for `maliciousGMW2WordProtocolOfBitOT wIn wOut C` over control port
`control`: adversaries are `SteadyAdversaryAdmissible` (`#5293`), and environments are unrestricted
beyond strict PPT except at `Cset = {1}`, where `absorbAdversary Cset A Z` must make polynomially
many calls (`#10521`). -/
@[expose] def maliciousGMW2WordOfBitOTSource (wIn wOut : ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R where
  network := maliciousGMW2WordOfBitOTRealNetPort wIn wOut
  adversary := SteadyAdversaryAdmissible (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control
  tester A Cset Z := ((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset) ∨
    ∃ pZ, (absorbAdversary Cset A Z).PolyBounded pZ

/-- `maliciousGMW2WordOfBitOTSource wIn wOut control` indexed by the number of calls made by the
environment and adversary together at `Cset = {1}`. -/
@[expose] def maliciousGMW2WordOfBitOTCallSource (wIn wOut : ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R ℕ where
  adversary := (maliciousGMW2WordOfBitOTSource wIn wOut control).Eligible control
  tester κ q A Cset Z draw := ((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- `maliciousGMWAuthTarget 2 wIn wOut Q R` over control port `control`, with a trivial call
index. -/
@[expose] def maliciousGMW2WordOfBitOTCallTarget (wIn wOut : ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R ℕ where
  adversary := (maliciousGMWAuthTarget 2 wIn wOut Q R).Eligible control
  tester _ _ _ _ _ _ := True

/-- `dummyAdversary` is eligible for `maliciousGMW2WordOfBitOTSource` at the routed real-network
port. -/
theorem maliciousGMW2WordOfBitOTSource_eligible_dummy (wIn wOut : ℕ) :
    (maliciousGMW2WordOfBitOTSource wIn wOut
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut)).Eligible
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (maliciousGMW2WordOfBitOTRealNetPort wIn wOut),
    steadyAdversaryAdmissible_dummy 2 (maliciousGMW2WordOfBitOTRealNetPort wIn wOut)⟩

/-! ### Fixed-circuit strict-PPT certificates -/

/-- Intermediate step toward `#1212` for a fixed circuit (`#5285`): `(wIn, wOut, C)` is fixed
outside `Protocol.IsPPT`, so no runtime uniform in `|C|` is claimed.
`maliciousGMW2WordProtocolOfBitOT wIn wOut C` is uniform strict PPT over
`(sfePartyPort 2 wIn wOut, maliciousGMW2WordOfBitOTCompNetPort)`. -/
theorem maliciousGMW2WordProtocolOfBitOT_isPPT_of_fixedFinite (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    (maliciousGMW2WordProtocolOfBitOT wIn wOut C).IsPPT
      (sfePartyPort 2 wIn wOut) maliciousGMW2WordOfBitOTCompNetPort :=
  maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite 2 wIn wOut C
    (authGMW2WordProtocolOfBitOT_isPPT (.const (gmwCapVal 2 wIn wOut C)))

/-- Intermediate step toward `#1212` for a fixed circuit (`#5285`): `(wIn, wOut, C)` is fixed
outside `Adversary.IsPPT`, so no runtime uniform in `|C|` is claimed.
`maliciousGMW2WordDummySimOfBitOT wIn wOut C` is uniform strict PPT over
`(gmwAuthIdealNetPort 2 wIn wOut, maliciousGMW2WordOfBitOTRealNetPort wIn wOut)`. -/
theorem maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    (maliciousGMW2WordDummySimOfBitOT wIn wOut C).IsPPT
      (gmwAuthIdealNetPort 2 wIn wOut) (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) :=
  isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite 2 wIn wOut C
    (maliciousGMW2WordOfBitOTRealNetPort wIn wOut)
    (Adversary.IsPPT.hybridSim (sfePartyPort 2 wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMW2WordSimOfBitOT_isPPT (cap := gmwCap 2 wIn wOut C)
        (.const (gmwCapVal 2 wIn wOut C))))

/-- Intermediate step toward `#1212` for a fixed circuit (`#5285`) and `SteadyAdversaryAdmissible`
adversaries (`#5293`): every such adversary attacking `maliciousGMW2WordOfBitOTRealNetPort wIn wOut`
compiles via `maliciousGMW2WordDummySimOfBitOT wIn wOut C` to a uniform strict-PPT adversary against
`gmwAuthIdealNetPort 2 wIn wOut`. -/
theorem isPPT_compSim_maliciousGMW2WordSimOfBitOT_of_fixedFinite (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : SteadyAdversaryAdmissible (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control A) :
    (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A).IsPPT
      (gmwAuthIdealNetPort 2 wIn wOut) control :=
  hA.isPPT_compSim (maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite wIn wOut C)

/-! ### Pointwise statistical simulation bounds and negligibility -/

private theorem advantage_maliciousGMW2WordOfBitOT_dummy_eq (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfBitOTNetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfBitOTNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
        (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfBitOT wIn wOut C) Cset Z κ z =
      advantage (authGMW2WordProtocolOfBitOT (gmwCap 2 wIn wOut C))
        (fAuthGMWWord 2 (gmwCap 2 wIn wOut C)).toProtocol (dummyAdversary 2 _ _)
        (authGMW2WordSimOfBitOT (gmwCap 2 wIn wOut C)) Cset
        (absorbHybrid Cset (maliciousGMWAuthHybrid 2 wIn wOut C) Z) κ z := by
  rw [advantage, advantage, maliciousGMW2WordProtocolOfBitOT, exec_compose_dummy,
    maliciousGMW2WordDummySimOfBitOT, exec_compSim, ← exec_maliciousGMWAuth_eq,
    ← exec_eq_exec_dummy (maliciousGMWAuthProtocol 2 wIn wOut C)
      (hybridSim (authGMW2WordSimOfBitOT (gmwCap 2 wIn wOut C))),
    maliciousGMWAuthProtocol, eval_exec_compose_hybridSim, ← eval_exec_fAuthGMWWord_eq]

/-- Pointwise distinguishing advantage at most `maliciousGMW2WordOfBitOTErr wIn wOut C κ q` between
`maliciousGMW2WordProtocolOfBitOT wIn wOut C` with `dummyAdversary` and
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with `maliciousGMW2WordDummySimOfBitOT wIn wOut C`,
for every static corruption set and every environment making at most `q` calls. -/
theorem advantage_maliciousGMW2WordOfBitOT_dummy_le (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfBitOTNetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfBitOTNetR))
    (κ q : ℕ) (z : List Bool) (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    advantage (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
        (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfBitOT wIn wOut C) Cset Z κ z ≤
      maliciousGMW2WordOfBitOTErr wIn wOut C κ q := by
  rw [advantage_maliciousGMW2WordOfBitOT_dummy_eq]
  have h := absorbHybrid_polyBounded Cset (maliciousGMWAuthHybrid_polyBounded 2 wIn wOut C)
    (Z := fun _ _ => Z κ z) (pZ := Polynomial.C q) (fun _ _ => by rwa [Polynomial.eval_C]) κ z
  rw [eval_absorbPoly, Polynomial.eval_C, Polynomial.eval_C] at h
  exact advantage_authGMW2WordProtocolOfBitOT_dummy_le (gmwCap 2 wIn wOut C) Cset _ κ _ z h

/-- Pointwise distinguishing advantage at most `maliciousGMW2WordOfBitOTErr wIn wOut C κ q` for an
arbitrary, possibly unbounded, adversary `A` and environment that together make at most `q`
calls. -/
theorem advantage_maliciousGMW2WordOfBitOT_compSim_le (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ q : ℕ) (z : List Bool)
    (hq : OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
        (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
        (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) Cset Z κ z ≤
      maliciousGMW2WordOfBitOTErr wIn wOut C κ q := by
  rw [advantage_compSim]
  exact advantage_maliciousGMW2WordOfBitOT_dummy_le wIn wOut C Cset _ κ q z hq

/-- Unless `Cset = {1}`, the pointwise bound drops the string-OT term and requires no call
bound. -/
theorem advantage_maliciousGMW2WordOfBitOT_compSim_le_of_exact (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R)
    {Cset : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset)
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
        (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
        (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) Cset Z κ z ≤
      authGMW2OfBitOTErr (gmwCap 2 wIn wOut C) κ := by
  rw [advantage_compSim, advantage_maliciousGMW2WordOfBitOT_dummy_eq, ← advantage_compSim_dummy]
  exact advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_exact (gmwCap 2 wIn wOut C)
    (dummyAdversary 2 _ _) hC _ κ z

/-- When both parties are honest or both are corrupted (`Cset = ∅` or `Cset = {0, 1}`), only the
committed-AND soundness term `mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ * 2⁻¹ ^ κ` remains,
without a call bound. -/
theorem advantage_maliciousGMW2WordOfBitOT_compSim_le_of_iff (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R)
    {Cset : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset)
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
        (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
        (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) Cset Z κ z ≤
      (mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage_compSim, advantage_maliciousGMW2WordOfBitOT_dummy_eq, ← advantage_compSim_dummy]
  exact advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_iff (gmwCap 2 wIn wOut C)
    (dummyAdversary 2 _ _) hC _ κ z

/-- `maliciousGMW2WordOfBitOTErr wIn wOut C` is negligible for every fixed `(wIn, wOut, C)` and
every polynomially bounded call schedule. -/
theorem negligible_maliciousGMW2WordOfBitOTErr (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {q : ℕ → ℕ}
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => maliciousGMW2WordOfBitOTErr wIn wOut C κ (q κ)) :=
  negligible_authGMW2OfBitOTTotalErr (.const (gmwCapVal 2 wIn wOut C))
    (by unfold ucAbsorbBound; fun_prop)

/-! ### Concrete and asymptotic emulation -/

/-- Intermediate `#1212` step under the module's model boundary (fixed circuit `#5285`, static
corruption, pull-based word ports, synchronous barrier, ideal `fot Bool` with inline authenticated
channels, `SteadyAdversaryAdmissible` adversaries `#5293`, call bound at `Cset = {1}` and uncapped
target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]):
call-indexed `Computational.ConcreteWitness` pairing any eligible adversary `A` with
`compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A`. -/
theorem maliciousGMW2WordOfBitOT_concreteWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : (maliciousGMW2WordOfBitOTSource wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness (maliciousGMW2WordOfBitOTCallSource wIn wOut control)
      (maliciousGMW2WordOfBitOTCallTarget wIn wOut control)
      (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) (fun _ q => q)
      (maliciousGMW2WordOfBitOTErr wIn wOut C) where
  eligible := ⟨isPPT_compSim_maliciousGMW2WordSimOfBitOT_of_fixedFinite wIn wOut C hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hC => (advantage_maliciousGMW2WordOfBitOT_compSim_le_of_exact wIn wOut C A hC Z κ
        z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_maliciousGMW2WordOfBitOT_compSim_le wIn wOut C A Cset Z κ q z (hq z hz)

/-- Intermediate `#1212` step under the module's model boundary (fixed circuit `#5285`, static
corruption, pull-based word ports, synchronous barrier, ideal `fot Bool` with inline authenticated
channels, `SteadyAdversaryAdmissible` adversaries `#5293`, call bound at `Cset = {1}` and uncapped
target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]):
`maliciousGMW2WordProtocolOfBitOT wIn wOut C` concretely emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with call-indexed error
`maliciousGMW2WordOfBitOTErr wIn wOut C`. -/
theorem maliciousGMW2WordOfBitOT_concreteEmulates_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (maliciousGMW2WordOfBitOTCallSource wIn wOut control)
      (maliciousGMW2WordOfBitOTCallTarget wIn wOut control)
      (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol (fun _ q => q)
      (maliciousGMW2WordOfBitOTErr wIn wOut C) :=
  fun _ hA => ⟨_, maliciousGMW2WordOfBitOT_concreteWitness_of_syncBarrier C control hA⟩

/-- Intermediate `#1212` step under the module's model boundary (fixed circuit `#5285`, static
corruption, pull-based word ports, synchronous barrier, ideal `fot Bool` with inline authenticated
channels, `SteadyAdversaryAdmissible` adversaries `#5293`, polynomial call bound at `Cset = {1}` and
uncapped target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]):
asymptotic strict-PPT witness pairing any eligible adversary `A` with
`compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A` for every static corruption set. -/
theorem maliciousGMW2WordOfBitOTWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : (maliciousGMW2WordOfBitOTSource wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfBitOTSource wIn wOut control) (maliciousGMWAuthTarget 2 wIn wOut Q R)
      (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) := by
  have w := maliciousGMW2WordOfBitOT_concreteWitness_of_syncBarrier C control hA
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hC | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (negligible_maliciousGMW2WordOfBitOTErr wIn wOut C (.const 0)) fun κ =>
      w.bound κ 0 Cset Z draw (.inl hC)
  · exact negligible_of_le (negligible_maliciousGMW2WordOfBitOTErr wIn wOut C (by fun_prop))
      fun κ => w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)

/-- Intermediate `#1212` step under the module's model boundary (fixed circuit `#5285`, static
corruption, pull-based word ports, synchronous barrier, ideal `fot Bool` with inline authenticated
channels, polynomial call bound at `Cset = {1}` and uncapped target `#10521`; the
`SteadyAdversaryAdmissible` restriction `#5293` holds for the dummy adversary; not unrestricted
`Computational.Realizes` and not ITM UC [Canetti2020]): against `dummyAdversary`,
`maliciousGMW2WordDummySimOfBitOT wIn wOut C` itself is an asymptotic strict-PPT witness for every
static corruption set. -/
theorem maliciousGMW2WordOfBitOTDummyWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Computational.Witness (sfePartyPort 2 wIn wOut) (maliciousGMW2WordOfBitOTRealNetPort wIn wOut)
      (maliciousGMW2WordOfBitOTSource wIn wOut (maliciousGMW2WordOfBitOTRealNetPort wIn wOut))
      (maliciousGMWAuthTarget 2 wIn wOut _ _) (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfBitOT wIn wOut C) :=
  have w := maliciousGMW2WordOfBitOTWitness_of_syncBarrier C
    (maliciousGMW2WordOfBitOTRealNetPort wIn wOut)
    (maliciousGMW2WordOfBitOTSource_eligible_dummy wIn wOut)
  ⟨⟨maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite wIn wOut C, trivial⟩,
    fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ =>
      (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
        rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate `#1212` step under the module's model boundary (fixed circuit `#5285`, static
corruption, pull-based word ports, synchronous barrier, ideal `fot Bool` with inline authenticated
channels, `SteadyAdversaryAdmissible` adversaries `#5293`, polynomial call bound at `Cset = {1}` and
uncapped target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]):
`maliciousGMW2WordProtocolOfBitOT wIn wOut C` emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` over bit OT alone for every static corruption
set. -/
theorem maliciousGMW2WordOfBitOT_emulatesOn_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfBitOTSource wIn wOut control) (maliciousGMWAuthTarget 2 wIn wOut Q R)
      (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol :=
  fun _ hA => ⟨_, maliciousGMW2WordOfBitOTWitness_of_syncBarrier C control hA⟩

end Cslib.Crypto.Protocols.UC

end

end
