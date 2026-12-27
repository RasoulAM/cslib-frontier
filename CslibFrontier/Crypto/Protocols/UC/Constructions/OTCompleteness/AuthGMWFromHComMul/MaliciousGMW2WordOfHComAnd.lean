/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfHComAnd
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Two-party malicious GMW over committed AND and string oblivious transfer

Intermediate `#1212` composition step (not a registered textbook endpoint and not unrestricted
`Computational.Realizes`; falls short of a distributed, party-local, circuit-family-uniform UC
realization; unresolved scope tracked under `#1212`, `#5285`, `#5293`, and `#10521`). Composes the
outer two-party malicious GMW hybrid `maliciousGMWAuthHybrid 2 wIn wOut C` (`MaliciousGMW`) with
the two-party authenticated-GMW realization `authGMW2WordProtocolOfHComAnd (gmwCap 2 wIn wOut C)`
(`AuthGMWFromHComMul.AuthGMW2WordOfHComAnd`) to realize
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` directly over the ideal committed-AND functionality
`fHComAndWord` and string oblivious transfer `fMulOTWord` across all four static corruption sets
`C ∈ {∅, {0}, {1}, {0, 1}}`.

The composition uses the black-box exact zero-error identity
`eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq` for the outer hybrid and
`advantage_authGMW2WordProtocolOfHComAnd_dummy_le` /
`eval_exec_authGMW2WordProtocolOfHComAnd_eq` for the inner subprotocol, glued through
`exec_compose_dummy`. It therefore inherits exact zero error
when `(0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset` and distinguishing advantage at most
`authGMW2MulCap (gmwCap 2 wIn wOut C) κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` in general (where
`authGMW2MulCap (gmwCap 2 wIn wOut C) κ = 6 * gmwCapVal 2 wIn wOut C + 1` is constant in `κ`).
Protocol strict PPT is certified via `PPTCertificate.isPPT_comp_of_steady_cost` from
`CslibFrontier/Crypto/Protocols/UC/PPT/SteadyComposition.lean`, and simulator strict PPT composes
via `SteadyAdversaryAdmissible.isPPT_compSim` and
`isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite`.

## Model boundary

Every result is an intermediate step toward #1212 in this library's two-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`, `PPT.lean`, and `RuntimeConcrete.lean`),
with zero computational hardness assumptions. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed:

* **Fixed instance (`#5285`).** `maliciousGMW2WordProtocolOfHComAnd wIn wOut C` fixes
  `(wIn, wOut, C)` outside `Protocol.IsPPT` via `maliciousGMWAuthHybrid 2 wIn wOut C` and constant
  `gmwCap 2 wIn wOut C`, and its strict-PPT protocol and simulator certificates rely on the
  fixed-finite outer certificates `maliciousGMWAuthHybridFixedFiniteCert` and
  `isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite`. Uniform growing-circuit-family SFE remains
  tracked in `#5285`.
* **Synchronous barrier.** Replacing `fAuthGMW` by `authGMW2WordProtocolOfHComAnd` inherits
  `authGMW2HybridWord`'s monolithic `finalizeWire` activation (reading both honest parties'
  uncommunicated `wireCmd` lists, short-circuiting `i ∈ C`, and atomically marking honest `ready`
  logs) and `Finset.Nonempty`-gated `AGMWNetQ.abort`. Theorems that inherit it carry the suffix
  `_of_syncBarrier`.
* **Ideal hybrids.** `fHComAndWord` and `fMulOTWord` remain ideal; realizing them down to bit
  oblivious transfer remains unresolved scope of `#1212`.
* **Adversaries (`#5293`).** `maliciousGMW2WordOfHComAndSource` restricts general adversaries to
  `SteadyAdversaryAdmissible` over `maliciousGMW2WordOfHComAndRealNetPort wIn wOut`, and places no
  condition on environments beyond strict PPT. `dummyAdversary` satisfies eligibility
  unconditionally (`maliciousGMW2WordOfHComAndSource_eligible_dummy`).
* **Uncapped target (`#10521`).** Reuses uncapped `maliciousGMWAuthTarget 2 wIn wOut Q R` at
  `gmwAuthIdealNetPort 2 wIn wOut` without a `Computational.ExecCap` bound.
* **Statistical error, `RuntimeBudget`, and auxiliary input.** The pointwise bounds hold for every
  (possibly unbounded) adversary and environment and every auxiliary input `z : List Bool`. Concrete
  `RuntimeBudget`-indexed emulation bounds `(Z, draw)` only with reply-cap floor `0` and the
  identity budget map; `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers rather than non-uniform advice. Because `gmwCap 2 wIn wOut C` is constant in `κ`, the
  error is unconditionally negligible with no extra complexity premise on `C`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHComAndCompNetPort`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHComAndRealNetPort`: unrouted and routed network
  ports of `maliciousGMW2WordProtocolOfHComAnd`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordProtocolOfHComAnd`: composed two-party malicious GMW
  protocol directly over `fHComAndWord` and `fMulOTWord`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordDummySimOfHComAnd`: composed straight-line dummy
  simulator.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHComAndSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHComAndRuntimeSource`: asymptotic and
  `Computational.RuntimeBudget`-indexed real-world profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHComAndSource_eligible_dummy`: `dummyAdversary` is
  eligible under `maliciousGMW2WordOfHComAndSource`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordProtocolOfHComAnd_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordDummySimOfHComAnd_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMW2WordSimOfHComAnd_of_fixedFinite`:
  fixed-instance uniform strict-PPT protocol and simulator certificates.
* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMW2WordProtocolOfHComAnd_eq`: exact zero-error
  execution equality when both parties are honest or both are corrupted.
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2WordProtocolOfHComAnd_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2WordProtocolOfHComAnd_compSim_le`: pointwise
  distinguishing advantage at most
  `authGMW2MulCap (gmwCap 2 wIn wOut C) κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHComAnd_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHComAnd_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHComAndDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHComAndWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHComAnd_emulatesOn_of_syncBarrier`: concrete and
  asymptotic emulation of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` across all four static
  corruption sets.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization and
  composition in the hybrid model, adapted here to this library's word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Circuits Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and admissibility profiles -/

/-- Unrouted network queries of `maliciousGMW2WordProtocolOfHComAnd`: outer `Unit` trigger
channel beside the routed network queries of `authGMW2WordProtocolOfHComAnd`. -/
abbrev MaliciousGMW2OfHComAndNetQ : Type :=
  Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ

/-- Unrouted network replies of `maliciousGMW2WordProtocolOfHComAnd`. -/
abbrev MaliciousGMW2OfHComAndNetR : Type :=
  Unit ⊕ RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR

/-- Unrouted network port of `maliciousGMW2WordProtocolOfHComAnd`. -/
noncomputable abbrev maliciousGMW2WordOfHComAndCompNetPort :
    WordPort MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) authGMW2OfHComAndRealNetPort

/-- Statically routed real-world network port of `maliciousGMW2WordProtocolOfHComAnd wIn wOut`. -/
noncomputable abbrev maliciousGMW2WordOfHComAndRealNetPort (wIn wOut : ℕ) :
    WordPort (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHComAndNetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHComAndNetR) :=
  WordPort.sum (sfePartyPort 2 wIn wOut) maliciousGMW2WordOfHComAndCompNetPort

/-- Two-party malicious GMW word-state protocol directly over ideal `fHComAndWord` and
`fMulOTWord`: composes `maliciousGMWAuthHybrid 2 wIn wOut C` with
`authGMW2WordProtocolOfHComAnd (gmwCap 2 wIn wOut C)`. -/
@[expose] def maliciousGMW2WordProtocolOfHComAnd (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Protocol 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR :=
  compose (maliciousGMWAuthHybrid 2 wIn wOut C)
    (authGMW2WordProtocolOfHComAnd (gmwCap 2 wIn wOut C))

/-- Straight-line dummy-adversary simulator for `maliciousGMW2WordProtocolOfHComAnd wIn wOut C`
against `fsfe (MPC.circuitFunctionality 2 wIn wOut C)`. -/
@[expose] def maliciousGMW2WordDummySimOfHComAnd (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Adversary 2
      (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHComAndNetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHComAndNetR)
      (GMWAuthIdealQ 2 wIn) (GMWAuthIdealR 2 wOut) :=
  compSim (maliciousGMWAuthSim 2 wIn wOut C)
    (hybridSim (authGMW2WordSimOfHComAnd (gmwCap 2 wIn wOut C)))

/-- Real-world computational profile for `maliciousGMW2WordProtocolOfHComAnd wIn wOut C` over
control port `control`: adversaries satisfy `SteadyAdversaryAdmissible` (#5293), and environments
are unrestricted beyond strict PPT. -/
@[expose] noncomputable def maliciousGMW2WordOfHComAndSource (wIn wOut : ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R where
  network := maliciousGMW2WordOfHComAndRealNetPort wIn wOut
  adversary := SteadyAdversaryAdmissible (maliciousGMW2WordOfHComAndRealNetPort wIn wOut) control
  tester _ _ _ := True

/-- `maliciousGMW2WordOfHComAndSource wIn wOut control` indexed by `Computational.RuntimeBudget`,
with reply-cap floor `0`. -/
@[expose] noncomputable def maliciousGMW2WordOfHComAndRuntimeSource (wIn wOut : ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
    (maliciousGMW2WordOfHComAndSource wIn wOut control) (fun _ => 0)

/-- `dummyAdversary` is eligible for `maliciousGMW2WordOfHComAndSource` at the routed real-network
port. -/
theorem maliciousGMW2WordOfHComAndSource_eligible_dummy (wIn wOut : ℕ) :
    (maliciousGMW2WordOfHComAndSource wIn wOut
      (maliciousGMW2WordOfHComAndRealNetPort wIn wOut)).Eligible
      (maliciousGMW2WordOfHComAndRealNetPort wIn wOut) (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (maliciousGMW2WordOfHComAndRealNetPort wIn wOut),
    steadyAdversaryAdmissible_dummy 2 (maliciousGMW2WordOfHComAndRealNetPort wIn wOut)⟩

/-! ### Strict-PPT certificates -/

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(wIn, wOut, |C|)` strict PPT across growing circuit families because `(wIn, wOut, C)`
and constant `gmwCap 2 wIn wOut C` are fixed outside `Protocol.IsPPT`, the outer hybrid step uses
`maliciousGMWAuthHybridFixedFiniteCert` via `IsOraclePPTOn.finite_cases`, and the subprotocol
retains `authGMW2HybridWord`'s synchronous-barrier stand-ins; not ITM UC [Canetti2020]):
`maliciousGMW2WordProtocolOfHComAnd wIn wOut C` satisfies `Protocol.IsPPT` over party port
`sfePartyPort 2 wIn wOut` and unrouted network port `maliciousGMW2WordOfHComAndCompNetPort`. -/
theorem maliciousGMW2WordProtocolOfHComAnd_isPPT_of_fixedFinite (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    (maliciousGMW2WordProtocolOfHComAnd wIn wOut C).IsPPT
      (sfePartyPort 2 wIn wOut) maliciousGMW2WordOfHComAndCompNetPort :=
  maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite 2 wIn wOut C
    (authGMW2WordProtocolOfHComAnd_isPPT (.const (gmwCapVal 2 wIn wOut C)))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(wIn, wOut, |C|)` strict PPT across growing circuit families because `(wIn, wOut, C)`
and constant `gmwCap 2 wIn wOut C` are fixed outside `Adversary.IsPPT`, the outer simulator uses
`isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite` via `IsOraclePPTOn.finite_cases`, and the inner
simulator targets `authGMW2HybridWord`'s synchronous-barrier interface; not ITM UC [Canetti2020]):
`maliciousGMW2WordDummySimOfHComAnd wIn wOut C` satisfies `Adversary.IsPPT` over
`(gmwAuthIdealNetPort 2 wIn wOut, maliciousGMW2WordOfHComAndRealNetPort wIn wOut)`. -/
theorem maliciousGMW2WordDummySimOfHComAnd_isPPT_of_fixedFinite (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    (maliciousGMW2WordDummySimOfHComAnd wIn wOut C).IsPPT
      (gmwAuthIdealNetPort 2 wIn wOut) (maliciousGMW2WordOfHComAndRealNetPort wIn wOut) :=
  isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite 2 wIn wOut C
    (maliciousGMW2WordOfHComAndRealNetPort wIn wOut)
    (Adversary.IsPPT.hybridSim (sfePartyPort 2 wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMW2WordSimOfHComAnd_isPPT (cap := gmwCap 2 wIn wOut C)
        (.const (gmwCapVal 2 wIn wOut C))))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` / `#5293`: every
`SteadyAdversaryAdmissible` adversary `A` attacking `maliciousGMW2WordOfHComAndRealNetPort wIn wOut`
compiles via `maliciousGMW2WordDummySimOfHComAnd wIn wOut C` to a uniform strict-PPT simulator
against `gmwAuthIdealNetPort 2 wIn wOut`. -/
theorem isPPT_compSim_maliciousGMW2WordSimOfHComAnd_of_fixedFinite (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R}
    (hA : SteadyAdversaryAdmissible (maliciousGMW2WordOfHComAndRealNetPort wIn wOut) control A) :
    (compSim (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) A).IsPPT
      (gmwAuthIdealNetPort 2 wIn wOut) control :=
  hA.isPPT_compSim (maliciousGMW2WordDummySimOfHComAnd_isPPT_of_fixedFinite wIn wOut C)

/-! ### Pointwise statistical simulation bounds -/

/-- Exact execution equality with `maliciousGMW2WordDummySimOfHComAnd wIn wOut C` against
`dummyAdversary` when both parties are honest or both are corrupted, for every environment and
auxiliary input. -/
theorem eval_exec_maliciousGMW2WordProtocolOfHComAnd_eq (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Cset : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset)
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHComAndNetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHComAndNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMW2WordProtocolOfHComAnd wIn wOut C)
        (dummyAdversary 2 _ _) Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) Cset Z κ z).eval := by
  rw [maliciousGMW2WordProtocolOfHComAnd, exec_compose_dummy,
    maliciousGMW2WordDummySimOfHComAnd, eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq]
  exact eval_exec_authGMW2WordProtocolOfHComAnd_eq (gmwCap 2 wIn wOut C) hC
    (absorbHybrid Cset (maliciousGMWAuthHybrid 2 wIn wOut C) Z) κ z

/-- Pointwise distinguishing advantage at most
`authGMW2MulCap (gmwCap 2 wIn wOut C) κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` between
`maliciousGMW2WordProtocolOfHComAnd wIn wOut C` with `dummyAdversary` and
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with `maliciousGMW2WordDummySimOfHComAnd wIn wOut C`,
across every static corruption set, environment, and auxiliary input. -/
theorem advantage_maliciousGMW2WordProtocolOfHComAnd_dummy_le (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHComAndNetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHComAndNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2WordProtocolOfHComAnd wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) Cset Z κ z ≤
      (authGMW2MulCap (gmwCap 2 wIn wOut C) κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage, maliciousGMW2WordProtocolOfHComAnd, exec_compose_dummy,
    maliciousGMW2WordDummySimOfHComAnd, eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq]
  exact advantage_authGMW2WordProtocolOfHComAnd_dummy_le (gmwCap 2 wIn wOut C) Cset
    (absorbHybrid Cset (maliciousGMWAuthHybrid 2 wIn wOut C) Z) κ z

/-- Pointwise distinguishing advantage at most
`authGMW2MulCap (gmwCap 2 wIn wOut C) κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` for an arbitrary, possibly
unbounded, adversary `A` and `compSim (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) A`. -/
theorem advantage_maliciousGMW2WordProtocolOfHComAnd_compSim_le (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2WordProtocolOfHComAnd wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) A) Cset Z κ z ≤
      (authGMW2MulCap (gmwCap 2 wIn wOut C) κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage, exec_eq_exec_dummy, exec_compSim]
  exact advantage_maliciousGMW2WordProtocolOfHComAnd_dummy_le wIn wOut C Cset
    (absorbAdversary Cset A Z) κ z

/-! ### Concrete and asymptotic emulation -/

/-- Intermediate `#1212` step under the module's model boundary (fixed `(wIn, wOut, C)` `#5285`,
synchronous barrier, ideal `fHComAndWord` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries
`#5293`, uncapped target `#10521`; not ITM UC [Canetti2020]): `Computational.RuntimeBudget`-indexed
witness pairing any eligible adversary `A` with
`compSim (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) A`, with the identity budget map and error
`authGMW2MulCap (gmwCap 2 wIn wOut C) κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`. -/
theorem maliciousGMW2WordOfHComAnd_concreteWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R}
    (hA : (maliciousGMW2WordOfHComAndSource wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness
      (maliciousGMW2WordOfHComAndRuntimeSource wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
        (maliciousGMWAuthTarget 2 wIn wOut Q R) (fun _ => 0))
      (maliciousGMW2WordProtocolOfHComAnd wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) A) (fun _ b => b)
      (fun κ _ => (authGMW2MulCap (gmwCap 2 wIn wOut C) κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1)) where
  eligible := ⟨isPPT_compSim_maliciousGMW2WordSimOfHComAnd_of_fixedFinite wIn wOut C hA.2, trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_maliciousGMW2WordProtocolOfHComAnd_compSim_le wIn wOut C A Cset Z κ z

/-- Intermediate `#1212` step under the module's model boundary (fixed `(wIn, wOut, C)` `#5285`,
synchronous barrier, ideal `fHComAndWord` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries
`#5293`, uncapped target `#10521`; not ITM UC [Canetti2020]):
`maliciousGMW2WordProtocolOfHComAnd wIn wOut C` concretely emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` at every `Computational.RuntimeBudget`, with error
`authGMW2MulCap (gmwCap 2 wIn wOut C) κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`. -/
theorem maliciousGMW2WordOfHComAnd_concreteEmulates_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMW2WordOfHComAndRuntimeSource wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
        (maliciousGMWAuthTarget 2 wIn wOut Q R) (fun _ => 0))
      (maliciousGMW2WordProtocolOfHComAnd wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (fun _ b => b)
      (fun κ _ => (authGMW2MulCap (gmwCap 2 wIn wOut C) κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA => ⟨_, maliciousGMW2WordOfHComAnd_concreteWitness_of_syncBarrier C control hA⟩

/-- Intermediate `#1212` step under the module's model boundary (fixed `(wIn, wOut, C)` `#5285`,
synchronous barrier, ideal `fHComAndWord` and `fMulOTWord`, uncapped target `#10521`; not ITM UC
[Canetti2020]): against `dummyAdversary`, `maliciousGMW2WordDummySimOfHComAnd wIn wOut C` itself is
an asymptotic strict-PPT witness for every static corruption set. -/
theorem maliciousGMW2WordOfHComAndDummyWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Computational.Witness (sfePartyPort 2 wIn wOut)
      (maliciousGMW2WordOfHComAndRealNetPort wIn wOut)
      (maliciousGMW2WordOfHComAndSource wIn wOut
        (maliciousGMW2WordOfHComAndRealNetPort wIn wOut))
      (maliciousGMWAuthTarget 2 wIn wOut
        (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHComAndNetQ)
        (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHComAndNetR))
      (maliciousGMW2WordProtocolOfHComAnd wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) where
  eligible := ⟨maliciousGMW2WordDummySimOfHComAnd_isPPT_of_fixedFinite wIn wOut C, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close Cset Z _ draw _ :=
    negligible_of_le
      (negligible_hComMulWord_error (authGMW2MulCap_polynomiallyBounded (.const _)))
      fun κ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        advantage_maliciousGMW2WordProtocolOfHComAnd_dummy_le wIn wOut C Cset Z κ z

/-- Intermediate `#1212` step under the module's model boundary (fixed `(wIn, wOut, C)` `#5285`,
synchronous barrier, ideal `fHComAndWord` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries
`#5293`, uncapped target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC
[Canetti2020]): for every eligible adversary `A`, the composed simulator is a
`Computational.Witness` for `maliciousGMW2WordProtocolOfHComAnd wIn wOut C` against
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)`. -/
theorem maliciousGMW2WordOfHComAndWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R}
    (hA : (maliciousGMW2WordOfHComAndSource wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfHComAndSource wIn wOut control)
      (maliciousGMWAuthTarget 2 wIn wOut Q R)
      (maliciousGMW2WordProtocolOfHComAnd wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMW2WordDummySimOfHComAnd wIn wOut C) A) :=
  (maliciousGMW2WordOfHComAnd_concreteWitness_of_syncBarrier C control hA).toWitness_runtime
    (.const 0)
    fun _ _ => negligible_hComMulWord_error (authGMW2MulCap_polynomiallyBounded (.const _))

/-- Intermediate `#1212` step under the module's model boundary (fixed `(wIn, wOut, C)` `#5285`,
synchronous barrier, ideal `fHComAndWord` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries
`#5293`, uncapped target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC
[Canetti2020]): `maliciousGMW2WordProtocolOfHComAnd wIn wOut C` emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` directly over `(fHComAndWord, fMulOTWord)` across
all four static corruption sets `C ∈ {∅, {0}, {1}, {0, 1}}`. -/
theorem maliciousGMW2WordOfHComAnd_emulatesOn_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfHComAndSource wIn wOut control)
      (maliciousGMWAuthTarget 2 wIn wOut Q R)
      (maliciousGMW2WordProtocolOfHComAnd wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol :=
  (maliciousGMW2WordOfHComAnd_concreteEmulates_of_syncBarrier C control).toEmulatesOn_runtime
    (.const 0)
    fun _ _ => negligible_hComMulWord_error (authGMW2MulCap_polynomiallyBounded (.const _))

end Cslib.Crypto.Protocols.UC
