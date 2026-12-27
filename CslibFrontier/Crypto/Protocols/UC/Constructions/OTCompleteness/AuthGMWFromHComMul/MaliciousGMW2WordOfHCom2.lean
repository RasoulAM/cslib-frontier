/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Two-party malicious GMW over homomorphic commitments and string oblivious transfer

Intermediate `#1212` composition step (not a registered textbook endpoint and not unrestricted
`Computational.Realizes`; falls short of a distributed, party-local, circuit-family-uniform UC
realization; unresolved scope tracked under `#1212`, `#5285`, `#5293`, `#10521`, and `#11047`).
Composes the outer two-party malicious GMW hybrid `maliciousGMWAuthHybrid 2 wIn wOut C`
(`MaliciousGMW`) with the two-party authenticated-GMW realization
`authGMW2WordProtocolOfHCom2 (gmwCap 2 wIn wOut C)` (`AuthGMWFromHComMul.AuthGMW2WordOfHCom2`) to
emulate `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` directly over the ideal homomorphic
commitment functionality `fHCom2Word` and the ideal string oblivious transfer functionality
`fMulOTWord` across all four static corruption sets `Cset ∈ {∅, {0}, {1}, {0, 1}}` (eliminating
`fAuthGMWWord`, `fHComAndWord`, and `fHComMulWord`).

The composition reuses:
* the fixed-instance protocol composition theorem
  `maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite` with `authGMW2WordProtocolOfHCom2_isPPT`,
* the outer simulator composition theorem `isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite` with
  `authGMW2WordSimOfHCom2_isPPT` lifted through `Adversary.IsPPT.hybridSim` (and outer composition
  with every `SteadyAdversaryAdmissible` adversary via `SteadyAdversaryAdmissible.isPPT_compSim`),
* the black-box exact zero-error identity `exec_maliciousGMWAuth_eq` for the outer hybrid,
  `eval_exec_fAuthGMWWord_eq` for the word-state authenticated-GMW interface, and
  `advantage_authGMW2WordProtocolOfHCom2_dummy_le` /
  `advantage_authGMW2WordProtocolOfHCom2_dummy_le_of_iff` for the inner subprotocol, glued through
  `exec_compose_dummy`, `eval_exec_compose_hybridSim`, `advantage_compSim`, and `exec_compSim`, and
* `negligible_hComMulOfHCom2Err` and `authGMW2MulCap_polynomiallyBounded` for negligibility of
  `hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C))`.

## Statistical error and simulator composition

Because the outer `maliciousGMWAuthProtocol` to `fsfe` step is exact (`exec_maliciousGMWAuth_eq`),
composing with `authGMW2WordProtocolOfHCom2` inherits the exact statistical error of the latter at
capacity `gmwCap 2 wIn wOut C`:
* `advantage_maliciousGMW2WordOfHCom2_dummy_le` and
  `advantage_maliciousGMW2WordOfHCom2_compSim_le` bound the distinguishing advantage by
  `hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ` across all four static corruption
  sets `∅`, `{0}`, `{1}`, and `{0, 1}`, for every (possibly unbounded) adversary and environment
  and every auxiliary input `z : List Bool`.
* When both parties share corruption status (`(0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset`),
  `advantage_maliciousGMW2WordOfHCom2_dummy_le_of_iff` drops the committed-multiplication term,
  tightening the bound to
  `mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ * 2⁻¹ ^ κ`.
* Because `gmwCap 2 wIn wOut C` is constant in `κ`, `negligible_maliciousGMW2WordOfHCom2Err` holds
  unconditionally without an extra complexity premise on `C`.

## Model boundary

Every result is an intermediate step toward #1212 in this library's two-party, fixed-circuit,
single-session, static-corruption, pull-based, uniform strict-PPT word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, and
`CslibFrontier/Crypto/Protocols/UC/RuntimeConcrete.lean`), with zero computational hardness
assumptions. No equivalence with interactive Turing machine UC [Canetti2020] is claimed:

* **Fixed instance (`#5285`).** `maliciousGMW2WordProtocolOfHCom2 wIn wOut C` fixes
  `(wIn, wOut, C)` outside `Protocol.IsPPT` via `maliciousGMWAuthHybrid 2 wIn wOut C` and constant
  `gmwCap 2 wIn wOut C`, and its strict-PPT protocol and simulator certificates rely on the
  fixed-finite outer certificates `maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite` and
  `isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite` (which use `IsOraclePPTOn.finite_cases` and
  `ComputableInPolyTime.of_finite`). Uniform growing-circuit-family SFE remains tracked in `#5285`;
  the ideal endpoint is certified separately by
  `fsfe_circuitFunctionality_isPPT_of_fixedFinite`.
* **Synchronous barrier (`_of_syncBarrier`).** Replacing `fAuthGMW` by `authGMW2WordProtocolOfHCom2`
  inherits `authGMW2HybridWord`'s monolithic `AGMWNetQ.finalizeWire` activation (reading both
  honest parties' uncommunicated `wireCmd` lists, short-circuiting `i ∈ Cset`, and atomically
  marking honest `ready` logs) and `Finset.Nonempty`-gated `AGMWNetQ.abort`. Theorems that inherit
  this synchronous stand-in carry the suffix `_of_syncBarrier`.
* **Ideal hybrids (`#1212`).** `fHCom2Word` (at extended capacity
  `extCap (mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)))`) and `fMulOTWord` (at string width
  `mulOTLen`, the word-state counterpart of `(fotFixedLen mulOTLen).multiSession MulOTSID`) remain
  ideal. Inside `hComMulWordProtocolOfHCom2`, `comAndHybridWord` keeps the authenticated
  proof-announcement check of `ComAndNetQ.sendChallenge`, and the challenge deliveries of both the
  committed-AND and committed-multiplication layers accept adversary-supplied bit lists. Realizing
  `fHCom2Word` and `fMulOTWord` down to bit oblivious transfer remains unresolved scope of `#1212`.
* **Adversaries (`#5293`).** `maliciousGMW2WordOfHCom2Source` restricts general adversaries to
  `SteadyAdversaryAdmissible` over `maliciousGMW2WordOfHCom2RealNetPort wIn wOut`, and places no
  condition on environments beyond strict PPT. `dummyAdversary` satisfies eligibility
  unconditionally (`maliciousGMW2WordOfHCom2Source_eligible_dummy`) and is also simulated directly
  by `maliciousGMW2WordDummySimOfHCom2` without a `SteadyAdversaryAdmissible` premise in
  `maliciousGMW2WordOfHCom2DummyConcreteWitness_of_syncBarrier` and
  `maliciousGMW2WordOfHCom2DummyWitness_of_syncBarrier`.
* **Uncapped target (`#10521`).** Reuses uncapped `maliciousGMWAuthTarget 2 wIn wOut Q R` at
  `gmwAuthIdealNetPort 2 wIn wOut` without a `Computational.ExecCap` bound; strict PPT of the
  composed closed execution is not stated here.
* **Reply truncation (`#11047`), `RuntimeBudget`, and auxiliary input.** Concrete
  `Computational.RuntimeBudget`-indexed emulation bounds `(Z, draw)` only with reply-cap floor `0`
  and the identity budget map; the adversary and simulator enter through separate uniform
  strict-PPT certificates. `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers rather than non-uniform advice, while the pointwise bounds hold for every `z : List Bool`
  and every (possibly unbounded) adversary and environment.
* **Noncomputable ports:** `maliciousGMW2WordOfHCom2CompNetPort`,
  `maliciousGMW2WordOfHCom2RealNetPort`, and the source profiles are `noncomputable` because
  `hComMulOfHCom2RealNetPort` uses `WordPort.hetMultiNet` (`encFinite` / `Decoder.finite` on
  `Fin 2`), while `maliciousGMW2WordProtocolOfHCom2` and `maliciousGMW2WordDummySimOfHCom2` are
  computable definitions certified efficient by `Protocol.IsPPT` and `Adversary.IsPPT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MaliciousGMW2OfHCom2NetQ`,
  `Cslib.Crypto.Protocols.UC.MaliciousGMW2OfHCom2NetR`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2CompNetPort`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2RealNetPort`: unrouted and statically routed
  network queries, replies, and ports of `maliciousGMW2WordProtocolOfHCom2`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordProtocolOfHCom2`: composed two-party malicious GMW
  protocol directly over `fHCom2Word` and `fMulOTWord`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordDummySimOfHCom2`: composed straight-line dummy
  simulator against `fsfe (MPC.circuitFunctionality 2 wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2Source`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2RuntimeSource`: asymptotic and
  `Computational.RuntimeBudget`-indexed real-world profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2Source_eligible_dummy`: `dummyAdversary` is
  eligible under `maliciousGMW2WordOfHCom2Source`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordProtocolOfHCom2_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordDummySimOfHCom2_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMW2WordSimOfHCom2_of_fixedFinite`:
  fixed-instance uniform strict-PPT protocol and simulator certificates.
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2WordOfHCom2_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2WordOfHCom2_dummy_le_of_iff`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2WordOfHCom2_compSim_le`,
  `Cslib.Crypto.Protocols.UC.negligible_maliciousGMW2WordOfHCom2Err`: pointwise distinguishing
  advantage bounds (including the tighter `mulExtCap` bound when both parties share corruption
  status) and negligibility of the error bound.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2DummyConcreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2DummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2Witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfHCom2_emulatesOn_of_syncBarrier`: concrete and
  asymptotic emulation of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` across all four static
  corruption sets.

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
open scoped NNReal

/-! ### Ports, protocol, simulator, and admissibility profiles -/

/-- Unrouted network queries of `maliciousGMW2WordProtocolOfHCom2`: outer `Unit` trigger channel
beside the routed network queries of `authGMW2WordProtocolOfHCom2`. -/
abbrev MaliciousGMW2OfHCom2NetQ : Type :=
  Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHCom2NetQ

/-- Unrouted network replies of `maliciousGMW2WordProtocolOfHCom2`. -/
abbrev MaliciousGMW2OfHCom2NetR : Type :=
  Unit ⊕ RoutedNetR AuthGMWOutput AuthGMW2OfHCom2NetR

/-- Unrouted network port of `maliciousGMW2WordProtocolOfHCom2`. -/
noncomputable abbrev maliciousGMW2WordOfHCom2CompNetPort :
    WordPort MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) authGMW2OfHCom2RealNetPort

/-- Statically routed real-world network port of `maliciousGMW2WordProtocolOfHCom2 wIn wOut`. -/
noncomputable abbrev maliciousGMW2WordOfHCom2RealNetPort (wIn wOut : ℕ) :
    WordPort (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHCom2NetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHCom2NetR) :=
  WordPort.sum (sfePartyPort 2 wIn wOut) maliciousGMW2WordOfHCom2CompNetPort

/-- Two-party malicious GMW word-state protocol directly over ideal `fHCom2Word` and `fMulOTWord`:
composes `maliciousGMWAuthHybrid 2 wIn wOut C` with
`authGMW2WordProtocolOfHCom2 (gmwCap 2 wIn wOut C)`. -/
@[expose] def maliciousGMW2WordProtocolOfHCom2 (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Protocol 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR :=
  compose (maliciousGMWAuthHybrid 2 wIn wOut C)
    (authGMW2WordProtocolOfHCom2 (gmwCap 2 wIn wOut C))

/-- Straight-line dummy-adversary simulator for `maliciousGMW2WordProtocolOfHCom2 wIn wOut C`
against `fsfe (MPC.circuitFunctionality 2 wIn wOut C)`. -/
@[expose] def maliciousGMW2WordDummySimOfHCom2 (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Adversary 2
      (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHCom2NetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHCom2NetR)
      (GMWAuthIdealQ 2 wIn) (GMWAuthIdealR 2 wOut) :=
  compSim (maliciousGMWAuthSim 2 wIn wOut C)
    (hybridSim (authGMW2WordSimOfHCom2 (gmwCap 2 wIn wOut C)))

/-- Real-world computational profile for `maliciousGMW2WordProtocolOfHCom2 wIn wOut C` over control
port `control`: adversaries satisfy `SteadyAdversaryAdmissible` (`#5293`), and environments are
unrestricted beyond strict PPT. -/
@[expose] noncomputable def maliciousGMW2WordOfHCom2Source (wIn wOut : ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R where
  network := maliciousGMW2WordOfHCom2RealNetPort wIn wOut
  adversary := SteadyAdversaryAdmissible (maliciousGMW2WordOfHCom2RealNetPort wIn wOut) control
  tester _ _ _ := True

/-- `maliciousGMW2WordOfHCom2Source wIn wOut control` indexed by `Computational.RuntimeBudget`, with
reply-cap floor `0` (`#11047`). -/
@[expose] noncomputable def maliciousGMW2WordOfHCom2RuntimeSource (wIn wOut : ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
    (maliciousGMW2WordOfHCom2Source wIn wOut control) (fun _ => 0)

/-- `dummyAdversary` is eligible for `maliciousGMW2WordOfHCom2Source` at the routed real-network
port. -/
theorem maliciousGMW2WordOfHCom2Source_eligible_dummy (wIn wOut : ℕ) :
    (maliciousGMW2WordOfHCom2Source wIn wOut
      (maliciousGMW2WordOfHCom2RealNetPort wIn wOut)).Eligible
      (maliciousGMW2WordOfHCom2RealNetPort wIn wOut) (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (maliciousGMW2WordOfHCom2RealNetPort wIn wOut),
    steadyAdversaryAdmissible_dummy 2 (maliciousGMW2WordOfHCom2RealNetPort wIn wOut)⟩

/-! ### Fixed-instance strict-PPT certificates -/

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(wIn, wOut, |C|)` strict PPT across growing circuit families because `(wIn, wOut, C)`
and constant `gmwCap 2 wIn wOut C` are fixed outside `Protocol.IsPPT`, the outer hybrid step uses
`maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite` via `IsOraclePPTOn.finite_cases`, and the
subprotocol retains `authGMW2HybridWord`'s synchronous-barrier stand-ins; not ITM UC [Canetti2020]):
`maliciousGMW2WordProtocolOfHCom2 wIn wOut C` satisfies `Protocol.IsPPT` over party port
`sfePartyPort 2 wIn wOut` and unrouted network port `maliciousGMW2WordOfHCom2CompNetPort`. -/
theorem maliciousGMW2WordProtocolOfHCom2_isPPT_of_fixedFinite (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    (maliciousGMW2WordProtocolOfHCom2 wIn wOut C).IsPPT
      (sfePartyPort 2 wIn wOut) maliciousGMW2WordOfHCom2CompNetPort :=
  maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite 2 wIn wOut C
    (authGMW2WordProtocolOfHCom2_isPPT (.const (gmwCapVal 2 wIn wOut C)))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(wIn, wOut, |C|)` strict PPT across growing circuit families because `(wIn, wOut, C)`
and constant `gmwCap 2 wIn wOut C` are fixed outside `Adversary.IsPPT`, the outer simulator uses
`isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite` via `IsOraclePPTOn.finite_cases`, and the inner
simulator targets `authGMW2HybridWord`'s synchronous-barrier interface; not ITM UC [Canetti2020]):
`maliciousGMW2WordDummySimOfHCom2 wIn wOut C` satisfies `Adversary.IsPPT` over
`(gmwAuthIdealNetPort 2 wIn wOut, maliciousGMW2WordOfHCom2RealNetPort wIn wOut)`. -/
theorem maliciousGMW2WordDummySimOfHCom2_isPPT_of_fixedFinite (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    (maliciousGMW2WordDummySimOfHCom2 wIn wOut C).IsPPT
      (gmwAuthIdealNetPort 2 wIn wOut) (maliciousGMW2WordOfHCom2RealNetPort wIn wOut) :=
  isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite 2 wIn wOut C
    (maliciousGMW2WordOfHCom2RealNetPort wIn wOut)
    (Adversary.IsPPT.hybridSim (sfePartyPort 2 wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMW2WordSimOfHCom2_isPPT (cap := gmwCap 2 wIn wOut C)
        (.const (gmwCapVal 2 wIn wOut C))))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` / `#5293` (falls
short of uniform `poly(wIn, wOut, |C|)` strict PPT across growing circuit families and unrestricted
strict-PPT adversaries: `(wIn, wOut, C)` are fixed outside `Adversary.IsPPT`, the outer simulator
uses `IsOraclePPTOn.finite_cases`, `A` is gated by `SteadyAdversaryAdmissible`, and the inner
simulator targets `authGMW2HybridWord`'s synchronous-barrier interface; not ITM UC [Canetti2020]):
every `SteadyAdversaryAdmissible` adversary `A` attacking
`maliciousGMW2WordOfHCom2RealNetPort wIn wOut` compiles via
`maliciousGMW2WordDummySimOfHCom2 wIn wOut C` to a uniform strict-PPT simulator against
`gmwAuthIdealNetPort 2 wIn wOut`. -/
theorem isPPT_compSim_maliciousGMW2WordSimOfHCom2_of_fixedFinite (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R}
    (hA : SteadyAdversaryAdmissible (maliciousGMW2WordOfHCom2RealNetPort wIn wOut) control A) :
    (compSim (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) A).IsPPT
      (gmwAuthIdealNetPort 2 wIn wOut) control :=
  hA.isPPT_compSim (maliciousGMW2WordDummySimOfHCom2_isPPT_of_fixedFinite wIn wOut C)

/-! ### Pointwise statistical simulation bounds and negligibility -/

private theorem eval_exec_maliciousGMW2WordDummySimOfHCom2_eq (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHCom2NetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHCom2NetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) Cset Z κ z).eval =
      (exec (fAuthGMWWord 2 (gmwCap 2 wIn wOut C)).toProtocol
        (authGMW2WordSimOfHCom2 (gmwCap 2 wIn wOut C)) Cset
        (absorbHybrid Cset (maliciousGMWAuthHybrid 2 wIn wOut C) Z) κ z).eval := by
  rw [maliciousGMW2WordDummySimOfHCom2, exec_compSim, ← exec_maliciousGMWAuth_eq,
    ← exec_eq_exec_dummy (maliciousGMWAuthProtocol 2 wIn wOut C)
      (hybridSim (authGMW2WordSimOfHCom2 (gmwCap 2 wIn wOut C))),
    maliciousGMWAuthProtocol, eval_exec_compose_hybridSim, ← eval_exec_fAuthGMWWord_eq]

/-- Intermediate `#1212` step (for the synchronous-barrier protocol described in the module
docstring; not ITM UC [Canetti2020]): pointwise distinguishing advantage at most
`hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ` between
`maliciousGMW2WordProtocolOfHCom2 wIn wOut C` with `dummyAdversary` and
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with `maliciousGMW2WordDummySimOfHCom2 wIn wOut C`,
across every static corruption set, environment, and auxiliary input. -/
theorem advantage_maliciousGMW2WordOfHCom2_dummy_le (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHCom2NetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHCom2NetR))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2WordProtocolOfHCom2 wIn wOut C)
        (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) Cset Z κ z ≤
      hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ := by
  rw [advantage, maliciousGMW2WordProtocolOfHCom2, exec_compose_dummy,
    eval_exec_maliciousGMW2WordDummySimOfHCom2_eq]
  exact advantage_authGMW2WordProtocolOfHCom2_dummy_le (gmwCap 2 wIn wOut C) Cset
    (absorbHybrid Cset (maliciousGMWAuthHybrid 2 wIn wOut C) Z) κ z

/-- Intermediate `#1212` step (for the synchronous-barrier protocol described in the module
docstring; not ITM UC [Canetti2020]): when both parties share corruption status
(`(0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset`), the committed-multiplication term vanishes and only the
committed-AND bound `mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ * 2⁻¹ ^ κ` remains
against `dummyAdversary`, for every environment and auxiliary input. -/
theorem advantage_maliciousGMW2WordOfHCom2_dummy_le_of_iff (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Cset : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset)
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHCom2NetQ)
      (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHCom2NetR))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2WordProtocolOfHCom2 wIn wOut C)
        (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) Cset Z κ z ≤
      (mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage, maliciousGMW2WordProtocolOfHCom2, exec_compose_dummy,
    eval_exec_maliciousGMW2WordDummySimOfHCom2_eq]
  exact advantage_authGMW2WordProtocolOfHCom2_dummy_le_of_iff (gmwCap 2 wIn wOut C) hC
    (absorbHybrid Cset (maliciousGMWAuthHybrid 2 wIn wOut C) Z) κ z

/-- Intermediate `#1212` step (for the synchronous-barrier protocol described in the module
docstring; not ITM UC [Canetti2020]): pointwise distinguishing advantage at most
`hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ` for an arbitrary, possibly unbounded,
adversary `A` and `compSim (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) A`. -/
theorem advantage_maliciousGMW2WordOfHCom2_compSim_le (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2WordProtocolOfHCom2 wIn wOut C)
        (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
        (compSim (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) A) Cset Z κ z ≤
      hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ := by
  rw [advantage_compSim]
  exact advantage_maliciousGMW2WordOfHCom2_dummy_le wIn wOut C Cset _ κ z

/-- The statistical error `hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C))` is
negligible in `κ` for every fixed `(wIn, wOut, C)`. -/
theorem negligible_maliciousGMW2WordOfHCom2Err (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Negligible (hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C))) :=
  negligible_hComMulOfHCom2Err (authGMW2MulCap_polynomiallyBounded (.const _))

/-! ### Concrete `RuntimeBudget`-indexed and asymptotic emulation -/

/-- Intermediate `#1212` step under the module's model boundary (fixed `(wIn, wOut, C)` `#5285`,
synchronous barrier, ideal `fHCom2Word` and `fMulOTWord`, uncapped target `#10521`, reply-cap
floor `0` `#11047`; not ITM UC [Canetti2020]): `Computational.RuntimeBudget`-indexed witness pairing
`dummyAdversary` directly with `maliciousGMW2WordDummySimOfHCom2 wIn wOut C` against
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)`, with identity budget map and statistical error
`hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ`. -/
theorem maliciousGMW2WordOfHCom2DummyConcreteWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Computational.ConcreteWitness
      (maliciousGMW2WordOfHCom2RuntimeSource wIn wOut
        (maliciousGMW2WordOfHCom2RealNetPort wIn wOut))
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut)
        (maliciousGMW2WordOfHCom2RealNetPort wIn wOut)
        (maliciousGMWAuthTarget 2 wIn wOut
          (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHCom2NetQ)
          (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHCom2NetR))
        (fun _ => 0))
      (maliciousGMW2WordProtocolOfHCom2 wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfHCom2 wIn wOut C)
      (fun _ b => b) (fun κ _ => hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ) where
  eligible := ⟨maliciousGMW2WordDummySimOfHCom2_isPPT_of_fixedFinite wIn wOut C, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_maliciousGMW2WordOfHCom2_dummy_le wIn wOut C Cset Z κ z

/-- Intermediate `#1212` step under the module's model boundary (fixed `(wIn, wOut, C)` `#5285`,
synchronous barrier, ideal `fHCom2Word` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries
`#5293`, uncapped target `#10521`, reply-cap floor `0` `#11047`; not ITM UC [Canetti2020]):
`Computational.RuntimeBudget`-indexed witness pairing any eligible adversary `A` with
`compSim (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) A`, with the identity budget map and error
`hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ`. -/
theorem maliciousGMW2WordOfHCom2_concreteWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R}
    (hA : (maliciousGMW2WordOfHCom2Source wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness
      (maliciousGMW2WordOfHCom2RuntimeSource wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
        (maliciousGMWAuthTarget 2 wIn wOut Q R) (fun _ => 0))
      (maliciousGMW2WordProtocolOfHCom2 wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) A) (fun _ b => b)
      (fun κ _ => hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ) where
  eligible := ⟨isPPT_compSim_maliciousGMW2WordSimOfHCom2_of_fixedFinite wIn wOut C hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_maliciousGMW2WordOfHCom2_compSim_le wIn wOut C A Cset Z κ z

/-- Intermediate `#1212` step under the module's model boundary (fixed `(wIn, wOut, C)` `#5285`,
synchronous barrier, ideal `fHCom2Word` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries
`#5293`, uncapped target `#10521`, reply-cap floor `0` `#11047`; not ITM UC [Canetti2020]):
`maliciousGMW2WordProtocolOfHCom2 wIn wOut C` concretely emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` at every `Computational.RuntimeBudget`, with error
`hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ`. -/
theorem maliciousGMW2WordOfHCom2_concreteEmulates_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMW2WordOfHCom2RuntimeSource wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
        (maliciousGMWAuthTarget 2 wIn wOut Q R) (fun _ => 0))
      (maliciousGMW2WordProtocolOfHCom2 wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (fun _ b => b)
      (fun κ _ => hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ) :=
  fun _ hA => ⟨_, maliciousGMW2WordOfHCom2_concreteWitness_of_syncBarrier C control hA⟩

/-- Intermediate `#1212` step under the module's model boundary (fixed `(wIn, wOut, C)` `#5285`,
synchronous barrier, ideal `fHCom2Word` and `fMulOTWord`, uncapped target `#10521`; not ITM UC
[Canetti2020]): against `dummyAdversary`, `maliciousGMW2WordDummySimOfHCom2 wIn wOut C` itself is
an asymptotic strict-PPT witness for every static corruption set. -/
theorem maliciousGMW2WordOfHCom2DummyWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Computational.Witness (sfePartyPort 2 wIn wOut)
      (maliciousGMW2WordOfHCom2RealNetPort wIn wOut)
      (maliciousGMW2WordOfHCom2Source wIn wOut
        (maliciousGMW2WordOfHCom2RealNetPort wIn wOut))
      (maliciousGMWAuthTarget 2 wIn wOut
        (RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHCom2NetQ)
        (RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHCom2NetR))
      (maliciousGMW2WordProtocolOfHCom2 wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) :=
  (maliciousGMW2WordOfHCom2DummyConcreteWitness_of_syncBarrier C).toWitness_runtime
    (.const 0) fun _ _ => negligible_maliciousGMW2WordOfHCom2Err wIn wOut C

/-- Intermediate `#1212` step under the module's model boundary (fixed `(wIn, wOut, C)` `#5285`,
synchronous barrier, ideal `fHCom2Word` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries
`#5293`, uncapped target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC
[Canetti2020]): for every eligible adversary `A`, the composed simulator is a
`Computational.Witness` for `maliciousGMW2WordProtocolOfHCom2 wIn wOut C` against
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)`. -/
theorem maliciousGMW2WordOfHCom2Witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R}
    (hA : (maliciousGMW2WordOfHCom2Source wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfHCom2Source wIn wOut control)
      (maliciousGMWAuthTarget 2 wIn wOut Q R)
      (maliciousGMW2WordProtocolOfHCom2 wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMW2WordDummySimOfHCom2 wIn wOut C) A) :=
  (maliciousGMW2WordOfHCom2_concreteWitness_of_syncBarrier C control hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_maliciousGMW2WordOfHCom2Err wIn wOut C

/-- Intermediate `#1212` step under the module's model boundary (fixed `(wIn, wOut, C)` `#5285`,
synchronous barrier, ideal `fHCom2Word` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries
`#5293`, uncapped target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC
[Canetti2020]): `maliciousGMW2WordProtocolOfHCom2 wIn wOut C` emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` directly over `(fHCom2Word, fMulOTWord)` across
all four static corruption sets `Cset ∈ {∅, {0}, {1}, {0, 1}}`. -/
theorem maliciousGMW2WordOfHCom2_emulatesOn_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfHCom2Source wIn wOut control)
      (maliciousGMWAuthTarget 2 wIn wOut Q R)
      (maliciousGMW2WordProtocolOfHCom2 wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol :=
  (maliciousGMW2WordOfHCom2_concreteEmulates_of_syncBarrier C control).toEmulatesOn_runtime
    (.const 0) fun _ _ => negligible_maliciousGMW2WordOfHCom2Err wIn wOut C

end Cslib.Crypto.Protocols.UC

end
