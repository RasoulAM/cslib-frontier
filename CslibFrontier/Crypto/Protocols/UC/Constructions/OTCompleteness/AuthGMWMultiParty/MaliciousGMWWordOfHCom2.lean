/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWWordRealize
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Synchronous-Barrier Strict-PPT `n`-Party Malicious GMW over `(fHCom2Word, fHComMulWord)`

Intermediate `#1212` composition step module (not a registered textbook endpoint and not
unrestricted `Computational.Realizes`). Replaces the `authGMWWordProtocol` subroutine of
`maliciousGMWWordProtocol n wIn wOut C` with `authGMWWordProtocolOfHCom2 n (gmwCap n wIn wOut C)`,
yielding `maliciousGMWWordProtocolOfHCom2 n wIn wOut C` directly over pairwise `fHCom2Word` and
pairwise `fHComMulWord` sessions (eliminating the ideal `fMultiHComWord` session). It combines:
* the fixed-instance protocol composition theorem
  `maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite` with `authGMWWordProtocolOfHCom2_isPPT`,
* the steady-admissibility certificate `steadyAdversaryAdmissible_authGMWWordSimOfHCom2`, lifted
  through `SteadyAdversaryAdmissible.hybridSim` and composed with
  `maliciousGMWWordDummySim_isPPT_of_fixedFinite` via `SteadyAdversaryAdmissible.isPPT_compSim`,
* the pointwise statistical bounds `advantage_authGMWWordProtocolOfHCom2_compSim_le` and
  `advantage_maliciousGMWWord_dummy_le`, glued by `advantage_triangle`, `exec_compose_dummy`,
  `eval_exec_compose_hybridSim`, and `exec_compSim`, and
* the negligibility lemmas `negligible_authGMWOfHCom2_err` and `negligible_authGMWWordErr`

into concrete `Computational.RuntimeBudget`-indexed (`Computational.ConcreteWitness`,
`Computational.ConcreteEmulates`) and asymptotic (`Computational.Witness`,
`Computational.EmulatesOn`) fixed-instance strict-PPT emulation steps targeting
`fsfe (MPC.circuitFunctionality n wIn wOut C)`, for every fixed Boolean circuit `C` and every
static corruption set `Cset : Finset (Fin n)` (#1212, #5285, #5293, #10521, #11047).

## Statistical error and simulator composition

Both constituent simulation bounds are used as black boxes and summed via `advantage_triangle`
through the intermediate protocol `maliciousGMWWordProtocol n wIn wOut C` and adversary
`hybridSim (authGMWWordSimOfHCom2 n (gmwCap n wIn wOut C))`:
* `advantage_maliciousGMWWordOfHCom2_dummy_le` and `advantage_maliciousGMWWordOfHCom2_compSim_le`
  bound the distinguishing advantage by
  `n * authGMWMultiCap n (gmwCap n wIn wOut C) κ * 2⁻¹ ^ (κ + 1) +
   gmwCapVal n wIn wOut C * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`.
  They hold for every `n : ℕ` (including `n = 0`), every `z : List Bool`, and every (possibly
  unbounded) `A` and `Z`. The second term vanishes when `Cset = ∅`, `Cset = Finset.univ`, or
  `n ≤ 1`. Because `advantage_authGMWWordProtocolOfHCom2_compSim_le` already applies
  `multiHComErr_le_global`, the first term is independent of `Cset`: it vanishes at `n = 0` and
  remains strictly positive for every `n ≥ 1` (even when `Cset = ∅`, `Cset = Finset.univ`, or
  `n ≤ 2`).
* `maliciousGMWWordOfHCom2Err n wIn wOut C κ` replaces the second term by
  `authGMWWordErr n (gmwCap n wIn wOut C) κ` (via `corruptErr_le_authGMWWordErr`), giving a
  `Cset`-independent bound that is `0` at `n = 0` and negligible for every fixed `(n, wIn, wOut, C)`
  (`negligible_maliciousGMWWordOfHCom2Err`). Because `gmwCap n wIn wOut C` is constant in `κ`,
  neither the concrete nor the asymptotic theorems require a capacity hypothesis.
* The straight-line dummy-adversary simulator `maliciousGMWWordDummySimOfHCom2 n wIn wOut C` is
  `compSim (maliciousGMWWordDummySim n wIn wOut C)
   (hybridSim (authGMWWordSimOfHCom2 n (gmwCap n wIn wOut C)))`. Because
  `authGMWWordSimOfHCom2` is `SteadyAdversaryAdmissible`, `SteadyAdversaryAdmissible.isPPT_compSim`
  certifies `maliciousGMWWordDummySimOfHCom2` directly and then compiles every
  `SteadyAdversaryAdmissible` real-world adversary `A` to
  `compSim (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) A`.

`Computational.RuntimeBudget` bounds the environment and the auxiliary-input sampler only
(reply-cap floor `0`, `#11047`), with the identity budget map; the adversary and simulator enter
through separate uniform strict-PPT certificates.

## Model boundary

Every result is an intermediate step toward #1212, not unrestricted `Computational.Realizes`, in
this library's constant-party, fixed-circuit, single-session, static-corruption, pull-based,
uniform strict-PPT word-port UC model. No computational hardness assumption is used. No equivalence
with interactive Turing machine UC [Canetti2020] is claimed. The `_of_syncBarrier` suffix marks the
synchronous stand-ins inherited from both `authGMWHybridWord` and `multiHComHybridWord`:
1. `AuthGMWNetQ.finalizeWire` and the `Finset.Nonempty`-gated `AuthGMWNetQ.abort` of
   `authGMWHybridWord` are monolithic synchronous barriers updating all honest parties' ready or
   aborted flags in one activation (at `Cset = ∅`, `AuthGMWNetQ.abort` is a no-op).
2. `AuthGMWNetQ.finalizeWire` branches directly on `i ∈ Cset` and inspects the local state and
   subroutine sessions of several parties (as in `authGMWPartyCanFinalize`).
3. The input owner's pairwise linear-opening check (`mpGMWPairLinIn`) is relayed implicitly to the
   other honest parties (as in `authGMWCheckPeerWire`).
4. `authGMWHybridWord` keeps sync challenges, sync responses, and opening readiness in a shared
   write-once public transcript (as in `AuthGMWHybridState.pub`), not an explicit `fbc` subroutine.
5. `multiHComHybridWord` (session `0` of `authGMWWordProtocolOfHCom2`) retains implicit
   non-equivocating authenticated broadcast via `MultiHComHybridWordState.pub` (rather than an
   explicit `fbc` subroutine; strictly stronger than pairwise `fHCom2Word` plus point-to-point
   channels for `n ≥ 3`) and `Cset.Nonempty`-gated synchronous abort via `MultiHComNetQ.abort` and
   `MultiHComHybridWordState.setAbortAll` (marking a sender aborted for every honest party
   simultaneously when `Cset.Nonempty`, and acting as a no-op when `Cset = ∅`).

Further restrictions (unresolved scope under #1212, #5285, #5293, #10521, and #11047):
* **Hybrid model (#1212):** the protocol runs over `pairCount n` ideal pairwise
  `fHCom2Word (multiHComPairCap n (authGMWMultiCap n (gmwCap n wIn wOut C)))` sessions (inside
  `multiHComWordProtocol` at session `0`) and `pairCount n` ideal pairwise
  `fHComMulWord (authGMWPairCap (gmwCap n wIn wOut C))` sessions (at tail sessions). Realizing
  those functionalities from bit OT and replacing implicit broadcast with explicit `fbc` remain
  open under #1212.
* **Fixed party count and circuit (#1212, #5285):** `(n, wIn, wOut, C)` and constant
  `gmwCap n wIn wOut C` are fixed outside `Protocol.IsPPT`, `Adversary.IsPPT`, and
  `IdealFunctionality.IsPPT`, not functions of `κ`. The ports, profiles, and strict-PPT theorems
  require `[NeZero n]` because the party port is empty at `n = 0` (at `n = 1`, `pairCount 1 = 0`).
  Strict-PPT uniformity holds in `(κ, replyBound, Cset, request, state)` only, not across growing
  circuit families; the outer hybrid and simulator handlers still rely on fixed-instance
  `IsOraclePPTOn.finite_cases` witnesses (and outer simulator initialization uses
  `ComputableInPolyTime.of_finite` over `Finset (Fin n)`), and freezing `(n, wIn, wOut, C)` leaves
  the `fsfe` domain finite. Accordingly, the protocol and simulator certificates carry
  `_of_fixedFinite`. The ideal endpoint is certified separately by
  `fsfe_circuitFunctionality_isPPT_of_fixedFinite`.
* **Adversaries (#5293):** `maliciousGMWWordOfHCom2Source` restricts general adversaries to
  `SteadyAdversaryAdmissible` (excluding stateful adversaries whose additive growth depends on
  `PPTParam.replyBound` or whose per-activation request cost is not bounded by a polynomial-time
  unary function of the parameter and request). `dummyAdversary` satisfies it unconditionally
  (`maliciousGMWWordOfHCom2Source_eligible_dummy`) and is also simulated directly by
  `maliciousGMWWordDummySimOfHCom2` without a `SteadyAdversaryAdmissible` premise in
  `maliciousGMWWordOfHCom2DummyConcreteWitness_of_syncBarrier` and
  `maliciousGMWWordOfHCom2DummyWitness_of_syncBarrier`.
* **Uncapped target (#10521):** the target profile is `maliciousGMWAuthTarget n wIn wOut Q R`
  (`Computational.Profile.all` at `gmwAuthIdealNetPort n wIn wOut`), with no
  `Computational.ExecCap` bound on the ideal-world execution. Replies on
  `maliciousGMWWordOfHCom2RealNetPort n wIn wOut` carry `authGMWOfHCom2RealNetPort n` payloads
  whose lengths depend on environment queries and state, and strict PPT of the composed closed
  execution is not stated here.
* **Auxiliary input:** `Computational.Close` ranges over uniform strict-PPT samplers, not
  non-uniform advice. The pointwise advantage bounds cover every auxiliary input.
* **Noncomputable ports and error:** `maliciousGMWWordOfHCom2NetPort`,
  `maliciousGMWWordOfHCom2RealNetPort`, and the profiles are `noncomputable` because
  `WordPort.hetMultiNet` uses `encFinite` / `Decoder.finite` on `Fin (pairCount n + 1)`, and
  `maliciousGMWWordOfHCom2Err` is `noncomputable` over `ℝ≥0`; efficiency is certified by the
  multi-tape Turing machine witnesses of `Protocol.IsPPT` and `Adversary.IsPPT`, not Lean
  executability.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2NetPort`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2RealNetPort`: unrouted and statically routed
  network word ports for `maliciousGMWWordProtocolOfHCom2 n wIn wOut C`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocolOfHCom2`: composed `n`-party word-state
  malicious GMW protocol over pairwise `fHCom2Word` and `fHComMulWord`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordDummySimOfHCom2`: composed straight-line
  dummy-adversary simulator against `fsfe (MPC.circuitFunctionality n wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2Err`: `Cset`-independent statistical error
  summing the `authGMWWordProtocolOfHCom2` and `authGMWWordErr` bounds.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2Source`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2RuntimeSource`: asymptotic and
  `Computational.RuntimeBudget`-indexed real-world profiles over
  `maliciousGMWWordOfHCom2RealNetPort n wIn wOut`.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2Source_eligible_dummy`: `dummyAdversary` is
  eligible for `maliciousGMWWordOfHCom2Source` at
  `maliciousGMWWordOfHCom2RealNetPort n wIn wOut`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocolOfHCom2_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordDummySimOfHCom2_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWWordSimOfHCom2_of_fixedFinite`: intermediate
  fixed-instance strict-PPT certificates for the composed protocol, dummy simulator, and compiled
  simulator of every `SteadyAdversaryAdmissible` adversary (`#1212`, `#5285`, `#5293`).
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWWordOfHCom2_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWWordOfHCom2_compSim_le`,
  `Cslib.Crypto.Protocols.UC.negligible_maliciousGMWWordOfHCom2Err`: pointwise
  distinguishing-advantage bounds (for `dummyAdversary` and for every adversary) and negligibility
  of `maliciousGMWWordOfHCom2Err`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2DummyConcreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2_concreteEmulates_of_syncBarrier`: concrete
  `Computational.RuntimeBudget`-indexed witnesses (direct dummy and general admissible) and
  emulation of `fsfe (MPC.circuitFunctionality n wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2DummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2Witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfHCom2_emulatesOn_admissible_of_syncBarrier`:
  asymptotic strict-PPT witnesses (direct dummy and general admissible) and emulation of
  `fsfe (MPC.circuitFunctionality n wIn wOut C)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3–7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, error bound, and computational profiles -/

/-- Unrouted network word port of `maliciousGMWWordProtocolOfHCom2 n wIn wOut C` (`[NeZero n]`),
pairing `maliciousGMWAuthHybrid`'s trivial `Unit` network port with
`authGMWOfHCom2RealNetPort n`. -/
noncomputable abbrev maliciousGMWWordOfHCom2NetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfHCom2RealNetPort n)

/-- Statically routed real-world network word port of
`maliciousGMWWordProtocolOfHCom2 n wIn wOut C` (`[NeZero n]`), pairing `sfePartyPort n wIn wOut`
with `maliciousGMWWordOfHCom2NetPort n`. -/
noncomputable abbrev maliciousGMWWordOfHCom2RealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfHCom2RealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfHCom2RealR n)) :=
  WordPort.sum (sfePartyPort n wIn wOut) (maliciousGMWWordOfHCom2NetPort n)

/-- Library construction (no cited definition): intermediate fixed-circuit (`C`), static-corruption
`n`-party word-state malicious GMW protocol over pairwise `fHCom2Word` and `fHComMulWord`,
composing `maliciousGMWAuthHybrid n wIn wOut C` with
`authGMWWordProtocolOfHCom2 n (gmwCap n wIn wOut C)`. Inherits the synchronous-barrier and
implicit-broadcast stand-ins of `authGMWHybridWord` and `multiHComHybridWord` (`#1212`, `#5285`). -/
@[expose] def maliciousGMWWordProtocolOfHCom2 (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) :=
  UC.compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWWordProtocolOfHCom2 n (gmwCap n wIn wOut C))

/-- Library construction (no cited definition): composed straight-line dummy-adversary simulator for
`maliciousGMWWordProtocolOfHCom2 n wIn wOut C` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`. -/
@[expose] def maliciousGMWWordDummySimOfHCom2 (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Adversary n
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfHCom2RealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfHCom2RealR n))
      (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) :=
  compSim (maliciousGMWWordDummySim n wIn wOut C)
    (hybridSim (authGMWWordSimOfHCom2 n (gmwCap n wIn wOut C)))

/-- Corruption-set-independent statistical error of the `maliciousGMWWordProtocolOfHCom2` emulation
steps: sums the `authGMWWordProtocolOfHCom2` bound
`n * authGMWMultiCap n (gmwCap n wIn wOut C) κ * 2⁻¹ ^ (κ + 1)` and
`authGMWWordErr n (gmwCap n wIn wOut C) κ`. It is `0` at `n = 0` and positive for `n ≥ 1`. -/
@[expose] noncomputable def maliciousGMWWordOfHCom2Err (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) : ℝ≥0 :=
  ((n * authGMWMultiCap n (gmwCap n wIn wOut C) κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
    authGMWWordErr n (gmwCap n wIn wOut C) κ

/-- Library construction (no cited definition): real-world computational UC profile for
`maliciousGMWWordProtocolOfHCom2 n wIn wOut C` over control port `control`. It uses
`maliciousGMWWordOfHCom2RealNetPort n wIn wOut`, requires `SteadyAdversaryAdmissible` of
adversaries (`#5293`), and imposes no tester predicate beyond strict PPT of the environment. -/
@[expose] noncomputable def maliciousGMWWordOfHCom2Source (n wIn wOut : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) Q R where
  network := maliciousGMWWordOfHCom2RealNetPort n wIn wOut
  adversary := SteadyAdversaryAdmissible (maliciousGMWWordOfHCom2RealNetPort n wIn wOut) control
  tester _ _ _ := True

/-- Concrete `Computational.RuntimeBudget`-indexed form of
`maliciousGMWWordOfHCom2Source n wIn wOut control` with reply-cap floor `0` (`#11047`). -/
@[expose] noncomputable def maliciousGMWWordOfHCom2RuntimeSource (n wIn wOut : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
    (maliciousGMWWordOfHCom2Source n wIn wOut control) (fun _ => 0)

/-- `dummyAdversary` satisfies `maliciousGMWWordOfHCom2Source` eligibility over
`maliciousGMWWordOfHCom2RealNetPort n wIn wOut`. -/
theorem maliciousGMWWordOfHCom2Source_eligible_dummy (n wIn wOut : ℕ) [NeZero n] :
    (maliciousGMWWordOfHCom2Source n wIn wOut
        (maliciousGMWWordOfHCom2RealNetPort n wIn wOut)).Eligible
      (maliciousGMWWordOfHCom2RealNetPort n wIn wOut) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n (maliciousGMWWordOfHCom2RealNetPort n wIn wOut),
    steadyAdversaryAdmissible_dummy n (maliciousGMWWordOfHCom2RealNetPort n wIn wOut)⟩

/-! ### Fixed-instance protocol and simulator strict-PPT certificates -/

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because
`(n, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Protocol.IsPPT`, the
outer hybrid uses `maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite` via
`IsOraclePPTOn.finite_cases`, and the subprotocol retains the synchronous-barrier and
implicit-broadcast stand-ins of `authGMWHybridWord` and `multiHComHybridWord`; not ITM UC
[Canetti2020]): `maliciousGMWWordProtocolOfHCom2 n wIn wOut C` satisfies `Protocol.IsPPT` over
`(sfePartyPort n wIn wOut, maliciousGMWWordOfHCom2NetPort n)` at every fixed `n ≥ 1` (`[NeZero n]`)
and fixed Boolean circuit `C`. -/
theorem maliciousGMWWordProtocolOfHCom2_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordProtocolOfHCom2 n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (maliciousGMWWordOfHCom2NetPort n) :=
  maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite n wIn wOut C
    (authGMWWordProtocolOfHCom2_isPPT n (ComputableInPolyTime.const (gmwCapVal n wIn wOut C)))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because
`(n, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Adversary.IsPPT`, the
outer simulator uses `maliciousGMWWordDummySim_isPPT_of_fixedFinite` via
`IsOraclePPTOn.finite_cases`, and the inner simulators target the synchronous-barrier and
implicit-broadcast interfaces of `authGMWHybridWord` and `multiHComHybridWord`; not ITM UC
[Canetti2020]): `maliciousGMWWordDummySimOfHCom2 n wIn wOut C` satisfies `Adversary.IsPPT` over
`gmwAuthIdealNetPort n wIn wOut` and `maliciousGMWWordOfHCom2RealNetPort n wIn wOut` at every fixed
`n ≥ 1` (`[NeZero n]`) and fixed Boolean circuit `C`. -/
theorem maliciousGMWWordDummySimOfHCom2_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordDummySimOfHCom2 n wIn wOut C).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) (maliciousGMWWordOfHCom2RealNetPort n wIn wOut) :=
  ((steadyAdversaryAdmissible_authGMWWordSimOfHCom2 n
      (cap := gmwCap n wIn wOut C) (.const (gmwCapVal n wIn wOut C))).hybridSim
    (sfePartyPort n wIn wOut) (WordPort.ofDecoder Decoder.unit Decoder.unit)).isPPT_compSim
    (maliciousGMWWordDummySim_isPPT_of_fixedFinite n wIn wOut C)

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` / `#5293` (falls
short of uniform `poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families and of
unrestricted strict-PPT adversaries: `(n, wIn, wOut, C)` are fixed outside `Adversary.IsPPT`, the
outer simulator uses `IsOraclePPTOn.finite_cases`, `A` is gated by `SteadyAdversaryAdmissible`, and
the inner simulators target the synchronous-barrier and implicit-broadcast interfaces of
`authGMWHybridWord` and `multiHComHybridWord`; not ITM UC [Canetti2020]): every
`SteadyAdversaryAdmissible` adversary `A` over `maliciousGMWWordOfHCom2RealNetPort n wIn wOut`
compiles via `maliciousGMWWordDummySimOfHCom2 n wIn wOut C` to a strict-PPT simulator against
`gmwAuthIdealNetPort n wIn wOut`. -/
theorem isPPT_compSim_maliciousGMWWordSimOfHCom2_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) Q R}
    (hA : SteadyAdversaryAdmissible (maliciousGMWWordOfHCom2RealNetPort n wIn wOut) control A) :
    (compSim (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) A).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) control :=
  hA.isPPT_compSim (maliciousGMWWordDummySimOfHCom2_isPPT_of_fixedFinite n wIn wOut C)

/-! ### Pointwise statistical bounds and negligibility -/

/-- Intermediate `#1212` step (for the synchronous-barrier and implicit-broadcast protocol
described in the module docstring; not ITM UC [Canetti2020]): the dummy adversary's distinguishing
advantage between `maliciousGMWWordProtocolOfHCom2 n wIn wOut C` and
`fsfe (MPC.circuitFunctionality n wIn wOut C)` with simulator
`maliciousGMWWordDummySimOfHCom2 n wIn wOut C` is at most
`n * authGMWMultiCap n (gmwCap n wIn wOut C) κ * 2⁻¹ ^ (κ + 1) +
 gmwCapVal n wIn wOut C * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`, for every `n`
(including `n = 0`), `wIn`, `wOut`, `C`, `Cset`, `Z`, `κ`, and `z`. -/
theorem advantage_maliciousGMWWordOfHCom2_dummy_le (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfHCom2RealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfHCom2RealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfHCom2 n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (dummyAdversary n _ _) (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) Cset Z κ z ≤
      ((n * authGMWMultiCap n (gmwCap n wIn wOut C) κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
        (gmwCapVal n wIn wOut C : ℝ≥0) *
          ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  let S₁ : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n)
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfHCom2RealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfHCom2RealR n)) :=
    hybridSim (authGMWWordSimOfHCom2 n (gmwCap n wIn wOut C))
  refine (advantage_triangle (maliciousGMWWordProtocolOfHCom2 n wIn wOut C)
    (maliciousGMWWordProtocol n wIn wOut C)
    (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
    (dummyAdversary n _ _) S₁ (maliciousGMWWordDummySimOfHCom2 n wIn wOut C)
    Cset Z κ z).trans (add_le_add ?_ ?_)
  · dsimp only [advantage, S₁]
    rw [maliciousGMWWordProtocolOfHCom2, exec_compose_dummy, maliciousGMWWordProtocol,
      eval_exec_compose_hybridSim]
    have h := advantage_authGMWWordProtocolOfHCom2_compSim_le n (gmwCap n wIn wOut C)
      (dummyAdversary n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n)) Cset
      (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C) Z) κ z
    rwa [advantage_compSim_dummy] at h
  · dsimp only [advantage]
    rw [exec_eq_exec_dummy (maliciousGMWWordProtocol n wIn wOut C) S₁,
      maliciousGMWWordDummySimOfHCom2, exec_compSim]
    exact advantage_maliciousGMWWord_dummy_le n wIn wOut C Cset (absorbAdversary Cset S₁ Z) κ z

/-- Intermediate `#1212` step (for the synchronous-barrier and implicit-broadcast protocol
described in the module docstring; not ITM UC [Canetti2020]): the bound of
`advantage_maliciousGMWWordOfHCom2_dummy_le` holds for every (possibly unbounded) adversary `A`
with the composed simulator `compSim (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) A`, for every
`n` (including `n = 0`), `wIn`, `wOut`, `C`, `Cset`, `Z`, `κ`, and `z`. -/
theorem advantage_maliciousGMWWordOfHCom2_compSim_le (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfHCom2 n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) A) Cset Z κ z ≤
      ((n * authGMWMultiCap n (gmwCap n wIn wOut C) κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
        (gmwCapVal n wIn wOut C : ℝ≥0) *
          ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  dsimp only [advantage]
  rw [exec_eq_exec_dummy (maliciousGMWWordProtocolOfHCom2 n wIn wOut C) A, exec_compSim]
  exact advantage_maliciousGMWWordOfHCom2_dummy_le n wIn wOut C Cset (absorbAdversary Cset A Z) κ z

/-- `maliciousGMWWordOfHCom2Err n wIn wOut C` is negligible in `κ` for every fixed
`(n, wIn, wOut, C)` (including `n = 0`). -/
theorem negligible_maliciousGMWWordOfHCom2Err (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Negligible (maliciousGMWWordOfHCom2Err n wIn wOut C) :=
  (negligible_authGMWOfHCom2_err n (.const (gmwCapVal n wIn wOut C))).add
    (negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C)))

/-! ### Concrete `RuntimeBudget`-indexed emulation steps -/

/-- Intermediate synchronous-barrier step of `#1212` (falls short of unrestricted
`Computational.Realizes`: ideal pairwise `fHCom2Word` and `fHComMulWord` hybrids,
synchronous-barrier `authGMWHybridWord` and implicit-broadcast / synchronous-abort
`multiHComHybridWord` stand-ins, fixed `(n, wIn, wOut, C)` `#5285`, and uncapped target `#10521`;
not ITM UC [Canetti2020]): `Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness`
pairing `dummyAdversary` directly with `maliciousGMWWordDummySimOfHCom2 n wIn wOut C` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`, with identity budget map and statistical error
`maliciousGMWWordOfHCom2Err n wIn wOut C κ`. No `SteadyAdversaryAdmissible` premise is required. -/
theorem maliciousGMWWordOfHCom2DummyConcreteWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.ConcreteWitness
      (maliciousGMWWordOfHCom2RuntimeSource n wIn wOut
        (maliciousGMWWordOfHCom2RealNetPort n wIn wOut))
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut)
        (maliciousGMWWordOfHCom2RealNetPort n wIn wOut)
        (maliciousGMWAuthTarget n wIn wOut
          (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfHCom2RealQ n))
          (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfHCom2RealR n)))
        (fun _ => 0))
      (maliciousGMWWordProtocolOfHCom2 n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordDummySimOfHCom2 n wIn wOut C)
      (fun _ b => b) (fun κ _ => maliciousGMWWordOfHCom2Err n wIn wOut C κ) where
  eligible := ⟨maliciousGMWWordDummySimOfHCom2_isPPT_of_fixedFinite n wIn wOut C, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_maliciousGMWWordOfHCom2_dummy_le n wIn wOut C Cset Z κ z).trans
      (add_le_add le_rfl (corruptErr_le_authGMWWordErr (gmwCap n wIn wOut C) Cset κ))

/-- Intermediate synchronous-barrier step of `#1212` (falls short of unrestricted
`Computational.Realizes`: ideal pairwise `fHCom2Word` and `fHComMulWord` hybrids,
synchronous-barrier `authGMWHybridWord` and implicit-broadcast / synchronous-abort
`multiHComHybridWord` stand-ins, fixed `(n, wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible`
gate `#5293`, and uncapped target `#10521`; not ITM UC [Canetti2020]):
`Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing any
`maliciousGMWWordOfHCom2Source`-eligible adversary `A` with
`compSim (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) A` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`, with identity budget map and statistical error
`maliciousGMWWordOfHCom2Err n wIn wOut C κ`. -/
theorem maliciousGMWWordOfHCom2_concreteWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) Q R}
    (hA : (maliciousGMWWordOfHCom2Source n wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness
      (maliciousGMWWordOfHCom2RuntimeSource n wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthTarget n wIn wOut Q R) (fun _ => 0))
      (maliciousGMWWordProtocolOfHCom2 n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) A)
      (fun _ b => b) (fun κ _ => maliciousGMWWordOfHCom2Err n wIn wOut C κ) where
  eligible := ⟨isPPT_compSim_maliciousGMWWordSimOfHCom2_of_fixedFinite n wIn wOut C hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_maliciousGMWWordOfHCom2_compSim_le n wIn wOut C A Cset Z κ z).trans
      (add_le_add le_rfl (corruptErr_le_authGMWWordErr (gmwCap n wIn wOut C) Cset κ))

/-- Intermediate synchronous-barrier step of `#1212` (falls short of unrestricted
`Computational.Realizes`: ideal pairwise `fHCom2Word` and `fHComMulWord` hybrids,
synchronous-barrier `authGMWHybridWord` and implicit-broadcast / synchronous-abort
`multiHComHybridWord` stand-ins, fixed `(n, wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible`
gate `#5293`, and uncapped target `#10521`; not ITM UC [Canetti2020]):
`Computational.RuntimeBudget`-indexed concrete emulation of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWWordProtocolOfHCom2 n wIn wOut C`
over any control port, with identity budget map and statistical error
`maliciousGMWWordOfHCom2Err n wIn wOut C κ`. -/
theorem maliciousGMWWordOfHCom2_concreteEmulates_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMWWordOfHCom2RuntimeSource n wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthTarget n wIn wOut Q R) (fun _ => 0))
      (maliciousGMWWordProtocolOfHCom2 n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (fun _ b => b) (fun κ _ => maliciousGMWWordOfHCom2Err n wIn wOut C κ) :=
  fun _ hA => ⟨_, maliciousGMWWordOfHCom2_concreteWitness_of_syncBarrier n wIn wOut C control hA⟩

/-! ### Asymptotic uniform strict-PPT witnesses and emulation step -/

/-- Intermediate synchronous-barrier step of `#1212` (falls short of unrestricted
`Computational.Realizes`: ideal pairwise `fHCom2Word` and `fHComMulWord` hybrids,
synchronous-barrier `authGMWHybridWord` and implicit-broadcast / synchronous-abort
`multiHComHybridWord` stand-ins, fixed `(n, wIn, wOut, C)` `#5285`, and uncapped target `#10521`;
not ITM UC [Canetti2020]): asymptotic strict-PPT `Computational.Witness` pairing `dummyAdversary`
directly with `maliciousGMWWordDummySimOfHCom2 n wIn wOut C` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)` for every strict-PPT environment, uniform strict-PPT
sampler, and static corruption set. No `SteadyAdversaryAdmissible` premise is required. -/
theorem maliciousGMWWordOfHCom2DummyWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfHCom2RealNetPort n wIn wOut)
      (maliciousGMWWordOfHCom2Source n wIn wOut (maliciousGMWWordOfHCom2RealNetPort n wIn wOut))
      (maliciousGMWAuthTarget n wIn wOut
        (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfHCom2RealQ n))
        (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfHCom2RealR n)))
      (maliciousGMWWordProtocolOfHCom2 n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) :=
  (maliciousGMWWordOfHCom2DummyConcreteWitness_of_syncBarrier n wIn wOut C).toWitness_runtime
    (.const 0) fun _ _ => negligible_maliciousGMWWordOfHCom2Err n wIn wOut C

/-- Intermediate synchronous-barrier step of `#1212` (falls short of unrestricted
`Computational.Realizes`: ideal pairwise `fHCom2Word` and `fHComMulWord` hybrids,
synchronous-barrier `authGMWHybridWord` and implicit-broadcast / synchronous-abort
`multiHComHybridWord` stand-ins, fixed `(n, wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible`
gate `#5293`, and uncapped target `#10521`; not ITM UC [Canetti2020]): asymptotic strict-PPT
`Computational.Witness` pairing any `maliciousGMWWordOfHCom2Source`-eligible adversary `A` with
`compSim (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) A` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)` over any control port. -/
theorem maliciousGMWWordOfHCom2Witness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) Q R}
    (hA : (maliciousGMWWordOfHCom2Source n wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfHCom2Source n wIn wOut control) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfHCom2 n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordDummySimOfHCom2 n wIn wOut C) A) :=
  (maliciousGMWWordOfHCom2_concreteWitness_of_syncBarrier n wIn wOut C control hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_maliciousGMWWordOfHCom2Err n wIn wOut C

/-- Intermediate synchronous-barrier step of `#1212` (falls short of unrestricted
`Computational.Realizes`: ideal pairwise `fHCom2Word` and `fHComMulWord` hybrids,
synchronous-barrier `authGMWHybridWord` and implicit-broadcast / synchronous-abort
`multiHComHybridWord` stand-ins, fixed `(n, wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible`
gate `#5293`, and uncapped target `#10521`; not ITM UC [Canetti2020]): asymptotic strict-PPT
emulation of `fsfe (MPC.circuitFunctionality n wIn wOut C)` by
`maliciousGMWWordProtocolOfHCom2 n wIn wOut C` across all static corruption sets, for every fixed
`n ≥ 1`, `wIn`, `wOut`, and Boolean circuit `C`. -/
theorem maliciousGMWWordOfHCom2_emulatesOn_admissible_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfHCom2Source n wIn wOut control) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfHCom2 n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  (maliciousGMWWordOfHCom2_concreteEmulates_of_syncBarrier n wIn wOut C
    control).toEmulatesOn_runtime (.const 0) fun _ _ =>
    negligible_maliciousGMWWordOfHCom2Err n wIn wOut C

end Cslib.Crypto.Protocols.UC

end
