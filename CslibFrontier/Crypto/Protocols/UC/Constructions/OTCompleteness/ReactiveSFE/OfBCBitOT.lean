/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBCBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-Round Reactive Polynomial-Time `n`-Party SFE over Explicit Broadcast and Bit OT

Original library composition (no cited external theorem; intermediate step toward `#1212`, `#5285`,
and `#10521`) composing `reactiveSFEHybrid` with `authGMWWordProtocolOfBCBitOT` at total wire
capacity `reactiveSFECap n cfg C`. The resulting computable protocol `reactiveSFEProtocolOfBCBitOT`
emulates `fReactiveSFE n cfg F` (and `fReactiveSFECircuitFamily n cfg C` directly via
`reactiveSFECircuitFamily_eval_eq`, since `fReactiveSFECircuitFamily` unfolds to `fReactiveSFE` on
`Cslib.Complexity.evalCircuitOutputs`) for every static corruption set, with no corruption
threshold, zero computational hardness assumptions, and zero uncertified reductions.

Unlike `ReactiveSFE.OfBitOT`, which inherits implicit non-equivocating broadcast via shared
write-once transcripts (`AuthGMWWordState.HybridState.pub` and `MultiHComHybridWordState.pub`),
`reactiveSFEProtocolOfBCBitOT` uses only two separate local instances of explicit ideal broadcast
`fMultiBCWord` and local bidirectional 1-out-of-2 bit OT `fot Bool` as ideal subroutines. No shared
broadcast transcript and no `fAuthGMWWord`, `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`,
`fHCom2Word`, or `fMulOTWord` remains.

## Statistical error, external-call budgets, and boundary cases

The outer `reactiveSFEHybrid` hop to `fReactiveSFE` is exact (`eval_exec_reactiveSFE_compSim_eq`),
so `reactiveSFEOfBCBitOTErr` is `authGMWOfBCBitOTErr` at capacity `reactiveSFECap n cfg C` and
absorbed call count `ucAbsorbBound q (reactiveSFEHybridBudget n cfg C κ)`.

* **General corruption sets (threshold-free).** When `absorbAdversary Cset A Z κ z` makes at most
  `q` external calls (`ProbOracleComp.IsQueryBounded`, private coins uncharged), coin fixing
  (`exists_isQueryBounded_env_advantage_le`) turns the bound into an all-call bound before absorbing
  `reactiveSFEHybrid`, giving advantage at most `reactiveSFEOfBCBitOTErr n cfg C κ q`.
* **Downward-closed corruption sets.** When `∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset`, the
  string-OT term vanishes and the call-independent bound
  `authGMWOfBitOTBaseErr n (reactiveSFECap n cfg C) κ` holds for unbounded `A` and `Z`.
* **Empty and full corruption sets.** When `Cset = ∅ ∨ Cset = Finset.univ`, only `pairCount n`
  copies of the committed-AND term
  `mulExtCap (authGMWPairCap (reactiveSFECap n cfg C)) κ * 2⁻¹ ^ κ` remain, with no call bound.
  Because `reactiveSFESimOfBCBitOT` does not wrap the protocol in `fullCorruptionSim`, exact
  simulation is not claimed for `n ≥ 2` at `Cset = ∅` or `Cset = Finset.univ`.
* **At most one party (`n ≤ 1`).** For `n = 0` and `n = 1` (`pairCount n = 0`), simulation is exact
  (`ProbComp.eval` equality) for every corruption set, circuit family, adversary, environment, `κ`,
  and `z` (even though `authGMWOfBitOTBaseErr 1` stays positive when `reactiveSFECap` is positive).

Concrete emulation is indexed by the external-call count `q : ℕ` rather than
`Computational.RuntimeBudget`, because `Computational.RuntimeBudget` does not bound untruncated
calls at non-downward-closed corruption sets (`#10521`). Both uncapped concrete emulation (into
`reactiveSFECallTarget`) and execution-capped concrete emulation (into
`reactiveSFEExecCutCallTarget`) are proved; asymptotic `Computational.EmulatesOn` into
`Computational.Profile.execCut` is derived directly from the execution-capped concrete witness by
turning `HasPolyRequestCost` into a polynomially bounded external-call schedule over the support of
any uniform strict-PPT auxiliary-input sampler.

## Model boundary

Every theorem below is an intermediate step toward `#1212` (neither unrestricted
`Computational.Realizes` nor `Computational.BoundedEmulation`, and `#1212`, `#5285`, `#5293`, and
`#10521` remain open) in this library's constant-party, single-session, static-corruption,
pull-based, monolithic-state, uniform strict-PPT word-port UC model. No equivalence with interactive
Turing machine UC [Canetti2020] is claimed.

* **Explicit broadcast; synchronous barriers remain (`#1212`).** The `_of_syncBarrier` suffix marks
  the synchronous barriers inherited from `authGMWWordProtocolOfBCBitOT`. Neither shared broadcast
  transcript remains (`authGMWHybridWordOfBC` and `multiHComHybridWordOfBC` store per-party views),
  but `authGMWHybridWordOfBC` retains monolithic synchronous `AuthGMWNetQ.finalizeWire` (branching
  directly on `i ∈ Cset`, implicitly relaying the input owner's `mpGMWPairLinIn` check, and updating
  all honest parties via `AuthGMWWordState.HybridState.setReadyAll`) and `Finset.Nonempty`-gated
  synchronous `AuthGMWNetQ.abort` (`AuthGMWWordState.HybridState.setAbortAll`, a no-op when
  `Cset = ∅`). Inside slot `1`, `multiHComHybridWordOfBC` retains `Finset.Nonempty`-gated
  synchronous `MultiHComNetQ.abort` (`MultiHComHybridWordState.setAbortAll`, a no-op when
  `Cset = ∅`). None of these barriers is derived from `fMultiBCWord`.
* **Local ideal hybrids and inline channels (`#1212`).** Writing `cap := reactiveSFECap n cfg C`,
  the protocol contains two separate local (non-global, simulator-emulated, not joint-state-merged)
  instances of `fMultiBCWord` with 1-bit payload caps (`multiBCBitMsgCap` and `multiHComBCMsgCap`):
  outer slot `0` at capacity `authGMWBCCap n cap`, and slot `1`'s inner slot `0` at capacity
  `multiHComBCCap n (authGMWMultiCap n cap)`. Broadcast is not realized from point-to-point
  channels. All remaining ideal subroutines are local `fot Bool` in nested dynamic-SID sessions
  beneath each unordered pair `(pair0 e, pair1 e)`, in both directions (no OT reversal).
  Authenticated point-to-point channels in `hComHybrid0Word`, `stringOTHybrid`, and
  `comAndHybridWord` are modeled inline, and challenge deliveries of `comAndHybridWord` and
  `hComMulHybridWord` accept adversary-supplied bit lists.
* **Deterministic transitions, round gating, and fixed `n` (`#1212`, `#5285`).** Transitions are
  deterministic, inputs are write-once per `(round, party)` with round-prefix delivery gating,
  `fReactiveSFE` uses corruption-gated abort (a no-op when `Cset = ∅`), and `n` is a fixed constant
  (not `n(κ)`). Pointwise bounds, `n ≤ 1` exactness, and `negligible_reactiveSFEOfBCBitOTErr` hold
  for all `n : ℕ` (including `n = 0`) and arbitrary (possibly non-uniform) circuit families. Word
  ports, profiles, strict-PPT certificates, execution caps, closed output laws, and emulation
  theorems require `[NeZero n]` (at `n = 0`, `Fin 0 × ReactiveSFEInput` and
  `AuthGMWOfBCBitOTSubBackQ 0 0` are empty, so no total `WordPort` exists) and unary-to-unary
  polynomial-time `maxRounds`, `wState`, and `wIn` (so `reactiveSFECap` is unary-to-unary
  polynomial-time computable; `wOut` is derived from `C` except in the existential compiler
  theorem).
* **Adversaries, environments, and auxiliary input (`#5293`, `#10521`).** Source profiles restrict
  general adversaries to `SteadyAdversaryAdmissible` so `compSim` with `reactiveSFESimOfBCBitOT`
  remains strict PPT; `dummyAdversary` is eligible and has a direct execution-capped witness.
  `reactiveSFEOfBCBitOTExecCutSource` restricts environments solely by `HasPolyRequestCost` (over
  all reply sequences, excluding reply-feedback environments such as echo doubling, while dropping
  any `z`-uniform call bound for every `Cset`). Real-side `Computational.ExecCap` and both closed
  `IsPPT` output laws need only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (no steadiness,
  no call bound; real-side `Computational.ExecCap` also omits `Environment.IsPPT`).
  `reactiveSFECallTarget` imposes no `Computational.ExecCap`, whereas `reactiveSFEExecCutCallTarget`
  and `Computational.Profile.execCut` do. `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers, while pointwise bounds hold for every `z : List Bool`.
* **Computability.** `reactiveSFEProtocolOfBCBitOT`, `reactiveSFESimOfBCBitOT`,
  `reactiveSFEOfBCBitOTCallSource`, `reactiveSFEOfBCBitOTExecCutCallSource`, and
  `reactiveSFEExecCutCallTarget` are computable Lean definitions (not marked `noncomputable`).
  `reactiveSFEOfBCBitOTNetPort`, `reactiveSFEOfBCBitOTRealNetPort`,
  `reactiveSFEOfBCBitOTExecCutSource`, and `reactiveSFEOfBCBitOTErr` are `noncomputable`, inherited
  from `authGMWOfBCBitOTRealNetPort` and `ℝ≥0`; strict-PPT certificates supply explicit
  polynomial-time machines and codecs.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `reactiveSFEOfBCBitOTNetPort`, `reactiveSFEOfBCBitOTRealNetPort`: unrouted and statically routed
  real-world network word ports (`n ≥ 1`).
* `reactiveSFEProtocolOfBCBitOT`, `reactiveSFESimOfBCBitOT`, `reactiveSFEOfBCBitOTErr`: computable
  composed protocol and straight-line simulator, and external-call-indexed statistical error bound.
* `reactiveSFEOfBCBitOTExecCutSource`, `reactiveSFEOfBCBitOTCallSource`,
  `reactiveSFEOfBCBitOTExecCutCallSource`, `reactiveSFEExecCutCallTarget`: request-cost-bounded
  asymptotic source profile, uncapped and execution-capped external-call-indexed source profiles,
  and execution-capped call-indexed target profile.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `reactiveSFEOfBCBitOTExecCutSource_eligible_dummy`, `reactiveSFEProtocolOfBCBitOT_isPPT`,
  `reactiveSFESimOfBCBitOT_isPPT`, `isPPT_compSim_reactiveSFESimOfBCBitOT`: dummy-adversary
  eligibility and uniform strict-PPT certificates.
* `advantage_reactiveSFEOfBCBitOT_dummy_le`, `advantage_reactiveSFEOfBCBitOT_dummy_le_of_exact`,
  `advantage_reactiveSFEOfBCBitOT_compSim_le`, `advantage_reactiveSFEOfBCBitOT_compSim_le_of_exact`,
  `advantage_reactiveSFEOfBCBitOT_compSim_le_of_empty_or_univ`,
  `eval_exec_reactiveSFEOfBCBitOT_dummy_eq_of_le_one`,
  `eval_exec_reactiveSFEOfBCBitOT_eq_of_le_one`, `negligible_reactiveSFEOfBCBitOTErr`:
  threshold-free pointwise bounds, exact `n ≤ 1` simulation, and negligibility (all `n : ℕ`).
* `reactiveSFEOfBCBitOT_concreteWitness_of_syncBarrier`,
  `reactiveSFEOfBCBitOT_concreteEmulates_of_syncBarrier`,
  `reactiveSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier`,
  `reactiveSFEOfBCBitOT_execCut_concreteEmulates_of_syncBarrier`: external-call-indexed concrete
  emulation into uncapped `reactiveSFECallTarget` and execution-capped
  `reactiveSFEExecCutCallTarget`.
* `reactiveSFEOfBCBitOT_execCut_admissible_witness_of_syncBarrier`,
  `reactiveSFEOfBCBitOT_execCut_dummy_witness_of_syncBarrier`,
  `reactiveSFEOfBCBitOT_emulatesOn_execCut_admissible_of_syncBarrier`: asymptotic emulation into
  `Computational.Profile.execCut`.
* `execCap_reactiveSFEProtocolOfBCBitOT_of_cost`, `isPPT_real_exec_reactiveSFEOfBCBitOT_of_cost`,
  `isPPT_ideal_exec_reactiveSFEOfBCBitOT_of_cost`: steadiness-free real-side `Computational.ExecCap`
  and closed strict-PPT output laws of both untruncated executions.
* `exists_reactiveSFEOfBCBitOT_emulatesOn_of_syncBarrier`: end-to-end existential realization for
  every deterministic polynomial-time transition `F`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  emulation and hybrid composition context, adapted to this library's word-port model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): multi-party Boolean-circuit evaluation
  background.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation
  background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, error bound, and UC profiles -/

/-- Unrouted real-world network word port of `reactiveSFEProtocolOfBCBitOT` (`n ≥ 1`), pairing the
trivial outer `Unit` channel with `authGMWOfBCBitOTRealNetPort n`. -/
noncomputable abbrev reactiveSFEOfBCBitOTNetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfBCBitOTRealNetPort n)

/-- Statically routed real-world network word port of `reactiveSFEProtocolOfBCBitOT` (`n ≥ 1`). -/
noncomputable abbrev reactiveSFEOfBCBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)) :=
  WordPort.sum (reactiveSFEPartyPort n) (reactiveSFEOfBCBitOTNetPort n)

/-- Library construction (no cited definition; intermediate step of `#1212`): computable multi-round
reactive `n`-party SFE protocol composing `reactiveSFEHybrid` with `authGMWWordProtocolOfBCBitOT` at
`reactiveSFECap n cfg C`. Its only ideal subroutines are two separate local instances of
`fMultiBCWord` and local bidirectional `fot Bool`; no shared broadcast transcript remains, while
the synchronous `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort`
barriers of `authGMWWordProtocolOfBCBitOT` remain. -/
@[expose] def reactiveSFEProtocolOfBCBitOT (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) :=
  compose (reactiveSFEHybrid n cfg C)
    (authGMWWordProtocolOfBCBitOT n (reactiveSFECap n cfg C))

/-- Library construction (no cited definition; intermediate step of `#1212`): computable
straight-line dummy-adversary simulator for `reactiveSFEProtocolOfBCBitOT` against `fReactiveSFE`,
layering `reactiveSFESim` over `hybridSim` of `authGMWWordSimOfBCBitOT` at `reactiveSFECap n cfg C`.
Fixed before the control port, adversary, corruption set, environment, and auxiliary-input
sampler. -/
@[expose] def reactiveSFESimOfBCBitOT (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  compSim (reactiveSFESim n cfg C)
    (hybridSim (authGMWWordSimOfBCBitOT n (reactiveSFECap n cfg C)))

/-- External-call-indexed statistical error of `reactiveSFEProtocolOfBCBitOT` when `q` external
calls enter the composition: the outer reactive hybrid is exact, leaving `authGMWOfBCBitOTErr` at
absorbed call count `ucAbsorbBound q (reactiveSFEHybridBudget n cfg C κ)`. -/
@[expose] noncomputable def reactiveSFEOfBCBitOTErr (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfBCBitOTErr n (reactiveSFECap n cfg C) κ
    (ucAbsorbBound q (reactiveSFEHybridBudget n cfg C κ))

/-- Library definition (no cited definition): execution-capped, threshold-free asymptotic source
profile for `reactiveSFEProtocolOfBCBitOT` (`#1212`, `#5293`, `#10521`). Requires
`SteadyAdversaryAdmissible` adversaries and `HasPolyRequestCost` environments (over all reply
sequences), with no separate call-bound clause for any corruption set. -/
@[expose] noncomputable def reactiveSFEOfBCBitOTExecCutSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR where
  network := reactiveSFEOfBCBitOTRealNetPort n
  adversary := SteadyAdversaryAdmissible (reactiveSFEOfBCBitOTRealNetPort n) ctl
  tester _ _ Z := HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z

/-- Library definition (no cited definition): external-call-indexed concrete source profile for
`reactiveSFEProtocolOfBCBitOT`, requiring `SteadyAdversaryAdmissible` adversaries (`#5293`) and
either downward-closed `Cset` or `q` external calls (`ProbOracleComp.IsQueryBounded`, private coins
uncharged) for `absorbAdversary Cset A Z` on the support of `draw κ`. Pairs with uncapped
`reactiveSFECallTarget`. -/
@[expose] def reactiveSFEOfBCBitOTCallSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR ℕ where
  adversary := (reactiveSFEOfBCBitOTExecCutSource n ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- Library definition (no cited definition): `reactiveSFEOfBCBitOTCallSource` restricted to the
tests of `reactiveSFEOfBCBitOTExecCutSource` (`#10521`). Pairs with
`reactiveSFEExecCutCallTarget`. -/
@[expose] def reactiveSFEOfBCBitOTExecCutCallSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR ℕ where
  adversary := (reactiveSFEOfBCBitOTExecCutSource n ctl).Eligible ctl
  tester κ q A Cset Z draw :=
    (reactiveSFEOfBCBitOTExecCutSource n ctl).Tests (reactiveSFEPartyPort n) ctl A Cset Z ∧
      (reactiveSFEOfBCBitOTCallSource n ctl).tester κ q A Cset Z draw

/-- Library definition (no cited definition): `Computational.Profile.execCut` of
`fReactiveSFE n cfg F` with a trivial call index `ℕ`, for external-call-indexed concrete emulation
into the execution-capped ideal target (`#10521`). -/
@[expose] def reactiveSFEExecCutCallTarget (n : ℕ) [NeZero n] (cfg : ReactiveSFEParams)
    (F : ℕ × List Bool → List Bool) {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR ℕ where
  adversary :=
    (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
      (fReactiveSFE n cfg F).toProtocol).Eligible ctl
  tester _ _ S Cset Z _ :=
    (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
      (fReactiveSFE n cfg F).toProtocol).Tests (reactiveSFEPartyPort n) ctl S Cset Z

/-- `dummyAdversary` is eligible in `reactiveSFEOfBCBitOTExecCutSource` (and definitionally in
`reactiveSFEOfBCBitOTCallSource` and `reactiveSFEOfBCBitOTExecCutCallSource`) over
`reactiveSFEOfBCBitOTRealNetPort n`. -/
theorem reactiveSFEOfBCBitOTExecCutSource_eligible_dummy (n : ℕ) [NeZero n] :
    (reactiveSFEOfBCBitOTExecCutSource n (reactiveSFEOfBCBitOTRealNetPort n)).Eligible
      (reactiveSFEOfBCBitOTRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Pointwise statistical bounds, exact `n ≤ 1` simulation, and negligibility -/

section Pointwise

variable (n : ℕ) (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg)
  {F : ℕ × List Bool → List Bool} (κ : ℕ)

private theorem advantage_dummy_eq_absorb
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)))
    (z : List Bool) :
    advantage (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfBCBitOT n cfg C) Cset Z κ z =
      advantage (authGMWWordProtocolOfBCBitOT n (reactiveSFECap n cfg C))
        (fAuthGMWWord n (reactiveSFECap n cfg C)).toProtocol (dummyAdversary n _ _)
        (compSim (authGMWWordSimOfBCBitOT n (reactiveSFECap n cfg C)) (dummyAdversary n _ _))
        Cset (absorbHybrid Cset (reactiveSFEHybrid n cfg C) Z) κ z := by
  rw [advantage_compSim_dummy, ← advantage_compose, advantage, advantage, reactiveSFESimOfBCBitOT,
    ← eval_exec_reactiveSFE_compSim_eq n cfg C κ hCeval]
  rfl

/-- Intermediate step of `#1212` (synchronous barriers retained over two separate local
`fMultiBCWord` instances and local bidirectional `fot Bool`; pull-based word-port model, not ITM UC
[Canetti2020], and neither `Computational.Realizes` nor `Computational.BoundedEmulation`): for every
`n : ℕ` (including `n = 0`), arbitrary circuit family `C`, static corruption set `Cset`, and
environment `Z` making at most `q` external calls (`ProbOracleComp.IsQueryBounded`, private coins
uncharged), the dummy-adversary advantage against `fReactiveSFE n cfg F` is at most
`reactiveSFEOfBCBitOTErr n cfg C κ q`. -/
theorem advantage_reactiveSFEOfBCBitOT_dummy_le (q : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)))
    (z : List Bool) (hq : ProbOracleComp.IsQueryBounded (Z κ z) q) :
    advantage (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfBCBitOT n cfg C) Cset Z κ z ≤
      reactiveSFEOfBCBitOTErr n cfg C κ q := by
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset Z hq
  have hρ : (reactiveSFEHybrid n cfg C κ Cset).IsBounded (reactiveSFEHybridBudget n cfg C κ) :=
    ⟨.pure _ _, isQueryBounded_reactiveSFEHybridHandle n cfg C κ⟩
  refine hle.trans ((advantage_dummy_eq_absorb n cfg C κ hCeval Cset (fun _ _ => prog) z).trans_le
    (advantage_authGMWWordOfBCBitOT_compSim_le _ (dummyAdversary n _ _) Cset _ κ _ z ?_))
  rw [absorbAdversary_dummy]
  exact (Machine.isQueryBounded_link (isBounded_routeCorrupt Cset (isBounded_hybridWrap hρ))
    hprog).of_le fun op => by cases op <;> simp

/-- Intermediate step of `#1212` (same synchronous-barrier model boundary as
`advantage_reactiveSFEOfBCBitOT_dummy_le`): for downward-closed `Cset`, the dummy-adversary
advantage drops to `authGMWOfBitOTBaseErr` with no call bound on `Z` (all `n : ℕ`, including
`n = 0`). -/
theorem advantage_reactiveSFEOfBCBitOT_dummy_le_of_exact
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin n)} (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)))
    (z : List Bool) :
    advantage (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfBCBitOT n cfg C) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (reactiveSFECap n cfg C) κ :=
  (advantage_dummy_eq_absorb n cfg C κ hCeval Cset Z z).trans_le
    (advantage_authGMWWordOfBCBitOT_compSim_le_of_exact _ (dummyAdversary n _ _) hdown _ κ z)

/-- Intermediate step of `#1212` (same synchronous-barrier model boundary as
`advantage_reactiveSFEOfBCBitOT_dummy_le`): general (possibly unbounded) adversary pointwise
advantage bound with `compSim (reactiveSFESimOfBCBitOT n cfg C) A` for at most `q` external calls
(`ProbOracleComp.IsQueryBounded`, private coins uncharged; all `n : ℕ`, including `n = 0`). -/
theorem advantage_reactiveSFEOfBCBitOT_compSim_le (q : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfBCBitOT n cfg C) A) Cset Z κ z ≤
      reactiveSFEOfBCBitOTErr n cfg C κ q :=
  (advantage_compSim ..).trans_le
    (advantage_reactiveSFEOfBCBitOT_dummy_le n cfg C κ q hCeval Cset _ z hq)

/-- Intermediate step of `#1212` (same synchronous-barrier model boundary as
`advantage_reactiveSFEOfBCBitOT_dummy_le`): general-adversary call-independent advantage bound for
downward-closed `Cset` (all `n : ℕ`, including `n = 0`). -/
theorem advantage_reactiveSFEOfBCBitOT_compSim_le_of_exact
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfBCBitOT n cfg C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (reactiveSFECap n cfg C) κ :=
  (advantage_compSim ..).trans_le
    (advantage_reactiveSFEOfBCBitOT_dummy_le_of_exact n cfg C κ hCeval hdown _ z)

/-- Intermediate step of `#1212` (same synchronous-barrier model boundary as
`advantage_reactiveSFEOfBCBitOT_dummy_le`): when `Cset = ∅ ∨ Cset = Finset.univ`, only the
`pairCount n` committed-AND soundness terms remain, with no call bound on `A` or `Z` (all `n : ℕ`).
Exact simulation is not claimed for `n ≥ 2`. -/
theorem advantage_reactiveSFEOfBCBitOT_compSim_le_of_empty_or_univ
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfBCBitOT n cfg C) A) Cset Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (reactiveSFECap n cfg C)) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  ((advantage_compSim ..).trans
    (advantage_dummy_eq_absorb n cfg C κ hCeval Cset (absorbAdversary Cset A Z) z)).trans_le
    (advantage_authGMWWordOfBCBitOT_compSim_le_of_empty_or_univ _ (dummyAdversary n _ _) hCset _ κ
      z)

variable {n}

/-- Intermediate step of `#1212` (same synchronous-barrier model boundary as
`advantage_reactiveSFEOfBCBitOT_dummy_le`): for `n ≤ 1` (`n = 0` or `n = 1`, where
`pairCount n = 0`), simulation of `dummyAdversary` by `reactiveSFESimOfBCBitOT n cfg C` is exact for
every `Cset`, `Z`, `κ`, and `z`. -/
theorem eval_exec_reactiveSFEOfBCBitOT_dummy_eq_of_le_one (hn : n ≤ 1)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)))
    (z : List Bool) :
    (exec (reactiveSFEProtocolOfBCBitOT n cfg C) (dummyAdversary n _ _) Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol
        (reactiveSFESimOfBCBitOT n cfg C) Cset Z κ z).eval := by
  rw [reactiveSFEProtocolOfBCBitOT, exec_compose_dummy,
    eval_exec_authGMWWordOfBCBitOT_dummy_eq_of_le_one hn, ← eval_exec_compose_hybridSim,
    reactiveSFESimOfBCBitOT]
  exact eval_exec_reactiveSFE_compSim_eq n cfg C κ hCeval _ Cset Z z

/-- Intermediate step of `#1212` (same synchronous-barrier model boundary as
`advantage_reactiveSFEOfBCBitOT_dummy_le`): for `n ≤ 1` (`n = 0` or `n = 1`), simulation of every
(possibly unbounded) adversary `A` by `compSim (reactiveSFESimOfBCBitOT n cfg C) A` is exact. -/
theorem eval_exec_reactiveSFEOfBCBitOT_eq_of_le_one (hn : n ≤ 1)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveSFEProtocolOfBCBitOT n cfg C) A Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfBCBitOT n cfg C) A) Cset Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compSim]
  exact eval_exec_reactiveSFEOfBCBitOT_dummy_eq_of_le_one cfg C κ hn hCeval Cset _ z

end Pointwise

/-- `reactiveSFEOfBCBitOTErr n cfg C κ (q κ)` is negligible for every `n : ℕ` (including `n = 0` and
`cfg.maxRounds κ = 0`) whenever `reactiveSFECap n cfg C` and `q` are `PolynomiallyBounded`. -/
theorem negligible_reactiveSFEOfBCBitOTErr (n : ℕ) {cfg : ReactiveSFEParams} {q : ℕ → ℕ}
    (C : ReactiveSFECircuitFamily n cfg)
    (hcap : PolynomiallyBounded (reactiveSFECap n cfg C)) (hq : PolynomiallyBounded q) :
    Negligible (fun κ => reactiveSFEOfBCBitOTErr n cfg C κ (q κ)) := by
  have hb : PolynomiallyBounded (reactiveSFEHybridBudget n cfg C) :=
    (((PolynomiallyBounded.const 2).mul hcap).add (.const n)).mono_of_le fun κ => by
      by_cases hR : cfg.maxRounds κ = 0
      · simp [reactiveSFEHybridBudget, hR]
      · have hmul := Nat.le_mul_of_pos_left
          (reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code) (Nat.pos_of_ne_zero hR)
        simp only [reactiveSFEHybridBudget, reactiveSFECap, hR, ↓reduceIte,
          reactiveSFECodeStride_eq, Nat.mul_add, Nat.mul_one] at hmul ⊢
        omega
  refine negligible_authGMWOfBCBitOTErr n hcap ?_
  unfold ucAbsorbBound
  fun_prop

/-! ### Uniform strict PPT, concrete and `Profile.execCut` emulation, and closed output laws -/

section Efficient

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)

include hR hwS hwI hC

/-- `reactiveSFEProtocolOfBCBitOT n cfg C` is uniform strict PPT for fixed `n ≥ 1`. -/
theorem reactiveSFEProtocolOfBCBitOT_isPPT :
    (reactiveSFEProtocolOfBCBitOT n cfg C).IsPPT
      (reactiveSFEPartyPort n) (reactiveSFEOfBCBitOTNetPort n) :=
  reactiveSFEHybrid_isPPT_compose n C (ComputableInPolyTime.unary_to_binary.comp hR) hwS hwI hC
    (authGMWWordProtocolOfBCBitOT_isPPT n
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC))

/-- `reactiveSFESimOfBCBitOT n cfg C` is uniform strict PPT for fixed `n ≥ 1`. -/
theorem reactiveSFESimOfBCBitOT_isPPT :
    (reactiveSFESimOfBCBitOT n cfg C).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveSFEOfBCBitOTRealNetPort n) :=
  isPPT_compSim_reactiveSFESim n C hR hwS hwI hC _
    ((authGMWWordSimOfBCBitOT_isPPT n
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC)).hybridSim
        (reactiveSFEPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit))

/-- Every `SteadyAdversaryAdmissible` adversary `A` (`#5293`) composes with
`reactiveSFESimOfBCBitOT` to a uniform strict-PPT simulator over `reactiveSFEIdealNetPort n`. -/
theorem isPPT_compSim_reactiveSFESimOfBCBitOT {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (reactiveSFEOfBCBitOTRealNetPort n) ctl A) :
    (compSim (reactiveSFESimOfBCBitOT n cfg C) A).IsPPT (reactiveSFEIdealNetPort n) ctl :=
  hA.isPPT_compSim (reactiveSFESimOfBCBitOT_isPPT n C hR hwS hwI hC)

/-- Real-side `Computational.ExecCap` of `reactiveSFEProtocolOfBCBitOT` for every strict-PPT,
`AdversaryRequestCostBounded` adversary `A` (no steadiness needed) and every `HasPolyRequestCost`
environment `Z` (no `Environment.IsPPT` or call bound needed; `#10521`). -/
theorem execCap_reactiveSFEProtocolOfBCBitOT_of_cost {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfBCBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBCBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveSFEOfBCBitOTNetPort n) ctl
      (reactiveSFEProtocolOfBCBitOT n cfg C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveSFEProtocolOfBCBitOT_isPPT n C hR hwS hwI hC) hA hcostA Cset Z hZ

/-- Uniform closed strict-PPT output law for the untruncated real execution of
`reactiveSFEProtocolOfBCBitOT n cfg C`, requiring only `Adversary.IsPPT` and
`AdversaryRequestCostBounded` (no `SteadyAdversaryAdmissible`, no call bound; `#10521`). -/
theorem isPPT_real_exec_reactiveSFEOfBCBitOT_of_cost {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfBCBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBCBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (reactiveSFEProtocolOfBCBitOT n cfg C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveSFEProtocolOfBCBitOT_isPPT n C hR hwS hwI hC) hA hcostA Cset hZ hcostZ

variable {F : ℕ × List Bool → List Bool}
  (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)

include hCeval

/-- Intermediate synchronous-barrier step of `#1212` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool` (`SteadyAdversaryAdmissible` source `#5293`, uncapped
`reactiveSFECallTarget` `#10521`, not ITM UC [Canetti2020]): external-call-indexed
`Computational.ConcreteWitness` with error `reactiveSFEOfBCBitOTErr n cfg C`. -/
theorem reactiveSFEOfBCBitOT_concreteWitness_of_syncBarrier
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR}
    (hA : (reactiveSFEOfBCBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (reactiveSFEOfBCBitOTCallSource n ctl) (reactiveSFECallTarget n ctl)
      (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfBCBitOT n cfg C) A)
      (fun _ q => q) (reactiveSFEOfBCBitOTErr n cfg C) where
  eligible := ⟨isPPT_compSim_reactiveSFESimOfBCBitOT n C hR hwS hwI hC hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hdown => (advantage_reactiveSFEOfBCBitOT_compSim_le_of_exact n cfg C κ (hCeval κ) A
        hdown Z z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_reactiveSFEOfBCBitOT_compSim_le n cfg C κ q (hCeval κ) A Cset Z z
        (hq z hz)

/-- Intermediate synchronous-barrier step of `#1212` (same restrictions as
`reactiveSFEOfBCBitOT_concreteWitness_of_syncBarrier`; uncapped `reactiveSFECallTarget` `#10521`,
not ITM UC [Canetti2020]): external-call-indexed `Computational.ConcreteEmulates` of
`fReactiveSFE n cfg F` with adversary-uniform error `reactiveSFEOfBCBitOTErr n cfg C`. -/
theorem reactiveSFEOfBCBitOT_concreteEmulates_of_syncBarrier
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (reactiveSFEOfBCBitOTCallSource n ctl) (reactiveSFECallTarget n ctl)
      (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
      (fun _ q => q) (reactiveSFEOfBCBitOTErr n cfg C) :=
  fun _ hA =>
    ⟨_, reactiveSFEOfBCBitOT_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA⟩

/-- Intermediate synchronous-barrier step of `#1212` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool` (`SteadyAdversaryAdmissible` source `#5293`,
`HasPolyRequestCost` environments, execution-capped `reactiveSFEExecCutCallTarget` `#10521`, not ITM
UC [Canetti2020]): external-call-indexed `Computational.ConcreteWitness` into
`reactiveSFEExecCutCallTarget`. -/
theorem reactiveSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR}
    (hA : (reactiveSFEOfBCBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (reactiveSFEOfBCBitOTExecCutCallSource n ctl) (reactiveSFEExecCutCallTarget n cfg F ctl)
      (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfBCBitOT n cfg C) A)
      (fun _ q => q) (reactiveSFEOfBCBitOTErr n cfg C) :=
  have w := reactiveSFEOfBCBitOT_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA
  { eligible := w.eligible
    carry := fun _ _ Cset _ _ ⟨⟨hZ, hcost⟩, _⟩ => ⟨hZ, execCap_fReactiveSFE_of_cost n cfg F
      (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded w.eligible.1 Cset hcost⟩
    bound := fun κ q Cset Z draw h => w.bound κ q Cset Z draw h.2 }

/-- Intermediate synchronous-barrier step of `#1212` (same restrictions as
`reactiveSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier`; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): external-call-indexed
`Computational.ConcreteEmulates` of `fReactiveSFE n cfg F` into `reactiveSFEExecCutCallTarget`. -/
theorem reactiveSFEOfBCBitOT_execCut_concreteEmulates_of_syncBarrier
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (reactiveSFEOfBCBitOTExecCutCallSource n ctl) (reactiveSFEExecCutCallTarget n cfg F ctl)
      (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
      (fun _ q => q) (reactiveSFEOfBCBitOTErr n cfg C) :=
  fun _ hA =>
    ⟨_, reactiveSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA⟩

/-- Intermediate synchronous-barrier step of `#1212` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool` (`SteadyAdversaryAdmissible` source `#5293`,
`HasPolyRequestCost` environments with no call bound `#10521`, not ITM UC [Canetti2020]): designated
asymptotic `Computational.Witness` pairing every eligible `A` with
`compSim (reactiveSFESimOfBCBitOT n cfg C) A` into `Computational.Profile.execCut`. -/
theorem reactiveSFEOfBCBitOT_execCut_admissible_witness_of_syncBarrier
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR}
    (hA : (reactiveSFEOfBCBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfBCBitOTExecCutSource n ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfBCBitOT n cfg C) A) := by
  have w :=
    reactiveSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA
  refine ⟨w.eligible, fun Cset _ hZ => ⟨hZ.1, execCap_fReactiveSFE_of_cost n cfg F
      (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded w.eligible.1 Cset hZ.2⟩,
    fun Cset Z hZ draw hdraw => ?_⟩
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n) (reactiveSFEOfBCBitOTRealNetPort n)
      ctl hA.2.requestCostBounded Cset Z hZ.2) hdraw
  exact negligible_of_le (negligible_reactiveSFEOfBCBitOTErr n C
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded hq)
    fun κ => w.bound κ (q κ) Cset Z draw ⟨hZ, .inr (hcalls κ)⟩

/-- Intermediate synchronous-barrier step of `#1212` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool` (`HasPolyRequestCost` environments with no call bound
`#10521`, no `SteadyAdversaryAdmissible` premise, not ITM UC [Canetti2020]):
`reactiveSFESimOfBCBitOT n cfg C` directly simulates `dummyAdversary` into
`Computational.Profile.execCut`. -/
theorem reactiveSFEOfBCBitOT_execCut_dummy_witness_of_syncBarrier :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfBCBitOTRealNetPort n)
      (reactiveSFEOfBCBitOTExecCutSource n (reactiveSFEOfBCBitOTRealNetPort n))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
        (reactiveSFEOfBCBitOTRealNetPort n) (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfBCBitOT n cfg C) :=
  have hS := reactiveSFESimOfBCBitOT_isPPT n C hR hwS hwI hC
  have w := reactiveSFEOfBCBitOT_execCut_admissible_witness_of_syncBarrier n C hR hwS hwI hC hCeval
    (reactiveSFEOfBCBitOTRealNetPort n) (reactiveSFEOfBCBitOTExecCutSource_eligible_dummy n)
  ⟨⟨hS, trivial⟩,
    fun Cset _ hZ => ⟨hZ.1, execCap_fReactiveSFE_of_cost n cfg F
      (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded hS Cset hZ.2⟩,
    fun Cset Z hZ => (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate synchronous-barrier step of `#1212` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool` (`SteadyAdversaryAdmissible` source `#5293`,
`HasPolyRequestCost` environments `#10521`; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): asymptotic uniform strict-PPT
`Computational.EmulatesOn` of `fReactiveSFE n cfg F` into `Computational.Profile.execCut` for every
fixed `n ≥ 1` and every static corruption set. -/
theorem reactiveSFEOfBCBitOT_emulatesOn_execCut_admissible_of_syncBarrier
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfBCBitOTExecCutSource n ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol :=
  fun _ hA => ⟨_, reactiveSFEOfBCBitOT_execCut_admissible_witness_of_syncBarrier n C hR hwS hwI hC
    hCeval ctl hA⟩

/-- Uniform closed strict-PPT output law for the untruncated ideal execution of
`fReactiveSFE n cfg F` with `compSim (reactiveSFESimOfBCBitOT n cfg C) A`, requiring only
`Adversary.IsPPT` and `AdversaryRequestCostBounded` (no `SteadyAdversaryAdmissible`, no call bound,
and no separate computability premise on `F`; `#10521`). -/
theorem isPPT_ideal_exec_reactiveSFEOfBCBitOT_of_cost {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfBCBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBCBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfBCBitOT n cfg C) A) Cset Z κ z) :=
  let hS := reactiveSFESimOfBCBitOT_isPPT n C hR hwS hwI hC
  let hcaps := execCap_fReactiveSFE_of_cost n cfg
    (fun p => Cslib.Complexity.evalCircuitOutputs (C p.1).code p.2)
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded hS Cset
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveSFEOfBCBitOTRealNetPort n) ctl hcostA Cset Z hcostZ)
  (isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort)
    (fReactiveSFECircuitFamily_isPPT n C (by polytime) hwS (by polytime) hC).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hcaps.1 hcaps.2).congr fun κ z =>
      (congrArg ProbComp.eval (exec_compSim ..)).symm.trans
        (eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE (C := C) κ (hCeval κ) _ Cset Z z)

end Efficient

/-! ### Headline existential theorem for polynomial-time reactive transitions -/

/-- Intermediate synchronous-barrier step toward `#1212`, `#5285`, and `#10521` (falls short of
unrestricted `Computational.Realizes`, `Computational.BoundedEmulation`, a point-to-point-channel
realization, and ITM UC [Canetti2020]): **multi-round reactive polynomial-time `n`-party SFE over
explicit local broadcast `fMultiBCWord` and local bidirectional `fot Bool`**, with no shared
broadcast transcript, deterministic transition `F`, fixed `n ≥ 1`, threshold-free static
corruption, single session, corruption-gated abort, retained `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` barriers, inline authenticated
point-to-point channels, `SteadyAdversaryAdmissible` adversaries (`#5293`), `HasPolyRequestCost`
environments (`#10521`), and zero computational hardness assumptions.

For every deterministic polynomial-time transition `F` and unary-computable `maxRounds`, `wState`,
`wIn`, and `wOut`, there exists a uniform transition-circuit family `C` (chosen before `ctl`, `A`,
`Cset`, `Z`, and `draw`) computing `F`'s padded output bits such that
`reactiveSFEProtocolOfBCBitOT n cfg C` is uniform strict PPT, has negligible
`reactiveSFEOfBCBitOTErr` on every polynomial external-call schedule, admits the direct dummy
witness `reactiveSFESimOfBCBitOT n cfg C`, emulates `fReactiveSFE n cfg F` into
`Computational.Profile.execCut` over every control port and static corruption set, meets the
execution-capped external-call-indexed concrete error bound (into `reactiveSFEExecCutCallTarget`),
and has uniform closed strict-PPT real and ideal output laws. -/
theorem exists_reactiveSFEOfBCBitOT_emulatesOn_of_syncBarrier (n : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n cfg,
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      (reactiveSFEProtocolOfBCBitOT n cfg C).IsPPT
        (reactiveSFEPartyPort n) (reactiveSFEOfBCBitOTNetPort n) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => reactiveSFEOfBCBitOTErr n cfg C κ (q κ)) ∧
      Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfBCBitOTRealNetPort n)
        (reactiveSFEOfBCBitOTExecCutSource n (reactiveSFEOfBCBitOTRealNetPort n))
        (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
          (reactiveSFEOfBCBitOTRealNetPort n) (fReactiveSFE n cfg F).toProtocol)
        (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfBCBitOT n cfg C) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
          (reactiveSFEOfBCBitOTExecCutSource n ctl)
          (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
            (fReactiveSFE n cfg F).toProtocol)
          (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol ∧
        ∀ A, (reactiveSFEOfBCBitOTExecCutSource n ctl).Eligible ctl A →
          Computational.ConcreteWitness (reactiveSFEOfBCBitOTExecCutCallSource n ctl)
            (reactiveSFEExecCutCallTarget n cfg F ctl)
            (reactiveSFEProtocolOfBCBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol A
            (compSim (reactiveSFESimOfBCBitOT n cfg C) A) (fun _ q => q)
            (reactiveSFEOfBCBitOTErr n cfg C) ∧
          ∀ Cset Z, (reactiveSFEOfBCBitOTExecCutSource n ctl).Tests
              (reactiveSFEPartyPort n) ctl A Cset Z →
            IsPPT encBool (fun κ z => exec (reactiveSFEProtocolOfBCBitOT n cfg C) A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
              (compSim (reactiveSFESimOfBCBitOT n cfg C) A) Cset Z κ z) := by
  obtain ⟨C, hcode, hCeval⟩ := exists_reactiveSFECircuitFamily n hwS hwI hwO hF
  have hcap := (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hcode).polynomiallyBounded
  exact ⟨C, hcode, hCeval, reactiveSFEProtocolOfBCBitOT_isPPT n C hR hwS hwI hcode,
    fun _ hq => negligible_reactiveSFEOfBCBitOTErr n C hcap hq,
    reactiveSFEOfBCBitOT_execCut_dummy_witness_of_syncBarrier n C hR hwS hwI hcode hCeval,
    fun ctl => ⟨reactiveSFEOfBCBitOT_emulatesOn_execCut_admissible_of_syncBarrier n C hR hwS hwI
        hcode hCeval ctl,
      fun _ hA => ⟨reactiveSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier n C hR hwS hwI hcode
          hCeval ctl hA,
        fun Cset _ hZ =>
          ⟨isPPT_real_exec_reactiveSFEOfBCBitOT_of_cost n C hR hwS hwI hcode hA.1
              hA.2.requestCostBounded Cset hZ.1 hZ.2,
            isPPT_ideal_exec_reactiveSFEOfBCBitOT_of_cost n C hR hwS hwI hcode hCeval hA.1
              hA.2.requestCostBounded Cset hZ.1 hZ.2⟩⟩⟩⟩

/-! ### Inline non-vacuity, boundary, and echo-doubling witnesses -/

-- Closed 3-party 2-round rotating-state circuit family: `EmulatesOn` into `Profile.execCut` for
-- `fReactiveSFECircuitFamily` and concrete advantage `< 1/2` at `κ = 64` for non-downward-closed
-- dishonest majority `{1, 2}` and 4 external calls.
private example :
    let cfg : ReactiveSFEParams := ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let C : ReactiveSFECircuitFamily 3 cfg := fun _ =>
      { size := 0, program := .empty,
        outputs := fun j => .input ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ }
    let pp := reactiveSFEPartyPort 3
    let np := reactiveSFEOfBCBitOTRealNetPort 3
    Computational.EmulatesOn pp np (reactiveSFEOfBCBitOTExecCutSource 3 np)
      (Computational.Profile.execCut pp (reactiveSFEBackPort 3) np
        (fReactiveSFECircuitFamily 3 cfg C).toProtocol)
      (reactiveSFEProtocolOfBCBitOT 3 cfg C) (fReactiveSFECircuitFamily 3 cfg C).toProtocol ∧
    ∀ Z z, ProbOracleComp.IsQueryBounded (Z 64 z) 4 →
      advantage (reactiveSFEProtocolOfBCBitOT 3 cfg C)
        (fReactiveSFECircuitFamily 3 cfg C).toProtocol (dummyAdversary 3 _ _)
        (reactiveSFESimOfBCBitOT 3 cfg C) {1, 2} Z 64 z < 2⁻¹ := by
  intro cfg C pp np
  refine ⟨reactiveSFEOfBCBitOT_emulatesOn_execCut_admissible_of_syncBarrier 3 C (.const 2)
      (.const 1) (.const 1) (.const (C 0).code) (reactiveSFECircuitFamily_eval_eq C) np,
    fun Z z hq => (advantage_reactiveSFEOfBCBitOT_dummy_le 3 cfg C 64 4
      (reactiveSFECircuitFamily_eval_eq C 64) {1, 2} Z z hq).trans_lt ?_⟩
  have hp : (pairList 3).length = 3 := by decide
  simp only [reactiveSFEOfBCBitOTErr, reactiveSFECap, reactiveSFEHybridBudget,
    reactiveSFECodeStride_eq, authGMWOfBCBitOTErr, hComMulBitOTOTErr, hComMulOTErr, hComMulOTCalls,
    hComMulBitOTSlotSimBudget, authGMWBCHybridBudget, authGMWHybridBudget, ucAbsorbBound,
    authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr, hComMulOfHCom2Err,
    authGMWWordErr, authGMWMultiCap, authGMWPairCap, mpGMWMultiStride, mpGMWPairStride, mulExtCap,
    mulSlotStride, mulCheckReps, mulOTLen, pairCount, cfg, C, hp]
  norm_num

-- Closed growing-round, growing-width (`κ + 1`) compilation of `Prod.snd` for 3 parties.
private example :
    let gCfg : ReactiveSFEParams := ⟨(· + 1), (· + 1), (· + 1), (· + 1)⟩
    let pp := reactiveSFEPartyPort 3
    ∃ Cg : ReactiveSFECircuitFamily 3 gCfg,
      Computational.EmulatesOn pp dynEchoBitsPort
        (reactiveSFEOfBCBitOTExecCutSource 3 dynEchoBitsPort)
        (Computational.Profile.execCut pp (reactiveSFEBackPort 3) dynEchoBitsPort
          (fReactiveSFE 3 gCfg Prod.snd).toProtocol)
        (reactiveSFEProtocolOfBCBitOT 3 gCfg Cg) (fReactiveSFE 3 gCfg Prod.snd).toProtocol := by
  have hg : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary := by realize_ppt
  obtain ⟨Cg, _, _, _, _, _, hCg⟩ := exists_reactiveSFEOfBCBitOT_emulatesOn_of_syncBarrier 3
    (cfg := ⟨(· + 1), (· + 1), (· + 1), (· + 1)⟩) hg hg hg hg (.snd encUnary encBits)
  exact ⟨Cg, (hCg dynEchoBitsPort).1⟩

/-- One-query environment polling party `0` at round `0` and combining the reply with `z.headD`. -/
private def exProbeEnv (n : ℕ) [NeZero n] {AdvQ AdvR : Type} :
    Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR := fun _ z => do
  let o ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inl (0, .query 0))
  pure (o.isSome || z.headD false)

private theorem exProbeEnv_isPPT_and_cost (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    (exProbeEnv n (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT (reactiveSFEPartyPort n) ctl ∧
      HasPolyRequestCost (reactiveSFEPartyPort n) ctl (exProbeEnv n) := by
  let pp := reactiveSFEPartyPort n
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have _ := pp.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      (pp.replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  refine ⟨((IsOraclePPTOn.query_take (Operation := (WordInterface.exec pp ctl).Channel) (.inl ())
    (.const (pp.query (0, .query 0))) hlim).bind_with
    (second := fun e u => pure ((pp.replyDecoder.decode u).isSome || e.aux.headD false))
    hfin.isOraclePPTOn).congr fun _ _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [exProbeEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.elim_inl]
      rfl),
    ⟨fun _ => 0 + (WordInterface.exec pp ctl).requestCost (.inr (.inl (0, .query 0))),
      .const _, fun _ _ => .liftBind _ _ 0 fun _ => .pure _ 0⟩⟩

-- Positive non-vacuity of `ExecCut` source/target profiles on a 3-party growing-round instance at
-- dishonest majority `{1, 2}` with `dummyAdversary`, growing sampler `encUnary`, and `exProbeEnv`.
private example :
    let cfg : ReactiveSFEParams := ⟨(· + 1), fun _ => 1, fun _ => 1, fun _ => 1⟩
    let C : ReactiveSFECircuitFamily 3 cfg := fun _ => ⟨.empty, .input⟩
    let F := fun p : ℕ × List Bool => Cslib.Complexity.evalCircuitOutputs (C p.1).code p.2
    let np := reactiveSFEOfBCBitOTRealNetPort 3
    let D := dummyAdversary 3 _ _
    let π := reactiveSFEProtocolOfBCBitOT 3 cfg C
    let S := compSim (reactiveSFESimOfBCBitOT 3 cfg C) D
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (∀ κ, (reactiveSFEOfBCBitOTExecCutCallSource 3 np).tester κ 1 D {1, 2} (exProbeEnv 3) draw ∧
      (reactiveSFEExecCutCallTarget 3 cfg F np).tester κ 1 S {1, 2} (exProbeEnv 3) draw) ∧
    Computational.ExecCap (reactiveSFEPartyPort 3) (reactiveSFEOfBCBitOTNetPort 3) np
      π D {1, 2} (exProbeEnv 3) ∧
    IsPPT encBool (fun κ z => exec π D {1, 2} (exProbeEnv 3) κ z) ∧
    IsPPT encBool (fun κ z =>
      exec (fReactiveSFECircuitFamily 3 cfg C).toProtocol S {1, 2} (exProbeEnv 3) κ z) := by
  intro cfg C F np D π S draw
  have hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary := by realize_ppt
  have hD := reactiveSFEOfBCBitOTExecCutSource_eligible_dummy 3
  obtain ⟨hZ, hcost⟩ := exProbeEnv_isPPT_and_cost 3 np
  have ht (κ : ℕ) : (reactiveSFEOfBCBitOTExecCutCallSource 3 np).tester κ 1 D {1, 2}
      (exProbeEnv 3) draw := ⟨⟨hZ, hcost⟩, .inr fun _ _ => by
    rw [absorbAdversary_dummy]
    exact .liftBind _ _ 0 fun _ => .pure _ 0⟩
  have hw := reactiveSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier 3 C hR (.const 1)
    (.const 1) (.const (C 0).code) (F := F) (reactiveSFECircuitFamily_eval_eq C) np hD
  exact ⟨fun κ => ⟨ht κ, hw.carry κ 1 {1, 2} (exProbeEnv 3) draw (ht κ)⟩,
    execCap_reactiveSFEProtocolOfBCBitOT_of_cost 3 C hR (.const 1) (.const 1) (.const (C 0).code)
      hD.1 hD.2.requestCostBounded {1, 2} hcost,
    isPPT_real_exec_reactiveSFEOfBCBitOT_of_cost 3 C hR (.const 1) (.const 1) (.const (C 0).code)
      hD.1 hD.2.requestCostBounded {1, 2} hZ hcost,
    isPPT_ideal_exec_reactiveSFEOfBCBitOT_of_cost 3 C hR (.const 1) (.const 1) (.const (C 0).code)
      (reactiveSFECircuitFamily_eval_eq C) hD.1 hD.2.requestCostBounded {1, 2} hZ hcost⟩

-- External-call-budget sharpness: downward-closed `{0}` admits `exProbeEnv` at `q = 0`, while
-- non-downward-closed `{1}` admits it at `q = 1` and rejects it at `q = 0`.
private example :
    let np := reactiveSFEOfBCBitOTRealNetPort 2
    let draw : Computational.Sampler := fun _ => pure []
    (reactiveSFEOfBCBitOTCallSource 2 np).tester 0 0 (dummyAdversary 2 _ _) {0} (exProbeEnv 2)
      draw ∧
    (reactiveSFEOfBCBitOTCallSource 2 np).tester 0 1 (dummyAdversary 2 _ _) {1} (exProbeEnv 2)
      draw ∧
    ¬ (reactiveSFEOfBCBitOTCallSource 2 np).tester 0 0 (dummyAdversary 2 _ _) {1} (exProbeEnv 2)
      draw := by
  refine ⟨.inl (by decide), .inr fun _ _ => ?_, ?_⟩
  · rw [absorbAdversary_dummy]
    exact .liftBind _ _ 0 fun _ => .pure _ 0
  · rintro (hdc | hle)
    · exact absurd (hdc 0 1 (by decide) (by simp)) (by decide)
    · have hq := hle [] (by simp)
      rw [absorbAdversary_dummy] at hq
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp hq).1 (by simp)

-- Boundary cases: exact `n = 0` (`maxRounds = 0`) and `n = 1` (`wState = 0`) simulation, `n = 0`
-- negligibility, and call-free `Cset = ∅` / `Finset.univ` bounds `< 1/2` at `n = 3`, `κ = 64`.
private example :
    let zCfg : ReactiveSFEParams := ⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let C0 : ReactiveSFECircuitFamily 0 zCfg := fun _ => ⟨.empty, .input⟩
    let sCfg : ReactiveSFEParams := ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 1⟩
    let C1 : ReactiveSFECircuitFamily 1 sCfg := fun _ => ⟨.empty, .input⟩
    let C3 : ReactiveSFECircuitFamily 3 sCfg := fun _ => ⟨.empty, .input⟩
    (∀ Z κ z, (exec (reactiveSFEProtocolOfBCBitOT 0 zCfg C0) (dummyAdversary 0 _ _) ∅ Z κ z).eval =
      (exec (fReactiveSFECircuitFamily 0 zCfg C0).toProtocol
        (reactiveSFESimOfBCBitOT 0 zCfg C0) ∅ Z κ z).eval) ∧
    Negligible (fun κ => reactiveSFEOfBCBitOTErr 0 zCfg C0 κ (κ + 1)) ∧
    (∀ Cset Z κ z,
      (exec (reactiveSFEProtocolOfBCBitOT 1 sCfg C1) (dummyAdversary 1 _ _) Cset Z κ z).eval =
      (exec (fReactiveSFECircuitFamily 1 sCfg C1).toProtocol
        (reactiveSFESimOfBCBitOT 1 sCfg C1) Cset Z κ z).eval) ∧
    (∀ Cset, Cset = ∅ ∨ Cset = Finset.univ → ∀ Z z,
      advantage (reactiveSFEProtocolOfBCBitOT 3 sCfg C3)
        (fReactiveSFECircuitFamily 3 sCfg C3).toProtocol (dummyAdversary 3 _ _)
        (compSim (reactiveSFESimOfBCBitOT 3 sCfg C3) (dummyAdversary 3 _ _))
        Cset Z 64 z < 2⁻¹) := by
  intro zCfg C0 sCfg C1 C3
  refine ⟨fun Z κ z => eval_exec_reactiveSFEOfBCBitOT_dummy_eq_of_le_one zCfg C0 κ zero_le_one
      (reactiveSFECircuitFamily_eval_eq C0 κ) ∅ Z z,
    negligible_reactiveSFEOfBCBitOTErr 0 C0
      ((PolynomiallyBounded.const 0).mono_of_le fun _ => by simp [reactiveSFECap, zCfg])
      (PolynomiallyBounded.id.add (.const 1)),
    fun Cset Z κ z => eval_exec_reactiveSFEOfBCBitOT_dummy_eq_of_le_one sCfg C1 κ le_rfl
      (reactiveSFECircuitFamily_eval_eq C1 κ) Cset Z z,
    fun Cset hC Z z => (advantage_reactiveSFEOfBCBitOT_compSim_le_of_empty_or_univ 3 sCfg C3 64
      (reactiveSFECircuitFamily_eval_eq C3 64) _ hC Z z).trans_lt ?_⟩
  have hp : (pairList 3).length = 3 := by decide
  simp only [reactiveSFECap, reactiveSFECodeStride_eq, authGMWPairCap, mpGMWPairStride, mulExtCap,
    mulSlotStride, mulCheckReps, mulOTLen, pairCount, sCfg, C3, hp]
  norm_num

-- Sharp `#10521` echo-doubling separation: `(dynDoublingAdv, dynFeedbackEnv)` is admitted by
-- `Profile.all` and `reactiveSFEOfBCBitOTCallSource` (`q = 0`, reaching `reactiveSFECallTarget`),
-- yet rejected by `Profile.execCut` and `reactiveSFEOfBCBitOTExecCutSource`, and cannot reach
-- `reactiveSFEExecCutCallTarget` via any `ConcreteWitness`.
open Computational in
private example : ∀ Cset : Finset (Fin 2),
    let cfg : ReactiveSFEParams := ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let C : ReactiveSFECircuitFamily 2 cfg := fun _ => ⟨.empty, .input⟩
    let F := fun p : ℕ × List Bool => Cslib.Complexity.evalCircuitOutputs (C p.1).code p.2
    let pp := reactiveSFEPartyPort 2
    let bp := dynEchoBitsPort
    let A := dynDoublingAdv 2 _ _
    let Z := dynFeedbackEnv 2 ReactiveSFEInput (SFEOutput (List Bool))
    let S := compSim (reactiveSFESimOfBCBitOT 2 cfg C) A
    let π := reactiveSFEProtocolOfBCBitOT 2 cfg C
    let idL := (fReactiveSFE 2 cfg F).toProtocol
    let cs := reactiveSFEOfBCBitOTCallSource 2 bp
    let es := reactiveSFEOfBCBitOTExecCutSource 2 bp
    es.Eligible bp A ∧ (Profile.all (reactiveSFEOfBCBitOTRealNetPort 2)).Tests pp bp A Cset Z ∧
    cs.tester 0 0 A Cset Z (fun _ => pure []) ∧
    ConcreteWitness cs (reactiveSFECallTarget 2 bp) π idL A S (fun _ q => q)
      (reactiveSFEOfBCBitOTErr 2 cfg C) ∧
    ¬ (Profile.execCut pp (reactiveSFEBackPort 2) bp idL).Tests pp bp S Cset Z ∧
    ¬ es.Tests pp bp A Cset Z ∧
    ∀ Φ ε, ¬ ConcreteWitness cs (reactiveSFEExecCutCallTarget 2 cfg F bp) π idL A S Φ ε := by
  intro Cset cfg C F pp bp A Z S π idL cs es
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hA : es.Eligible bp A := ⟨dynDoublingAdv_isPPT 2 _, dynDoublingAdv_steady 2 _⟩
  have hq0 : cs.tester 0 0 A Cset Z (fun _ => pure []) := .inr fun _ _ => .pure _ 0
  have hnoS := not_adversaryCap_dynFeedbackEnv pp (reactiveSFEIdealNetPort 2) (T := S) Cset
    fun _ _ ⟨⟨⟩, sD⟩ => ⟨(PUnit.unit, sD), rfl⟩
  have hw := reactiveSFEOfBCBitOT_execCut_admissible_witness_of_syncBarrier 2 C h1 h1 h1
    (.const (C 0).code) (F := F) (reactiveSFECircuitFamily_eval_eq C) bp hA
  exact ⟨hA, ⟨dynFeedbackEnv_isPPT pp, trivial⟩, hq0,
    reactiveSFEOfBCBitOT_concreteWitness_of_syncBarrier 2 C h1 h1 h1 (.const (C 0).code)
      (reactiveSFECircuitFamily_eval_eq C) bp hA,
    fun h => hnoS h.2.1, fun h => hnoS (hw.carry Cset Z h).2.1,
    fun _ _ w => hnoS (w.carry 0 0 Cset Z (fun _ => pure []) hq0).2.1⟩

end Cslib.Crypto.Protocols.UC

end
