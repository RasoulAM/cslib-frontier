/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfDolevStrongBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Realize
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Broadcast-Free Multi-Round Reactive `n`-Party SFE over Dolev-Strong and Bit OT

*(No `fMultiBCWord` or shared `pub` transcripts; monolithic synchronous `finalizeWire`/`abort`
barriers remain.)*

Original library composition (no cited external theorem; intermediate step toward `#1212`, `#5285`,
and `#10521`) composing `reactiveSFEHybrid` with `authGMWWordProtocolOfDolevStrongBitOT` at total
capacity `reactiveSFECap n cfg C`. For `n ≥ 1` and fixed `(n, t)`, the resulting computable protocol
`reactiveSFEProtocolOfDolevStrongBitOT` satisfies profile-restricted `Computational.EmulatesOn` of
`fReactiveSFE n cfg F` (and `fReactiveSFECircuitFamily n cfg C` via
`reactiveSFECircuitFamily_eval_eq` and `eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE`) for
`SteadyAdversaryAdmissible` adversaries, static corruptions
`Cset.card ≤ t ∨ Cset = Finset.univ`, and either downward-closed `Cset` / `z`-uniform polynomial
call bounds (`Profile.all`) or `HasPolyRequestCost` environments (`Profile.execCut`), with
monolithic synchronous `finalizeWire`/`abort` barriers still retained and zero computational
hardness assumptions relative to the local ideal `(DolevStrong.fMultiSyncSigWord, fot Bool)`-hybrid
model (no uncertified reductions).

Expanding both `DolevStrong.multiDSWordProtocol` slots
(`eval_exec_reactiveSFEProtocolOfDolevStrongBitOT_eq_compose`) leaves only two separate local
instances of `DolevStrong.fMultiSyncSigWord` and local bidirectional 1-out-of-2 bit OT `fot Bool`
as ideal subroutines: no `fMultiBCWord`, no shared broadcast transcript
(`AuthGMWWordState.HybridState.pub` or `MultiHComHybridWordState.pub`), and no `fAuthGMWWord`,
`fMultiHComWord`, `fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord` remains.

## Model boundary

Every theorem below is an intermediate step toward `#1212` (neither unrestricted
`Computational.Realizes` nor `Computational.BoundedEmulation`) in this library's constant-party,
single-session, static-corruption, pull-based, monolithic-state, uniform strict-PPT word-port UC
model; no equivalence with interactive Turing machine UC [Canetti2020] is claimed. The suffix
`_of_syncBarrier_of_card_le` marks both the retained synchronous barriers and the
corruption-threshold restriction on the emulation and witness theorems (pointwise advantage bounds
target the concrete protocol directly with explicit hypotheses).

* **Synchronous barriers remain (`#1212`).** Neither `fMultiBCWord` nor either shared broadcast
  transcript remains, but `authGMWHybridWordOfBC` retains monolithic synchronous
  `AuthGMWNetQ.finalizeWire` (direct `i ∈ Cset` branching, implicit input-owner relay of
  `mpGMWPairLinIn`, and `AuthGMWWordState.HybridState.setReadyAll`) and `Finset.Nonempty`-gated
  synchronous `AuthGMWNetQ.abort` (`setAbortAll`, a no-op when `Cset = ∅`). Slot `1`
  (`multiHComHybridWordOfBC`) retains `Finset.Nonempty`-gated synchronous `MultiHComNetQ.abort`.
  None of these barriers is derived from Dolev-Strong broadcast.
* **Local ideal hybrids and inline channels (`#1212`).** The two `DolevStrong.fMultiSyncSigWord`
  instances (outer slot `0` at `authGMWBCCap n cap` with `multiBCBitMsgCap`, slot `1`'s inner slot
  `0` at `multiHComBCCap n (authGMWMultiCap n cap)` with `multiHComBCMsgCap := multiBCBitMsgCap`,
  each `t + 1` rounds and 1-bit payload cap `fun _ => 1`) and pairwise
  bidirectional `fot Bool` sessions (no OT reversal) are all local (non-global, simulator-emulated,
  not joint-state-merged). Authenticated point-to-point channels in `hComHybrid0Word`,
  `stringOTHybrid`, and `comAndHybridWord` are modeled inline, and challenge deliveries of
  `comAndHybridWord` and `hComMulHybridWord` accept adversary-supplied bit lists.
* **Deterministic transitions, fixed `(n, t)`, and boundary cases (`#1212`, `#5285`).** Transitions
  are deterministic, and `n` and `t` are fixed constants (not functions of `κ`). Closeness requires
  `Cset.card ≤ t ∨ Cset = Finset.univ` (for `n ≥ 1` and `t = n - 1`,
  `DolevStrong.card_le_pred_or_eq_univ` covers every subset). Implicit strict-PPT constants can be
  exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`; no quadratic communication bound is
  claimed. The dual-slot expansion, pointwise bounds, and `n ≤ 1` exactness hold for all `n : ℕ`
  (including `n = 0`) and arbitrary (possibly non-uniform) circuit families;
  `negligible_reactiveSFEOfDolevStrongBitOTErr` likewise holds for all `n : ℕ` (including `n = 0`)
  and possibly non-uniform families, but explicitly requires
  `PolynomiallyBounded (reactiveSFECap n cfg C)` and `PolynomiallyBounded q` (no negligibility is
  claimed for super-polynomially sized circuit families). Word-port, strict-PPT, execution-cap,
  output-law, and emulation theorems require `[NeZero n]`. For `n ≥ 2` and `Cset = ∅` or
  `Cset = Finset.univ`, exact simulation is not claimed: only `pairCount n` copies of the
  committed-AND term remain.
* **Source vs. target profiles (`#5293`, `#10521`).**
  * *Source profiles:* All three sources restrict general adversaries to
    `SteadyAdversaryAdmissible` so `compSim` with `reactiveSFESimOfDolevStrongBitOT` is strict PPT
    (`dummyAdversary` is eligible). `reactiveSFEOfDolevStrongBitOTSource` requires
    `Cset.card ≤ t ∨ Cset = Finset.univ` and either downward-closed `Cset` or a `z`-uniform
    polynomial external-call bound on `absorbAdversary Cset A Z` (`ProbOracleComp.IsQueryBounded`,
    private coins uncharged); `reactiveSFEOfDolevStrongBitOTCallSource` indexes that call count by
    `q : ℕ`, still requires `A.IsPPT` (along with `SteadyAdversaryAdmissible`) via `Eligible`, and
    scopes `ProbOracleComp.IsQueryBounded` to `z ∈ (draw κ).eval.support`.
    `reactiveSFEOfDolevStrongBitOTExecCutSource` drops the call bound and instead pairs
    `Cset.card ≤ t ∨ Cset = Finset.univ` with `HasPolyRequestCost` over all reply sequences
    (excluding reply-feedback environments, while admitting environments whose call count grows
    polynomially with `z.length`).
  * *Target profiles:* Uncapped `Computational.Profile.all (reactiveSFEIdealNetPort n)` and
    `reactiveSFECallTarget n ctl` impose no `Computational.ExecCap`. Hardened
    `Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
    (fReactiveSFE n cfg F).toProtocol` enforces full `ExecCap` on the ideal execution.
  * *Steadiness-free, threshold-free results:* Real-side `ExecCap` and both untruncated closed
    `IsPPT encBool` output laws require only `A.IsPPT` and `AdversaryRequestCostBounded` on the
    adversary (no steadiness, no threshold premise, no call bound; the theorems also carry
    `[NeZero n]`, environment `HasPolyRequestCost` — plus `Z.IsPPT` for the output laws — and
    polynomial-time parameter/circuit hypotheses, plus circuit-to-transition agreement `hCeval` for
    the ideal output law). `Computational.Close` quantifies over uniform
    strict-PPT auxiliary-input samplers, while pointwise bounds hold for every `z : List Bool`.
* **Computability.** `reactiveSFEProtocolOfDolevStrongBitOT`, `reactiveSFESimOfDolevStrongBitOT`,
  and `reactiveSFEOfDolevStrongBitOTCallSource` are computable Lean definitions (not marked
  `noncomputable`); the port, error bound, and two `Computational.Profile` definitions are
  `noncomputable`.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `reactiveSFEOfDolevStrongBitOTRealNetPort`, `reactiveSFEProtocolOfDolevStrongBitOT`,
  `reactiveSFESimOfDolevStrongBitOT`, `reactiveSFEOfDolevStrongBitOTErr`: network port, protocol,
  straight-line simulator, and external-call-indexed error bound.
* `reactiveSFEOfDolevStrongBitOTSource`, `reactiveSFEOfDolevStrongBitOTCallSource`,
  `reactiveSFEOfDolevStrongBitOTExecCutSource`: uncapped, call-indexed, and execution-capped source
  profiles.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `reactiveSFEOfDolevStrongBitOTExecCutSource_eligible_dummy`,
  `reactiveSFEProtocolOfDolevStrongBitOT_isPPT`, `reactiveSFESimOfDolevStrongBitOT_isPPT`,
  `isPPT_compSim_reactiveSFESimOfDolevStrongBitOT`: dummy eligibility and strict-PPT certificates.
* `eval_exec_reactiveSFEProtocolOfDolevStrongBitOT_eq_compose`: exact dual-slot expansion exposing
  both local `DolevStrong.fMultiSyncSigWord` instances alongside local `fot Bool` subprotocols.
* `advantage_reactiveSFEOfDolevStrongBitOT_compSim_le`,
  `advantage_reactiveSFEOfDolevStrongBitOT_compSim_le_of_exact`,
  `advantage_reactiveSFEOfDolevStrongBitOT_compSim_le_of_empty_or_univ`,
  `eval_exec_reactiveSFEOfDolevStrongBitOT_eq_of_le_one`,
  `negligible_reactiveSFEOfDolevStrongBitOTErr`: pointwise bounds, `n ≤ 1` exactness, and
  negligibility.
* `reactiveSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrongBitOT_dummyWitness_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le`: uncapped call-indexed
  concrete and asymptotic emulation.
* `execCap_reactiveSFEProtocolOfDolevStrongBitOT_of_cost`,
  `reactiveSFEOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le`,
  `isPPT_ideal_exec_reactiveSFEOfDolevStrongBitOT_of_cost`,
  `isPPT_real_exec_reactiveSFEOfDolevStrongBitOT_of_cost`: real `ExecCap`, emulation into
  `Profile.execCut`, and steadiness-free, threshold-free closed strict-PPT output laws.
* `exists_reactiveSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le`: single-compilation
  existential profile-restricted emulation (`EmulatesOn`) for every deterministic polynomial-time
  transition `F` (fixed `n ≥ 1` and `t`, retained synchronous barriers, threshold
  `Cset.card ≤ t ∨ Cset = Finset.univ`).

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1–6.3: UC
  emulation and composition context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation
  background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Port, protocol, simulator, error bound, and source profiles -/

/-- Routed real-world network word port of `reactiveSFEProtocolOfDolevStrongBitOT` (`n ≥ 1`,
independent of `t`). -/
noncomputable abbrev reactiveSFEOfDolevStrongBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)) :=
  WordPort.sum (reactiveSFEPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWOfDolevStrongBitOTRealNetPort n))

/-- Multi-round reactive `n`-party SFE protocol over two separate local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool`, composing
`reactiveSFEHybrid` with `authGMWWordProtocolOfDolevStrongBitOT` at `reactiveSFECap n cfg C`
(inherits the retained synchronous barriers of `AuthGMWWordOfDolevStrongBitOT`; no `fMultiBCWord` or
shared broadcast transcript remains). -/
@[expose] def reactiveSFEProtocolOfDolevStrongBitOT (n t : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) :=
  compose (reactiveSFEHybrid n cfg C)
    (authGMWWordProtocolOfDolevStrongBitOT n t (reactiveSFECap n cfg C))

/-- Straight-line dummy-adversary simulator for `reactiveSFEProtocolOfDolevStrongBitOT` against
`fReactiveSFE`, layering `reactiveSFESim` over `hybridSim` of
`authGMWWordSimOfDolevStrongBitOT`. -/
@[expose] def reactiveSFESimOfDolevStrongBitOT (n t : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  compSim (reactiveSFESim n cfg C)
    (hybridSim (authGMWWordSimOfDolevStrongBitOT n t (reactiveSFECap n cfg C)))

/-- External-call-indexed statistical error of `reactiveSFEProtocolOfDolevStrongBitOT` when `q`
calls enter the composition (independent of `t`): the outer reactive hybrid is exact, leaving
`authGMWOfBCBitOTErr` at absorbed call count `ucAbsorbBound q (reactiveSFEHybridBudget n cfg C κ)`.
-/
@[expose] noncomputable def reactiveSFEOfDolevStrongBitOTErr (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfBCBitOTErr n (reactiveSFECap n cfg C) κ
    (ucAbsorbBound q (reactiveSFEHybridBudget n cfg C κ))

/-- Uncapped threshold-`t` asymptotic source profile for `reactiveSFEProtocolOfDolevStrongBitOT`:
`SteadyAdversaryAdmissible` adversaries (`#5293`), `Cset.card ≤ t ∨ Cset = Finset.univ`, and either
downward-closed `Cset` or a `z`-uniform polynomial external-call bound on `absorbAdversary Cset A Z`
(`ProbOracleComp.IsQueryBounded`, private coins uncharged; `#10521`). -/
@[expose] noncomputable def reactiveSFEOfDolevStrongBitOTSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR where
  network := reactiveSFEOfDolevStrongBitOTRealNetPort n
  adversary := SteadyAdversaryAdmissible (reactiveSFEOfDolevStrongBitOTRealNetPort n) ctl
  tester A Cset Z := (Cset.card ≤ t ∨ Cset = Finset.univ) ∧
    ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∃ pZ : Polynomial ℕ, ∀ κ z,
        ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (pZ.eval κ))

/-- External-call-indexed concrete source profile for `reactiveSFEProtocolOfDolevStrongBitOT`:
`SteadyAdversaryAdmissible` adversaries, `Cset.card ≤ t ∨ Cset = Finset.univ`, and either
downward-closed `Cset` or `q`-external-call-bounded `absorbAdversary Cset A Z` on the support of
`draw κ` (`ProbOracleComp.IsQueryBounded`, private coins uncharged). -/
@[expose] def reactiveSFEOfDolevStrongBitOTCallSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR ℕ where
  adversary := (reactiveSFEOfDolevStrongBitOTSource n t ctl).Eligible ctl
  tester κ q A Cset Z draw := (Cset.card ≤ t ∨ Cset = Finset.univ) ∧
    ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∀ z ∈ (draw κ).eval.support,
        ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q)

/-- Execution-capped threshold-`t` source profile for `reactiveSFEProtocolOfDolevStrongBitOT`:
`SteadyAdversaryAdmissible` adversaries (`#5293`), `HasPolyRequestCost` environments (`#10521`), and
`Cset.card ≤ t ∨ Cset = Finset.univ`, with no separate call-bound clause. -/
@[expose] noncomputable def reactiveSFEOfDolevStrongBitOTExecCutSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR :=
  { reactiveSFEOfDolevStrongBitOTSource n t ctl with
    tester := fun _ Cset Z =>
      HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z ∧ (Cset.card ≤ t ∨ Cset = Finset.univ) }

/-- `dummyAdversary` is eligible in `reactiveSFEOfDolevStrongBitOTExecCutSource` (and
definitionally in `reactiveSFEOfDolevStrongBitOTSource` and
`reactiveSFEOfDolevStrongBitOTCallSource`) over `reactiveSFEOfDolevStrongBitOTRealNetPort n`. -/
theorem reactiveSFEOfDolevStrongBitOTExecCutSource_eligible_dummy (n t : ℕ) [NeZero n] :
    (reactiveSFEOfDolevStrongBitOTExecCutSource n t
      (reactiveSFEOfDolevStrongBitOTRealNetPort n)).Eligible
      (reactiveSFEOfDolevStrongBitOTRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Uniform strict-PPT certificates -/

/-- `reactiveSFEProtocolOfDolevStrongBitOT n t cfg C` is uniform strict PPT for fixed `n ≥ 1` and
`t` (implicit constants can be exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`). -/
theorem reactiveSFEProtocolOfDolevStrongBitOT_isPPT (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C).IsPPT (reactiveSFEPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfDolevStrongBitOTRealNetPort n)) :=
  reactiveSFEHybrid_isPPT_compose n C (ComputableInPolyTime.unary_to_binary.comp hR) hwS hwI hC
    (authGMWWordProtocolOfDolevStrongBitOT_isPPT n t
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC))

/-- `reactiveSFESimOfDolevStrongBitOT n t cfg C` is uniform strict PPT for fixed `n ≥ 1` and `t`.
-/
theorem reactiveSFESimOfDolevStrongBitOT_isPPT (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (reactiveSFESimOfDolevStrongBitOT n t cfg C).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveSFEOfDolevStrongBitOTRealNetPort n) :=
  isPPT_compSim_reactiveSFESim n C hR hwS hwI hC _
    ((authGMWWordSimOfDolevStrongBitOT_isPPT n t
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC)).hybridSim
        (reactiveSFEPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit))

/-- Every `SteadyAdversaryAdmissible` adversary `A` composes with
`reactiveSFESimOfDolevStrongBitOT` to a uniform strict-PPT simulator over
`reactiveSFEIdealNetPort n`. -/
theorem isPPT_compSim_reactiveSFESimOfDolevStrongBitOT (n t : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (reactiveSFEOfDolevStrongBitOTRealNetPort n) ctl A) :
    (compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A).IsPPT
      (reactiveSFEIdealNetPort n) ctl :=
  hA.isPPT_compSim (reactiveSFESimOfDolevStrongBitOT_isPPT n t C hR hwS hwI hC)

/-! ### Exact dual-slot expansion, pointwise bounds, `n ≤ 1` exactness, and negligibility -/

/-- Exact dual-slot execution expansion exposing both local `DolevStrong.fMultiSyncSigWord` slots
alongside `multiHComPairSubsOfBitOT` and `hComMulWordProtocolOfBitOT` (over local `fot Bool`).
Holds for every `n : ℕ` (including `n = 0`), `t`, corruption set (no threshold premise), arbitrary
circuit family, adversary, environment, `κ`, and `z`. -/
theorem eval_exec_reactiveSFEProtocolOfDolevStrongBitOT_eq_compose (n t : ℕ)
    (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg) {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let cap := reactiveSFECap n cfg C
    (exec (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) A Cset Z κ z).eval =
      (exec (compose (reactiveSFEHybrid n cfg C)
        (composeHetFamily (authGMWHybridWordOfBC n cap)
          (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
            (compose (multiDSHybrid n t (authGMWBCCap n cap) multiBCBitMsgCap)
              (fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol)
            (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
              (composeHetFamily (multiHComHybridWordOfBC n (authGMWMultiCap n cap))
                (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
                  (compose (multiDSHybrid n t (multiHComBCCap n (authGMWMultiCap n cap))
                      multiHComBCMsgCap)
                    (fMultiSyncSigWord n (t + 1) (multiHComBCCap n (authGMWMultiCap n cap))
                      multiHComBCMsgCap).toProtocol)
                  (multiHComPairSubsOfBitOT n (authGMWMultiCap n cap))))
              fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
                (pair0 e) (pair1 e) (pair0_ne_pair1 e))))) A Cset Z κ z).eval := by
  intro cap
  have h1 := eval_exec_authGMWWordProtocolOfDolevStrongBitOT_eq_compose t cap
    (dummyAdversary n _ _) Cset
    (absorbHybrid Cset (reactiveSFEHybrid n cfg C) (absorbAdversary Cset A Z)) κ z
  rw [reactiveSFEProtocolOfDolevStrongBitOT, exec_eq_exec_dummy, exec_compose_dummy, h1]
  symm
  rw [exec_eq_exec_dummy, exec_compose_dummy]

/-- General-adversary pointwise advantage bound for `reactiveSFEProtocolOfDolevStrongBitOT`
against `fReactiveSFE` under `Cset.card ≤ t ∨ Cset = Finset.univ` and external-call bound
`ProbOracleComp.IsQueryBounded` (private coins uncharged; all `n : ℕ`, including `n = 0`;
synchronous-barrier model, not ITM UC [Canetti2020]). -/
theorem advantage_reactiveSFEOfDolevStrongBitOT_compSim_le (n t : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ q : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A) Cset Z κ z ≤
      reactiveSFEOfDolevStrongBitOTErr n cfg C κ q := by
  rw [advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ hq
  have hρ : (reactiveSFEHybrid n cfg C κ Cset).IsBounded (reactiveSFEHybridBudget n cfg C κ) :=
    ⟨.pure _ _, isQueryBounded_reactiveSFEHybridHandle n cfg C κ⟩
  have habs : ProbOracleComp.IsQueryBounded
      (absorbAdversary Cset (dummyAdversary n _ _)
        (absorbHybrid Cset (reactiveSFEHybrid n cfg C) (fun _ _ => prog)) κ z)
      (ucAbsorbBound q (reactiveSFEHybridBudget n cfg C κ)) := by
    rw [absorbAdversary_dummy]
    exact (Machine.isQueryBounded_link (isBounded_routeCorrupt Cset (isBounded_hybridWrap hρ))
      hprog).of_le fun op => by cases op <;> simp
  refine hle.trans ?_
  rw [reactiveSFEProtocolOfDolevStrongBitOT, reactiveSFESimOfDolevStrongBitOT,
    advantage_reactiveSFECompose_dummy_eq n cfg C _ _ κ hCeval]
  exact advantage_authGMWWordOfDolevStrongBitOT_compSim_le t _ (dummyAdversary n _ _) hCset _ κ _ z
    habs

/-- Call-independent pointwise bound for downward-closed `Cset` satisfying
`Cset.card ≤ t ∨ Cset = Finset.univ` (all `n : ℕ`, arbitrary adversary and environment). -/
theorem advantage_reactiveSFEOfDolevStrongBitOT_compSim_le_of_exact (n t : ℕ)
    (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg)
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (reactiveSFECap n cfg C) κ := by
  rw [advantage_compSim, reactiveSFEProtocolOfDolevStrongBitOT, reactiveSFESimOfDolevStrongBitOT,
    advantage_reactiveSFECompose_dummy_eq n cfg C _ _ κ hCeval]
  exact advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_exact t _ (dummyAdversary n _ _)
    hCset hdown _ κ z

/-- Threshold-free, call-independent committed-AND bound when `Cset = ∅ ∨ Cset = Finset.univ`
(all `n : ℕ`, every `t`, arbitrary adversary and environment; exact simulation is not claimed for
`n ≥ 2`). -/
theorem advantage_reactiveSFEOfDolevStrongBitOT_compSim_le_of_empty_or_univ (n t : ℕ)
    (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg)
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A) Cset Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (reactiveSFECap n cfg C)) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  rw [advantage_compSim, reactiveSFEProtocolOfDolevStrongBitOT, reactiveSFESimOfDolevStrongBitOT,
    advantage_reactiveSFECompose_dummy_eq n cfg C _ _ κ hCeval]
  exact advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ t _
    (dummyAdversary n _ _) hCset _ κ z

/-- Exact `ProbComp.eval` simulation for `n ≤ 1` (`n = 0` or `n = 1`, where `pairCount n = 0`), for
every `t`, corruption set, arbitrary circuit family, adversary, environment, `κ`, and `z`. -/
theorem eval_exec_reactiveSFEOfDolevStrongBitOT_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (t : ℕ)
    (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg)
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) A Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A) Cset Z κ z).eval := by
  have hCset : Cset = ∅ ∨ Cset = Finset.univ := by
    rcases Cset.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · exact .inl h
    · exact .inr (Finset.eq_univ_of_forall fun j => (Fin.ext (by omega) : j = i) ▸ hi)
  have hp : pairCount n = 0 := by
    rcases n with _ | _ | _ <;> first | decide | omega
  rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  exact (advantage_reactiveSFEOfDolevStrongBitOT_compSim_le_of_empty_or_univ n t cfg C κ hCeval A
    hCset Z z).trans_eq (by simp [hp])

/-- `reactiveSFEOfDolevStrongBitOTErr n cfg C κ (q κ)` is negligible for every `n : ℕ` (including
`n = 0` and `cfg.maxRounds κ = 0`) whenever `reactiveSFECap n cfg C` and `q` are
`PolynomiallyBounded`. -/
theorem negligible_reactiveSFEOfDolevStrongBitOTErr (n : ℕ) {cfg : ReactiveSFEParams} {q : ℕ → ℕ}
    (C : ReactiveSFECircuitFamily n cfg)
    (hcap : PolynomiallyBounded (reactiveSFECap n cfg C)) (hq : PolynomiallyBounded q) :
    Negligible (fun κ => reactiveSFEOfDolevStrongBitOTErr n cfg C κ (q κ)) := by
  have hb : PolynomiallyBounded (reactiveSFEHybridBudget n cfg C) :=
    (((PolynomiallyBounded.const 2).mul hcap).add (.const n)).mono_of_le
      (reactiveSFEHybridBudget_le n cfg C)
  refine negligible_authGMWOfBCBitOTErr n hcap ?_
  unfold ucAbsorbBound
  fun_prop

/-! ### Concrete emulation, uncapped and `Profile.execCut` emulation, and closed output laws -/

section Emulation

variable (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  {F : ℕ × List Bool → List Bool}

/-- Call-indexed `Computational.ConcreteWitness` into uncapped `reactiveSFECallTarget`
(synchronous-barrier model, threshold `Cset.card ≤ t ∨ Cset = Finset.univ`,
`SteadyAdversaryAdmissible` source `#5293`, not ITM UC [Canetti2020]). -/
theorem reactiveSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR}
    (hA : (reactiveSFEOfDolevStrongBitOTSource n t ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (reactiveSFEOfDolevStrongBitOTCallSource n t ctl) (reactiveSFECallTarget n ctl)
      (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A)
      (fun _ q => q) (reactiveSFEOfDolevStrongBitOTErr n cfg C) where
  eligible := ⟨isPPT_compSim_reactiveSFESimOfDolevStrongBitOT n t C hR hwS hwI hC hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q _ Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.2.elim
      (fun hdown => (advantage_reactiveSFEOfDolevStrongBitOT_compSim_le_of_exact n t cfg C κ
        (hCeval κ) A h.1 hdown Z z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_reactiveSFEOfDolevStrongBitOT_compSim_le n t cfg C κ q (hCeval κ) A h.1
        Z z (hq z hz)

/-- Call-indexed `Computational.ConcreteEmulates` into uncapped `reactiveSFECallTarget`
(synchronous-barrier model, threshold `Cset.card ≤ t ∨ Cset = Finset.univ`, not ITM UC
[Canetti2020]). -/
theorem reactiveSFEOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (reactiveSFEOfDolevStrongBitOTCallSource n t ctl) (reactiveSFECallTarget n ctl)
      (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol
      (fun _ q => q) (reactiveSFEOfDolevStrongBitOTErr n cfg C) :=
  fun _ hA => ⟨_, reactiveSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t C
    hR hwS hwI hC hCeval ctl hA⟩

/-- Asymptotic `Computational.Witness` into uncapped `Profile.all (reactiveSFEIdealNetPort n)`
(synchronous-barrier model, threshold `Cset.card ≤ t ∨ Cset = Finset.univ`,
`SteadyAdversaryAdmissible` source `#5293`, not ITM UC [Canetti2020]). -/
theorem reactiveSFEOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR}
    (hA : (reactiveSFEOfDolevStrongBitOTSource n t ctl).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfDolevStrongBitOTSource n t ctl)
      (Computational.Profile.all (reactiveSFEIdealNetPort n))
      (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A) := by
  have w := reactiveSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t C
    hR hwS hwI hC hCeval ctl hA
  have hcap := (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hdown | ⟨pZ, hpZ⟩ := hZ.2.2
  · exact negligible_of_le (negligible_reactiveSFEOfDolevStrongBitOTErr n C hcap (.const 0))
      fun κ => w.bound κ 0 Cset Z draw ⟨hZ.2.1, .inl hdown⟩
  · exact negligible_of_le (negligible_reactiveSFEOfDolevStrongBitOTErr n C hcap (by fun_prop))
      fun κ => w.bound κ (pZ.eval κ) Cset Z draw ⟨hZ.2.1, .inr fun z _ => hpZ κ z⟩

/-- Direct dummy-adversary `Computational.Witness` into uncapped
`Profile.all (reactiveSFEIdealNetPort n)` with no `SteadyAdversaryAdmissible` premise. -/
theorem reactiveSFEOfDolevStrongBitOT_dummyWitness_of_syncBarrier_of_card_le
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false) :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfDolevStrongBitOTRealNetPort n)
      (reactiveSFEOfDolevStrongBitOTSource n t (reactiveSFEOfDolevStrongBitOTRealNetPort n))
      (Computational.Profile.all (reactiveSFEIdealNetPort n))
      (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfDolevStrongBitOT n t cfg C) :=
  have w := reactiveSFEOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le n t C
    hR hwS hwI hC hCeval (reactiveSFEOfDolevStrongBitOTRealNetPort n)
    (reactiveSFEOfDolevStrongBitOTExecCutSource_eligible_dummy n t)
  ⟨⟨reactiveSFESimOfDolevStrongBitOT_isPPT n t C hR hwS hwI hC, trivial⟩,
    fun _ _ h => ⟨h.1, trivial⟩,
    fun Cset Z hZ => (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Asymptotic `Computational.EmulatesOn` into uncapped `Profile.all (reactiveSFEIdealNetPort n)`
(synchronous-barrier model, threshold `Cset.card ≤ t ∨ Cset = Finset.univ`,
`SteadyAdversaryAdmissible` source `#5293`, neither `BoundedEmulation` nor ITM UC
[Canetti2020]). -/
theorem reactiveSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfDolevStrongBitOTSource n t ctl)
      (Computational.Profile.all (reactiveSFEIdealNetPort n))
      (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol :=
  fun _ hA => ⟨_, reactiveSFEOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le n t C
    hR hwS hwI hC hCeval ctl hA⟩

/-- Real-side `Computational.ExecCap` of `reactiveSFEProtocolOfDolevStrongBitOT` for every
strict-PPT, `AdversaryRequestCostBounded` adversary `A` and every `HasPolyRequestCost` environment
`Z` (no steadiness, no threshold premise, no call bound; `#10521`). -/
theorem execCap_reactiveSFEProtocolOfDolevStrongBitOT_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfDolevStrongBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfDolevStrongBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfDolevStrongBitOTRealNetPort n))
      ctl (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) A Cset Z :=
  Computational.execCap_of_cost (reactiveSFEPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWOfDolevStrongBitOTRealNetPort n))
    ctl (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveSFEProtocolOfDolevStrongBitOT_isPPT n t C hR hwS hwI hC) hA hcostA Cset Z hZ

private theorem close_reactiveSFEOfDolevStrongBitOT_of_cost
    (hcap : PolynomiallyBounded (reactiveSFECap n cfg C))
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR}
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfDolevStrongBitOTRealNetPort n) ctl A)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.Close
      (exec (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) A Cset Z)
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A) Cset Z) := by
  intro draw hdraw
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveSFEOfDolevStrongBitOTRealNetPort n) ctl hcostA Cset Z hcostZ) hdraw
  exact negligible_of_le (negligible_reactiveSFEOfDolevStrongBitOTErr n C hcap hq) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
      advantage_reactiveSFEOfDolevStrongBitOT_compSim_le n t cfg C κ (q κ) (hCeval κ) A hCset Z z
        (hcalls κ z hz)

/-- Direct dummy-adversary `Computational.Witness` into `Profile.execCut` of `fReactiveSFE`
(synchronous-barrier model, threshold `Cset.card ≤ t ∨ Cset = Finset.univ`, `HasPolyRequestCost`
environments, no call bound, `#10521`, not ITM UC [Canetti2020]). -/
theorem reactiveSFEOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false) :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfDolevStrongBitOTRealNetPort n)
      (reactiveSFEOfDolevStrongBitOTExecCutSource n t (reactiveSFEOfDolevStrongBitOTRealNetPort n))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
        (reactiveSFEOfDolevStrongBitOTRealNetPort n) (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfDolevStrongBitOT n t cfg C) where
  eligible := ⟨reactiveSFESimOfDolevStrongBitOT_isPPT n t C hR hwS hwI hC, trivial⟩
  carry Cset _ hZ := ⟨hZ.1, execCap_fReactiveSFE_of_cost n cfg F
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded
    (reactiveSFESimOfDolevStrongBitOT_isPPT n t C hR hwS hwI hC) Cset hZ.2.1⟩
  close Cset _ hZ :=
    (close_reactiveSFEOfDolevStrongBitOT_of_cost n t C
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded hCeval
      (reactiveSFEOfDolevStrongBitOTExecCutSource_eligible_dummy n t).2.requestCostBounded hZ.2.2
      hZ.2.1).trans
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Designated `Computational.Witness` pairing every `SteadyAdversaryAdmissible` adversary `A` with
`compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A` into `Profile.execCut` of `fReactiveSFE`
(synchronous-barrier model, threshold `Cset.card ≤ t ∨ Cset = Finset.univ`, `#5293`, `#10521`, not
ITM UC [Canetti2020]). -/
theorem reactiveSFEOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR}
    (hA : (reactiveSFEOfDolevStrongBitOTExecCutSource n t ctl).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfDolevStrongBitOTExecCutSource n t ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A) where
  eligible := ⟨isPPT_compSim_reactiveSFESimOfDolevStrongBitOT n t C hR hwS hwI hC hA.2, trivial⟩
  carry Cset _ hZ := ⟨hZ.1, execCap_fReactiveSFE_of_cost n cfg F
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded
    (isPPT_compSim_reactiveSFESimOfDolevStrongBitOT n t C hR hwS hwI hC hA.2) Cset hZ.2.1⟩
  close _ _ hZ := close_reactiveSFEOfDolevStrongBitOT_of_cost n t C
    (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded hCeval
    hA.2.requestCostBounded hZ.2.2 hZ.2.1

/-- Asymptotic `Computational.EmulatesOn` of `fReactiveSFE n cfg F` into `Profile.execCut`
(synchronous-barrier model, threshold `Cset.card ≤ t ∨ Cset = Finset.univ`,
`SteadyAdversaryAdmissible` source `#5293`, `HasPolyRequestCost` environments `#10521`, neither
`BoundedEmulation` nor ITM UC [Canetti2020]). -/
theorem reactiveSFEOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfDolevStrongBitOTExecCutSource n t ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol :=
  fun _ hA => ⟨_, reactiveSFEOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le
    n t C hR hwS hwI hC hCeval ctl hA⟩

/-- Uniform closed strict-PPT output law for the untruncated ideal execution of
`fReactiveSFE n cfg F` with `compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A`, requiring
only `A.IsPPT` and `AdversaryRequestCostBounded` (no steadiness, no threshold premise, no call
bound, no separate `F` computability premise; `#10521`). -/
theorem isPPT_ideal_exec_reactiveSFEOfDolevStrongBitOT_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfDolevStrongBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfDolevStrongBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A) Cset Z κ z) :=
  isPPT_ideal_exec_fReactiveSFE_compSim_of_cost n C (ComputableInPolyTime.unary_to_binary.comp hR)
    hwS hwI hC hCeval (reactiveSFESimOfDolevStrongBitOT_isPPT n t C hR hwS hwI hC) hA hcostA Cset
    hZ hcostZ

/-- Uniform closed strict-PPT output law for the untruncated real execution of
`reactiveSFEProtocolOfDolevStrongBitOT n t cfg C`, requiring only `A.IsPPT` and
`AdversaryRequestCostBounded` (no steadiness, no threshold premise, no call bound; `#10521`). -/
theorem isPPT_real_exec_reactiveSFEOfDolevStrongBitOT_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfDolevStrongBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfDolevStrongBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z =>
      exec (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveSFEProtocolOfDolevStrongBitOT_isPPT n t C hR hwS hwI hC) hA hcostA Cset hZ hcostZ

end Emulation

/-! ### Headline existential theorem for polynomial-time reactive transitions -/

/-- **Broadcast-free multi-round reactive polynomial-time `n`-party SFE over Dolev-Strong and bit
OT** (intermediate step toward `#1212`, `#5285`, and `#10521`; synchronous barriers retained, two
separate local `DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` with
inline authenticated channels, deterministic transition `F`, fixed constants `n ≥ 1` and `t`, static
corruption threshold `Cset.card ≤ t ∨ Cset = Finset.univ`, single session, corruption-gated abort,
`SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments `#10521` on the
`Profile.execCut` source while the uncapped `Profile.all` source
(`reactiveSFEOfDolevStrongBitOTSource`) uses downward-closed `Cset` or a `z`-uniform polynomial
external-call bound, zero hardness assumptions relative to the local ideal
`(DolevStrong.fMultiSyncSigWord, fot Bool)`-hybrid model; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]).

For every deterministic polynomial-time transition `F` and unary-computable `maxRounds`, `wState`,
`wIn`, and `wOut`, a single uniform transition-circuit family `C` (chosen before `ctl`, `A`, `Cset`,
`Z`, and `draw`) emulates `fReactiveSFE n cfg F` (and `fReactiveSFECircuitFamily n cfg C` via
`eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE`): `reactiveSFEProtocolOfDolevStrongBitOT` is
uniform strict PPT, has negligible error on every polynomial call schedule, admits the direct dummy
witness into `Profile.execCut`, emulates into both `Profile.execCut` and uncapped `Profile.all`
over every control port, meets the external-call-indexed concrete bound into
`reactiveSFECallTarget`, and has uniform closed strict-PPT real and ideal output laws. -/
theorem exists_reactiveSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cfg : ReactiveSFEParams} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n cfg,
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C).IsPPT (reactiveSFEPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfDolevStrongBitOTRealNetPort n)) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => reactiveSFEOfDolevStrongBitOTErr n cfg C κ (q κ)) ∧
      Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfDolevStrongBitOTRealNetPort n)
        (reactiveSFEOfDolevStrongBitOTExecCutSource n t
          (reactiveSFEOfDolevStrongBitOTRealNetPort n))
        (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
          (reactiveSFEOfDolevStrongBitOTRealNetPort n) (fReactiveSFE n cfg F).toProtocol)
        (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfDolevStrongBitOT n t cfg C) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
          (reactiveSFEOfDolevStrongBitOTExecCutSource n t ctl)
          (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
            (fReactiveSFE n cfg F).toProtocol)
          (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol ∧
        Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
          (reactiveSFEOfDolevStrongBitOTSource n t ctl)
          (Computational.Profile.all (reactiveSFEIdealNetPort n))
          (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol ∧
        (∀ A, (reactiveSFEOfDolevStrongBitOTExecCutSource n t ctl).Eligible ctl A →
          Computational.ConcreteWitness (reactiveSFEOfDolevStrongBitOTCallSource n t ctl)
            (reactiveSFECallTarget n ctl)
            (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) (fReactiveSFE n cfg F).toProtocol A
            (compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A) (fun _ q => q)
            (reactiveSFEOfDolevStrongBitOTErr n cfg C)) ∧
        ∀ A, A.IsPPT (reactiveSFEOfDolevStrongBitOTRealNetPort n) ctl →
          AdversaryRequestCostBounded (reactiveSFEOfDolevStrongBitOTRealNetPort n) ctl A →
          ∀ Cset Z, Z.IsPPT (reactiveSFEPartyPort n) ctl →
            HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z →
            IsPPT encBool (fun κ z =>
              exec (reactiveSFEProtocolOfDolevStrongBitOT n t cfg C) A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
              (compSim (reactiveSFESimOfDolevStrongBitOT n t cfg C) A) Cset Z κ z) := by
  obtain ⟨C, hcode, hCeval⟩ := exists_reactiveSFECircuitFamily n hwS hwI hwO hF
  have hcap := (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hcode).polynomiallyBounded
  exact ⟨C, hcode, hCeval, reactiveSFEProtocolOfDolevStrongBitOT_isPPT n t C hR hwS hwI hcode,
    fun _ hq => negligible_reactiveSFEOfDolevStrongBitOTErr n C hcap hq,
    reactiveSFEOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le n t C
      hR hwS hwI hcode hCeval,
    fun ctl =>
      ⟨reactiveSFEOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le n t C
          hR hwS hwI hcode hCeval ctl,
        reactiveSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le n t C
          hR hwS hwI hcode hCeval ctl,
        fun _ hA => reactiveSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t C
          hR hwS hwI hcode hCeval ctl hA,
        fun _ hA hcostA Cset _ hZ hcostZ =>
          ⟨isPPT_real_exec_reactiveSFEOfDolevStrongBitOT_of_cost n t C hR hwS hwI hcode hA hcostA
              Cset hZ hcostZ,
            isPPT_ideal_exec_reactiveSFEOfDolevStrongBitOT_of_cost n t C hR hwS hwI hcode hCeval hA
              hcostA Cset hZ hcostZ⟩⟩⟩

end Cslib.Crypto.Protocols.UC

end
