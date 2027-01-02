/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2OT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfBC
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfHCom2
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-Round Reactive Polynomial-Time `n`-Party SFE over Multiparty Malicious GMW Hybrids

Original library composition (no cited external theorem; intermediate step toward `#1212`, `#5285`,
and `#10521`) uniting all three multiparty malicious GMW word-state hybrids beneath
`reactiveSFEHybrid` (`ReactiveSFE.Realize`) to obtain profile-restricted `Computational.EmulatesOn`
for fixed `n ≥ 1` with zero computational hardness assumptions relative to the local ideal
subroutines while retaining the monolithic synchronous `finalizeWire`/`abort` barriers:

* **`reactiveSFEProtocolOfBC`** (`ReactiveSFE.OfBC`, re-exported): explicit slot-`0` local
  broadcast `fMultiBCWord`, slot-`1` `fMultiHComWord`, and pairwise `fHComMulWord` (eliminating
  `AuthGMWWordState.HybridState.pub`).
* **`reactiveSFEProtocolOfHCom2`** (`ReactiveSFE.OfHCom2`, re-exported): slot-`0`
  `multiHComWordProtocol` over local pairwise `fHCom2Word` and pairwise `fHComMulWord` tail slots
  (eliminating `fMultiHComWord`).
* **`reactiveSFEProtocolOfHCom2OT`** (defined here): local pairwise `fHCom2Word` and nested
  dynamic-SID local `fot Bool` oriented `pair0 e → pair1 e` inside `dynStringOTWordProtocol`
  (eliminating `fMultiHComWord` and `fHComMulWord`).

Every theorem is stated against `fReactiveSFE n cfg F` under the pointwise circuit-correctness
premise `hCeval`, specializing immediately to `fReactiveSFECircuitFamily n cfg C` via
`reactiveSFECircuitFamily_eval_eq`. `exists_reactiveSFEOfMultiParty_emulatesOn_of_syncBarrier`
performs a single outermost circuit compilation via `exists_reactiveSFECircuitFamily` and delivers
all three hybrids simultaneously for one shared transition-circuit family `C`.

## Model boundary

Every result below is an intermediate step toward `#1212` (neither unrestricted
`Computational.Realizes` nor `Computational.BoundedEmulation`; `#1212`, `#5285`, `#5293`, and
`#10521` remain open) in this library's constant-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model, with zero computational hardness assumptions
relative to the local ideal subroutines. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

* **Synchronous barriers (`#1212`).** The `_of_syncBarrier` suffix marks stand-ins inherited from
  `authGMWHybridWord` / `authGMWHybridWordOfBC`: monolithic `AuthGMWNetQ.finalizeWire` (direct
  `i ∈ Cset` branching and implicit relay of the input owner's `mpGMWPairLinIn` check) and
  `Finset.Nonempty`-gated synchronous `AuthGMWNetQ.abort` (no-op when `Cset = ∅`), plus
  `Finset.Nonempty`-gated `MultiHComNetQ.abort` in `reactiveSFEProtocolOfHCom2` and
  `reactiveSFEProtocolOfHCom2OT`.
* **Explicit vs. implicit broadcast and inline channels (`#1212`).** `reactiveSFEProtocolOfBC`
  routes broadcast messages through explicit local `fMultiBCWord`; `reactiveSFEProtocolOfHCom2` and
  `reactiveSFEProtocolOfHCom2OT` retain implicit non-equivocating authenticated broadcast
  transcripts (`AuthGMWWordState.HybridState.pub` and `MultiHComHybridWordState.pub`). In
  `reactiveSFEProtocolOfHCom2OT`, `fot Bool` is called only unidirectionally `pair0 e → pair1 e`
  inside `dynStringOTWordProtocol` (bidirectional `fot Bool` arises only when `fHCom2Word` is also
  realized via `ReactiveSFE.OfBitOT`), while the authenticated ciphertext channel of
  `stringOTHybrid` and proof announcement of `comAndHybridWord` are modeled inline and challenge
  deliveries accept adversary-supplied bit lists. All ideal subroutines are local (non-global).
* **Deterministic transitions, fixed `n`, and negligibility (`#1212`, `#5285`).** Transitions are
  deterministic and `n` is a fixed constant (not `n(κ)`). Pointwise advantage bounds and exact
  `n ≤ 1` simulation equalities hold for all `n : ℕ` (including `n = 0` and `n = 1`) and arbitrary
  (possibly non-uniform) circuit families at a single `κ`. `negligible_reactiveSFEOfHCom2Err`
  requires `PolynomiallyBounded (reactiveSFECap n cfg C)`, and `negligible_reactiveSFEOfHCom2OTErr`
  requires both `PolynomiallyBounded (reactiveSFECap n cfg C)` and `PolynomiallyBounded q`
  (negligibility is not claimed for super-polynomial circuit families). Word ports, strict-PPT
  certificates, execution caps, and emulation theorems require `[NeZero n]`.
* **Source vs. target profile restrictions (`#5293`, `#10521`).** All source profiles restrict
  general adversaries to `SteadyAdversaryAdmissible` (`dummyAdversary` is eligible). Uncapped
  targets (`Computational.Profile.all`, `reactiveSFERuntimeTarget`, `reactiveSFECallTarget`) impose
  no `Computational.ExecCap`; `RuntimeBudget` bounds only `(Z, draw)` with reply-cap floor `0`.
  `Profile.execCut` targets enforce full ideal-side `Computational.ExecCap`, pairing with
  `HasPolyRequestCost` source profiles (dropping any call bound for `reactiveSFEProtocolOfHCom2OT`,
  even on non-downward-closed corruption sets, via `hasPolyRequestCost_absorbAdversary`,
  `exists_polynomiallyBounded_calls_of_requestCost`, and coin fixing). Pointwise bounds and
  uncapped `reactiveSFEOfHCom2OTSource` / `reactiveSFEOfHCom2OTCallSource` are external-call-indexed
  via `ProbOracleComp.IsQueryBounded` (private coins uncharged), with
  `reactiveSFEOfHCom2OTCallSource` requiring `Adversary.IsPPT` via `Eligible` and scoping the call
  bound to `z ∈ (draw κ).eval.support`. Protocol `IsPPT`, real-side `ExecCap`, and closed real
  `IsPPT` require only unary-to-binary `cfg.maxRounds` and no steadiness on the adversary
  (`Adversary.IsPPT` and `AdversaryRequestCostBounded`, alongside `[NeZero n]`, environment
  `IsPPT`/`HasPolyRequestCost`, and polynomial-time parameter/circuit hypotheses); closed ideal
  `IsPPT` likewise requires no steadiness on the adversary and no separate `F` computability
  premise. `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers.
* **Computability.** `reactiveSFEProtocolOfBC`, `reactiveSFESimOfBC`, `reactiveSFEProtocolOfHCom2`,
  and `reactiveSFESimOfHCom2` are computable; `reactiveSFEProtocolOfHCom2OT`,
  `reactiveSFESimOfHCom2OT`, ports, `ℝ≥0` errors, and profiles are `noncomputable`, while strict-PPT
  certificates supply explicit polynomial-time Turing machines and codecs.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `ReactiveSFEOfHCom2OTNetQ`, `ReactiveSFEOfHCom2OTNetR`, `reactiveSFEOfHCom2OTNetPort`,
  `reactiveSFEOfHCom2OTRealNetPort`, `reactiveSFEProtocolOfHCom2OT`, `reactiveSFESimOfHCom2OT`,
  `reactiveSFEOfHCom2OTErr`, `reactiveSFEOfHCom2OTSource`, `reactiveSFEOfHCom2OTCallSource`,
  `reactiveSFEOfHCom2OTExecCutSource`.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `reactiveSFEOfHCom2OTSource_eligible_dummy`, `advantage_reactiveSFEOfHCom2OT_dummy_le`,
  `advantage_reactiveSFEOfHCom2OT_dummy_le_of_exact`, `advantage_reactiveSFEOfHCom2OT_compSim_le`,
  `advantage_reactiveSFEOfHCom2OT_compSim_le_of_exact`,
  `eval_exec_reactiveSFEOfHCom2OT_eq_of_le_one`, `negligible_reactiveSFEOfHCom2OTErr`.
* `reactiveSFEProtocolOfHCom2OT_isPPT`, `reactiveSFESimOfHCom2OT_isPPT`,
  `isPPT_compSim_reactiveSFESimOfHCom2OT`,
  `reactiveSFEOfHCom2OT_dummy_concreteWitness_of_syncBarrier`,
  `reactiveSFEOfHCom2OT_concreteWitness_of_syncBarrier`,
  `reactiveSFEOfHCom2OT_concreteEmulates_of_syncBarrier`,
  `reactiveSFEOfHCom2OT_emulatesOn_of_syncBarrier`,
  `reactiveSFEOfHCom2OT_execCut_dummy_witness_of_syncBarrier`,
  `reactiveSFEOfHCom2OT_execCut_witness_of_syncBarrier`,
  `reactiveSFEOfHCom2OT_emulatesOn_execCut_of_syncBarrier`,
  `execCap_reactiveSFEProtocolOfHCom2OT_of_cost`,
  `isPPT_real_exec_reactiveSFEOfHCom2OT_of_cost`,
  `isPPT_ideal_exec_reactiveSFEOfHCom2OT_of_cost`.
* `exists_reactiveSFEOfMultiParty_emulatesOn_of_syncBarrier`: single outermost circuit compilation
  delivering `reactiveSFEProtocolOfBC`, `reactiveSFEProtocolOfHCom2`, and
  `reactiveSFEProtocolOfHCom2OT` simultaneously for every deterministic polynomial-time
  transition `F`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC emulation
  and composition context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Sections 7.5.2.3–7.5.4: multi-party Boolean-circuit evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Pairwise commitments and unidirectional bit OT over `(fHCom2Word, fot Bool)` -/

/-- Raw network query type of `reactiveSFEProtocolOfHCom2OT`. -/
abbrev ReactiveSFEOfHCom2OTNetQ (n : ℕ) : Type :=
  ReactiveSFEComposeNetQ n (AuthGMWOfHCom2OTCompNetQ n)

/-- Raw network reply type of `reactiveSFEProtocolOfHCom2OT`. -/
abbrev ReactiveSFEOfHCom2OTNetR (n : ℕ) : Type :=
  ReactiveSFEComposeNetR (AuthGMWOfHCom2OTCompNetR n)

/-- Raw network word port of `reactiveSFEProtocolOfHCom2OT`. -/
noncomputable abbrev reactiveSFEOfHCom2OTNetPort (n : ℕ) [NeZero n] :
    WordPort (ReactiveSFEOfHCom2OTNetQ n) (ReactiveSFEOfHCom2OTNetR n) :=
  reactiveSFEComposeNetPort n (authGMWOfHCom2OTCompNetPort n)

/-- Routed real-world network word port of `reactiveSFEProtocolOfHCom2OT`. -/
noncomputable abbrev reactiveSFEOfHCom2OTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfHCom2OTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfHCom2OTNetR n)) :=
  reactiveSFEComposeRealNetPort n (authGMWOfHCom2OTCompNetPort n)

/-- Multi-round reactive `n`-party SFE protocol over local pairwise `fHCom2Word` and nested
dynamic-SID local `fot Bool` oriented `pair0 e → pair1 e` (inherits synchronous barriers, implicit
broadcast transcripts, and inline authenticated channels; `#1212`). -/
@[expose] noncomputable def reactiveSFEProtocolOfHCom2OT (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfHCom2OTNetQ n) (ReactiveSFEOfHCom2OTNetR n) :=
  compose (reactiveSFEHybrid n cfg C) (authGMWWordProtocolOfHCom2OT n (reactiveSFECap n cfg C))

/-- Straight-line dummy-adversary simulator for `reactiveSFEProtocolOfHCom2OT` against
`fReactiveSFE` (`#1212`). -/
@[expose] noncomputable def reactiveSFESimOfHCom2OT (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfHCom2OTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfHCom2OTNetR n))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  compSim (reactiveSFESim n cfg C) (hybridSim (authGMWWordSimOfHCom2OT n (reactiveSFECap n cfg C)))

/-- External-call-indexed statistical error of `reactiveSFEProtocolOfHCom2OT` against
`fReactiveSFE` when `q` external calls enter the composition (all `n : ℕ`). -/
@[expose] noncomputable def reactiveSFEOfHCom2OTErr (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfHCom2OTErr n (reactiveSFECap n cfg C) κ
    (ucAbsorbBound q (reactiveSFEHybridBudget n cfg C κ))

/-- Uncapped asymptotic source profile of `reactiveSFEProtocolOfHCom2OT`:
`SteadyAdversaryAdmissible` adversaries (`#5293`) and either downward-closed `Cset` or polynomially
bounded external calls (`ProbOracleComp.IsQueryBounded`, private coins uncharged; `#10521`). -/
@[expose] noncomputable def reactiveSFEOfHCom2OTSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfHCom2OTNetQ n) (ReactiveSFEOfHCom2OTNetR n) AdvQ AdvR where
  network := reactiveSFEOfHCom2OTRealNetPort n
  adversary := SteadyAdversaryAdmissible (reactiveSFEOfHCom2OTRealNetPort n) ctl
  tester A Cset Z := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧
      ∀ κ z, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (q κ)

/-- External-call-indexed concrete source profile of `reactiveSFEProtocolOfHCom2OT`:
`SteadyAdversaryAdmissible` adversaries and either downward-closed `Cset` or `q` external calls on
the support of `draw κ` (private coins uncharged; `#10521`). -/
@[expose] noncomputable def reactiveSFEOfHCom2OTCallSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfHCom2OTNetQ n) (ReactiveSFEOfHCom2OTNetR n) AdvQ AdvR ℕ where
  adversary := (reactiveSFEOfHCom2OTSource n ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- Execution-cut source profile of `reactiveSFEProtocolOfHCom2OT`: `SteadyAdversaryAdmissible`
adversaries and `HasPolyRequestCost` environments, with no call bound for any `Cset` (`#10521`). -/
noncomputable abbrev reactiveSFEOfHCom2OTExecCutSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :=
  reactiveSFEComposeExecCutSource n (authGMWOfHCom2OTCompNetPort n) ctl

/-- `dummyAdversary` is eligible in `reactiveSFEOfHCom2OTSource` (and definitionally in
`reactiveSFEOfHCom2OTCallSource` and `reactiveSFEOfHCom2OTExecCutSource`). -/
theorem reactiveSFEOfHCom2OTSource_eligible_dummy (n : ℕ) [NeZero n] :
    (reactiveSFEOfHCom2OTSource n (reactiveSFEOfHCom2OTRealNetPort n)).Eligible
      (reactiveSFEOfHCom2OTRealNetPort n) (dummyAdversary n _ _) :=
  reactiveSFEComposeSteadySource_eligible_dummy n (authGMWOfHCom2OTCompNetPort n)

/-- External-call-indexed pointwise dummy-adversary advantage bound for
`reactiveSFEProtocolOfHCom2OT` at a single `κ` (private coins uncharged via coin fixing, all
`n : ℕ`; `#1212`). -/
theorem advantage_reactiveSFEOfHCom2OT_dummy_le (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ q : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfHCom2OTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfHCom2OTNetR n)))
    (z : List Bool) (hq : ProbOracleComp.IsQueryBounded (Z κ z) q) :
    advantage (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfHCom2OT n cfg C) Cset Z κ z ≤
      reactiveSFEOfHCom2OTErr n cfg C κ q := by
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le
    (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol
    (dummyAdversary n _ _) (reactiveSFESimOfHCom2OT n cfg C) Cset Z hq
  refine hle.trans ?_
  rw [reactiveSFEProtocolOfHCom2OT, reactiveSFESimOfHCom2OT,
    advantage_reactiveSFECompose_dummy_eq n cfg C _ _ κ hCeval]
  refine advantage_authGMWWordProtocolOfHCom2OT_compSim_le n (reactiveSFECap n cfg C)
    (dummyAdversary n _ _) Cset (absorbHybrid Cset (reactiveSFEHybrid n cfg C) fun _ _ => prog)
    κ (ucAbsorbBound q (reactiveSFEHybridBudget n cfg C κ)) z ?_
  rw [absorbAdversary_dummy]
  exact Machine.isQueryBounded_link (isBounded_routeCorrupt Cset
    (isBounded_hybridWrap (isBounded_reactiveSFEHybrid n cfg C κ Cset))) hprog

/-- Call-free pointwise dummy-adversary advantage bound for `reactiveSFEProtocolOfHCom2OT` when
`Cset` is downward closed (all `n : ℕ`; `#1212`). -/
theorem advantage_reactiveSFEOfHCom2OT_dummy_le_of_exact (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin n)} (hCset : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfHCom2OTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfHCom2OTNetR n))) (z : List Bool) :
    advantage (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfHCom2OT n cfg C) Cset Z κ z ≤
      authGMWOfHCom2OTBaseErr n (reactiveSFECap n cfg C) κ := by
  rw [reactiveSFEProtocolOfHCom2OT, reactiveSFESimOfHCom2OT,
    advantage_reactiveSFECompose_dummy_eq n cfg C _ _ κ hCeval]
  exact advantage_authGMWWordProtocolOfHCom2OT_compSim_le_of_exact n (reactiveSFECap n cfg C)
    (dummyAdversary n _ _) hCset (absorbHybrid Cset (reactiveSFEHybrid n cfg C) Z) κ z

/-- External-call-indexed pointwise general-adversary advantage bound for
`reactiveSFEProtocolOfHCom2OT` at a single `κ` (private coins uncharged, all `n : ℕ`; `#1212`). -/
theorem advantage_reactiveSFEOfHCom2OT_compSim_le (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ q : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfHCom2OTNetQ n) (ReactiveSFEOfHCom2OTNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfHCom2OT n cfg C) A) Cset Z κ z ≤
      reactiveSFEOfHCom2OTErr n cfg C κ q :=
  (advantage_compSim ..).trans_le
    (advantage_reactiveSFEOfHCom2OT_dummy_le n cfg C κ q hCeval Cset _ z hq)

/-- Call-free pointwise general-adversary advantage bound for `reactiveSFEProtocolOfHCom2OT` when
`Cset` is downward closed (all `n : ℕ`; `#1212`). -/
theorem advantage_reactiveSFEOfHCom2OT_compSim_le_of_exact (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfHCom2OTNetQ n) (ReactiveSFEOfHCom2OTNetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfHCom2OT n cfg C) A) Cset Z κ z ≤
      authGMWOfHCom2OTBaseErr n (reactiveSFECap n cfg C) κ :=
  (advantage_compSim ..).trans_le
    (advantage_reactiveSFEOfHCom2OT_dummy_le_of_exact n cfg C κ hCeval hCset _ z)

/-- Exact zero-error `ProbComp.eval` simulation for `reactiveSFEProtocolOfHCom2OT` for every
`n ≤ 1`, every `Cset`, and every (possibly unbounded) adversary and environment (no call bound). -/
theorem eval_exec_reactiveSFEOfHCom2OT_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfHCom2OTNetQ n) (ReactiveSFEOfHCom2OTNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveSFEProtocolOfHCom2OT n cfg C) A Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfHCom2OT n cfg C) A) Cset Z κ z).eval := by
  have hpc : pairCount n = 0 := by rcases n with _ | _ | _ <;> [decide; decide; omega]
  have hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset := fun i j hij => by omega
  let cap := reactiveSFECap n cfg C
  let Z' := absorbHybrid Cset (reactiveSFEHybrid n cfg C) (absorbAdversary Cset A Z)
  let S₁ := authGMWWordTailSimOfHCom2OT n cap
  let S₂ := compSim (authGMWWordSimOfHCom2 n cap) S₁
  have h1 := advantage_authGMWWordProtocolOfHCom2OT_tailSim_le_of_exact n cap hdown Z' κ z
  have h2 : advantage (authGMWWordProtocolOfHCom2 n cap) (authGMWWordProtocol n cap)
      S₁ S₂ Cset Z' κ z ≤ multiHComErr n (authGMWMultiCap n cap) Cset κ :=
    (advantage_compSim ..).trans_le (advantage_authGMWWordOfHCom2_slot0_le n cap Cset _ κ z)
  have h3 := advantage_authGMWWord_compSim_le n cap S₂ Cset Z' κ z
  have hle : advantage (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol A
      (compSim (reactiveSFESimOfHCom2OT n cfg C) A) Cset Z κ z ≤
      (pairCount n : ℝ≥0) * hComMulOfHCom2Err (authGMWPairCap cap) κ +
        (multiHComErr n (authGMWMultiCap n cap) Cset κ +
          (cap κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
            (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
    rw [reactiveSFEProtocolOfHCom2OT, reactiveSFESimOfHCom2OT,
      advantage_reactiveSFECompose_compSim_eq n cfg C _ _ κ hCeval]
    exact (advantage_triangle _ (authGMWWordProtocolOfHCom2 n cap) _ _ S₁ _ Cset Z' κ z).trans
      (add_le_add h1 ((advantage_triangle _ (authGMWWordProtocol n cap) _ S₁ S₂ _ Cset Z' κ
        z).trans (add_le_add h2 h3)))
  rcases corruptSet_empty_or_univ_of_le_one hn Cset with rfl | rfl
  · simp only [hpc, Nat.cast_zero, zero_mul, multiHComErr_empty, Finset.card_empty, mul_zero,
      add_zero] at hle
    exact Game.advantage_eq_zero_iff.mp (le_antisymm hle zero_le)
  · simp only [hpc, Nat.cast_zero, zero_mul, multiHComErr_univ, Finset.card_univ, Fintype.card_fin,
      Nat.sub_self, mul_zero, add_zero] at hle
    exact Game.advantage_eq_zero_iff.mp (le_antisymm hle zero_le)

/-- `reactiveSFEOfHCom2OTErr n cfg C κ (q κ)` is negligible for every `n : ℕ` (including `n = 0`)
whenever `reactiveSFECap n cfg C` and `q` are `PolynomiallyBounded`. -/
theorem negligible_reactiveSFEOfHCom2OTErr (n : ℕ) {cfg : ReactiveSFEParams} {q : ℕ → ℕ}
    (C : ReactiveSFECircuitFamily n cfg)
    (hcap : PolynomiallyBounded (reactiveSFECap n cfg C)) (hq : PolynomiallyBounded q) :
    Negligible (fun κ => reactiveSFEOfHCom2OTErr n cfg C κ (q κ)) := by
  have hb := polynomiallyBounded_reactiveSFEHybridBudget n C hcap
  refine negligible_authGMWOfHCom2OTErr n hcap ?_
  unfold ucAbsorbBound
  fun_prop

section BinaryHCom2OT

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveSFEOfHCom2OTNetQ n) (ReactiveSFEOfHCom2OTNetR n) AdvQ AdvR}
include hR hwS hwI hC

/-- `reactiveSFEProtocolOfHCom2OT` is uniform strict PPT (requires only binary `cfg.maxRounds`). -/
theorem reactiveSFEProtocolOfHCom2OT_isPPT :
    (reactiveSFEProtocolOfHCom2OT n cfg C).IsPPT
      (reactiveSFEPartyPort n) (reactiveSFEOfHCom2OTNetPort n) :=
  reactiveSFEHybrid_isPPT_compose n C hR hwS hwI hC
    (authGMWWordProtocolOfHCom2OT_isPPT n
      (computableInPolyTime_reactiveSFECap_binary n hR hwS hwI hC))

/-- Real-side `Computational.ExecCap` of `reactiveSFEProtocolOfHCom2OT` (no steadiness, binary
`cfg.maxRounds`; `#10521`). -/
theorem execCap_reactiveSFEProtocolOfHCom2OT_of_cost
    (hA : A.IsPPT (reactiveSFEOfHCom2OTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfHCom2OTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveSFEOfHCom2OTNetPort n) ctl
      (reactiveSFEProtocolOfHCom2OT n cfg C) A Cset Z :=
  execCap_reactiveSFECompose_of_cost n C hR hwS hwI hC
    (authGMWWordProtocolOfHCom2OT_isPPT n
      (computableInPolyTime_reactiveSFECap_binary n hR hwS hwI hC))
    hA hcostA Cset hZ

/-- Uniform closed strict-PPT real output law of `reactiveSFEProtocolOfHCom2OT` (no steadiness,
binary `cfg.maxRounds`; `#10521`). -/
theorem isPPT_real_exec_reactiveSFEOfHCom2OT_of_cost
    (hA : A.IsPPT (reactiveSFEOfHCom2OTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfHCom2OTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (reactiveSFEProtocolOfHCom2OT n cfg C) A Cset Z κ z) :=
  isPPT_real_exec_reactiveSFECompose_of_cost n C hR hwS hwI hC
    (authGMWWordProtocolOfHCom2OT_isPPT n
      (computableInPolyTime_reactiveSFECap_binary n hR hwS hwI hC))
    hA hcostA Cset hZ hcostZ

end BinaryHCom2OT

section UnaryHCom2OT

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  {F : ℕ × List Bool → List Bool}
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveSFEOfHCom2OTNetQ n) (ReactiveSFEOfHCom2OTNetR n) AdvQ AdvR}
include hR hwS hwI hC

/-- `reactiveSFESimOfHCom2OT` is uniform strict PPT. -/
theorem reactiveSFESimOfHCom2OT_isPPT :
    (reactiveSFESimOfHCom2OT n cfg C).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveSFEOfHCom2OTRealNetPort n) :=
  reactiveSFEComposeSim_isPPT n C hR hwS hwI hC
    (authGMWWordSimOfHCom2OT_isPPT n
      (computableInPolyTime_reactiveSFECap_binary n (by polytime) hwS hwI hC))

/-- Every `SteadyAdversaryAdmissible` adversary composes with `reactiveSFESimOfHCom2OT` to a
strict-PPT simulator over `reactiveSFEIdealNetPort n`. -/
theorem isPPT_compSim_reactiveSFESimOfHCom2OT
    (hA : SteadyAdversaryAdmissible (reactiveSFEOfHCom2OTRealNetPort n) ctl A) :
    (compSim (reactiveSFESimOfHCom2OT n cfg C) A).IsPPT (reactiveSFEIdealNetPort n) ctl :=
  hA.isPPT_compSim (reactiveSFESimOfHCom2OT_isPPT n C hR hwS hwI hC)

variable (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
    (F (κ, List.ofFn x)).getD j.val false)
include hCeval

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
unidirectional `fot Bool`; uncapped `#10521`): external-call-indexed dummy concrete witness. -/
theorem reactiveSFEOfHCom2OT_dummy_concreteWitness_of_syncBarrier :
    Computational.ConcreteWitness
      (reactiveSFEOfHCom2OTCallSource n (reactiveSFEOfHCom2OTRealNetPort n))
      (reactiveSFECallTarget n (reactiveSFEOfHCom2OTRealNetPort n))
      (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfHCom2OT n cfg C)
      (fun _ q => q) (reactiveSFEOfHCom2OTErr n cfg C) where
  eligible := ⟨reactiveSFESimOfHCom2OT_isPPT n C hR hwS hwI hC, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hCset => (advantage_reactiveSFEOfHCom2OT_dummy_le_of_exact n cfg C κ (hCeval κ)
        hCset Z z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_reactiveSFEOfHCom2OT_dummy_le n cfg C κ q (hCeval κ) Cset Z z
        (by simpa only [absorbAdversary_dummy] using hq z hz)

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (`SteadyAdversaryAdmissible`
`#5293`, uncapped `#10521`): external-call-indexed concrete witness for any eligible `A`. -/
theorem reactiveSFEOfHCom2OT_concreteWitness_of_syncBarrier (ctl : WordPort AdvQ AdvR)
    (hA : (reactiveSFEOfHCom2OTSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (reactiveSFEOfHCom2OTCallSource n ctl) (reactiveSFECallTarget n ctl)
      (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfHCom2OT n cfg C) A)
      (fun _ q => q) (reactiveSFEOfHCom2OTErr n cfg C) where
  eligible := ⟨isPPT_compSim_reactiveSFESimOfHCom2OT n C hR hwS hwI hC hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hCset => (advantage_reactiveSFEOfHCom2OT_compSim_le_of_exact n cfg C κ (hCeval κ) A
        hCset Z z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_reactiveSFEOfHCom2OT_compSim_le n cfg C κ q (hCeval κ) A Cset Z z
        (hq z hz)

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
unidirectional `fot Bool`; uncapped `#10521`, not ITM UC [Canetti2020]): external-call-indexed
`ConcreteEmulates`. -/
theorem reactiveSFEOfHCom2OT_concreteEmulates_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (reactiveSFEOfHCom2OTCallSource n ctl) (reactiveSFECallTarget n ctl)
      (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol
      (fun _ q => q) (reactiveSFEOfHCom2OTErr n cfg C) :=
  fun _ hA => ⟨_, reactiveSFEOfHCom2OT_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl
    hA⟩

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
unidirectional `fot Bool`; uncapped `#10521`, not ITM UC [Canetti2020]): asymptotic `EmulatesOn`
over `reactiveSFEOfHCom2OTSource`. -/
theorem reactiveSFEOfHCom2OT_emulatesOn_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfHCom2OTSource n ctl) (Computational.Profile.all (reactiveSFEIdealNetPort n))
      (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol := fun _ hA =>
  ⟨_, (reactiveSFEOfHCom2OT_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl
      hA).toWitness PolynomiallyBounded id (fun _ _ h _ => ⟨h.1, trivial⟩)
    (fun _ _ hZ _ _ => hZ.2.elim
      (fun hCset => ⟨fun _ => 0, .const 0, .of_forall fun _ => .inl hCset⟩)
      fun ⟨q, hq, hbd⟩ => ⟨q, hq, .of_forall fun κ => .inr fun z _ => hbd κ z⟩)
    fun _ => negligible_reactiveSFEOfHCom2OTErr n C
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded⟩

private theorem close_reactiveSFEOfHCom2OT_of_cost
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfHCom2OTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.Close
      (exec (reactiveSFEProtocolOfHCom2OT n cfg C) A Cset Z)
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfHCom2OT n cfg C) A) Cset Z) := by
  have hcap := (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded
  intro draw hdraw
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveSFEOfHCom2OTRealNetPort n) ctl hcostA Cset Z hcostZ) hdraw
  exact negligible_of_le (negligible_reactiveSFEOfHCom2OTErr n C hcap hq) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
      advantage_reactiveSFEOfHCom2OT_compSim_le n cfg C κ (q κ) (hCeval κ) A Cset Z z
        (hcalls κ z hz)

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (`HasPolyRequestCost`
`#10521`, no call bound): `dummyAdversary` witness into `Profile.execCut` of `fReactiveSFE`. -/
theorem reactiveSFEOfHCom2OT_execCut_dummy_witness_of_syncBarrier :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfHCom2OTRealNetPort n)
      (reactiveSFEOfHCom2OTExecCutSource n (reactiveSFEOfHCom2OTRealNetPort n))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
        (reactiveSFEOfHCom2OTRealNetPort n) (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfHCom2OT n cfg C) :=
  reactiveSFECompose_execCut_witness n
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded
    (reactiveSFESimOfHCom2OT_isPPT n C hR hwS hwI hC) fun Cset _ _ hcostZ =>
      (close_reactiveSFEOfHCom2OT_of_cost n C hR hwS hwI hC hCeval
        (reactiveSFEOfHCom2OTSource_eligible_dummy n).2.requestCostBounded Cset hcostZ).trans
        (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (`SteadyAdversaryAdmissible`
`#5293`, `HasPolyRequestCost` `#10521`, no call bound): eligible-adversary witness into
`Profile.execCut`. -/
theorem reactiveSFEOfHCom2OT_execCut_witness_of_syncBarrier (ctl : WordPort AdvQ AdvR)
    (hA : (reactiveSFEOfHCom2OTExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfHCom2OTExecCutSource n ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfHCom2OT n cfg C) A) :=
  reactiveSFECompose_execCut_witness n
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded
    (isPPT_compSim_reactiveSFESimOfHCom2OT n C hR hwS hwI hC hA.2) fun Cset _ _ hcostZ =>
      close_reactiveSFEOfHCom2OT_of_cost n C hR hwS hwI hC hCeval hA.2.requestCostBounded Cset
        hcostZ

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
unidirectional `fot Bool`; `HasPolyRequestCost` `#10521`, no call bound, not ITM UC [Canetti2020]):
`EmulatesOn` into `Profile.execCut` of `fReactiveSFE`. -/
theorem reactiveSFEOfHCom2OT_emulatesOn_execCut_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfHCom2OTExecCutSource n ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol :=
  fun _ hA => ⟨_, reactiveSFEOfHCom2OT_execCut_witness_of_syncBarrier n C hR hwS hwI hC hCeval ctl
    hA⟩

/-- Uniform closed strict-PPT ideal output law of `fReactiveSFE n cfg F` with
`compSim (reactiveSFESimOfHCom2OT n cfg C) A` (no steadiness, no separate `F` computability
premise; `#10521`). -/
theorem isPPT_ideal_exec_reactiveSFEOfHCom2OT_of_cost
    (hA : A.IsPPT (reactiveSFEOfHCom2OTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfHCom2OTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfHCom2OT n cfg C) A) Cset Z κ z) :=
  isPPT_ideal_exec_fReactiveSFE_compSim_of_cost n C (by polytime) hwS hwI hC hCeval
    (reactiveSFESimOfHCom2OT_isPPT n C hR hwS hwI hC) hA hcostA Cset hZ hcostZ

end UnaryHCom2OT

/-! ### Single outermost circuit compilation across all three multiparty hybrids -/

/-- **Synchronous-barrier intermediate step: multi-round reactive polynomial-time `n`-party SFE
over all three multiparty malicious GMW hybrids** (intermediate step toward `#1212`, `#5285`, and
`#10521`; synchronous barriers, explicit local broadcast in `reactiveSFEProtocolOfBC` vs. implicit
broadcast transcripts in `reactiveSFEProtocolOfHCom2` and `reactiveSFEProtocolOfHCom2OT`,
unidirectional `pair0 e → pair1 e` local `fot Bool` and inline channels in
`reactiveSFEProtocolOfHCom2OT`, deterministic transition `F`, fixed `n ≥ 1`, static corruption,
single session, corruption-gated abort, `SteadyAdversaryAdmissible` adversaries `#5293`,
`HasPolyRequestCost` environments `#10521` on the `Profile.execCut` sources vs. `True` on
`reactiveSFEOfBCSource`/`reactiveSFEOfHCom2Source` and downward-closed-or-external-call-bounded on
`reactiveSFEOfHCom2OTSource` for uncapped `Profile.all`, zero hardness assumptions relative to the
local ideal subroutines; neither `Computational.Realizes` nor `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]).

Compiles `F` once via `exists_reactiveSFECircuitFamily` into a single uniform transition-circuit
family `C` (chosen before `ctl`, `A`, `Cset`, `Z`, and `draw`) and delivers strict PPT, negligible
error bounds, direct dummy `Profile.execCut` witnesses, and uncapped plus `Profile.execCut`
`Computational.EmulatesOn` simultaneously for `reactiveSFEProtocolOfBC`,
`reactiveSFEProtocolOfHCom2`, and `reactiveSFEProtocolOfHCom2OT`. -/
theorem exists_reactiveSFEOfMultiParty_emulatesOn_of_syncBarrier (n : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n cfg,
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      ((reactiveSFEProtocolOfBC n cfg C).IsPPT
          (reactiveSFEPartyPort n) (reactiveSFEOfBCNetPort n) ∧
        (reactiveSFEProtocolOfHCom2 n cfg C).IsPPT
          (reactiveSFEPartyPort n) (reactiveSFEOfHCom2NetPort n) ∧
        (reactiveSFEProtocolOfHCom2OT n cfg C).IsPPT
          (reactiveSFEPartyPort n) (reactiveSFEOfHCom2OTNetPort n)) ∧
      (Negligible (authGMWWordErr n (reactiveSFECap n cfg C)) ∧
        Negligible (reactiveSFEOfHCom2Err n cfg C) ∧
        ∀ q, PolynomiallyBounded q →
          Negligible fun κ => reactiveSFEOfHCom2OTErr n cfg C κ (q κ)) ∧
      (Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfBCRealNetPort n)
          (reactiveSFEOfBCExecCutSource n (reactiveSFEOfBCRealNetPort n))
          (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
            (reactiveSFEOfBCRealNetPort n) (fReactiveSFE n cfg F).toProtocol)
          (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol
          (dummyAdversary n _ _) (reactiveSFESimOfBC n cfg C) ∧
        Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfHCom2RealNetPort n)
          (reactiveSFEOfHCom2ExecCutSource n (reactiveSFEOfHCom2RealNetPort n))
          (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
            (reactiveSFEOfHCom2RealNetPort n) (fReactiveSFE n cfg F).toProtocol)
          (reactiveSFEProtocolOfHCom2 n cfg C) (fReactiveSFE n cfg F).toProtocol
          (dummyAdversary n _ _) (reactiveSFESimOfHCom2 n cfg C) ∧
        Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfHCom2OTRealNetPort n)
          (reactiveSFEOfHCom2OTExecCutSource n (reactiveSFEOfHCom2OTRealNetPort n))
          (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
            (reactiveSFEOfHCom2OTRealNetPort n) (fReactiveSFE n cfg F).toProtocol)
          (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol
          (dummyAdversary n _ _) (reactiveSFESimOfHCom2OT n cfg C)) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        (Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
            (reactiveSFEOfBCSource n ctl) (Computational.Profile.all (reactiveSFEIdealNetPort n))
            (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol ∧
          Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
            (reactiveSFEOfBCExecCutSource n ctl)
            (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
              (fReactiveSFE n cfg F).toProtocol)
            (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol) ∧
        (Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
            (reactiveSFEOfHCom2Source n ctl)
            (Computational.Profile.all (reactiveSFEIdealNetPort n))
            (reactiveSFEProtocolOfHCom2 n cfg C) (fReactiveSFE n cfg F).toProtocol ∧
          Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
            (reactiveSFEOfHCom2ExecCutSource n ctl)
            (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
              (fReactiveSFE n cfg F).toProtocol)
            (reactiveSFEProtocolOfHCom2 n cfg C) (fReactiveSFE n cfg F).toProtocol) ∧
        (Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
            (reactiveSFEOfHCom2OTSource n ctl)
            (Computational.Profile.all (reactiveSFEIdealNetPort n))
            (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol ∧
          Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
            (reactiveSFEOfHCom2OTExecCutSource n ctl)
            (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
              (fReactiveSFE n cfg F).toProtocol)
            (reactiveSFEProtocolOfHCom2OT n cfg C) (fReactiveSFE n cfg F).toProtocol) := by
  obtain ⟨C, hcode, hCeval⟩ := exists_reactiveSFECircuitFamily n hwS hwI hwO hF
  have hRB : ComputableInPolyTime cfg.maxRounds encUnary encNat := by polytime
  have hcap := (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hcode).polynomiallyBounded
  exact ⟨C, hcode, hCeval,
    ⟨reactiveSFEProtocolOfBC_isPPT n C hRB hwS hwI hcode,
      reactiveSFEProtocolOfHCom2_isPPT n C hRB hwS hwI hcode,
      reactiveSFEProtocolOfHCom2OT_isPPT n C hRB hwS hwI hcode⟩,
    ⟨negligible_authGMWWordErr n hcap, negligible_reactiveSFEOfHCom2Err n C hcap,
      fun _ hq => negligible_reactiveSFEOfHCom2OTErr n C hcap hq⟩,
    ⟨reactiveSFEOfBC_execCut_dummy_witness_of_syncBarrier n C hR hwS hwI hcode hCeval,
      reactiveSFEOfHCom2_execCut_dummy_witness_of_syncBarrier n C hR hwS hwI hcode hCeval,
      reactiveSFEOfHCom2OT_execCut_dummy_witness_of_syncBarrier n C hR hwS hwI hcode hCeval⟩,
    fun ctl =>
      ⟨⟨reactiveSFEOfBC_emulatesOn_of_syncBarrier n C hR hwS hwI hcode hCeval ctl,
          reactiveSFEOfBC_emulatesOn_execCut_of_syncBarrier n C hR hwS hwI hcode hCeval ctl⟩,
        ⟨reactiveSFEOfHCom2_emulatesOn_of_syncBarrier n C hR hwS hwI hcode hCeval ctl,
          reactiveSFEOfHCom2_emulatesOn_execCut_of_syncBarrier n C hR hwS hwI hcode hCeval ctl⟩,
        ⟨reactiveSFEOfHCom2OT_emulatesOn_of_syncBarrier n C hR hwS hwI hcode hCeval ctl,
          reactiveSFEOfHCom2OT_emulatesOn_execCut_of_syncBarrier n C hR hwS hwI hcode hCeval ctl⟩⟩⟩

end Cslib.Crypto.Protocols.UC

end

/-! ### Checked non-vacuity, boundary, and `#10521` separation witnesses -/

namespace Cslib.Crypto.Protocols.UC

section BoundaryWitnesses

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Computational
open scoped NNReal

private def rGrowCfg : ReactiveSFEParams :=
  ⟨fun κ => κ + 1, fun κ => κ + 1, fun κ => κ + 1, fun κ => κ + 1⟩

private def rGrowF : ℕ × List Bool → List Bool := fun p => p.2.map (!·)

private def rScaleEnv {Q R : Type} (q : Q) :
    Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) Q R := fun κ _ => do
  let _ ← queryParty (AdvQ := Q) (AdvR := R) (0 : Fin 3) (.input 0 (List.replicate (κ + 1) true))
  let _ ← queryAdv (n := 3) (In := ReactiveSFEInput) (Out := SFEOutput (List Bool)) (AdvR := R) q
  pure true

private theorem comp_rPartyInput0 {γ : Type} {encIn : γ ↪ List Bool} {v : γ → List Bool}
    (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun x => (reactiveSFEPartyPort 3).query ((0 : Fin 3), .input 0 (v x)))
      encIn encBits := by
  have h : ComputableInPolyTime (fun x => ((0 : Fin 3), (0, some (v x)))) encIn
      (encProd (encFinEnum (Fin 3)) (encProd encNat (encOption encBits))) := by
    polytime
  exact h.encoding_comp

private theorem rScaleEnv_isPPT {Q R : Type} (ctl : WordPort Q R) (q : Q) :
    (rScaleEnv (R := R) q).IsPPT (reactiveSFEPartyPort 3) ctl := by
  let iE := WordInterface.exec (reactiveSFEPartyPort 3) ctl
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun e : EnvParam => List.replicate (e.secParam + 1) true)
      encEnvParam encBits := by realize_ppt
  have hq0 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (comp_rPartyInput0 hv) hlim
  have hq1 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (ctl.query q)) hlim
  exact (hq0.seq (hq1.map (.const true))).congr fun _ _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [rScaleEnv, queryParty, queryAdv, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        WordInterface.lowerQuery, map_eq_bind_pure_comp, iE, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

private theorem rScaleEnv_cost {Q R : Type} (ctl : WordPort Q R) (q : Q) :
    HasPolyRequestCost (reactiveSFEPartyPort 3) ctl (rScaleEnv (R := R) q) := by
  have _ := comp_rPartyInput0 (show ComputableInPolyTime (fun p : ℕ × List Bool =>
      List.replicate (p.1 + 1) true) (encProd encUnary encBits) encBits by realize_ppt)
  exact ⟨fun p => (((reactiveSFEPartyPort 3).query
      ((0 : Fin 3), .input 0 (List.replicate (p.1 + 1) true))).length + 1) +
      (((ctl.query q).length + 1) + 0),
    by realize_ppt, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

-- 1a. Dishonest-majority / non-downward-closed (`n = 3`, `Cset = {1, 2}`) call-source sharpness.
private example :
    let pOT := reactiveSFEOfHCom2OTRealNetPort 3
    let Zot := rScaleEnv (R := RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfHCom2OTNetR 3))
      (.inr (.inl ()))
    (¬ ∀ i j : Fin 3, i < j → j ∈ ({1, 2} : Finset (Fin 3)) → i ∈ ({1, 2} : Finset (Fin 3))) ∧
      (reactiveSFEOfHCom2OTCallSource 3 pOT).tester 0 0 (dummyAdversary 3 _ _) {0, 1} Zot
        (fun _ => pure []) ∧
      ¬ (reactiveSFEOfHCom2OTCallSource 3 pOT).tester 0 0 (dummyAdversary 3 _ _) {1, 2} Zot
        (fun _ => pure []) ∧
      (reactiveSFEOfHCom2OTCallSource 3 pOT).tester 0 2 (dummyAdversary 3 _ _) {1, 2} Zot
        (fun _ => pure []) := by
  intro pOT Zot
  refine ⟨fun h => absurd (h 0 1 (by decide) (by decide)) (by decide), .inl (by decide), ?_,
    .inr fun _ _ => (absorbAdversary_dummy (C := {1, 2}) (Z := Zot)).symm ▸
      ((OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0)⟩
  rintro (hd | hq)
  · exact absurd (hd 0 1 (by decide) (by decide)) (by decide)
  · have h0 := hq [] (by simp)
    rw [absorbAdversary_dummy] at h0
    have hq0 := (OracleComp.IsCostBounded.liftBind_iff.mp h0).1
    simp only [Sum.elim_inr] at hq0
    omega

-- 1b. Dishonest-majority / non-downward-closed (`n = 3`, `Cset = {1, 2}`) non-vacuity on
-- `exists_reactiveSFEOfMultiParty_emulatesOn_of_syncBarrier`, `execCut` carry, and output laws.
private example :
    let pOT := reactiveSFEOfHCom2OTRealNetPort 3
    let Zot := rScaleEnv (R := RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfHCom2OTNetR 3))
      (.inr (.inl ()))
    ∃ C : ReactiveSFECircuitFamily 3 rGrowCfg,
      (Profile.execCut (reactiveSFEPartyPort 3) (reactiveSFEBackPort 3) pOT
          (fReactiveSFE 3 rGrowCfg rGrowF).toProtocol).Tests
        (reactiveSFEPartyPort 3) pOT (reactiveSFESimOfHCom2OT 3 rGrowCfg C) {1, 2} Zot ∧
      IsPPT encBool (fun κ z => exec (reactiveSFEProtocolOfHCom2OT 3 rGrowCfg C)
        (dummyAdversary 3 _ _) {1, 2} Zot κ z) ∧
      IsPPT encBool (fun κ z => exec (fReactiveSFE 3 rGrowCfg rGrowF).toProtocol
        (compSim (reactiveSFESimOfHCom2OT 3 rGrowCfg C) (dummyAdversary 3 _ _))
        {1, 2} Zot κ z) := by
  intro pOT Zot
  have h1 : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary := by realize_ppt
  obtain ⟨C, hcode, hCeval, _, _, ⟨_, _, hwOT⟩, _⟩ :=
    exists_reactiveSFEOfMultiParty_emulatesOn_of_syncBarrier 3 (cfg := rGrowCfg) (F := rGrowF)
      h1 h1 h1 h1 (by realize_ppt [rGrowF])
  have hZ := rScaleEnv_isPPT pOT (.inr (.inl ()))
  have hZc := rScaleEnv_cost pOT (.inr (.inl ()))
  have hde := reactiveSFEOfHCom2OTSource_eligible_dummy 3
  exact ⟨C, hwOT.carry {1, 2} Zot ⟨hZ, hZc⟩,
    isPPT_real_exec_reactiveSFEOfHCom2OT_of_cost 3 C (by polytime) h1 h1 hcode hde.1
      hde.2.requestCostBounded {1, 2} hZ hZc,
    isPPT_ideal_exec_reactiveSFEOfHCom2OT_of_cost 3 C h1 h1 h1 hcode hCeval hde.1
      hde.2.requestCostBounded {1, 2} hZ hZc⟩

-- 2. Boundary `n = 0` and `n = 1`: exact `ProbComp.eval` simulation, `n = 0` negligibility,
-- and `n = 1` `Profile.execCut` emulation.
private example (κ : ℕ) (z : List Bool) (C0 : ReactiveSFECircuitFamily 0 rGrowCfg)
    (C1 : ReactiveSFECircuitFamily 1 rGrowCfg) (Cset1 : Finset (Fin 1))
    (A0 : ExecAdversary 0 ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfBCNetQ 0) (ReactiveSFEOfBCNetR 0) Unit Unit)
    (Z0 : Environment 0 ReactiveSFEInput (SFEOutput (List Bool)) Unit Unit)
    (A1 : ExecAdversary 1 ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfHCom2OTNetQ 1) (ReactiveSFEOfHCom2OTNetR 1) Unit Unit)
    (Z1 : Environment 1 ReactiveSFEInput (SFEOutput (List Bool)) Unit Unit)
    (h1 : ∀ x j, (C1 κ).eval Boolean.interpretation x j =
      (rGrowF (κ, List.ofFn x)).getD j.val false) :
    (exec (reactiveSFEProtocolOfBC 0 rGrowCfg C0) A0 ∅ Z0 κ z).eval =
      (exec (fReactiveSFECircuitFamily 0 rGrowCfg C0).toProtocol
        (compSim (reactiveSFESimOfBC 0 rGrowCfg C0) A0) ∅ Z0 κ z).eval ∧
    (exec (reactiveSFEProtocolOfHCom2OT 1 rGrowCfg C1) A1 Cset1 Z1 κ z).eval =
      (exec (fReactiveSFE 1 rGrowCfg rGrowF).toProtocol
        (compSim (reactiveSFESimOfHCom2OT 1 rGrowCfg C1) A1) Cset1 Z1 κ z).eval ∧
    (PolynomiallyBounded (reactiveSFECap 0 rGrowCfg C0) →
      Negligible (reactiveSFEOfHCom2Err 0 rGrowCfg C0) ∧
      Negligible (fun κ => reactiveSFEOfHCom2OTErr 0 rGrowCfg C0 κ κ)) ∧
    ∃ C : ReactiveSFECircuitFamily 1 rGrowCfg,
      EmulatesOn (reactiveSFEPartyPort 1) (reactiveSFEOfBCRealNetPort 1)
        (reactiveSFEOfBCExecCutSource 1 (reactiveSFEOfBCRealNetPort 1))
        (Profile.execCut (reactiveSFEPartyPort 1) (reactiveSFEBackPort 1)
          (reactiveSFEOfBCRealNetPort 1) (fReactiveSFE 1 rGrowCfg rGrowF).toProtocol)
        (reactiveSFEProtocolOfBC 1 rGrowCfg C) (fReactiveSFE 1 rGrowCfg rGrowF).toProtocol := by
  have hg : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary := by realize_ppt
  obtain ⟨C, _, _, _, _, _, hall⟩ := exists_reactiveSFEOfMultiParty_emulatesOn_of_syncBarrier 1
    (cfg := rGrowCfg) (F := rGrowF) hg hg hg hg (by realize_ppt [rGrowF])
  obtain ⟨⟨_, hBCexec⟩, _, _⟩ := hall (reactiveSFEOfBCRealNetPort 1)
  exact ⟨eval_exec_reactiveSFEOfBC_eq_of_le_one (by decide) rGrowCfg C0 κ
      (reactiveSFECircuitFamily_eval_eq C0 κ) A0 ∅ Z0 z,
    eval_exec_reactiveSFEOfHCom2OT_eq_of_le_one (by decide) rGrowCfg C1 κ h1 A1 Cset1 Z1 z,
    fun hcap => ⟨negligible_reactiveSFEOfHCom2Err 0 C0 hcap,
      negligible_reactiveSFEOfHCom2OTErr 0 C0 hcap (by fun_prop)⟩, C, hBCexec⟩

-- 3. `#10521` echo-doubling separation strictly reusing `DynamicMultiSessionExecCut.Separations`:
-- uncapped profiles accept `(dynDoublingAdv, dynFeedbackEnv)`, while all three `ExecCutSource`s
-- and `Profile.execCut` of `fReactiveSFE` (including under `compSim`) reject it.
private example (C : ReactiveSFECircuitFamily 3 rGrowCfg) (Cset : Finset (Fin 3)) :
    let Z := dynFeedbackEnv 3 ReactiveSFEInput (SFEOutput (List Bool))
    let A1 := dynDoublingAdv 3 _ (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 3))
    let A2 := dynDoublingAdv 3 _ (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfHCom2NetR 3))
    let A3 := dynDoublingAdv 3 _ (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfHCom2OTNetR 3))
    (reactiveSFEOfBCSource 3 dynEchoBitsPort).Eligible dynEchoBitsPort A1 ∧
      (reactiveSFEOfBCSource 3 dynEchoBitsPort).Tests
        (reactiveSFEPartyPort 3) dynEchoBitsPort A1 Cset Z ∧
      (reactiveSFEOfHCom2Source 3 dynEchoBitsPort).Tests
        (reactiveSFEPartyPort 3) dynEchoBitsPort A2 Cset Z ∧
      ¬ (reactiveSFEOfBCExecCutSource 3 dynEchoBitsPort).Tests
        (reactiveSFEPartyPort 3) dynEchoBitsPort A1 Cset Z ∧
      ¬ (reactiveSFEOfHCom2ExecCutSource 3 dynEchoBitsPort).Tests
        (reactiveSFEPartyPort 3) dynEchoBitsPort A2 Cset Z ∧
      ¬ (reactiveSFEOfHCom2OTExecCutSource 3 dynEchoBitsPort).Tests
        (reactiveSFEPartyPort 3) dynEchoBitsPort A3 Cset Z ∧
      ¬ (Profile.execCut (reactiveSFEPartyPort 3) (reactiveSFEBackPort 3) dynEchoBitsPort
          (fReactiveSFE 3 rGrowCfg rGrowF).toProtocol).Tests (reactiveSFEPartyPort 3)
        dynEchoBitsPort (compSim (reactiveSFESimOfHCom2OT 3 rGrowCfg C) A3) Cset Z := by
  intro Z A1 A2 A3
  have hZ := dynFeedbackEnv_isPPT (reactiveSFEPartyPort 3)
  have hno {NQ NR : Type} (net : WordPort NQ NR) :
      ¬ HasPolyRequestCost (reactiveSFEPartyPort 3) dynEchoBitsPort Z := fun hc =>
    not_adversaryCap_dynFeedbackEnv (reactiveSFEPartyPort 3) net Cset (fun _ _ _ => ⟨_, rfl⟩)
      ((dynDoublingAdv_isPPT 3 net).liftAdversary.replyCapOn_of_cost Cset Z hc)
  exact ⟨⟨dynDoublingAdv_isPPT 3 _, dynDoublingAdv_steady 3 _⟩, ⟨hZ, trivial⟩, ⟨hZ, trivial⟩,
    fun ⟨_, hc⟩ => hno (reactiveSFEOfBCRealNetPort 3) hc,
    fun ⟨_, hc⟩ => hno (reactiveSFEOfHCom2RealNetPort 3) hc,
    fun ⟨_, hc⟩ => hno (reactiveSFEOfHCom2OTRealNetPort 3) hc,
    fun ⟨_, hc, _⟩ => not_adversaryCap_dynFeedbackEnv (reactiveSFEPartyPort 3)
      (reactiveSFEIdealNetPort 3) (T := compSim (reactiveSFESimOfHCom2OT 3 rGrowCfg C) A3) Cset
      (fun _ _ ⟨⟨⟩, s⟩ => ⟨(PUnit.unit, s), rfl⟩) hc⟩

end BoundaryWitnesses

end Cslib.Crypto.Protocols.UC
