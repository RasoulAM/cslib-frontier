/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Multi-Round Reactive Polynomial-Time `n`-Party SFE over Ideal Bit OT

Original library composition (no cited external theorem; intermediate step toward `#1212`, `#5285`,
and `#10521`) composing `reactiveSFEHybrid` with `authGMWWordProtocolOfBitOT` at total capacity
`reactiveSFECap n cfg C`. The resulting protocol `reactiveSFEProtocolOfBitOT` realizes
`fReactiveSFE n cfg F` (and `fReactiveSFECircuitFamily n cfg C` via
`reactiveSFECircuitFamily_eval_eq`) using local ideal 1-out-of-2 bit OT `fot Bool` as its **only**
ideal subroutine, with zero computational hardness assumptions and zero uncertified reductions.

## Model boundary

Every theorem below is an intermediate step toward `#1212` (neither unrestricted
`Computational.Realizes` nor `Computational.BoundedEmulation`) in this library's constant-party,
single-session, static-corruption, pull-based, uniform strict-PPT word-port UC model; no equivalence
with interactive Turing machine UC [Canetti2020] is claimed.

* **Synchronous barriers and implicit broadcast (`#1212`).** The `_of_syncBarrier` suffix marks the
  stand-ins inherited from `authGMWHybridWord` (monolithic `AuthGMWNetQ.finalizeWire`,
  `Finset.Nonempty`-gated `AuthGMWNetQ.abort`, direct corruption-set branching, implicit relay of
  `mpGMWPairLinIn`, shared write-once transcript `AuthGMWHybridState.pub`) and
  `multiHComHybridWord` (implicit non-equivocating authenticated broadcast via
  `MultiHComHybridWordState.pub`, not an explicit broadcast subroutine, and `Finset.Nonempty`-gated
  synchronous abort via `MultiHComNetQ.abort`).
* **Subroutines and inline channels (`#1212`).** Only local (non-global) pairwise `fot Bool` is
  called (in both directions, via nested dynamic-SID sessions; no OT reversal). Authenticated
  point-to-point channels and proof announcements are modeled inline, as in `AuthGMWWordOfBitOT`.
* **Deterministic transitions and fixed `n` (`#1212`, `#5285`).** Transitions are deterministic and
  `n` is a fixed constant (not `n(κ)`). Pointwise advantage bounds and
  `negligible_reactiveSFEOfBitOTErr` hold for all `n : ℕ` (including `n = 0`) and arbitrary
  (possibly non-uniform) circuit families; word-port, strict-PPT, and emulation results require
  `[NeZero n]`.
* **Adversaries, environments, and auxiliary input (`#5293`, `#10521`).** Source profiles require
  `SteadyAdversaryAdmissible` so `compSim` with `reactiveSFESimOfBitOT` is strict PPT
  (`dummyAdversary` is eligible). `reactiveSFEOfBitOTExecCutSource` restricts environments solely by
  `HasPolyRequestCost` (dropping any `Environment.PolyBounded` call bound for every `Cset`,
  including non-downward-closed sets, via `hasPolyRequestCost_absorbAdversary`,
  `exists_polynomiallyBounded_calls_of_requestCost`, and coin fixing). Real-side `ExecCap` and both
  closed `IsPPT` output laws need only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (no
  steadiness). Call-indexed concrete emulation targets the uncapped `reactiveSFECallTarget`.
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers, while
  pointwise bounds hold for every `z : List Bool`.
* **Computability.** `reactiveSFEOfBitOTRealNetPort`, `reactiveSFEProtocolOfBitOT`,
  `reactiveSFESimOfBitOT`, `reactiveSFEOfBitOTErr`, and both source profiles are `noncomputable`,
  inherited from `authGMWWordProtocolOfBitOT` / `authGMWWordSimOfBitOT` and `ℝ≥0`; the strict-PPT
  certificates supply explicit polynomial-time machines and codecs.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOTRealNetPort`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEProtocolOfBitOT`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOTErr`: port, protocol, simulator, and error bound.
* `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOTExecCutSource`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOTCallSource`: request-cost-bounded and call-indexed
  source profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOTExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEProtocolOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESimOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_reactiveSFESimOfBitOT`: dummy eligibility and strict PPT.
* `Cslib.Crypto.Protocols.UC.advantage_reactiveSFEOfBitOT_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_reactiveSFEOfBitOT_dummy_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.advantage_reactiveSFEOfBitOT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_reactiveSFEOfBitOT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.negligible_reactiveSFEOfBitOTErr`: pointwise bounds and negligibility.
* `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOT_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOT_dummy_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOT_concreteEmulates_of_syncBarrier`: call-indexed
  concrete emulation.
* `Cslib.Crypto.Protocols.UC.execCap_reactiveSFEProtocolOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOT_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOT_execCut_admissible_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_reactiveSFEOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_reactiveSFEOfBitOT_of_cost`: real `ExecCap`, emulation
  into `Profile.execCut`, and steadiness-free closed strict-PPT output laws.
* `Cslib.Crypto.Protocols.UC.exists_reactiveSFEOfBitOT_emulatesOn_of_syncBarrier`: end-to-end
  existential realization for every deterministic polynomial-time transition `F`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC composition
  context.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation
  background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Port, protocol, simulator, error bound, and source profiles -/

/-- Routed real-world network word port of `reactiveSFEProtocolOfBitOT`. -/
noncomputable abbrev reactiveSFEOfBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)) :=
  WordPort.sum (reactiveSFEPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfBitOTRealNetPort n))

/-- Multi-round reactive `n`-party SFE protocol over local ideal pairwise `fot Bool` alone,
composing `reactiveSFEHybrid` with `authGMWWordProtocolOfBitOT` at `reactiveSFECap n cfg C`
(inherits the synchronous-barrier and implicit-broadcast stand-ins of `AuthGMWWordOfBitOT`). -/
@[expose] noncomputable def reactiveSFEProtocolOfBitOT (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) :=
  compose (reactiveSFEHybrid n cfg C)
    (authGMWWordProtocolOfBitOT n (reactiveSFECap n cfg C))

/-- Straight-line dummy-adversary simulator for `reactiveSFEProtocolOfBitOT` against `fReactiveSFE`,
layering `reactiveSFESim` over `hybridSim` of `authGMWWordSimOfBitOT`. -/
@[expose] noncomputable def reactiveSFESimOfBitOT (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  compSim (reactiveSFESim n cfg C)
    (hybridSim (authGMWWordSimOfBitOT n (reactiveSFECap n cfg C)))

/-- Call-indexed statistical error of `reactiveSFEProtocolOfBitOT` when `q` calls enter the
composition: the outer reactive hybrid is exact, leaving `authGMWOfBitOTErr` at absorbed call count
`ucAbsorbBound q (reactiveSFEHybridBudget n cfg C κ)`. -/
@[expose] noncomputable def reactiveSFEOfBitOTErr (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfBitOTErr n (reactiveSFECap n cfg C) κ
    (ucAbsorbBound q (reactiveSFEHybridBudget n cfg C κ))

/-- Hardened asymptotic source profile for `reactiveSFEProtocolOfBitOT`: `SteadyAdversaryAdmissible`
adversaries (`#5293`) and `HasPolyRequestCost` environments (`#10521`), with no
`Environment.PolyBounded` call bound for any corruption set. -/
@[expose] noncomputable def reactiveSFEOfBitOTExecCutSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR where
  network := reactiveSFEOfBitOTRealNetPort n
  adversary := SteadyAdversaryAdmissible (reactiveSFEOfBitOTRealNetPort n) ctl
  tester _ _ Z := HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z

/-- Call-indexed concrete source profile for `reactiveSFEProtocolOfBitOT`:
`SteadyAdversaryAdmissible` adversaries, and either downward-closed `Cset` or `q`-call-bounded
`absorbAdversary Cset A Z` on the support of `draw κ`. -/
@[expose] noncomputable def reactiveSFEOfBitOTCallSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR ℕ where
  adversary := (reactiveSFEOfBitOTExecCutSource n ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- `dummyAdversary` is eligible in `reactiveSFEOfBitOTExecCutSource` (and
`reactiveSFEOfBitOTCallSource`) over `reactiveSFEOfBitOTRealNetPort n`. -/
theorem reactiveSFEOfBitOTExecCutSource_eligible_dummy (n : ℕ) [NeZero n] :
    (reactiveSFEOfBitOTExecCutSource n (reactiveSFEOfBitOTRealNetPort n)).Eligible
      (reactiveSFEOfBitOTRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Uniform strict-PPT certificates -/

/-- `reactiveSFEProtocolOfBitOT n cfg C` is uniform strict PPT for fixed `n ≥ 1`. -/
theorem reactiveSFEProtocolOfBitOT_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (reactiveSFEProtocolOfBitOT n cfg C).IsPPT (reactiveSFEPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfBitOTRealNetPort n)) :=
  reactiveSFEHybrid_isPPT_compose n C (ComputableInPolyTime.unary_to_binary.comp hR) hwS hwI hC
    (authGMWWordProtocolOfBitOT_isPPT n
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC))

/-- `reactiveSFESimOfBitOT n cfg C` is uniform strict PPT for fixed `n ≥ 1`. -/
theorem reactiveSFESimOfBitOT_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (reactiveSFESimOfBitOT n cfg C).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveSFEOfBitOTRealNetPort n) :=
  isPPT_compSim_reactiveSFESim n C hR hwS hwI hC _
    ((authGMWWordSimOfBitOT_isPPT n
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC)).hybridSim
        (reactiveSFEPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit))

/-- Every `SteadyAdversaryAdmissible` adversary `A` composes with `reactiveSFESimOfBitOT` to a
uniform strict-PPT simulator over `reactiveSFEIdealNetPort n`. -/
theorem isPPT_compSim_reactiveSFESimOfBitOT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (reactiveSFEOfBitOTRealNetPort n) ctl A) :
    (compSim (reactiveSFESimOfBitOT n cfg C) A).IsPPT (reactiveSFEIdealNetPort n) ctl :=
  hA.isPPT_compSim (reactiveSFESimOfBitOT_isPPT n C hR hwS hwI hC)

/-! ### Pointwise statistical advantage bounds and negligibility -/

private theorem advantage_dummy_eq_absorb (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)))
    (z : List Bool) :
    advantage (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfBitOT n cfg C) Cset Z κ z =
      advantage (authGMWWordProtocolOfBitOT n (reactiveSFECap n cfg C))
        (fAuthGMWWord n (reactiveSFECap n cfg C)).toProtocol (dummyAdversary n _ _)
        (compSim (authGMWWordSimOfBitOT n (reactiveSFECap n cfg C)) (dummyAdversary n _ _))
        Cset (absorbHybrid Cset (reactiveSFEHybrid n cfg C) Z) κ z := by
  rw [advantage_compSim_dummy, ← advantage_compose, advantage, advantage, reactiveSFESimOfBitOT,
    ← eval_exec_reactiveSFE_compSim_eq n cfg C κ hCeval]
  rfl

/-- Pointwise dummy-adversary advantage bound for `reactiveSFEProtocolOfBitOT` against
`fReactiveSFE` for every `n : ℕ` (including `n = 0`) and every `q`-call-bounded environment
(synchronous-barrier / implicit-broadcast model, not ITM UC [Canetti2020]). -/
theorem advantage_reactiveSFEOfBitOT_dummy_le (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ q : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)))
    (z : List Bool) (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    advantage (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfBitOT n cfg C) Cset Z κ z ≤
      reactiveSFEOfBitOTErr n cfg C κ q := by
  have hρ : (reactiveSFEHybrid n cfg C κ Cset).IsBounded (reactiveSFEHybridBudget n cfg C κ) :=
    ⟨.pure _ _, isQueryBounded_reactiveSFEHybridHandle n cfg C κ⟩
  rw [advantage_dummy_eq_absorb n cfg C κ hCeval]
  refine advantage_authGMWWordProtocolOfBitOT_compSim_le n _ (dummyAdversary n _ _) Cset _ κ _ z ?_
  rw [absorbAdversary_dummy]
  exact Machine.isQueryBounded_link (isBounded_routeCorrupt Cset (isBounded_hybridWrap hρ)) hq

/-- For downward-closed `Cset`, the dummy-adversary advantage drops to `authGMWOfBitOTBaseErr` with
no call bound on `Z` (all `n : ℕ`, including `n = 0`). -/
theorem advantage_reactiveSFEOfBitOT_dummy_le_of_exact (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin n)} (hCset : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)))
    (z : List Bool) :
    advantage (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfBitOT n cfg C) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (reactiveSFECap n cfg C) κ :=
  (advantage_dummy_eq_absorb n cfg C κ hCeval Cset Z z).trans_le
    (advantage_authGMWWordProtocolOfBitOT_compSim_le_of_exact n _ (dummyAdversary n _ _) hCset _ κ
      z)

/-- General-adversary pointwise advantage bound with simulator
`compSim (reactiveSFESimOfBitOT n cfg C) A` (all `n : ℕ`, including `n = 0`). -/
theorem advantage_reactiveSFEOfBitOT_compSim_le (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ q : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) (hq : OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfBitOT n cfg C) A) Cset Z κ z ≤
      reactiveSFEOfBitOTErr n cfg C κ q :=
  (advantage_compSim ..).trans_le
    (advantage_reactiveSFEOfBitOT_dummy_le n cfg C κ q hCeval Cset _ z hq)

/-- General-adversary call-independent advantage bound for downward-closed `Cset` (all `n : ℕ`). -/
theorem advantage_reactiveSFEOfBitOT_compSim_le_of_exact (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfBitOT n cfg C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (reactiveSFECap n cfg C) κ :=
  (advantage_compSim ..).trans_le
    (advantage_reactiveSFEOfBitOT_dummy_le_of_exact n cfg C κ hCeval hCset _ z)

private theorem reactiveSFEHybridBudget_le (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) :
    reactiveSFEHybridBudget n cfg C κ ≤ 2 * reactiveSFECap n cfg C κ + n := by
  dsimp only [reactiveSFEHybridBudget, reactiveSFECap]
  split_ifs with hR
  · exact Nat.zero_le _
  · have h1 : reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code ≤
        cfg.maxRounds κ * reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hR)
    have h2 := reactiveSFECodeStride_eq (C κ)
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- `reactiveSFEOfBitOTErr n cfg C κ (q κ)` is negligible for every `n : ℕ` (including `n = 0` and
`cfg.maxRounds κ = 0`) whenever `reactiveSFECap n cfg C` and `q` are `PolynomiallyBounded`. -/
theorem negligible_reactiveSFEOfBitOTErr (n : ℕ) {cfg : ReactiveSFEParams} {q : ℕ → ℕ}
    (C : ReactiveSFECircuitFamily n cfg)
    (hcap : PolynomiallyBounded (reactiveSFECap n cfg C)) (hq : PolynomiallyBounded q) :
    Negligible (fun κ => reactiveSFEOfBitOTErr n cfg C κ (q κ)) := by
  have hb : PolynomiallyBounded (reactiveSFEHybridBudget n cfg C) :=
    (((PolynomiallyBounded.const 2).mul hcap).add (.const n)).mono_of_le
      (reactiveSFEHybridBudget_le n cfg C)
  refine negligible_authGMWOfBitOTErr n hcap ?_
  unfold ucAbsorbBound
  fun_prop

/-! ### Concrete emulation, `Profile.execCut` emulation, and closed execution PPT -/

section Emulation

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  {F : ℕ × List Bool → List Bool}

/-- Call-indexed `Computational.ConcreteWitness` over local ideal pairwise `fot Bool` alone
(synchronous-barrier / implicit-broadcast model, `SteadyAdversaryAdmissible` source `#5293`,
uncapped `reactiveSFECallTarget` `#10521`, not ITM UC [Canetti2020]). -/
theorem reactiveSFEOfBitOT_concreteWitness_of_syncBarrier
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : (reactiveSFEOfBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (reactiveSFEOfBitOTCallSource n ctl) (reactiveSFECallTarget n ctl)
      (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfBitOT n cfg C) A)
      (fun _ q => q) (reactiveSFEOfBitOTErr n cfg C) where
  eligible := ⟨isPPT_compSim_reactiveSFESimOfBitOT n C hR hwS hwI hC hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hCset => (advantage_reactiveSFEOfBitOT_compSim_le_of_exact n cfg C κ (hCeval κ) A
        hCset Z z).trans (add_le_add_right (le_add_of_nonneg_right zero_le) _))
      fun hq => advantage_reactiveSFEOfBitOT_compSim_le n cfg C κ q (hCeval κ) A Cset Z z (hq z hz)

/-- Dummy-adversary counterpart of `reactiveSFEOfBitOT_concreteWitness_of_syncBarrier`, using
`reactiveSFESimOfBitOT n cfg C` directly. -/
theorem reactiveSFEOfBitOT_dummy_concreteWitness_of_syncBarrier
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false) :
    Computational.ConcreteWitness
      (reactiveSFEOfBitOTCallSource n (reactiveSFEOfBitOTRealNetPort n))
      (reactiveSFECallTarget n (reactiveSFEOfBitOTRealNetPort n))
      (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfBitOT n cfg C)
      (fun _ q => q) (reactiveSFEOfBitOTErr n cfg C) where
  eligible := ⟨reactiveSFESimOfBitOT_isPPT n C hR hwS hwI hC, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hCset => (advantage_reactiveSFEOfBitOT_dummy_le_of_exact n cfg C κ (hCeval κ)
        hCset Z z).trans (add_le_add_right (le_add_of_nonneg_right zero_le) _))
      fun hq => advantage_reactiveSFEOfBitOT_dummy_le n cfg C κ q (hCeval κ) Cset Z z
        (by simpa only [absorbAdversary_dummy] using hq z hz)

/-- Call-indexed `Computational.ConcreteEmulates` of `fReactiveSFE n cfg F` over local ideal
pairwise `fot Bool` alone (synchronous-barrier / implicit-broadcast model, uncapped
`reactiveSFECallTarget`, not ITM UC [Canetti2020]). -/
theorem reactiveSFEOfBitOT_concreteEmulates_of_syncBarrier
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (reactiveSFEOfBitOTCallSource n ctl) (reactiveSFECallTarget n ctl)
      (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
      (fun _ q => q) (reactiveSFEOfBitOTErr n cfg C) :=
  fun _ hA => ⟨_, reactiveSFEOfBitOT_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA⟩

/-- Real-side `Computational.ExecCap` of `reactiveSFEProtocolOfBitOT` for every strict-PPT,
`AdversaryRequestCostBounded` adversary `A` (no steadiness needed) and every `HasPolyRequestCost`
environment `Z` (`#10521`). -/
theorem execCap_reactiveSFEProtocolOfBitOT_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfBitOTRealNetPort n))
      ctl (reactiveSFEProtocolOfBitOT n cfg C) A Cset Z :=
  have hrouter := (reactiveSFEProtocolOfBitOT_isPPT n C hR hwS hwI hC).corruptRouter
    (WordPort.computable_partyIndex reactiveSFEInputPort)
  ⟨hA.liftAdversary.replyCapOn_of_cost Cset Z hZ, hrouter.replyCapOn_of_cost Cset _
    (hasPolyRequestCost_absorbAdversary _ _ _ hcostA Cset Z hZ)⟩

private theorem close_reactiveSFEOfBitOT_of_cost
    (hcap : PolynomiallyBounded (reactiveSFECap n cfg C))
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.Close
      (exec (reactiveSFEProtocolOfBitOT n cfg C) A Cset Z)
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfBitOT n cfg C) A) Cset Z) := by
  intro draw hdraw
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveSFEOfBitOTRealNetPort n) ctl hcostA Cset Z hcostZ) hdraw
  refine negligible_of_le (negligible_reactiveSFEOfBitOTErr n C hcap hq) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  rw [show Game.advantage _ _ = advantage _ _ A _ Cset Z κ z from rfl, advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ :=
    exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ (hcalls κ z hz)
  exact hle.trans (advantage_reactiveSFEOfBitOT_dummy_le n cfg C κ (q κ) (hCeval κ) Cset
    (fun _ _ => prog) z hprog)

/-- Dummy-adversary `Computational.Witness` for `reactiveSFEProtocolOfBitOT` into
`Profile.execCut` of `fReactiveSFE` (synchronous-barrier / implicit-broadcast model,
`HasPolyRequestCost` environments, no call bound, `#10521`, not ITM UC [Canetti2020]). -/
theorem reactiveSFEOfBitOT_execCut_dummy_witness_of_syncBarrier
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false) :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfBitOTRealNetPort n)
      (reactiveSFEOfBitOTExecCutSource n (reactiveSFEOfBitOTRealNetPort n))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
        (reactiveSFEOfBitOTRealNetPort n) (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfBitOT n cfg C) where
  eligible := ⟨reactiveSFESimOfBitOT_isPPT n C hR hwS hwI hC, trivial⟩
  carry Cset _ hZ := ⟨hZ.1, execCap_fReactiveSFE_of_cost n cfg F
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded
    (reactiveSFESimOfBitOT_isPPT n C hR hwS hwI hC) Cset hZ.2⟩
  close Cset _ hZ :=
    (close_reactiveSFEOfBitOT_of_cost n C
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded hCeval
      (reactiveSFEOfBitOTExecCutSource_eligible_dummy n).2.requestCostBounded Cset hZ.2).trans
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Designated `Computational.Witness` pairing every `SteadyAdversaryAdmissible` adversary `A` with
`compSim (reactiveSFESimOfBitOT n cfg C) A` into `Profile.execCut` of `fReactiveSFE`
(synchronous-barrier / implicit-broadcast model, `#5293`, `#10521`, not ITM UC [Canetti2020]). -/
theorem reactiveSFEOfBitOT_execCut_admissible_witness_of_syncBarrier
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : (reactiveSFEOfBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfBitOTExecCutSource n ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfBitOT n cfg C) A) where
  eligible := ⟨isPPT_compSim_reactiveSFESimOfBitOT n C hR hwS hwI hC hA.2, trivial⟩
  carry Cset _ hZ := ⟨hZ.1, execCap_fReactiveSFE_of_cost n cfg F
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded
    (isPPT_compSim_reactiveSFESimOfBitOT n C hR hwS hwI hC hA.2) Cset hZ.2⟩
  close Cset _ hZ := close_reactiveSFEOfBitOT_of_cost n C
    (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded hCeval
    hA.2.requestCostBounded Cset hZ.2

/-- Asymptotic `Computational.EmulatesOn` of `fReactiveSFE n cfg F` directly over local ideal
pairwise `fot Bool` alone into `Profile.execCut` (synchronous-barrier / implicit-broadcast model,
`SteadyAdversaryAdmissible` source `#5293`, `HasPolyRequestCost` environments `#10521`, neither
`BoundedEmulation` nor ITM UC [Canetti2020]). -/
theorem reactiveSFEOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfBitOTExecCutSource n ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol :=
  fun _ hA => ⟨_, reactiveSFEOfBitOT_execCut_admissible_witness_of_syncBarrier n C hR hwS hwI hC
    hCeval ctl hA⟩

/-- Uniform closed strict-PPT output law for the untruncated ideal execution of
`fReactiveSFE n cfg F` with `compSim (reactiveSFESimOfBitOT n cfg C) A`, requiring only `A.IsPPT`
and `AdversaryRequestCostBounded` (no `SteadyAdversaryAdmissible`, no call bound, no separate `F`
computability premise; `#10521`). -/
theorem isPPT_ideal_exec_reactiveSFEOfBitOT_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfBitOT n cfg C) A) Cset Z κ z) := by
  have hS := reactiveSFESimOfBitOT_isPPT n C hR hwS hwI hC
  have hcaps := execCap_fReactiveSFE_of_cost n cfg
    (fun p => Cslib.Complexity.evalCircuitOutputs (C p.1).code p.2)
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded hS Cset
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveSFEOfBitOTRealNetPort n) ctl hcostA Cset Z hcostZ)
  refine (isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort)
    (fReactiveSFECircuitFamily_isPPT n C (ComputableInPolyTime.unary_to_binary.comp hR) hwS
      (ComputableInPolyTime.unary_to_binary.comp hwI) hC).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hcaps.1 hcaps.2).congr fun κ z => ?_
  rw [← exec_compSim]
  exact eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE (C := C) κ (hCeval κ) _ Cset Z z

/-- Uniform closed strict-PPT output law for the untruncated real execution of
`reactiveSFEProtocolOfBitOT n cfg C`, requiring only `A.IsPPT` and `AdversaryRequestCostBounded`
(no `SteadyAdversaryAdmissible`, no call bound; `#10521`). -/
theorem isPPT_real_exec_reactiveSFEOfBitOT_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (reactiveSFEProtocolOfBitOT n cfg C) A Cset Z κ z) :=
  have hcaps := execCap_reactiveSFEProtocolOfBitOT_of_cost n C hR hwS hwI hC hA hcostA Cset hcostZ
  isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveSFEProtocolOfBitOT_isPPT n C hR hwS hwI hC) hA hZ Cset hcaps.1 hcaps.2

end Emulation

/-! ### Headline existential theorem for polynomial-time reactive transitions -/

/-- **Multi-round reactive polynomial-time `n`-party SFE over ideal bit OT** (intermediate step
toward `#1212`, `#5285`, and `#10521`; synchronous barriers, implicit non-equivocating broadcast via
shared transcripts, local pairwise `fot Bool` with inline authenticated channels, deterministic
transition `F`, fixed `n ≥ 1`, static corruption, single session, corruption-gated abort,
`SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments `#10521`, zero
hardness assumptions; neither `Computational.Realizes` nor `Computational.BoundedEmulation` nor ITM
UC [Canetti2020]).

For every deterministic polynomial-time transition `F` and unary-computable `maxRounds`, `wState`,
`wIn`, and `wOut`, there exists a uniform transition-circuit family `C` (chosen before `ctl`, `A`,
`Cset`, `Z`, and `draw`) such that `reactiveSFEProtocolOfBitOT n cfg C` is uniform strict PPT, has
negligible `reactiveSFEOfBitOTErr` on every polynomial call schedule, admits the direct dummy
witness `reactiveSFESimOfBitOT n cfg C`, emulates `fReactiveSFE n cfg F` into `Profile.execCut` over
every control port and static corruption set, meets the call-indexed concrete error bound (into
uncapped `reactiveSFECallTarget`), and has uniform closed strict-PPT real and ideal output laws. -/
theorem exists_reactiveSFEOfBitOT_emulatesOn_of_syncBarrier (n : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n cfg,
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (reactiveSFEProtocolOfBitOT n cfg C).IsPPT (reactiveSFEPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfBitOTRealNetPort n)) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => reactiveSFEOfBitOTErr n cfg C κ (q κ)) ∧
      Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfBitOTRealNetPort n)
        (reactiveSFEOfBitOTExecCutSource n (reactiveSFEOfBitOTRealNetPort n))
        (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
          (reactiveSFEOfBitOTRealNetPort n) (fReactiveSFE n cfg F).toProtocol)
        (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfBitOT n cfg C) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
          (reactiveSFEOfBitOTExecCutSource n ctl)
          (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
            (fReactiveSFE n cfg F).toProtocol)
          (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol ∧
        ∀ A, (reactiveSFEOfBitOTExecCutSource n ctl).Eligible ctl A →
          Computational.ConcreteWitness (reactiveSFEOfBitOTCallSource n ctl)
            (reactiveSFECallTarget n ctl)
            (reactiveSFEProtocolOfBitOT n cfg C) (fReactiveSFE n cfg F).toProtocol A
            (compSim (reactiveSFESimOfBitOT n cfg C) A) (fun _ q => q)
            (reactiveSFEOfBitOTErr n cfg C) ∧
          ∀ Cset Z, (reactiveSFEOfBitOTExecCutSource n ctl).Tests
              (reactiveSFEPartyPort n) ctl A Cset Z →
            IsPPT encBool (fun κ z => exec (reactiveSFEProtocolOfBitOT n cfg C) A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
              (compSim (reactiveSFESimOfBitOT n cfg C) A) Cset Z κ z) := by
  obtain ⟨C, hcode, hCeval⟩ := exists_reactiveSFECircuitFamily n hwS hwI hwO hF
  have hcap := (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hcode).polynomiallyBounded
  exact ⟨C, hcode, reactiveSFEProtocolOfBitOT_isPPT n C hR hwS hwI hcode,
    fun _ hq => negligible_reactiveSFEOfBitOTErr n C hcap hq,
    reactiveSFEOfBitOT_execCut_dummy_witness_of_syncBarrier n C hR hwS hwI hcode hCeval,
    fun ctl => ⟨reactiveSFEOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier n C hR hwS hwI
        hcode hCeval ctl,
      fun _ hA => ⟨reactiveSFEOfBitOT_concreteWitness_of_syncBarrier n C hR hwS hwI hcode hCeval
          ctl hA,
        fun Cset _ hZ =>
          ⟨isPPT_real_exec_reactiveSFEOfBitOT_of_cost n C hR hwS hwI hcode hA.1
              hA.2.requestCostBounded Cset hZ.1 hZ.2,
            isPPT_ideal_exec_reactiveSFEOfBitOT_of_cost n C hR hwS hwI hcode hCeval hA.1
              hA.2.requestCostBounded Cset hZ.1 hZ.2⟩⟩⟩⟩

end Cslib.Crypto.Protocols.UC

end
