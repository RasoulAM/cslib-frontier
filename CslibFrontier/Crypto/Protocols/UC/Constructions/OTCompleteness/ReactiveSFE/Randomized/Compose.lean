/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Compose
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Functionality
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Simulation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Shared Coin-Sharing Composition Infrastructure for Randomized Reactive SFE

Original library infrastructure (no cited external theorem) factored out for composing the
per-round XOR coin-sharing hybrid `reactiveRandHybrid` with any deterministic multi-round reactive
SFE protocol `π` and dummy-adversary simulator `S` for `reactiveRandDetF n cfg wRand F`.

The coin-sharing step is exact and makes at most one external query per activation (private coins
are uncharged by `ProbOracleComp.IsQueryBounded`), so pointwise advantage bounds and external-call
budgets transfer verbatim to `π` against the hybrid-absorbing environment. The composed simulator
`reactiveRandComposeSim` layers `reactiveRandHonestSim` over `S` when some party is honest and
runs the composed protocol locally via `fullCorruptionSim` when all parties are corrupted.

## Model boundary

Shared library infrastructure in this library's constant-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model; no equivalence with interactive Turing machine
UC [Canetti2020] is claimed.

* **Party count and exactness.** `isExtQueryBounded_reactiveRandHybrid`,
  `advantage_reactiveRandCompose_compSim_le`, and `eval_exec_reactiveRandCompose_eq` hold for every
  constant party count `n : ℕ` (including `n = 0`). Word ports, source profiles, strict-PPT
  certificates, execution caps, output laws, and witnesses require `[NeZero n]`.
* **Adversaries, environments, and uniformity.** Source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible` (`dummyAdversary` is eligible). `reactiveRandComposeExecCutSource`
  pairs `HasPolyRequestCost` environments with `reactiveRandExecCutTarget`
  (`Computational.Profile.execCut`). `reactiveRandComposeDownwardOrCallSource` and
  `reactiveRandComposeDownwardOrCallConcreteSource` admit downward-closed corruption sets or
  external-call-bounded executions (private coins uncharged).
  `execCap_and_isPPT_exec_reactiveRandCompose_of_cost` drops steadiness and requires only
  `Adversary.IsPPT`, `AdversaryRequestCostBounded`, and `HasPolyRequestCost`.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `ReactiveRandComposeNetQ`, `ReactiveRandComposeNetR`, `reactiveRandComposeNetPort`,
  `reactiveRandComposeRealNetPort`: raw and routed network types and word ports.
* `reactiveRandComposeSim`: composed dummy-adversary simulator.
* `reactiveRandComposeSource`, `reactiveRandComposeExecCutSource`,
  `reactiveRandComposeDownwardOrCallSource`, `reactiveRandComposeDownwardOrCallConcreteSource`:
  shared uncapped, execution-cut, and downward-closed-or-call-bounded source profiles.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `isExtQueryBounded_reactiveRandHybrid`: `reactiveRandHybrid` makes at most one external query
  per activation.
* `reactiveRandComposeSource_eligible_dummy`: eligibility of `dummyAdversary`.
* `advantage_reactiveRandCompose_compSim_le`, `eval_exec_reactiveRandCompose_eq`: pointwise
  advantage transfer and exact simulation transfer.
* `reactiveRandComposeSim_isPPT`, `reactiveRandCompose_execCut_witness`,
  `reactiveRandCompose_concreteWitness`, `execCap_and_isPPT_exec_reactiveRandCompose_of_cost`:
  strict-PPT simulator certificate, execution-cut and concrete witnesses, execution cap, and closed
  strict-PPT output laws.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin XOR.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### External calls of `reactiveRandHybrid` -/

/-- `reactiveRandHybrid` makes at most one external query per activation (private uniform-tape
sampling is uncharged by `ProbOracleComp.IsQueryBounded`). -/
theorem isExtQueryBounded_reactiveRandHybrid (n : ℕ) (wRand : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) : (reactiveRandHybrid n wRand κ Cset).IsExtQueryBounded 1 := by
  rintro (⟨i, ⟨r, x⟩ | ⟨r⟩⟩ | ⟨⟩) (s : PUnit)
  · dsimp only [reactiveRandHybrid]
    rw [StateT.run_lift]
    exact ((ProbOracleComp.IsQueryBounded.sample _).bind fun t =>
      ProbOracleComp.IsQueryBounded.query (spec := partySpec n _ _)
        (i, ReactiveSFEInput.input r (x ++ t))).bind fun _ => .pure _ 0
  · dsimp only [reactiveRandHybrid]
    rw [StateT.run_lift]
    exact (ProbOracleComp.IsQueryBounded.query (spec := partySpec n _ _)
      (i, ReactiveSFEInput.query r)).bind fun _ => .pure _ 0
  · exact .pure _ _

/-! ### Coin sharing over an arbitrary deterministic reactive SFE protocol -/

/-- Raw network queries of `compose (reactiveRandHybrid n wRand) π`. -/
abbrev ReactiveRandComposeNetQ (n : ℕ) (NQ : Type) : Type :=
  Unit ⊕ RoutedNetQ n ReactiveSFEInput NQ

/-- Raw network replies of `compose (reactiveRandHybrid n wRand) π`. -/
abbrev ReactiveRandComposeNetR (NR : Type) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) NR

/-- Raw network word port of `compose (reactiveRandHybrid n wRand) π`. -/
noncomputable abbrev reactiveRandComposeNetPort (n : ℕ) [NeZero n] {NQ NR : Type}
    (net : WordPort NQ NR) :
    WordPort (ReactiveRandComposeNetQ n NQ) (ReactiveRandComposeNetR NR) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (WordPort.sum (reactiveSFEPartyPort n) net)

/-- Routed real-world network word port of `compose (reactiveRandHybrid n wRand) π`. -/
noncomputable abbrev reactiveRandComposeRealNetPort (n : ℕ) [NeZero n] {NQ NR : Type}
    (net : WordPort NQ NR) :
    WordPort (RoutedNetQ n ReactiveSFEInput (ReactiveRandComposeNetQ n NQ))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandComposeNetR NR)) :=
  WordPort.sum (reactiveSFEPartyPort n) (reactiveRandComposeNetPort n net)

/-- Dummy-adversary simulator for `compose (reactiveRandHybrid n wRand) π` against
`fReactiveRandSFE`, from a simulator `S` for `π`: it layers `reactiveRandHonestSim` over `S` if some
party is honest, and otherwise runs the composed protocol locally. -/
@[expose] def reactiveRandComposeSim (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    {NQ NR : Type} (π : Protocol n ReactiveSFEInput (SFEOutput (List Bool)) NQ NR)
    (S : Adversary n (RoutedNetQ n ReactiveSFEInput NQ) (RoutedNetR (SFEOutput (List Bool)) NR)
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) :
    Adversary n (RoutedNetQ n ReactiveSFEInput (ReactiveRandComposeNetQ n NQ))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandComposeNetR NR))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  fullCorruptionSim (compose (reactiveRandHybrid n wRand) π)
    (compSim (reactiveRandHonestSim n cfg wRand) (hybridSim S))

/-- Uncapped source profile of `compose (reactiveRandHybrid n wRand) π` over subroutine port `net`:
`SteadyAdversaryAdmissible` adversaries and arbitrary strict-PPT environments. -/
@[expose] noncomputable def reactiveRandComposeSource (n : ℕ) [NeZero n]
    {NQ NR AdvQ AdvR : Type} (net : WordPort NQ NR) (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n NQ) (ReactiveRandComposeNetR NR) AdvQ AdvR where
  network := reactiveRandComposeRealNetPort n net
  adversary := SteadyAdversaryAdmissible (reactiveRandComposeRealNetPort n net) ctl
  tester _ _ _ := True

/-- Execution-cut source profile of `compose (reactiveRandHybrid n wRand) π`: as
`reactiveRandComposeSource`, but with `HasPolyRequestCost` environments. -/
@[expose] noncomputable def reactiveRandComposeExecCutSource (n : ℕ) [NeZero n]
    {NQ NR AdvQ AdvR : Type} (net : WordPort NQ NR) (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n NQ) (ReactiveRandComposeNetR NR) AdvQ AdvR :=
  { reactiveRandComposeSource n net ctl with
    tester := fun _ _ Z => HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z }

/-- Uncapped source profile for `compose (reactiveRandHybrid n wRand) π` over subroutine port
`net`: `SteadyAdversaryAdmissible` adversaries and either a downward-closed corruption set or a
`z`-uniform polynomial external-call bound on `absorbAdversary Cset A Z` (private coins uncharged),
with no corruption threshold. -/
@[expose] noncomputable def reactiveRandComposeDownwardOrCallSource (n : ℕ) [NeZero n]
    {NQ NR AdvQ AdvR : Type} (net : WordPort NQ NR) (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n NQ) (ReactiveRandComposeNetR NR) AdvQ AdvR :=
  { reactiveRandComposeSource n net ctl with
    tester := fun A Cset Z => (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧
        ∀ κ z, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (q κ) }

/-- Call-indexed form of `reactiveRandComposeDownwardOrCallSource`, parameterized by its
adversary-eligibility predicate (taking a `Prop` predicate keeps instantiations over
`noncomputable` network ports computable): either a downward-closed `Cset` or at most `q` external
calls on the support of `draw κ`. -/
@[expose] def reactiveRandComposeDownwardOrCallConcreteSource (n : ℕ)
    {NQ NR AdvQ AdvR : Type}
    (adv : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n NQ) (ReactiveRandComposeNetR NR) AdvQ AdvR → Prop) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n NQ) (ReactiveRandComposeNetR NR) AdvQ AdvR ℕ where
  adversary := adv
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- `dummyAdversary` is eligible in `reactiveRandComposeSource` (and definitionally in
`reactiveRandComposeExecCutSource`, `reactiveRandComposeDownwardOrCallSource`, and
`reactiveRandComposeDownwardOrCallConcreteSource`). -/
theorem reactiveRandComposeSource_eligible_dummy (n : ℕ) [NeZero n] {NQ NR : Type}
    (net : WordPort NQ NR) :
    (reactiveRandComposeSource n net (reactiveRandComposeRealNetPort n net)).Eligible
      (reactiveRandComposeRealNetPort n net) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

section Compose

variable {n : ℕ} {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
  {NQ NR AdvQ AdvR : Type} {π : Protocol n ReactiveSFEInput (SFEOutput (List Bool)) NQ NR}
  {S : Adversary n (RoutedNetQ n ReactiveSFEInput NQ) (RoutedNetR (SFEOutput (List Bool)) NR)
    (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)}

/-- An advantage bound for `π` against the environment that absorbs `A` and `reactiveRandHybrid`
bounds the advantage against the composed protocol. No bound is needed if all parties are
corrupted. -/
theorem advantage_reactiveRandCompose_compSim_le
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n NQ) (ReactiveRandComposeNetR NR) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (h : Cset ≠ Finset.univ → advantage π
      (fReactiveSFE n (reactiveRandDetCfg cfg wRand) (reactiveRandDetF n cfg wRand F)).toProtocol
      (dummyAdversary n _ _) S Cset
      (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z)) κ z ≤ ε) :
    advantage (compose (reactiveRandHybrid n wRand) π) (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandComposeSim n cfg wRand π S) A) Cset Z κ z ≤ ε := by
  rw [advantage_compSim, reactiveRandComposeSim]
  by_cases hCset : Cset = Finset.univ
  · subst hCset
    rw [advantage, eval_exec_fullCorruptionSim_univ, Game.advantage_self]
    exact zero_le
  · refine (le_of_eq ?_).trans (h hCset)
    rw [← advantage_compose, advantage, advantage, exec_fullCorruptionSim_of_ne _ _ _ hCset,
      exec_compSim, ← eval_exec_reactiveRandHonestSim_eq n cfg wRand F hCset,
      ← exec_eq_exec_dummy (reactiveRandProtocol n cfg wRand F)]
    rfl

/-- If `S` simulates `π` exactly, then `reactiveRandComposeSim` simulates the composed protocol
exactly. If all parties are corrupted, it does so for every `π` and `S` and every party count. -/
theorem eval_exec_reactiveRandCompose_eq
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n NQ) (ReactiveRandComposeNetR NR) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool)
    (h : Cset ≠ Finset.univ →
      (exec π (dummyAdversary n _ _) Cset
        (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z)) κ z).eval =
      (exec (fReactiveSFE n (reactiveRandDetCfg cfg wRand)
          (reactiveRandDetF n cfg wRand F)).toProtocol S Cset
        (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z)) κ z).eval) :
    (exec (compose (reactiveRandHybrid n wRand) π) A Cset Z κ z).eval =
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandComposeSim n cfg wRand π S) A) Cset Z κ z).eval :=
  Game.advantage_eq_zero_iff.mp (le_antisymm
    (advantage_reactiveRandCompose_compSim_le A Cset Z κ z fun hne => by
      rw [advantage, h hne, Game.advantage_self]) zero_le)

variable [NeZero n] {net : WordPort NQ NR} {ctl : WordPort AdvQ AdvR}

private theorem close_reactiveRandCompose_of_cost {ε : ℕ → ℕ → ℝ≥0}
    (Cset : Finset (Fin n))
    (hadv : Cset ≠ Finset.univ → ∀ κ q Z' z, ProbOracleComp.IsQueryBounded (Z' κ z) q →
      advantage π
        (fReactiveSFE n (reactiveRandDetCfg cfg wRand) (reactiveRandDetF n cfg wRand F)).toProtocol
        (dummyAdversary n _ _) S Cset Z' κ z ≤ ε κ q)
    (hneg : ∀ q, PolynomiallyBounded q → Negligible fun κ => ε κ (q κ))
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n NQ) (ReactiveRandComposeNetR NR) AdvQ AdvR}
    (hcostA : AdversaryRequestCostBounded (reactiveRandComposeRealNetPort n net) ctl A)
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.Close (exec (compose (reactiveRandHybrid n wRand) π) A Cset Z)
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandComposeSim n cfg wRand π S) A) Cset Z) := by
  intro draw hdraw
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveRandComposeRealNetPort n net) ctl hcostA Cset Z hcostZ) hdraw
  exact negligible_of_le (hneg q hq) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
      advantage_reactiveRandCompose_compSim_le A Cset Z κ z fun hne => hadv hne κ (q κ) _ z (by
        simpa only [max_self, Nat.one_mul] using isExtQueryBounded_absorbHybrid
          (isExtQueryBounded_reactiveRandHybrid n wRand κ Cset) (hcalls κ z hz))

variable (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hwR : ComputableInPolyTime wRand encUnary encUnary)
  (hπ : π.IsPPT (reactiveSFEPartyPort n) net)
  (hS : S.IsPPT (reactiveSFEIdealNetPort n) (WordPort.sum (reactiveSFEPartyPort n) net))
include hwI hwR hπ hS

/-- The composed simulator is uniform strict PPT if the protocol `π` and its simulator `S` are. -/
theorem reactiveRandComposeSim_isPPT :
    (reactiveRandComposeSim n cfg wRand π S).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveRandComposeRealNetPort n net) :=
  Adversary.IsPPT.fullCorruptionSim
    (Machine.IsPPTFamily.comp_of_replyBounded_subsingleton
      (hS.hybridSim (reactiveSFEPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit))
      (reactiveRandHonestSim_isPPT n hwI hwR) (reactiveRandHonestSim_isReplyBounded n cfg wRand)
      fun _ _ => inferInstanceAs (Subsingleton PUnit))
    (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandHybrid_isPPT_compose n hwR hπ)

/-- Execution-cut witnesses for the composed protocol from strict-PPT certificates and call-indexed
advantage bounds for `π` (needed only when `Cset ≠ Finset.univ`): `reactiveRandComposeSim` itself
for `dummyAdversary`, and its composition with `A` for every eligible adversary `A` at every control
port. -/
theorem reactiveRandCompose_execCut_witness {ε : ℕ → ℕ → ℝ≥0}
    (hwO : PolynomiallyBounded cfg.wOut)
    (hadv : ∀ κ q Cset, Cset ≠ Finset.univ → ∀ Z z, ProbOracleComp.IsQueryBounded (Z κ z) q →
      advantage π
        (fReactiveSFE n (reactiveRandDetCfg cfg wRand) (reactiveRandDetF n cfg wRand F)).toProtocol
        (dummyAdversary n _ _) S Cset Z κ z ≤ ε κ q)
    (hneg : ∀ q, PolynomiallyBounded q → Negligible fun κ => ε κ (q κ)) :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveRandComposeRealNetPort n net)
      (reactiveRandComposeExecCutSource n net (reactiveRandComposeRealNetPort n net))
      (reactiveRandExecCutTarget n cfg wRand F (reactiveRandComposeRealNetPort n net))
      (compose (reactiveRandHybrid n wRand) π) (fReactiveRandSFE n cfg wRand F).toProtocol
      (dummyAdversary n _ _) (reactiveRandComposeSim n cfg wRand π S) ∧
    ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
      (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
        (ReactiveRandComposeNetQ n NQ) (ReactiveRandComposeNetR NR) AdvQ AdvR),
      (reactiveRandComposeExecCutSource n net ctl).Eligible ctl A →
      Computational.Witness (reactiveSFEPartyPort n) ctl
        (reactiveRandComposeExecCutSource n net ctl) (reactiveRandExecCutTarget n cfg wRand F ctl)
        (compose (reactiveRandHybrid n wRand) π) (fReactiveRandSFE n cfg wRand F).toProtocol
        A (compSim (reactiveRandComposeSim n cfg wRand π S) A) := by
  have hD := reactiveRandComposeSim_isPPT hwI hwR hπ hS
  refine ⟨⟨⟨hD, trivial⟩, fun Cset _ hZ => ⟨hZ.1, execCap_fReactiveRandSFE_of_cost n cfg wRand F
      hwO hD Cset hZ.2⟩, fun Cset _ hZ => ?_⟩, fun ctl A hA => ?_⟩
  · exact (close_reactiveRandCompose_of_cost Cset (fun hne κ q => hadv κ q Cset hne) hneg
      (reactiveRandComposeSource_eligible_dummy n net).2.requestCostBounded hZ.2).trans
        (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])
  · have hSA := hA.2.isPPT_compSim hD
    exact ⟨⟨hSA, trivial⟩, fun Cset _ hZ => ⟨hZ.1, execCap_fReactiveRandSFE_of_cost n cfg wRand F
      hwO hSA Cset hZ.2⟩, fun Cset _ hZ => close_reactiveRandCompose_of_cost Cset
        (fun hne κ q => hadv κ q Cset hne) hneg hA.2.requestCostBounded hZ.2⟩

/-- Call-free advantage bounds `ε` for `π` (needed only when `Cset ≠ Finset.univ`) give a
`Computational.RuntimeBudget`-indexed concrete witness for the composed protocol and every eligible
adversary into the uncapped target. -/
theorem reactiveRandCompose_concreteWitness {ε : ℕ → ℝ≥0}
    (hadv : ∀ κ Cset, Cset ≠ Finset.univ → ∀ Z z, advantage π
      (fReactiveSFE n (reactiveRandDetCfg cfg wRand) (reactiveRandDetF n cfg wRand F)).toProtocol
      (dummyAdversary n _ _) S Cset Z κ z ≤ ε κ)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n NQ) (ReactiveRandComposeNetR NR) AdvQ AdvR}
    (hA : (reactiveRandComposeSource n net ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveRandComposeSource n net ctl) fun _ => 0)
      (reactiveSFERuntimeTarget n ctl)
      (compose (reactiveRandHybrid n wRand) π) (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandComposeSim n cfg wRand π S) A) (fun _ b => b) (fun κ _ => ε κ) where
  eligible := ⟨hA.2.isPPT_compSim (reactiveRandComposeSim_isPPT hwI hwR hπ hS), trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_reactiveRandCompose_compSim_le A Cset Z κ z fun hne => hadv κ Cset hne _ z

/-- Execution cap and uniform closed strict-PPT output laws of the untruncated real and ideal
executions of the composed protocol, for every strict-PPT `AdversaryRequestCostBounded` adversary
(no steadiness). -/
theorem execCap_and_isPPT_exec_reactiveRandCompose_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n NQ) (ReactiveRandComposeNetR NR) AdvQ AdvR}
    (hA : A.IsPPT (reactiveRandComposeRealNetPort n net) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandComposeRealNetPort n net) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveRandComposeNetPort n net) ctl
        (compose (reactiveRandHybrid n wRand) π) A Cset Z ∧
      IsPPT encBool (fun κ z => exec (compose (reactiveRandHybrid n wRand) π) A Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandComposeSim n cfg wRand π S) A) Cset Z κ z) := by
  have hidx := WordPort.computable_partyIndex (n := n) reactiveSFEInputPort
  have hc := reactiveRandHybrid_isPPT_compose n hwR hπ
  have hD := reactiveRandComposeSim_isPPT hwI hwR hπ hS
  refine ⟨Computational.execCap_of_cost _ _ _ hidx hc hA hcostA Cset Z hcostZ,
    isPPT_exec_of_cost hidx hc hA hcostA Cset hZ hcostZ, ?_⟩
  have hcaps := execCap_fReactiveRandSFE_of_cost n cfg wRand F hwO.polynomiallyBounded hD Cset
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveRandComposeRealNetPort n net) ctl hcostA Cset Z hcostZ)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable hidx
    (fReactiveRandSFE_isPPT n hR hwS (ComputableInPolyTime.unary_to_binary.comp hwI) hwR hwO
      hF).toProtocol
    hD (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hcaps.1 hcaps.2

end Compose

end Cslib.Crypto.Protocols.UC

end
