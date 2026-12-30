/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfMultiParty
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Functionality
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Simulation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.EchoSeparation
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized Multi-Round Reactive `n`-Party SFE over Multiparty Malicious GMW Hybrids

Original library composition (no cited external theorem; intermediate step toward `#1212` and
`#5285`). The coin-sharing hybrid `reactiveRandHybrid` of `ReactiveSFE.Randomized` runs on top
of each of the three deterministic multiparty protocols of `ReactiveSFE.OfMultiParty`, realizing the
stateful randomized functionality `fReactiveRandSFE n cfg wRand F` over
* explicit local broadcast `fMultiBCWord`, `fMultiHComWord`, and pairwise `fHComMulWord`
  (`reactiveRandProtocolOfBC`),
* local pairwise `fHCom2Word` and `fHComMulWord` (`reactiveRandProtocolOfHCom2`), and
* local pairwise `fHCom2Word` and local bit OT `fot Bool` (`reactiveRandProtocolOfHCom2OT`).

The first part of the file is generic: **any** protocol `π` with simulator `S` for the deterministic
coin-XOR transition `reactiveRandDetF n cfg wRand F` composes with `reactiveRandHybrid` to a
protocol for `fReactiveRandSFE n cfg wRand F`. The coin-sharing step is exact and makes at most one
external call per activation, so error bounds transfer verbatim, with the same call index. The
composed simulator `reactiveRandComposeSim` runs the composed protocol locally when all parties are
corrupted (`fullCorruptionSim`), where it is exact for every `π` and `S`.

`exists_reactiveRandSFEOfMultiParty_emulatesOn_of_syncBarrier` compiles `F` once, before the control
port, adversary, corruption set, environment, and auxiliary-input sampler are chosen, and serves all
three protocols with the same transition-circuit family.

## Model boundary

Every result holds in this library's constant-party, single-session, static-corruption, pull-based,
uniform strict-PPT word-port UC model, with no computational hardness assumptions relative to the
local ideal subroutines. Neither `Computational.Realizes` nor `Computational.BoundedEmulation` nor
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Synchronous barriers and broadcast (`#1212`).** Theorems carrying `_of_syncBarrier` inherit from
  `ReactiveSFE.OfMultiParty` the monolithic `AuthGMWNetQ.finalizeWire` activation and the
  `Finset.Nonempty`-gated synchronous `AuthGMWNetQ.abort`, plus `MultiHComNetQ.abort` for the two
  protocols over `fHCom2Word`. Those two also keep implicit authenticated broadcast transcripts
  (`AuthGMWWordState.HybridState.pub` and `MultiHComHybridWordState.pub`), and
  `reactiveRandProtocolOfHCom2OT` keeps inline authenticated channels and calls `fot Bool` only in
  the direction `pair0 e → pair1 e`. All ideal subroutines are local (non-global).
* **Uniform tapes and party count (`#1212`, `#5285`).** Each completed round `r < cfg.maxRounds κ`
  draws a fresh tape `BitString.uniformBits (wRand κ)`; other distributions are not treated. The
  party count `n` is a constant. Pointwise bounds and the exactness results hold for every `n`
  (including `0`); word ports, strict-PPT certificates, and emulation need `[NeZero n]`.
* **Adversaries and environments (`#5293`).** Emulation and concrete witnesses need
  `SteadyAdversaryAdmissible` adversaries (`dummyAdversary` is eligible). Execution caps and closed
  output laws need only `Adversary.IsPPT` and `AdversaryRequestCostBounded`.
  `Computational.Profile.execCut` targets pair with `HasPolyRequestCost` environments. The uncapped
  `Computational.Profile.all` pairs with all strict-PPT environments, but
  `reactiveRandOfHCom2OTSource` needs a polynomial bound on external calls (private coins uncharged)
  unless the corruption set is downward closed. `Computational.RuntimeBudget` bounds only the
  environment and sampler (reply-cap floor `0`); `Computational.Close` ranges over uniform
  strict-PPT samplers.
* **Uniformity and computability.** Strict PPT of the protocols allows a unary-to-binary
  `cfg.maxRounds`; simulators and emulation need unary-to-unary. Only the bit-OT protocol and
  simulator, ports, and profiles are `noncomputable`.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `reactiveRandComposeSim`, `reactiveRandComposeSource`, `reactiveRandComposeExecCutSource`,
  `reactiveRandOfHCom2OTSource`, `reactiveRandOfHCom2OTCallSource`: simulator and source profiles.
* `reactiveRandProtocolOfBC`, `reactiveRandProtocolOfHCom2`, `reactiveRandProtocolOfHCom2OT`,
  `reactiveRandSimOfBC`, `reactiveRandSimOfHCom2`, `reactiveRandSimOfHCom2OT`: protocols and
  simulators.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `advantage_reactiveRandCompose_compSim_le`, `eval_exec_reactiveRandCompose_eq`,
  `reactiveRandCompose_execCut_witness`, `reactiveRandCompose_concreteWitness`,
  `execCap_and_isPPT_exec_reactiveRandCompose_of_cost`: generic transfer of advantage bounds, exact
  simulation, execution-cut and concrete witnesses, and strict-PPT output laws.
* `advantage_reactiveRandOfHCom2OT_compSim_le`,
  `reactiveRandOfBC_concreteWitness_of_syncBarrier`,
  `reactiveRandOfHCom2_concreteWitness_of_syncBarrier`,
  `reactiveRandOfHCom2OT_concreteWitness_of_syncBarrier`: pointwise bit-OT bounds and concrete
  security of the three protocols.
* `exists_reactiveRandSFEOfMultiParty_emulatesOn_of_syncBarrier`: all three from one compilation.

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

private theorem isExtQueryBounded_reactiveRandHybrid (n : ℕ) (wRand : ℕ → ℕ) (κ : ℕ)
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
`SteadyAdversaryAdmissible` adversaries (`#5293`) and arbitrary strict-PPT environments. -/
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

/-- `dummyAdversary` is eligible in `reactiveRandComposeSource` (and definitionally in
`reactiveRandComposeExecCutSource`). -/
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

/-! ### The three protocols and their simulators -/

section Protocols

variable (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))

/-- Randomized reactive SFE protocol over explicit local broadcast `fMultiBCWord`, `fMultiHComWord`,
and pairwise `fHComMulWord` (synchronous barriers of `ReactiveSFE.OfBC`; `#1212`). -/
@[expose] def reactiveRandProtocolOfBC :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (ReactiveSFEOfBCNetQ n))
      (ReactiveRandComposeNetR (ReactiveSFEOfBCNetR n)) :=
  compose (reactiveRandHybrid n wRand) (reactiveSFEProtocolOfBC n (reactiveRandDetCfg cfg wRand) C)

/-- Dummy-adversary simulator for `reactiveRandProtocolOfBC` against `fReactiveRandSFE`. -/
@[expose] def reactiveRandSimOfBC :
    Adversary n (RoutedNetQ n ReactiveSFEInput (ReactiveRandComposeNetQ n (ReactiveSFEOfBCNetQ n)))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandComposeNetR (ReactiveSFEOfBCNetR n)))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  reactiveRandComposeSim n cfg wRand (reactiveSFEProtocolOfBC n (reactiveRandDetCfg cfg wRand) C)
    (reactiveSFESimOfBC n (reactiveRandDetCfg cfg wRand) C)

/-- Randomized reactive SFE protocol over local pairwise `fHCom2Word` and `fHComMulWord`
(synchronous barriers and implicit broadcast of `ReactiveSFE.OfHCom2`; `#1212`). -/
@[expose] def reactiveRandProtocolOfHCom2 :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (ReactiveSFEOfHCom2NetQ n))
      (ReactiveRandComposeNetR (ReactiveSFEOfHCom2NetR n)) :=
  compose (reactiveRandHybrid n wRand)
    (reactiveSFEProtocolOfHCom2 n (reactiveRandDetCfg cfg wRand) C)

/-- Dummy-adversary simulator for `reactiveRandProtocolOfHCom2` against `fReactiveRandSFE`. -/
@[expose] def reactiveRandSimOfHCom2 :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandComposeNetQ n (ReactiveSFEOfHCom2NetQ n)))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandComposeNetR (ReactiveSFEOfHCom2NetR n)))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  reactiveRandComposeSim n cfg wRand (reactiveSFEProtocolOfHCom2 n (reactiveRandDetCfg cfg wRand) C)
    (reactiveSFESimOfHCom2 n (reactiveRandDetCfg cfg wRand) C)

/-- Randomized reactive SFE protocol over local pairwise `fHCom2Word` and local bit OT `fot Bool`
(synchronous barriers, implicit broadcast, and inline channels of `ReactiveSFE.OfMultiParty`;
`#1212`). -/
@[expose] noncomputable def reactiveRandProtocolOfHCom2OT :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (ReactiveSFEOfHCom2OTNetQ n))
      (ReactiveRandComposeNetR (ReactiveSFEOfHCom2OTNetR n)) :=
  compose (reactiveRandHybrid n wRand)
    (reactiveSFEProtocolOfHCom2OT n (reactiveRandDetCfg cfg wRand) C)

/-- Dummy-adversary simulator for `reactiveRandProtocolOfHCom2OT` against `fReactiveRandSFE`. -/
@[expose] noncomputable def reactiveRandSimOfHCom2OT :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandComposeNetQ n (ReactiveSFEOfHCom2OTNetQ n)))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandComposeNetR (ReactiveSFEOfHCom2OTNetR n)))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  reactiveRandComposeSim n cfg wRand
    (reactiveSFEProtocolOfHCom2OT n (reactiveRandDetCfg cfg wRand) C)
    (reactiveSFESimOfHCom2OT n (reactiveRandDetCfg cfg wRand) C)

end Protocols

/-- Uncapped source profile of `reactiveRandProtocolOfHCom2OT`: `SteadyAdversaryAdmissible`
adversaries and either a downward-closed `Cset` or polynomially many external calls (private coins
uncharged; `#5293`). -/
@[expose] noncomputable def reactiveRandOfHCom2OTSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (ReactiveSFEOfHCom2OTNetQ n))
      (ReactiveRandComposeNetR (ReactiveSFEOfHCom2OTNetR n)) AdvQ AdvR :=
  { reactiveRandComposeSource n (reactiveSFEOfHCom2OTNetPort n) ctl with
    tester := fun A Cset Z => (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧
        ∀ κ z, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (q κ) }

/-- Call-indexed form of `reactiveRandOfHCom2OTSource`: a downward-closed `Cset` or at most `q`
external calls on the support of `draw κ`. -/
@[expose] noncomputable def reactiveRandOfHCom2OTCallSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (ReactiveSFEOfHCom2OTNetQ n))
      (ReactiveRandComposeNetR (ReactiveSFEOfHCom2OTNetR n)) AdvQ AdvR ℕ where
  adversary := (reactiveRandOfHCom2OTSource n ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- Pointwise advantage bounds for `reactiveRandProtocolOfHCom2OT` at a single `κ`, for every
adversary, environment, and party count: call-indexed with the error of the deterministic protocol
at the same call count, and call-free if `Cset` is downward closed (`#1212`). -/
theorem advantage_reactiveRandOfHCom2OT_compSim_le (n : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (ReactiveSFEOfHCom2OTNetQ n))
      (ReactiveRandComposeNetR (ReactiveSFEOfHCom2OTNetR n)) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (∀ q, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q →
      advantage (reactiveRandProtocolOfHCom2OT n cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfHCom2OT n cfg wRand C) A) Cset Z κ z ≤
          reactiveSFEOfHCom2OTErr n (reactiveRandDetCfg cfg wRand) C κ q) ∧
    ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) →
      advantage (reactiveRandProtocolOfHCom2OT n cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfHCom2OT n cfg wRand C) A) Cset Z κ z ≤
          authGMWOfHCom2OTBaseErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ) :=
  ⟨fun q hq => advantage_reactiveRandCompose_compSim_le A Cset Z κ z fun _ =>
      advantage_reactiveSFEOfHCom2OT_dummy_le n _ C κ q hCeval Cset _ z (by
        simpa only [max_self, Nat.one_mul] using isExtQueryBounded_absorbHybrid
          (isExtQueryBounded_reactiveRandHybrid n wRand κ Cset) hq),
    fun hdown => advantage_reactiveRandCompose_compSim_le A Cset Z κ z fun _ =>
      advantage_reactiveSFEOfHCom2OT_dummy_le_of_exact n _ C κ hCeval hdown _ z⟩

/-! ### Strict PPT and concrete security of the three protocols -/

section Emulation

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {F : ℕ × List Bool → List Bool}

section ProtocolPPT

variable (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hwR : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
include hR hwS hwI hwR hC

/-- `reactiveRandProtocolOfBC` is uniform strict PPT (binary `cfg.maxRounds` suffices). -/
theorem reactiveRandProtocolOfBC_isPPT :
    (reactiveRandProtocolOfBC n cfg wRand C).IsPPT (reactiveSFEPartyPort n)
      (reactiveRandComposeNetPort n (reactiveSFEOfBCNetPort n)) :=
  reactiveRandHybrid_isPPT_compose n hwR (reactiveSFEProtocolOfBC_isPPT n
    (cfg := reactiveRandDetCfg cfg wRand) C hR hwS (hwI.unary_add' hwR) hC)

/-- `reactiveRandProtocolOfHCom2` is uniform strict PPT (binary `cfg.maxRounds` suffices). -/
theorem reactiveRandProtocolOfHCom2_isPPT :
    (reactiveRandProtocolOfHCom2 n cfg wRand C).IsPPT (reactiveSFEPartyPort n)
      (reactiveRandComposeNetPort n (reactiveSFEOfHCom2NetPort n)) :=
  reactiveRandHybrid_isPPT_compose n hwR (reactiveSFEProtocolOfHCom2_isPPT n
    (cfg := reactiveRandDetCfg cfg wRand) C hR hwS (hwI.unary_add' hwR) hC)

/-- `reactiveRandProtocolOfHCom2OT` is uniform strict PPT (binary `cfg.maxRounds` suffices). -/
theorem reactiveRandProtocolOfHCom2OT_isPPT :
    (reactiveRandProtocolOfHCom2OT n cfg wRand C).IsPPT (reactiveSFEPartyPort n)
      (reactiveRandComposeNetPort n (reactiveSFEOfHCom2OTNetPort n)) :=
  reactiveRandHybrid_isPPT_compose n hwR (reactiveSFEProtocolOfHCom2OT_isPPT n
    (cfg := reactiveRandDetCfg cfg wRand) C hR hwS (hwI.unary_add' hwR) hC)

end ProtocolPPT

variable (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hwR : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
include hR hwS hwI hwR hC

/-- `reactiveRandSimOfBC` is uniform strict PPT. -/
theorem reactiveRandSimOfBC_isPPT :
    (reactiveRandSimOfBC n cfg wRand C).IsPPT (reactiveSFEIdealNetPort n)
      (reactiveRandComposeRealNetPort n (reactiveSFEOfBCNetPort n)) :=
  reactiveRandComposeSim_isPPT hwI hwR
    (reactiveSFEProtocolOfBC_isPPT n C (by polytime) hwS (hwI.unary_add' hwR) hC)
    (reactiveSFESimOfBC_isPPT n C hR hwS (hwI.unary_add' hwR) hC)

/-- `reactiveRandSimOfHCom2` is uniform strict PPT. -/
theorem reactiveRandSimOfHCom2_isPPT :
    (reactiveRandSimOfHCom2 n cfg wRand C).IsPPT (reactiveSFEIdealNetPort n)
      (reactiveRandComposeRealNetPort n (reactiveSFEOfHCom2NetPort n)) :=
  reactiveRandComposeSim_isPPT hwI hwR
    (reactiveSFEProtocolOfHCom2_isPPT n C (by polytime) hwS (hwI.unary_add' hwR) hC)
    (reactiveSFESimOfHCom2_isPPT n C hR hwS (hwI.unary_add' hwR) hC)

/-- `reactiveRandSimOfHCom2OT` is uniform strict PPT. -/
theorem reactiveRandSimOfHCom2OT_isPPT :
    (reactiveRandSimOfHCom2OT n cfg wRand C).IsPPT (reactiveSFEIdealNetPort n)
      (reactiveRandComposeRealNetPort n (reactiveSFEOfHCom2OTNetPort n)) :=
  reactiveRandComposeSim_isPPT hwI hwR
    (reactiveSFEProtocolOfHCom2OT_isPPT n C (by polytime) hwS (hwI.unary_add' hwR) hC)
    (reactiveSFESimOfHCom2OT_isPPT n C hR hwS (hwI.unary_add' hwR) hC)

variable {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
  (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
    (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
include hCeval

/-- Concrete security of `reactiveRandProtocolOfBC` for every eligible adversary, with error
`authGMWWordErr` at the compiled capacity (synchronous barriers `#1212`, uncapped target, not ITM
UC [Canetti2020]). -/
theorem reactiveRandOfBC_concreteWitness_of_syncBarrier
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (ReactiveSFEOfBCNetQ n))
      (ReactiveRandComposeNetR (ReactiveSFEOfBCNetR n)) AdvQ AdvR}
    (hA : (reactiveRandComposeSource n (reactiveSFEOfBCNetPort n) ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveRandComposeSource n (reactiveSFEOfBCNetPort n) ctl) fun _ => 0)
      (reactiveSFERuntimeTarget n ctl)
      (reactiveRandProtocolOfBC n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandSimOfBC n cfg wRand C) A) (fun _ b => b)
      (fun κ _ => authGMWWordErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ) :=
  reactiveRandCompose_concreteWitness hwI hwR
    (reactiveSFEProtocolOfBC_isPPT n C (by polytime) hwS (hwI.unary_add' hwR) hC)
    (reactiveSFESimOfBC_isPPT n C hR hwS (hwI.unary_add' hwR) hC)
    (fun κ Cset _ Z z => (advantage_reactiveSFEOfBC_dummy_le n _ C κ (hCeval κ) Cset Z z).trans
      (corruptErr_le_authGMWWordErr _ Cset κ)) hA

/-- Concrete security of `reactiveRandProtocolOfHCom2` for every eligible adversary, with error
`reactiveSFEOfHCom2Err` (synchronous barriers and implicit broadcast `#1212`, uncapped target, not
ITM UC [Canetti2020]). -/
theorem reactiveRandOfHCom2_concreteWitness_of_syncBarrier
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (ReactiveSFEOfHCom2NetQ n))
      (ReactiveRandComposeNetR (ReactiveSFEOfHCom2NetR n)) AdvQ AdvR}
    (hA : (reactiveRandComposeSource n (reactiveSFEOfHCom2NetPort n) ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveRandComposeSource n (reactiveSFEOfHCom2NetPort n) ctl) fun _ => 0)
      (reactiveSFERuntimeTarget n ctl)
      (reactiveRandProtocolOfHCom2 n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandSimOfHCom2 n cfg wRand C) A) (fun _ b => b)
      (fun κ _ => reactiveSFEOfHCom2Err n (reactiveRandDetCfg cfg wRand) C κ) :=
  reactiveRandCompose_concreteWitness hwI hwR
    (reactiveSFEProtocolOfHCom2_isPPT n C (by polytime) hwS (hwI.unary_add' hwR) hC)
    (reactiveSFESimOfHCom2_isPPT n C hR hwS (hwI.unary_add' hwR) hC)
    (fun κ Cset _ Z z => (advantage_reactiveSFEOfHCom2_dummy_le n _ C κ (hCeval κ) Cset Z z).trans
      (add_le_add (multiHComErr_le_global n _ Cset κ) (corruptErr_le_authGMWWordErr _ Cset κ))) hA

/-- Call-indexed concrete security of `reactiveRandProtocolOfHCom2OT` for every eligible adversary,
with error `reactiveSFEOfHCom2OTErr` at the same call count (synchronous barriers, implicit
broadcast, and inline channels `#1212`, uncapped target, not ITM UC [Canetti2020]). -/
theorem reactiveRandOfHCom2OT_concreteWitness_of_syncBarrier
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (ReactiveSFEOfHCom2OTNetQ n))
      (ReactiveRandComposeNetR (ReactiveSFEOfHCom2OTNetR n)) AdvQ AdvR}
    (hA : (reactiveRandOfHCom2OTSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (reactiveRandOfHCom2OTCallSource n ctl) (reactiveSFECallTarget n ctl)
      (reactiveRandProtocolOfHCom2OT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandSimOfHCom2OT n cfg wRand C) A) (fun _ q => q)
      (reactiveSFEOfHCom2OTErr n (reactiveRandDetCfg cfg wRand) C) where
  eligible := ⟨hA.2.isPPT_compSim (reactiveRandSimOfHCom2OT_isPPT n C hR hwS hwI hwR hC), trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    have hle := advantage_reactiveRandOfHCom2OT_compSim_le n cfg wRand C κ (hCeval κ) A Cset Z z
    h.elim (fun hdown => (hle.2 hdown).trans (le_add_of_nonneg_right zero_le))
      fun hq => hle.1 q (hq z hz)

end Emulation

/-! ### All three protocols from a single compilation -/

/-- **Randomized multi-round reactive `n`-party SFE over the three multiparty malicious GMW
hybrids**, an intermediate step toward `#1212` and `#5285` under the module's model
boundary (synchronous barriers, implicit broadcast except over `fMultiBCWord`, inline channels over
bit OT, fresh uniform tapes per round, constant `n ≥ 1`, one session, static corruption,
`SteadyAdversaryAdmissible` adversaries `#5293`; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]).

For every polynomial-time transition `F` with unary-computable round count and widths, there is one
uniform transition-circuit family `C` for the coin-XOR transition `reactiveRandDetF n cfg wRand F`
such that each of the three protocols

1. is uniform strict PPT, as is its simulator, and has negligible error (over bit OT, at every
   polynomial call count);
2. is simulated against `dummyAdversary` by that simulator into the execution-cut target of
   `fReactiveRandSFE n cfg wRand F`;
3. emulates `fReactiveRandSFE n cfg wRand F` at every control port, into the uncapped target and,
   with the designated simulator for every eligible adversary, into the execution-cut target; and
4. has an execution cap and closed strict-PPT real and ideal output laws for every strict-PPT
   `AdversaryRequestCostBounded` adversary and `HasPolyRequestCost` environment. -/
theorem exists_reactiveRandSFEOfMultiParty_emulatesOn_of_syncBarrier (n : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand),
      let pp := reactiveSFEPartyPort n
      let ideal := (fReactiveRandSFE n cfg wRand F).toProtocol
      let bc := reactiveSFEOfBCNetPort n
      let hc := reactiveSFEOfHCom2NetPort n
      let ot := reactiveSFEOfHCom2OTNetPort n
      let bcReal := reactiveRandComposeRealNetPort n bc
      let hcReal := reactiveRandComposeRealNetPort n hc
      let otReal := reactiveRandComposeRealNetPort n ot
      let πbc := reactiveRandProtocolOfBC n cfg wRand C
      let πhc := reactiveRandProtocolOfHCom2 n cfg wRand C
      let πot := reactiveRandProtocolOfHCom2OT n cfg wRand C
      let Dbc := reactiveRandSimOfBC n cfg wRand C
      let Dhc := reactiveRandSimOfHCom2 n cfg wRand C
      let Dot := reactiveRandSimOfHCom2OT n cfg wRand C
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false) ∧
      (πbc.IsPPT pp (reactiveRandComposeNetPort n bc) ∧
        πhc.IsPPT pp (reactiveRandComposeNetPort n hc) ∧
        πot.IsPPT pp (reactiveRandComposeNetPort n ot)) ∧
      (Dbc.IsPPT (reactiveSFEIdealNetPort n) bcReal ∧ Dhc.IsPPT (reactiveSFEIdealNetPort n) hcReal ∧
        Dot.IsPPT (reactiveSFEIdealNetPort n) otReal) ∧
      (Negligible (authGMWWordErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C)) ∧
        Negligible (reactiveSFEOfHCom2Err n (reactiveRandDetCfg cfg wRand) C) ∧
        ∀ q, PolynomiallyBounded q →
          Negligible fun κ => reactiveSFEOfHCom2OTErr n (reactiveRandDetCfg cfg wRand) C κ (q κ)) ∧
      (Computational.Witness pp bcReal (reactiveRandComposeExecCutSource n bc bcReal)
          (reactiveRandExecCutTarget n cfg wRand F bcReal) πbc ideal (dummyAdversary n _ _) Dbc ∧
        Computational.Witness pp hcReal (reactiveRandComposeExecCutSource n hc hcReal)
          (reactiveRandExecCutTarget n cfg wRand F hcReal) πhc ideal (dummyAdversary n _ _) Dhc ∧
        Computational.Witness pp otReal (reactiveRandComposeExecCutSource n ot otReal)
          (reactiveRandExecCutTarget n cfg wRand F otReal) πot ideal (dummyAdversary n _ _) Dot) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let all := Computational.Profile.all (Q := AdvQ) (R := AdvR) (reactiveSFEIdealNetPort n)
        let cut := reactiveRandExecCutTarget n cfg wRand F ctl
        (Computational.EmulatesOn pp ctl (reactiveRandComposeSource n bc ctl) all πbc ideal ∧
          Computational.EmulatesOn pp ctl (reactiveRandComposeSource n hc ctl) all πhc ideal ∧
          Computational.EmulatesOn pp ctl (reactiveRandOfHCom2OTSource n ctl) all πot ideal) ∧
        (∀ A, (reactiveRandComposeExecCutSource n bc ctl).Eligible ctl A → Computational.Witness
          pp ctl (reactiveRandComposeExecCutSource n bc ctl) cut πbc ideal A (compSim Dbc A)) ∧
        (∀ A, (reactiveRandComposeExecCutSource n hc ctl).Eligible ctl A → Computational.Witness
          pp ctl (reactiveRandComposeExecCutSource n hc ctl) cut πhc ideal A (compSim Dhc A)) ∧
        (∀ A, (reactiveRandComposeExecCutSource n ot ctl).Eligible ctl A → Computational.Witness
          pp ctl (reactiveRandComposeExecCutSource n ot ctl) cut πot ideal A (compSim Dot A)) ∧
        ∀ Cset Z, Z.IsPPT pp ctl → HasPolyRequestCost pp ctl Z →
          (∀ A, A.IsPPT bcReal ctl → AdversaryRequestCostBounded bcReal ctl A →
            Computational.ExecCap pp (reactiveRandComposeNetPort n bc) ctl πbc A Cset Z ∧
            IsPPT encBool (fun κ z => exec πbc A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim Dbc A) Cset Z κ z)) ∧
          (∀ A, A.IsPPT hcReal ctl → AdversaryRequestCostBounded hcReal ctl A →
            Computational.ExecCap pp (reactiveRandComposeNetPort n hc) ctl πhc A Cset Z ∧
            IsPPT encBool (fun κ z => exec πhc A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim Dhc A) Cset Z κ z)) ∧
          ∀ A, A.IsPPT otReal ctl → AdversaryRequestCostBounded otReal ctl A →
            Computational.ExecCap pp (reactiveRandComposeNetPort n ot) ctl πot A Cset Z ∧
            IsPPT encBool (fun κ z => exec πot A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim Dot A) Cset Z κ z) := by
  have hwI' := hwI.unary_add' hwR
  have hRB : ComputableInPolyTime cfg.maxRounds encUnary encNat := by polytime
  obtain ⟨C, hC, hCeval⟩ := exists_reactiveSFECircuitFamily n (cfg := reactiveRandDetCfg cfg wRand)
    hwS hwI' hwO (computable_reactiveRandDetF n hwS hwI hwR hF)
  have hcap := (computableInPolyTime_reactiveSFECap_unary n (cfg := reactiveRandDetCfg cfg wRand)
    hR hwS hwI' hC).polynomiallyBounded
  have hnbc := negligible_authGMWWordErr n hcap
  have hnhc := negligible_reactiveSFEOfHCom2Err n C hcap
  have hnot (q : ℕ → ℕ) (hq : PolynomiallyBounded q) :=
    negligible_reactiveSFEOfHCom2OTErr n C hcap hq
  have hπbc := reactiveSFEProtocolOfBC_isPPT n C hRB hwS hwI' hC
  have hπhc := reactiveSFEProtocolOfHCom2_isPPT n C hRB hwS hwI' hC
  have hπot := reactiveSFEProtocolOfHCom2OT_isPPT n C hRB hwS hwI' hC
  have hSbc := reactiveSFESimOfBC_isPPT n C hR hwS hwI' hC
  have hShc := reactiveSFESimOfHCom2_isPPT n C hR hwS hwI' hC
  have hSot := reactiveSFESimOfHCom2OT_isPPT n C hR hwS hwI' hC
  have wbc := reactiveRandCompose_execCut_witness (F := F) hwI hwR hπbc hSbc
    hwO.polynomiallyBounded
    (fun κ _ Cset _ Z z _ => (advantage_reactiveSFEOfBC_dummy_le n _ C κ (hCeval κ) Cset Z z).trans
      (corruptErr_le_authGMWWordErr _ Cset κ)) fun _ _ => hnbc
  have whc := reactiveRandCompose_execCut_witness (F := F) hwI hwR hπhc hShc
    hwO.polynomiallyBounded
    (fun κ _ Cset _ Z z _ =>
      (advantage_reactiveSFEOfHCom2_dummy_le n _ C κ (hCeval κ) Cset Z z).trans
        (add_le_add (multiHComErr_le_global n _ Cset κ) (corruptErr_le_authGMWWordErr _ Cset κ)))
    fun _ _ => hnhc
  have wot := reactiveRandCompose_execCut_witness (F := F) hwI hwR hπot hSot
    hwO.polynomiallyBounded
    (fun κ q Cset _ Z z => advantage_reactiveSFEOfHCom2OT_dummy_le n _ C κ q (hCeval κ) Cset Z z)
    hnot
  exact ⟨C, hC, hCeval, ⟨reactiveRandProtocolOfBC_isPPT n C hRB hwS hwI hwR hC,
      reactiveRandProtocolOfHCom2_isPPT n C hRB hwS hwI hwR hC,
      reactiveRandProtocolOfHCom2OT_isPPT n C hRB hwS hwI hwR hC⟩,
    ⟨reactiveRandSimOfBC_isPPT n C hR hwS hwI hwR hC,
      reactiveRandSimOfHCom2_isPPT n C hR hwS hwI hwR hC,
      reactiveRandSimOfHCom2OT_isPPT n C hR hwS hwI hwR hC⟩,
    ⟨hnbc, hnhc, hnot⟩, ⟨wbc.1, whc.1, wot.1⟩, fun ctl =>
    ⟨⟨fun _ hA => ⟨_, (reactiveRandOfBC_concreteWitness_of_syncBarrier n C hR hwS hwI hwR hC ctl
        hCeval hA).toWitness_runtime (.const 0) fun _ _ => hnbc⟩,
      fun _ hA => ⟨_, (reactiveRandOfHCom2_concreteWitness_of_syncBarrier n C hR hwS hwI hwR hC ctl
        hCeval hA).toWitness_runtime (.const 0) fun _ _ => hnhc⟩,
      fun _ hA => ⟨_, (reactiveRandOfHCom2OT_concreteWitness_of_syncBarrier n C hR hwS hwI hwR hC
        ctl hCeval hA).toWitness PolynomiallyBounded id (fun _ _ h _ => ⟨h.1, trivial⟩)
          (fun _ _ hZ _ _ => hZ.2.elim
            (fun hdown => ⟨fun _ => 0, .const 0, .of_forall fun _ => .inl hdown⟩)
            fun ⟨q, hq, hbd⟩ => ⟨q, hq, .of_forall fun κ => .inr fun z _ => hbd κ z⟩) hnot⟩⟩,
      wbc.2 ctl, whc.2 ctl, wot.2 ctl, fun Cset _ hZ hcost =>
      ⟨fun _ hA hcostA => execCap_and_isPPT_exec_reactiveRandCompose_of_cost hwI hwR hπbc hSbc
          hR hwS hwO hF hA hcostA Cset hZ hcost,
        fun _ hA hcostA => execCap_and_isPPT_exec_reactiveRandCompose_of_cost hwI hwR hπhc hShc
          hR hwS hwO hF hA hcostA Cset hZ hcost,
        fun _ hA hcostA => execCap_and_isPPT_exec_reactiveRandCompose_of_cost hwI hwR hπot hSot
          hR hwS hwO hF hA hcostA Cset hZ hcost⟩⟩⟩

end Cslib.Crypto.Protocols.UC

end

/-! ### Checked non-vacuity, exactness, and echo-doubling witnesses -/

namespace Cslib.Crypto.Protocols.UC

section Witnesses

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Computational
open scoped NNReal

private abbrev latchCfg : ReactiveSFEParams :=
  ⟨fun κ => κ + 1, fun κ => κ + 1, fun κ => κ + 1, fun κ => κ + 1⟩

/-- Three-party latch: the new state, delivered to every party, is the old state XORed with party
`0`'s input and the fresh `(κ + 1)`-bit tape of the round. -/
private def coinLatch (p : ℕ × List Bool) : List Bool :=
  let y := List.zipWith Bool.xor (p.2.take (2 * (p.1 + 1)) |>.drop (p.1 + 1))
    (List.zipWith Bool.xor (p.2.take (p.1 + 1)) (p.2.drop (4 * (p.1 + 1))))
  y ++ y ++ y ++ y

private theorem coinLatch_poly :
    ComputableInPolyTime coinLatch (encProd encUnary encBits) encBits := by
  unfold coinLatch
  realize_ppt

/-- Party `0` submits a `(κ + 1)`-bit input matching `latchCfg.wIn κ`, the adversary receives `q`,
and party `0` polls round `0`. -/
private def latchEnv {Q R : Type} (q : Q) :
    Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) Q R := fun κ _ => do
  let _ ← queryParty (AdvQ := Q) (AdvR := R) (0 : Fin 3) (.input 0 (List.replicate (κ + 1) true))
  let _ ← queryAdv (n := 3) (In := ReactiveSFEInput) (Out := SFEOutput (List Bool)) (AdvR := R) q
  let _ ← queryParty (AdvQ := Q) (AdvR := R) (0 : Fin 3) (.query 0)
  pure true

private theorem latchEnv_isPPT {Q R : Type} (ctl : WordPort Q R) (q : Q) :
    (latchEnv (R := R) q).IsPPT (reactiveSFEPartyPort 3) ctl ∧
      HasPolyRequestCost (reactiveSFEPartyPort 3) ctl (latchEnv (R := R) q) := by
  let iE := WordInterface.exec (reactiveSFEPartyPort 3) ctl
  have hcomp {γ : Type} {encIn : γ ↪ List Bool} {v : γ → List Bool}
      (hv : ComputableInPolyTime v encIn encBits) :
      ComputableInPolyTime (fun x => (reactiveSFEPartyPort 3).query ((0 : Fin 3), .input 0 (v x)))
        encIn encBits :=
    (show ComputableInPolyTime (fun x => ((0 : Fin 3), (0, some (v x)))) encIn
        (encProd (encFinEnum (Fin 3)) (encProd encNat (encOption encBits))) by
      polytime).encoding_comp
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hq0 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (hcomp (show ComputableInPolyTime (fun e : EnvParam => List.replicate (e.secParam + 1) true)
      encEnvParam encBits by realize_ppt)) hlim
  have hq (c : iE.Channel) (w : List Bool) :=
    IsOraclePPTOn.query_take (Operation := iE.Channel) c (.const (encOut := encBits) w) hlim
  have _ := hcomp (show ComputableInPolyTime (fun p : ℕ × List Bool =>
      List.replicate (p.1 + 1) true) (encProd encUnary encBits) encBits by realize_ppt)
  refine ⟨(hq0.seq ((hq (.inr ()) (ctl.query q)).seq ((hq (.inl ()) ((reactiveSFEPartyPort 3).query
      (0, .query 0))).map (.const true)))).congr fun _ _ o t =>
        congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_,
    fun p => (((reactiveSFEPartyPort 3).query
        ((0 : Fin 3), .input 0 (List.replicate (p.1 + 1) true))).length + 1) +
      (((ctl.query q).length + 1) +
        ((((reactiveSFEPartyPort 3).query ((0 : Fin 3), .query 0)).length + 1) + 0)),
    by realize_ppt, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  simp only [latchEnv, queryParty, queryAdv, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
    WordInterface.lowerQuery, map_eq_bind_pure_comp, iE, WordInterface.exec, WordInterface.sum,
    WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- Strict-PPT environment polling party `0` once per bit of its auxiliary input `z`, so its
external-call count admits no `z`-independent bound `q κ`. -/
private def pollAuxEnv {Q R : Type} :
    Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) Q R := fun _ z =>
  OracleComp.iterate z.length (fun _ =>
    queryParty (AdvQ := Q) (AdvR := R) (0 : Fin 3) (.query 0) >>= fun _ => pure true) true

private theorem pollAuxEnv_isPPT {Q R : Type} (ctl : WordPort Q R) :
    (pollAuxEnv (Q := Q) (R := R)).IsPPT (reactiveSFEPartyPort 3) ctl := by
  let iE := WordInterface.exec (reactiveSFEPartyPort 3) ctl
  have hstep : IsOraclePPTOn (encProd encEnvParam encBool) encBool fun p =>
      ProbOracleComp.lowerWith iE p.1.replyBound
        (queryParty (AdvQ := Q) (AdvR := R) (0 : Fin 3) (.query 0) >>= fun _ => pure true) :=
    ((IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
      (.const ((reactiveSFEPartyPort 3).query ((0 : Fin 3), .query 0)))
      (limit := fun p : EnvParam × Bool => p.1.replyBound) (by fun_prop)).map
      (.const true)).of_eq fun _ => by
        simp only [queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
          map_eq_bind_pure_comp, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
          Sum.map_inl, Sum.elim_inl, Function.comp_def]
        rfl
  exact isOraclePPTOn_lowerWith_iterate iE (encSt := encBool)
    (count := fun e : EnvParam => e.aux.length) (init := fun _ => true)
    (by realize_ppt) (.const true) hstep (.const 0) fun _ s s' _ => by
      cases s <;> cases s' <;> decide

private theorem latchEnv_isQueryBounded {Q R : Type} (q : Q) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (latchEnv (R := R) q κ z) 3 :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

private theorem not_isQueryBounded_pollAuxEnv {Q R : Type} (κ k : ℕ) :
    ¬ ProbOracleComp.IsQueryBounded
      (pollAuxEnv (Q := Q) (R := R) κ (List.replicate (k + 1) false)) k := by
  let step : Bool → ProbOracleComp (execSpec 3 ReactiveSFEInput (SFEOutput (List Bool)) Q R) Bool :=
    fun _ => queryParty (0 : Fin 3) (.query 0) >>= fun _ => pure true
  change ¬ ProbOracleComp.IsQueryBounded
    (OracleComp.iterate (List.replicate (k + 1) false).length step true) k
  rw [List.length_replicate]
  have hstep (m : ℕ) : OracleComp.iterate (m + 1) step true =
      queryParty (0 : Fin 3) (.query 0) >>= fun _ => OracleComp.iterate m step true := by
    simp only [OracleComp.iterate_succ_bind, step, bind_assoc, pure_bind]
  induction k with
  | zero =>
    intro h
    rw [hstep] at h
    have h0 := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
    simp only [Sum.elim_inr] at h0
    omega
  | succ k ih =>
    intro h
    rw [hstep] at h
    exact ih (by
      simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind, Sum.elim_inr, Nat.add_sub_cancel] using
        (OracleComp.IsCostBounded.liftBind_iff.mp h).2 none)

-- 1. Growing-width latch at `n = 3` whose transition depends on the state and on the tape: for the
-- dishonest majority `{1, 2}` (not downward closed), the bit-OT protocol has a dummy witness that
-- admits `latchEnv`, and strict-PPT real and ideal outputs.
private example :
    let port := reactiveRandComposeRealNetPort 3 (reactiveSFEOfHCom2OTNetPort 3)
    let ideal := (fReactiveRandSFE 3 latchCfg (· + 1) coinLatch).toProtocol
    let Z := latchEnv (R := RoutedNetR (SFEOutput (List Bool)) (ReactiveRandComposeNetR
      (ReactiveSFEOfHCom2OTNetR 3))) (.inr (.inl ()))
    let F (st r : Bool) := coinLatch (0, [st, false, false, false, r])
    F false false ≠ F true false ∧ F false false ≠ F false true ∧
    ∃ C, let D := reactiveRandSimOfHCom2OT 3 latchCfg (· + 1) C
      Witness (reactiveSFEPartyPort 3) port
        (reactiveRandComposeExecCutSource 3 (reactiveSFEOfHCom2OTNetPort 3) port)
        (reactiveRandExecCutTarget 3 latchCfg (· + 1) coinLatch port)
        (reactiveRandProtocolOfHCom2OT 3 latchCfg (· + 1) C) ideal (dummyAdversary 3 _ _) D ∧
      (reactiveRandExecCutTarget 3 latchCfg (· + 1) coinLatch port).Tests
        (reactiveSFEPartyPort 3) port D {1, 2} Z ∧
      IsPPT encBool (fun κ z => exec (reactiveRandProtocolOfHCom2OT 3 latchCfg (· + 1) C)
        (dummyAdversary 3 _ _) {1, 2} Z κ z) ∧
      IsPPT encBool (fun κ z => exec ideal (compSim D (dummyAdversary 3 _ _)) {1, 2} Z κ z) := by
  intro port ideal Z F
  have hw : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary := by realize_ppt
  obtain ⟨C, _, _, _, _, _, ⟨_, _, hdw⟩, hall⟩ :=
    exists_reactiveRandSFEOfMultiParty_emulatesOn_of_syncBarrier 3 (cfg := latchCfg)
      (wRand := (· + 1)) hw hw hw hw hw coinLatch_poly
  obtain ⟨hZ, hcost⟩ := latchEnv_isPPT port (.inr (.inl ()))
  have hA := reactiveRandComposeSource_eligible_dummy 3 (reactiveSFEOfHCom2OTNetPort 3)
  obtain ⟨_, _, _, _, hlaws⟩ := hall port
  obtain ⟨_, _, hot⟩ := hlaws {1, 2} Z hZ hcost
  exact ⟨by decide, by decide, C, hdw, hdw.carry {1, 2} Z ⟨hZ, hcost⟩,
    (hot _ hA.1 hA.2.requestCostBounded).2⟩

-- 1b. `reactiveRandOfHCom2OTCallSource` boundary: `{0, 1}` is downward closed so it passes at
-- `q = 0`, whereas `{1, 2}` is not, so `latchEnv` fails at `q = 0` (and `q = 2`) and passes at
-- `q = 3`.
private example (κ : ℕ) :
    let port := reactiveRandComposeRealNetPort 3 (reactiveSFEOfHCom2OTNetPort 3)
    let csrc := reactiveRandOfHCom2OTCallSource 3 port
    let D := dummyAdversary 3 _ (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandComposeNetR
      (ReactiveSFEOfHCom2OTNetR 3)))
    let Z := latchEnv (R := RoutedNetR (SFEOutput (List Bool)) (ReactiveRandComposeNetR
      (ReactiveSFEOfHCom2OTNetR 3))) (.inr (.inl ()))
    (¬ ∀ i j : Fin 3, i < j → j ∈ ({1, 2} : Finset (Fin 3)) → i ∈ ({1, 2} : Finset (Fin 3))) ∧
      csrc.adversary D ∧
      csrc.tester κ 0 D {0, 1} Z (fun _ => pure []) ∧
      ¬ csrc.tester κ 0 D {1, 2} Z (fun _ => pure []) ∧
      ¬ csrc.tester κ 2 D {1, 2} Z (fun _ => pure []) ∧
      csrc.tester κ 3 D {1, 2} Z (fun _ => pure []) := by
  intro port csrc D Z
  have hno2 : ¬ csrc.tester κ 2 D {1, 2} Z (fun _ => pure []) := by
    rintro (hd | hq)
    · exact absurd (hd 0 1 (by decide) (by decide)) (by decide)
    · have h0 := hq [] (by simp)
      rw [absorbAdversary_dummy] at h0
      have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h0).2 none
      have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).2 (.inl none)
      have h3 := (OracleComp.IsCostBounded.liftBind_iff.mp h2).1
      simp only [Sum.elim_inr] at h3
      omega
  exact ⟨fun h => absurd (h 0 1 (by decide) (by decide)) (by decide),
    reactiveRandComposeSource_eligible_dummy 3 (reactiveSFEOfHCom2OTNetPort 3),
    .inl (by decide), fun h => hno2 (h.imp_right fun hq z hz => (hq z hz).mono (Nat.zero_le 2)),
    hno2, .inr fun z _ => (absorbAdversary_dummy (C := {1, 2}) (Z := Z)).symm ▸
      latchEnv_isQueryBounded _ κ z⟩

-- 1c. `reactiveRandOfHCom2OTSource` boundary: `latchEnv` passes at `{0, 1}` and `{1, 2}` (3 calls),
-- while strict-PPT `pollAuxEnv` (`z.length` calls) passes at `{0, 1}` and fails at `{1, 2}`.
private example :
    let pp := reactiveSFEPartyPort 3
    let port := reactiveRandComposeRealNetPort 3 (reactiveSFEOfHCom2OTNetPort 3)
    let src := reactiveRandOfHCom2OTSource 3 port
    let D := dummyAdversary 3 _ (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandComposeNetR
      (ReactiveSFEOfHCom2OTNetR 3)))
    let Z := latchEnv (R := RoutedNetR (SFEOutput (List Bool)) (ReactiveRandComposeNetR
      (ReactiveSFEOfHCom2OTNetR 3))) (.inr (.inl ()))
    let Zaux := pollAuxEnv (Q := RoutedNetQ 3 ReactiveSFEInput (ReactiveRandComposeNetQ 3
      (ReactiveSFEOfHCom2OTNetQ 3))) (R := RoutedNetR (SFEOutput (List Bool))
      (ReactiveRandComposeNetR (ReactiveSFEOfHCom2OTNetR 3)))
    src.Eligible port D ∧ src.Tests pp port D {0, 1} Z ∧ src.Tests pp port D {1, 2} Z ∧
      src.Tests pp port D {0, 1} Zaux ∧ ¬ src.Tests pp port D {1, 2} Zaux := by
  intro pp port src D Z Zaux
  have hZ := (latchEnv_isPPT port (.inr (.inl ()))).1
  refine ⟨reactiveRandComposeSource_eligible_dummy 3 (reactiveSFEOfHCom2OTNetPort 3),
    ⟨hZ, .inl (by decide)⟩, ⟨hZ, .inr ⟨fun _ => 3, .const 3, fun κ z =>
      (absorbAdversary_dummy (C := {1, 2}) (Z := Z)).symm ▸ latchEnv_isQueryBounded _ κ z⟩⟩,
    ⟨pollAuxEnv_isPPT port, .inl (by decide)⟩, ?_⟩
  rintro ⟨_, hd | ⟨q, _, hbd⟩⟩
  · exact absurd (hd 0 1 (by decide) (by decide)) (by decide)
  · have h0 := hbd 0 (List.replicate (q 0 + 1) false)
    rw [absorbAdversary_dummy] at h0
    exact not_isQueryBounded_pollAuxEnv 0 (q 0) h0

-- 2. Exactness for every `n` (including `0`), adversary, and environment: under full corruption
-- even if `C` does not compute the transition, and without corruption over explicit broadcast.
private example (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ) (F : ℕ × List Bool → List Bool)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {Q R : Type} (κ : ℕ)
    (z : List Bool) (A₁ : ExecAdversary n _ _ _ _ Q R) (A₂ : ExecAdversary n _ _ _ _ Q R)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) Q R) :
    let ideal := (fReactiveRandSFE n cfg wRand F).toProtocol
    (exec (reactiveRandProtocolOfHCom2OT n cfg wRand C) A₁ Finset.univ Z κ z).eval =
      (exec ideal (compSim (reactiveRandSimOfHCom2OT n cfg wRand C) A₁) Finset.univ Z κ z).eval ∧
    ((∀ x j, (C κ).eval Boolean.interpretation x j =
        (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false) →
      (exec (reactiveRandProtocolOfBC n cfg wRand C) A₂ ∅ Z κ z).eval =
        (exec ideal (compSim (reactiveRandSimOfBC n cfg wRand C) A₂) ∅ Z κ z).eval) :=
  ⟨eval_exec_reactiveRandCompose_eq A₁ _ Z κ z fun h => absurd rfl h,
    fun hC => eval_exec_reactiveRandCompose_eq A₂ ∅ Z κ z fun _ => by
      simpa only [exec_compSim, absorbAdversary_dummy] using
        eval_exec_reactiveSFEOfBC_eq_of_empty_or_univ n _ C κ hC (dummyAdversary n _ _) (.inl rfl)
          _ z⟩

-- 3. Echo-doubling separation: at every `Cset`, the uncapped source admits the steady
-- `dynDoublingAdv` with `dynFeedbackEnv`, but the execution-cut source and target reject the pair,
-- so the designated simulator gives no witness from the uncapped source to the cut.
private example (C : ReactiveSFECircuitFamily 3 (reactiveRandDetCfg latchCfg (· + 1)))
    (Cset : Finset (Fin 3)) :
    let pp := reactiveSFEPartyPort 3
    let bc := reactiveSFEOfBCNetPort 3
    let src := reactiveRandComposeSource 3 bc dynEchoBitsPort
    let tgt := reactiveRandExecCutTarget 3 latchCfg (· + 1) coinLatch dynEchoBitsPort
    let A := dynDoublingAdv 3 _ (RoutedNetR (SFEOutput (List Bool))
      (ReactiveRandComposeNetR (ReactiveSFEOfBCNetR 3)))
    let S := compSim (reactiveRandSimOfBC 3 latchCfg (· + 1) C) A
    let Z := dynFeedbackEnv 3 ReactiveSFEInput (SFEOutput (List Bool))
    src.Eligible dynEchoBitsPort A ∧ src.Tests pp dynEchoBitsPort A Cset Z ∧
      ¬ (reactiveRandComposeExecCutSource 3 bc dynEchoBitsPort).Tests pp dynEchoBitsPort A Cset Z ∧
      ¬ tgt.Tests pp dynEchoBitsPort S Cset Z ∧
      ¬ Witness pp dynEchoBitsPort src tgt (reactiveRandProtocolOfBC 3 latchCfg (· + 1) C)
        (fReactiveRandSFE 3 latchCfg (· + 1) coinLatch).toProtocol A S := by
  intro pp bc src tgt A S Z
  have hA : src.Eligible dynEchoBitsPort A := ⟨dynDoublingAdv_isPPT 3 _, dynDoublingAdv_steady 3 _⟩
  have hZ : src.Tests pp dynEchoBitsPort A Cset Z := ⟨dynFeedbackEnv_isPPT pp, trivial⟩
  have hno : ¬ tgt.Tests pp dynEchoBitsPort S Cset Z := fun ⟨_, hcap, _⟩ =>
    not_adversaryCap_dynFeedbackEnv pp (reactiveSFEIdealNetPort 3) (T := S) Cset
      (fun _ _ ⟨⟨⟩, s⟩ => ⟨(PUnit.unit, s), rfl⟩) hcap
  exact ⟨hA, hZ, fun ⟨_, hc⟩ => not_adversaryCap_dynFeedbackEnv pp
      (reactiveRandComposeRealNetPort 3 bc) Cset (fun _ _ _ => ⟨_, rfl⟩)
        (hA.1.liftAdversary.replyCapOn_of_cost Cset Z hc), hno, fun hw => hno (hw.carry Cset Z hZ)⟩

end Witnesses

end Cslib.Crypto.Protocols.UC
