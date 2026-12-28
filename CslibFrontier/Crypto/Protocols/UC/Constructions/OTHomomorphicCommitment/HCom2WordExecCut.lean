/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2WordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.SwapTransport
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped UC Emulation for `hCom2WordProtocol` and `hCom2Hybrid` Composition

`HCom2.Core` realizes `fHCom2Word cap` from `hCom2WordProtocol cap` (two ideal directional sessions
`fHComWord 0 cap` and `fHComWord 1 cap` composed through `hCom2Hybrid`) into the uncapped targets
`hCom2Target` and `hCom2RuntimeTarget`, and `HCom2WordRealize` composes directional dummy-adversary
realizations through `hCom2Hybrid` into the uncapped targets `Computational.Profile.all` and
`hCom2Target` (#10521). Neither target imposes `Computational.ExecCap` on the untruncated ideal
execution.

This module provides the shared `Computational.Profile.execCut` target `hCom2BitOTExecCutTarget`
and steadiness-free ideal-side caps for `fHCom2Word cap` (publicly re-exported downstream by
`HCom2.BitOTExecCut`, keeping the bit-OT and string-OT realization cones out of this module's
imports), and hardens both layers into `Computational.Profile.execCut` targets — reusing
`hCom2CostBoundedSource` (publicly re-exported from `HCom2WordRealize`) for the dummy-adversary
two-session composition witnesses, and `Computational.Profile.execCut` directly for
`hCom2WordProtocol cap` — while certifying uniform closed strict-PPT output laws (`IsPPT encBool`)
for both untruncated executions without requiring `SteadyAdversaryAdmissible` anywhere in this
module (#1212, #5293, #10521, #11047).

## Where the caps come from

* **Ideal `ProtocolCap` and `ExecCap`.** Because `fHCom2Word cap` echoes queried slot indices and
  index lists (via `HComOutput.committed` and `HComOutput.openedLin`), it is not globally
  `Machine.IsReplyBounded`, and `hCom2BitOTExecCutTarget` retains both `Computational.AdversaryCap`
  and `Computational.ProtocolCap`. Because every routed reply of `fHCom2Word cap` encodes in at
  most `2 * |q| + 8` bits of its query word `q` (via `length_encHCom2WordState_reply_stepInput_le`
  and `length_encHCom2WordState_reply_stepBackdoor_le`), `protocolCap_fHCom2Word`,
  `execCap_fHCom2Word_of_cost`, and `execCap_fHCom2Word_compSim_of_cost` (the last via
  `Computational.adversaryCap_compSim_of_cost`) supply steadiness-free ideal-side caps for every
  `cap : ℕ → ℕ`, with no computability or growth hypothesis on `cap`.
* **Real `ExecCap` for `hCom2WordProtocol` and `composeFamily hCom2Hybrid P`.** Reading the
  per-session reply bounds of `fHComWord sender cap` off
  `length_encHCom2WordState_reply_stepInput_le` and
  `length_encHCom2WordState_reply_stepBackdoor_le` bounds every routed reply of
  `fHComWord sender cap` and of `hCom2WordProtocol cap` by `2 * |q| + 10` bits of its query word
  `q`, independently of `cap`. Hence `execCap_hCom2WordProtocol_of_cost` holds for an arbitrary
  `cap : ℕ → ℕ`. For arbitrary strict-PPT session protocols `P : Fin 2 → Protocol ...`,
  `execCap_hCom2Hybrid_composeFamily_of_cost` transports the environment's request-cost bound via
  `hasPolyRequestCost_absorbAdversary` and applies `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `hCom2Hybrid_composeFamily_isPPT`.
* **Steadiness-free adversary and environment profiles.** Because `hCom2Sim` is stateless and
  reply-bounded, `isPPT_compSim_hCom2Sim` holds for every strict-PPT adversary `A` without
  `SteadyAdversaryAdmissible`. To prevent `A` from internally echoing and doubling `fHCom2Word`
  replies in one activation and to prevent `Z` from feeding control replies back as requests,
  `hCom2ExecCutSource` requires `AdversaryRequestCostBounded` on `A` and a polynomial-time
  computable unary-encoded bound on `Z`'s total `WordInterface.requestCost` over
  `WordInterface.exec hcomPartyPort control` (definitionally equal to `HasPolyRequestCost`, written
  inline so `UC.PPT.Concrete` stays outside public imports). The tester depends only on `Z`.
* **Steadiness-free two-session composition.** The same `2 * |q| + 10` linear reply bound on
  `fHComWord 0 cap` lets `Machine.IsPPTFamily.comp_of_linearReply_cost` certify
  `execMachine (fHComWord 0 cap).toProtocol (S 0)` from strict PPT and
  `AdversaryRequestCostBounded` of `S 0` alone, replacing the `SteadyAdversaryAdmissible` premise
  on `S 0` in `hCom2Hybrid_compose_dummyWitness` and `hCom2Hybrid_of_hCom0_dummyWitness`. Request
  cost of `multiHybridSim S` comes from `adversaryRequestCostBounded_hCom2_multiHybridSim`
  (`HCom2.PairSim`), and `AdversaryRequestCostBounded.embedDummySim` lifts session `0` to its
  party swap in session `1`.
* **Closed strict-PPT output laws.** `isPPT_ideal_exec_fHCom2Word_compSim_of_cost` rewrites along
  `exec_eq_exec_dummy` and `absorbAdversary_compSim`, absorbs `A` into `Z` via
  `Environment.IsPPT.absorbAdversary_of_reachable`, and applies `isPPT_exec_of_reachable` to `S`, so
  `compSim S A` itself need not be strict PPT (and the intermediate port `net` need not be routed).
  It covers `compSim hCom2Sim A`, `compSim hCom2Sim (multiHybridSim S)`, and further compositions in
  one theorem. `isPPT_real_exec_hCom2Hybrid_composeFamily_of_cost` similarly covers both
  `hCom2WordProtocol cap` (via `fHComWord_isPPT`) and arbitrary `composeFamily hCom2Hybrid P`.

## Model boundary

Every result is an intermediate step toward #1212, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session (two-subroutine),
static-corruption (`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model, with
no computational hardness assumption. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

* **Hybrid model (#1212).** `hCom2WordProtocol cap` runs over ideal directional `fHComWord 0 cap`
  and `fHComWord 1 cap` with exact `0` distinguishing advantage (the bit-OT realization lives in
  `HCom2.BitOTExecCut`). The three `hCom2Hybrid_*_execCut_dummyWitness` theorems compose arbitrary
  directional dummy-adversary witnesses with unconstrained per-session testers
  (`fun _ _ _ => True`) and `Computational.Profile.all` target, matching `HCom2WordRealize` and
  `hCom0_embedPair_dummyWitness`, and remain dummy-adversary-only at `hCom2RealNetPortOf subNet`.
* **Adversaries and simulators (#5293).** No theorem in this module requires
  `SteadyAdversaryAdmissible`. `hCom2ExecCutSource` and `hCom2ExecCutRuntimeSource` require
  `AdversaryRequestCostBounded` (unlike uncapped `hCom2Source`, which leaves adversaries
  unrestricted beyond strict PPT); `dummyAdversary` is eligible via
  `Adversary.isPPT_dummyAdversary` and `adversaryRequestCostBounded_dummyAdversary`. The
  two-session composition theorems require `AdversaryRequestCostBounded` on both `S 0` and `S 1`
  (or on `S₀`) and strict PPT of `P 1` (or `π₀`) for the single-session hybrid hop.
* **Environments and runtime budgets (#10521, #11047).** The uniform polynomial-time unary
  `WordInterface.requestCost` bound holds over every sequence of oracle replies, not only reachable
  ones, excluding reply-feedback strict-PPT environments admitted by `hCom2Source`.
  `hCom2ExecCutRuntimeSource` and `hCom2ExecCutRuntimeTarget` bound only the environment and
  auxiliary-input sampler (reply-cap floor `0`, identity budget map), not the adversary or
  simulator.
* **Ideal endpoint.** Only word-state `fHCom2Word cap` (and `hCom2WordProtocol cap`) is targeted;
  abstract `fHCom2 cap` stores function-valued state and carries no `WordCodec` or
  `IdealFunctionality.IsPPT` certificate (its execution law matches via `eval_exec_fHCom2Word_eq`).
* **Capacity schedule.** The three ideal-side caps (`protocolCap_fHCom2Word`,
  `execCap_fHCom2Word_of_cost`, `execCap_fHCom2Word_compSim_of_cost`),
  `execCap_hCom2WordProtocol_of_cost`, and all five `hCom2Word_execCut_*` /
  `hCom2Word_emulatesOn_execCut` theorems hold for an arbitrary `cap : ℕ → ℕ`. The three
  `hCom2Hybrid_*_execCut_dummyWitness` theorems and `isPPT_ideal_exec_fHCom2Word_compSim_of_cost`
  assume `ComputableInPolyTime cap encUnary encNat` (binary output, so no `PolynomiallyBounded cap`
  is needed; e.g. `cap κ = 2 ^ κ` is admitted).
* **Static corruption, auxiliary input, and computability.** `C : Finset (Fin 2)` is static (not
  adaptive), and `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers
  rather than non-uniform advice. `hCom2BitOTExecCutTarget`, `hCom2ExecCutSource`,
  `hCom2ExecCutRuntimeSource`, `hCom2ExecCutRuntimeTarget`, `hCom2WordProtocol`, and `hCom2Sim` are
  computable; `hCom2CostBoundedSource` is `noncomputable` in `HCom2WordRealize`.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `hCom2BitOTExecCutTarget`: shared `Computational.Profile.execCut` target for
  `(fHCom2Word cap).toProtocol`, publicly re-exported by `HCom2.BitOTExecCut`.
* `hCom2ExecCutSource`: `hCom2Source` restricted to `AdversaryRequestCostBounded` adversaries and
  environments with a polynomial-time computable unary `WordInterface.requestCost` bound.
* `hCom2ExecCutRuntimeSource`, `hCom2ExecCutRuntimeTarget`: `Computational.RuntimeBudget`-indexed
  forms of `hCom2ExecCutSource` and `hCom2BitOTExecCutTarget` with reply-cap floor `0`.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `protocolCap_fHCom2Word`, `execCap_fHCom2Word_of_cost`, `execCap_fHCom2Word_compSim_of_cost`:
  ideal-side `Computational.ProtocolCap` and `Computational.ExecCap` bounds for
  `(fHCom2Word cap).toProtocol` at arbitrary `cap : ℕ → ℕ`, without `SteadyAdversaryAdmissible` or
  `Environment.IsPPT`.

* `execCap_hCom2WordProtocol_of_cost`: real-side `Computational.ExecCap` for `hCom2WordProtocol cap`
  at arbitrary `cap : ℕ → ℕ`, without `SteadyAdversaryAdmissible` or `Environment.IsPPT`.
* `execCap_hCom2Hybrid_composeFamily_of_cost`: real-side `Computational.ExecCap` for
  `composeFamily hCom2Hybrid P` from strict PPT of each `P j`, without `SteadyAdversaryAdmissible`
  or `Environment.IsPPT`.
* `hCom2Word_execCut_concreteWitness`, `hCom2Word_execCut_concreteEmulates`: zero-error
  `Computational.RuntimeBudget`-indexed concrete emulation of `(fHCom2Word cap).toProtocol` by
  `hCom2WordProtocol cap` into `hCom2ExecCutRuntimeTarget` for arbitrary `cap : ℕ → ℕ`.
* `hCom2Word_execCut_dummy_witness`, `hCom2Word_execCut_witness`, `hCom2Word_emulatesOn_execCut`:
  asymptotic `Computational.Witness` and `Computational.EmulatesOn` of
  `(fHCom2Word cap).toProtocol` by `hCom2WordProtocol cap` into `hCom2BitOTExecCutTarget` for
  arbitrary `cap : ℕ → ℕ`.
* `hCom2Hybrid_compose_execCut_dummyWitness`, `hCom2Hybrid_compose_fHCom2Word_execCut_dummyWitness`,
  `hCom2Hybrid_of_hCom0_execCut_dummyWitness`: execution-capped, steadiness-free two-session and
  single-direction `hCom2Hybrid` dummy-adversary composition witnesses over
  `hCom2CostBoundedSource`.
* `isPPT_ideal_exec_fHCom2Word_compSim_of_cost`,
  `isPPT_real_exec_hCom2Hybrid_composeFamily_of_cost`: uniform closed strict-PPT output laws for
  untruncated ideal and real executions without `SteadyAdversaryAdmissible`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  UC commitment interface, extended by the linear openings of `fHCom2`.
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.parFinDep` and `SSP.hybridReductionDep`
  multi-session hybrid reduction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Execution-capped profiles for `fHCom2Word` and `hCom2WordProtocol` -/

/-- Library definition (no cited definition): `Computational.Profile.execCut` target profile for
`(fHCom2Word cap).toProtocol`, shared with and publicly re-exported by `HCom2.BitOTExecCut`
(#10521, #1212). -/
@[expose] def hCom2BitOTExecCutTarget (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) Q R :=
  Computational.Profile.execCut hcomPartyPort hcom2BackPort control (fHCom2Word cap).toProtocol

/-- Library definition (no cited definition): `hCom2Source Q R` restricted to
`AdversaryRequestCostBounded` adversaries (without requiring `SteadyAdversaryAdmissible`) and
environments whose total `WordInterface.requestCost` on `WordInterface.exec hcomPartyPort control`
is at most a polynomial-time computable unary function of `(1^κ, z)`, whatever replies they receive
(#10521, #5293). Its `tester` depends only on the environment, and `dummyAdversary` is eligible at
`hCom2RealNetPort` via `Adversary.isPPT_dummyAdversary` and
`adversaryRequestCostBounded_dummyAdversary`. -/
@[expose] def hCom2ExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R where
  network := hCom2RealNetPort
  adversary A := AdversaryRequestCostBounded hCom2RealNetPort control A
  tester _ _ Z := ∃ B : ℕ × List Bool → ℕ,
    ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))

/-- Library definition (no cited definition): `hCom2ExecCutSource control` indexed by
`Computational.RuntimeBudget` with reply-cap floor `0` (#11047, #1212, #10521). -/
@[expose] def hCom2ExecCutRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control (hCom2ExecCutSource control)
    (fun _ => 0)

/-- Library definition (no cited definition): `hCom2BitOTExecCutTarget cap control` indexed by
`Computational.RuntimeBudget` with reply-cap floor `0` (#11047, #1212, #10521). -/
@[expose] def hCom2ExecCutRuntimeTarget (cap : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput
      HCom2Backdoor (Option HComOutput) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control
    (hCom2BitOTExecCutTarget cap control) (fun _ => 0)

/-! ### 2. Ideal-side and real-side execution caps -/

/-- `fHCom2Word cap` satisfies `Computational.ProtocolCap` whenever the absorbed environment
`absorbAdversary C S Z` has a polynomial-time computable unary `WordInterface.requestCost` bound,
because every routed reply of `fHCom2Word cap` encodes in at most `2 * |q| + 8` bits of its query
word `q`. No computability or growth assumption on `cap` is required (#10521). -/
theorem protocolCap_fHCom2Word (cap : ℕ → ℕ) {Q R : Type}
    {S : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) Q R}
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort hCom2IdealNetPort).requestCost
        (absorbAdversary C S Z κ z) (B (κ, z))) :
    Computational.ProtocolCap hcomPartyPort hcom2BackPort (fHCom2Word cap).toProtocol S C Z := by
  obtain ⟨B, hB, hZ⟩ := hcost
  refine ⟨fun e => 2 * B (e.secParam, e.aux) + 8, by realize_ppt, fun e _ oracle sO s0 _ =>
    repliesFitOn_of_cost (fun q s y hq hy => ?_) oracle
      (absorbAdversary C S Z e.secParam e.aux) (hZ e.secParam e.aux) s0 sO⟩
  have hstep := (routeCorrupt_step_bounds ((fHCom2Word cap).toProtocol e.secParam C) C
    WordInterface.empty e.replyBound hcomPartyPort hcom2BackPort (fun _ => 0) (fun L => 2 * L + 8)
    (fun _ => by omega) (Nat.zero_le _) hy (fun i x _ r _ hr => ⟨?_, Nat.zero_le _⟩)
    (fun bq _ r _ hr => ⟨?_, Nat.zero_le _⟩)).1
  · exact (hstep.trans_eq (Nat.zero_add _)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_succ_le hq)) 8)
  · obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    have hx : (encHComInput x).length ≤ (hcomPartyPort.query (i, x)).length := by
      change _ ≤ (encProd (encFinEnum (Fin 2)) encHComInput (i, x)).length
      rw [length_encProd]
      dsimp only
      omega
    exact (length_encHCom2WordState_reply_stepInput_le i x s).trans (by omega)
  · obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    exact (length_encHCom2WordState_reply_stepBackdoor_le bq s).trans_eq (Nat.zero_add _).symm

/-- For an environment with a polynomial-time computable unary `WordInterface.requestCost` bound
(without requiring `Environment.IsPPT`), every strict-PPT `AdversaryRequestCostBounded` simulator
`S` (without requiring `SteadyAdversaryAdmissible`) carries full `Computational.ExecCap` against
`(fHCom2Word cap).toProtocol` for every `cap : ℕ → ℕ` (#10521, #5293). -/
theorem execCap_fHCom2Word_of_cost (cap : ℕ → ℕ) {Q R : Type} {control : WordPort Q R}
    {S : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) Q R}
    (hS : S.IsPPT hCom2IdealNetPort control)
    (hScost : AdversaryRequestCostBounded hCom2IdealNetPort control S)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hcom2BackPort control (fHCom2Word cap).toProtocol S C Z :=
  ⟨Machine.IsPPTFamily.replyCapOn_of_cost hS.liftAdversary C Z hcost,
    protocolCap_fHCom2Word cap C Z
      (hasPolyRequestCost_absorbAdversary hcomPartyPort hCom2IdealNetPort control
        hScost C Z hcost)⟩

/-- Steadiness-free ideal-side execution cap for composed simulators (#10521, #5293): for every
strict-PPT `AdversaryRequestCostBounded` simulator `S` and adversary `A` (without requiring
`SteadyAdversaryAdmissible` or strict PPT of `compSim S A`), and every environment `Z` with a
polynomial-time computable unary `WordInterface.requestCost` bound (without requiring
`Environment.IsPPT`), `compSim S A` carries full `Computational.ExecCap` against
`(fHCom2Word cap).toProtocol` for every `cap : ℕ → ℕ`. -/
theorem execCap_fHCom2Word_compSim_of_cost (cap : ℕ → ℕ)
    {NetQ NetR Q R : Type} {net : WordPort NetQ NetR} {control : WordPort Q R}
    {S : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) NetQ NetR}
    {A : Adversary 2 Q R NetQ NetR}
    (hS : S.IsPPT hCom2IdealNetPort net)
    (hScost : AdversaryRequestCostBounded hCom2IdealNetPort net S)
    (hA : A.IsPPT net control)
    (hAcost : AdversaryRequestCostBounded net control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hcom2BackPort control (fHCom2Word cap).toProtocol
      (compSim S A) C Z :=
  ⟨Computational.adversaryCap_compSim_of_cost hcomPartyPort net hCom2IdealNetPort control
      hS hA hAcost C Z hcost,
    protocolCap_fHCom2Word cap C Z
      (hasPolyRequestCost_absorbAdversary hcomPartyPort hCom2IdealNetPort control
        (hScost.compSim hAcost) C Z hcost)⟩

/-- Every routed reply of `(fHComWord sender cap).toProtocol` encodes in at most `2 * |q| + 10` bits
of its query word `q`, independently of `sender`, `cap`, `κ`, `b`, `C`, and state, read off the
paired-state `WordState2` reply bounds. -/
private theorem fHComWord_routed_reply_le (sender : Fin 2) (cap : ℕ → ℕ)
    (κ b : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComInput) ⊕ RoutedNetQ 2 HComInput HComBackdoor) (s : HComWordState)
    (y : execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput)) q × HComWordState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C ((fHComWord sender cap).toProtocol κ C)).handle q).run s))) :
    ((WordInterface.exec hcomPartyPort (hcomPartyPort.sum hcomBackPort)).reply q y.1).length ≤
      2 * ((WordInterface.exec hcomPartyPort (hcomPartyPort.sum hcomBackPort)).request q).length +
        10 := by
  refine (routeCorrupt_step_bounds ((fHComWord sender cap).toProtocol κ C) C WordInterface.empty b
    hcomPartyPort hcomBackPort (fun _ => 0) (fun L => 2 * L + 10) (fun _ => by omega)
    (Nat.zero_le _) hy (fun i x _ r _ hr => ⟨?_, Nat.zero_le _⟩)
    (fun bq _ r _ hr => ⟨?_, Nat.zero_le _⟩)).1.trans_eq (Nat.zero_add _)
  · obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    have h := length_encHCom2WordState_reply_stepInput_le i x ⟨s, s⟩
    have hx : (encHComInput x).length ≤ (hcomPartyPort.query (i, x)).length := by
      change _ ≤ (encProd (encFinEnum (Fin 2)) encHComInput (i, x)).length
      rw [length_encProd]
      dsimp only
      omega
    change (encSilentOption encHComOutput (s.stepInput sender i x).1).length ≤ _
    by_cases hi : i = sender <;> cases x <;>
      simp only [HCom2WordState.stepInput, HCom2WordState.bank, ite_self, HComWordState.stepInput,
        HComWordState.stepSender, HComWordState.stepReceiver, hi, ↓reduceIte] at h ⊢ <;>
      first | omega | (split_ifs <;> simp) | simp
  · obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    have h := length_encHCom2WordState_reply_stepBackdoor_le ⟨0, bq⟩ ⟨s, s⟩
    have h0 : (encFinEnum (Fin 2) 0).length = 0 := rfl
    have hq : (encHCom2Backdoor ⟨0, bq⟩).length ≤ (hcomBackPort.query bq).length + 1 := by
      change _ ≤ (encHComBackdoor bq).length + 1
      enc_len [encHCom2Backdoor_apply, encHCom2BackdoorFields]
    change (encSilentOption encHComOutput (s.stepBackdoor bq).1).length ≤ _
    exact h.trans (by omega)

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (without requiring
`SteadyAdversaryAdmissible`) and an environment `Z` with a polynomial-time computable unary
`WordInterface.requestCost` bound (without requiring `Environment.IsPPT`), the untruncated real
execution of `hCom2WordProtocol cap` carries full `Computational.ExecCap` for every static
corruption set and every `cap : ℕ → ℕ` (no computability or growth hypothesis on `cap`; every
routed reply encodes in at most `2 * |q| + 10` bits, #10521, #5293). -/
theorem execCap_hCom2WordProtocol_of_cost (cap : ℕ → ℕ) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R}
    (hA : A.IsPPT hCom2RealNetPort control)
    (hAcost : AdversaryRequestCostBounded hCom2RealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hCom2CompNetPort control
      (hCom2WordProtocol cap) A C Z := by
  refine ⟨(hA.liftAdversary (party := hcomPartyPort)).replyCapOn_of_cost C Z hcost, ?_⟩
  obtain ⟨B, hB, hZ⟩ := hasPolyRequestCost_absorbAdversary hcomPartyPort hCom2RealNetPort control
    hAcost C Z hcost
  refine ⟨fun e => 2 * B (e.secParam, e.aux) + 10, by realize_ppt, fun e _ oracle sO s0 _ =>
    repliesFitOn_of_cost (fun q s y hq hy => ?_) oracle
      (absorbAdversary C A Z e.secParam e.aux) (hZ e.secParam e.aux) s0 sO⟩
  rcases s with ⟨⟨⟩, sf⟩
  let sr := sessionRouter C fun j => (fHComWord j cap).toProtocol e.secParam C
  let W := multiHybridWrap (NQ := RoutedNetQ 2 HComInput HComBackdoor)
    (NR := RoutedNetR HComOutput (Option HComOutput)) (hCom2Hybrid e.secParam C)
  let iSub := WordInterface.exec hcomPartyPort (hcomPartyPort.sum hcomBackPort)
  let hSpec := hetSessionSpec (m := 2) 2 (fun _ => HComInput) (fun _ => HComOutput)
    (fun _ => RoutedNetQ 2 HComInput HComBackdoor)
    (fun _ => RoutedNetR HComOutput (Option HComOutput))
  have hfwd {α : Type} (j : Fin 2)
      (sq : (Fin 2 × HComInput) ⊕ RoutedNetQ 2 HComInput HComBackdoor)
      (f : hSpec ⟨j, sq⟩ → α) {prog : ProbOracleComp hSpec (α × Unit)}
      (hprog : prog = (fun a => (f a, ())) <$> ProbOracleComp.query (spec := hSpec) ⟨j, sq⟩)
      {r : α} {s' : Unit × sr.State}
      (hr : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty e.replyBound
        (Equiv.prodAssoc _ _ _ <$> sr.runFrom prog sf))) :
      ∃ r₀, f r₀ = r ∧ (iSub.reply sq r₀).length ≤ 2 * (iSub.request sq).length + 10 := by
    rw [hprog, Machine.runFrom_map, Machine.runFrom_query] at hr
    dsimp only [sr, sessionRouter, hetSessionRouter, SSP.parFinDep, StateT.run] at hr
    simp only [Functor.map_map, ProbOracleComp.lowerWith_map] at hr
    obtain ⟨⟨r₀, sj'⟩, hsub, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact ⟨r₀, (Prod.mk.inj heq).1,
      fHComWord_routed_reply_le j cap e.secParam e.replyBound C sq (sf j) (r₀, sj') hsub⟩
  have hstep := (routeCorrupt_step_bounds (hCom2WordProtocol cap e.secParam C) C
    WordInterface.empty e.replyBound hcomPartyPort hCom2CompNetPort (fun _ => 0)
    (fun L => 2 * L + 10) (fun _ => by omega) (Nat.zero_le _) hy
    (fun i x _ r s' hr => ⟨?_, Nat.zero_le _⟩)
    (fun nq _ r s' hr => ⟨?_, Nat.zero_le _⟩)).1
  · exact (hstep.trans_eq (Nat.zero_add _)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_succ_le hq)) 10)
  · let j : Fin 2 := if hComInputIsSender x then i else 1 - i
    have hw : (W.handle (.inl (i, x))).run () =
        (fun a => (a, ())) <$> ProbOracleComp.query (spec := hSpec) ⟨j, .inl (i, x)⟩ := by
      cases x <;> rfl
    obtain ⟨r₀, rfl, hrep⟩ := hfwd j (.inl (i, x)) id hw hr
    exact hrep.trans_eq (Nat.zero_add _).symm
  · rcases nq with e0 | ⟨j, rq⟩
    · exact e0.elim
    · obtain ⟨r₀, rfl, hrep⟩ := hfwd j (.inr rq) Sum.inr
        (multiHybridWrap_handle_inr_sub (NR := RoutedNetR HComOutput (Option HComOutput))
          (hCom2Hybrid e.secParam C) j rq ()) hr
      have hlen : ((hcomPartyPort.sum hcomBackPort).query rq).length ≤
          (hCom2CompNetPort.query (.sub j rq)).length := by
        change _ ≤ (encProd (encFinEnum (Fin 2)) (hcomPartyPort.sum hcomBackPort).query
          (j, rq)).length
        rw [length_encProd]
        exact Nat.le_add_left _ _
      exact hrep.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen) 10).trans_eq
        (Nat.zero_add _).symm)

/-- For any pair of uniform strict-PPT session protocols `P : Fin 2 → Protocol ...`, any
`AdversaryRequestCostBounded` strict-PPT adversary `A` (without requiring
`SteadyAdversaryAdmissible`), and any environment `Z` with a polynomial-time computable unary
`WordInterface.requestCost` bound (without requiring `Environment.IsPPT`), the untruncated real
execution of `composeFamily hCom2Hybrid P` carries full `Computational.ExecCap` across every static
corruption set (#10521, #5293). -/
theorem execCap_hCom2Hybrid_composeFamily_of_cost {NQ NR Q R : Type}
    {subNet : WordPort NQ NR} {control : WordPort Q R}
    {P : Fin 2 → Protocol 2 HComInput HComOutput NQ NR}
    (hP : ∀ j, (P j).IsPPT hcomPartyPort subNet)
    {A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ))
      (Empty ⊕ RoutedNetR HComOutput NR) Q R}
    (hA : A.IsPPT (hCom2RealNetPortOf subNet) control)
    (hAcost : AdversaryRequestCostBounded (hCom2RealNetPortOf subNet) control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort (hCom2CompNetPortOf subNet) control
      (composeFamily hCom2Hybrid P) A C Z :=
  ⟨(hA.liftAdversary (party := hcomPartyPort)).replyCapOn_of_cost C Z hcost,
    ((hCom2Hybrid_composeFamily_isPPT hP).corruptRouter
      (WordPort.computable_partyIndex hcomIn)).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary hcomPartyPort (hCom2RealNetPortOf subNet) control
        hAcost C Z hcost)⟩

/-! ### 3. Concrete and asymptotic emulation of `fHCom2Word` by `hCom2WordProtocol` -/

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal directional `fHComWord 0 cap` and `fHComWord 1 cap`;
`AdversaryRequestCostBounded` adversaries without `SteadyAdversaryAdmissible` `#5293`, and
polynomial-time unary environment `WordInterface.requestCost` bound `#10521`; neither
`Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC [Canetti2020]): zero-error
`Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing every
`hCom2ExecCutSource`-eligible adversary `A` with `compSim hCom2Sim A` into
`hCom2ExecCutRuntimeTarget cap control`, with the identity budget map, for every `cap : ℕ → ℕ`. -/
theorem hCom2Word_execCut_concreteWitness (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R}
    (hA : (hCom2ExecCutSource control).Eligible control A) :
    Computational.ConcreteWitness (hCom2ExecCutRuntimeSource control)
      (hCom2ExecCutRuntimeTarget cap control) (hCom2WordProtocol cap)
      (fHCom2Word cap).toProtocol A (compSim hCom2Sim A)
      (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_compSim_hCom2Sim hA.1, trivial⟩
  carry _ _ C Z _ h :=
    ⟨execCap_fHCom2Word_compSim_of_cost cap hCom2Sim_isPPT
      steadyAdversaryAdmissible_hCom2Sim.requestCostBounded hA.1 hA.2 C Z h.1, h.2⟩
  bound κ b C Z draw h :=
    (hCom2_concreteWitness cap control ⟨hA.1, trivial⟩).bound κ b C Z draw ⟨trivial, h.2⟩

/-- Intermediate step toward `#1212` (same model boundary as `hCom2Word_execCut_concreteWitness`:
ideal directional `fHComWord 0 cap` and `fHComWord 1 cap`, static corruption,
`AdversaryRequestCostBounded` adversaries `#5293`, polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): zero-error `Computational.ConcreteEmulates` of
`(fHCom2Word cap).toProtocol` by `hCom2WordProtocol cap` into
`hCom2ExecCutRuntimeTarget cap control` over any control port, with the identity budget map, for
every `cap : ℕ → ℕ`. -/
theorem hCom2Word_execCut_concreteEmulates (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hCom2ExecCutRuntimeSource control)
      (hCom2ExecCutRuntimeTarget cap control) (hCom2WordProtocol cap)
      (fHCom2Word cap).toProtocol (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨compSim hCom2Sim _, hCom2Word_execCut_concreteWitness cap control hA⟩

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal directional `fHComWord 0 cap` and `fHComWord 1 cap`, with polynomial-time
unary environment `WordInterface.requestCost` bound `#10521`; neither
`Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC [Canetti2020]): `hCom2Sim`
simulates `dummyAdversary` against `hCom2WordProtocol cap` and carries full `Computational.ExecCap`
into `hCom2BitOTExecCutTarget cap hCom2RealNetPort`, for every `cap : ℕ → ℕ`. -/
theorem hCom2Word_execCut_dummy_witness (cap : ℕ → ℕ) :
    Computational.Witness hcomPartyPort hCom2RealNetPort
      (hCom2ExecCutSource hCom2RealNetPort) (hCom2BitOTExecCutTarget cap hCom2RealNetPort)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol
      (dummyAdversary 2
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
      hCom2Sim where
  eligible := ⟨hCom2Sim_isPPT, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fHCom2Word_of_cost cap hCom2Sim_isPPT
    steadyAdversaryAdmissible_hCom2Sim.requestCostBounded C Z hZ.2⟩
  close C Z hZ := (hCom2DummyWitness cap).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate step toward `#1212` (same model boundary as `hCom2Word_execCut_concreteWitness`:
ideal directional `fHComWord 0 cap` and `fHComWord 1 cap`, static corruption,
`AdversaryRequestCostBounded` adversaries without `SteadyAdversaryAdmissible` `#5293`, and
polynomial-time unary environment `WordInterface.requestCost` bound `#10521`; neither
`Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC [Canetti2020]):
`compSim hCom2Sim A` simulates every `hCom2ExecCutSource`-eligible adversary `A` and carries full
`Computational.ExecCap` into `hCom2BitOTExecCutTarget cap control`, for every `cap : ℕ → ℕ`. -/
theorem hCom2Word_execCut_witness (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R}
    (hA : (hCom2ExecCutSource control).Eligible control A) :
    Computational.Witness hcomPartyPort control
      (hCom2ExecCutSource control) (hCom2BitOTExecCutTarget cap control)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol A (compSim hCom2Sim A) :=
  (hCom2Word_execCut_concreteWitness cap control hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_zero

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal directional `fHComWord 0 cap` and `fHComWord 1 cap`,
`AdversaryRequestCostBounded` adversaries without `SteadyAdversaryAdmissible` `#5293`, and
polynomial-time unary environment `WordInterface.requestCost` bound `#10521`; neither
`Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC [Canetti2020]): uniform
strict-PPT emulation of `(fHCom2Word cap).toProtocol` by `hCom2WordProtocol cap` into
`hCom2BitOTExecCutTarget cap control`, for every static corruption set, every control port, and
every `cap : ℕ → ℕ`, with no computational hardness assumption. -/
theorem hCom2Word_emulatesOn_execCut (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control
      (hCom2ExecCutSource control) (hCom2BitOTExecCutTarget cap control)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol :=
  (hCom2Word_execCut_concreteEmulates cap control).toEmulatesOn_runtime (.const 0) fun _ _ =>
    negligible_zero

/-! ### 4. Execution-capped two-session and single-direction `hCom2Hybrid` composition -/

/-- `execMachine (fHComWord sender cap).toProtocol S` is uniform strict PPT for every strict-PPT
`AdversaryRequestCostBounded` simulator `S` (without requiring `SteadyAdversaryAdmissible`), by
`Machine.IsPPTFamily.comp_of_linearReply_cost` against `fHComWord_routed_reply_le`. -/
private theorem execMachine_fHComWord_isPPT_of_cost (sender : Fin 2) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {S : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R}
    (hS : S.IsPPT (hcomPartyPort.sum hcomBackPort) control)
    (hScost : AdversaryRequestCostBounded (hcomPartyPort.sum hcomBackPort) control S) :
    Machine.IsPPTFamily (execMachine (fHComWord sender cap).toProtocol S)
      WordInterface.empty (WordInterface.exec hcomPartyPort control) := by
  obtain ⟨bS, hbS, hsS⟩ := hScost
  have hp : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        (hcomPartyPort.query (hcomPartyPort.queryDecoder.decode x.2)).length + 1)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := hcomPartyPort.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt
  refine (hS.liftAdversary (party := hcomPartyPort)).comp_of_linearReply_cost
    ((fHComWord_isPPT sender hcap).toProtocol.corruptRouter (WordPort.computable_partyIndex hcomIn))
    2 10 (fun p q s y hy => fHComWord_routed_reply_le sender cap p.secParam p.replyBound
      p.corrupted q s y hy)
    (fun p w => bS p w + ((hcomPartyPort.query (hcomPartyPort.queryDecoder.decode w)).length + 1))
    (hbS.add hp.polyBounded) fun p req s => ?_
  rcases req with ⟨ch, w⟩
  dsimp only
  rcases ch with ⟨⟩ | ⟨⟩
  · have hq : OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort (hcomPartyPort.sum hcomBackPort)).requestCost
        ((fun a => (a, s)) <$> ProbOracleComp.query
          (spec := protocolSpec 2 HComInput HComOutput
            (RoutedNetQ 2 HComInput HComBackdoor) (RoutedNetR HComOutput (Option HComOutput)))
          (.inl (hcomPartyPort.queryDecoder.decode w)))
        (bS p w + ((hcomPartyPort.query (hcomPartyPort.queryDecoder.decode w)).length + 1)) :=
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query
          (cost := (WordInterface.exec hcomPartyPort (hcomPartyPort.sum hcomBackPort)).requestCost)
          (.inr (.inl (hcomPartyPort.queryDecoder.decode w))))).mono (Nat.le_add_left _ _)
    exact (liftAdversary_handle_inl (Out := HComOutput) (S p.secParam p.corrupted)
      (hcomPartyPort.queryDecoder.decode w) s).symm ▸ hq
  · exact (isCostBounded_liftRightProgram (WordInterface.net hcomPartyPort)
      (WordInterface.net (hcomPartyPort.sum hcomBackPort)) (hsS p w s)).mono (Nat.le_add_right _ _)

/-- Intermediate step toward `#1212` (dummy adversary only, `hCom2CostBoundedSource` testers
`#10521`, unconstrained per-session input testers, `AdversaryRequestCostBounded` session simulators
without `SteadyAdversaryAdmissible` `#5293`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): dummy-adversary realizations `P j` of
`fHComWord j cap` with simulators `S j` compose through `hCom2Hybrid` into the
`Computational.Profile.execCut` target for `hCom2WordProtocol cap`, with simulator
`multiHybridSim S`. Unlike `hCom2Hybrid_compose_dummyWitness`, the target is execution-capped and
`S 0` need only be `AdversaryRequestCostBounded` rather than `SteadyAdversaryAdmissible`. -/
theorem hCom2Hybrid_compose_execCut_dummyWitness {NQ NR : Type} (subNet : WordPort NQ NR)
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {srcAdv₀ srcAdv₁ : ExecAdversary 2 HComInput HComOutput NQ NR
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR) → Prop}
    (P : Fin 2 → Protocol 2 HComInput HComOutput NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hP1 : (P 1).IsPPT hcomPartyPort subNet)
    (hScost : ∀ j, AdversaryRequestCostBounded (hcomPartyPort.sum hcomBackPort)
      (hcomPartyPort.sum subNet) (S j))
    (h0 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      ⟨hcomPartyPort.sum subNet, srcAdv₀, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (P 0) (fHComWord 0 cap).toProtocol (dummyAdversary 2 _ _) (S 0))
    (h1 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      ⟨hcomPartyPort.sum subNet, srcAdv₁, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (P 1) (fHComWord 1 cap).toProtocol (dummyAdversary 2 _ _) (S 1)) :
    Computational.Witness hcomPartyPort (hCom2RealNetPortOf subNet)
      (hCom2CostBoundedSource subNet)
      (Computational.Profile.execCut hcomPartyPort hCom2CompNetPort
        (hCom2RealNetPortOf subNet) (hCom2WordProtocol cap))
      (composeFamily hCom2Hybrid P) (hCom2WordProtocol cap)
      (dummyAdversary 2 _ _) (multiHybridSim S) := by
  have hSppt := hCom2_multiHybridSim_isPPT subNet S
    (Fin.forall_fin_two.mpr ⟨h0.eligible.1, h1.eligible.1⟩)
  have hSpairCost := adversaryRequestCostBounded_hCom2_multiHybridSim subNet S hScost
  refine ⟨⟨hSppt, trivial⟩,
    fun C Z hZ => ⟨hZ.1, execCap_hCom2WordProtocol_of_cost cap hSppt hSpairCost C Z hZ.2.2⟩,
    fun C Z hZ => ?_⟩
  let iSub := WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)
  let real (j : Fin 2) (κ : ℕ) := corruptRouter C (P j κ C)
  let ideal (j : Fin 2) (κ : ℕ) := execMachine (fHComWord j cap).toProtocol (S j) κ C
  have hIdeal0 := execMachine_fHComWord_isPPT_of_cost 0 hcap h0.eligible.1 (hScost 0)
  have hReal1 := hP1.corruptRouter (WordPort.computable_partyIndex hcomIn)
  have hAbs := absorbMultiHybrid_hCom2Hybrid_isPPT subNet C Z hZ.1
  obtain ⟨B, hB_pt, hB⟩ := hZ.2.2
  have hhop (j₀ : Fin 2) : Environment.IsPPT
      (fun κ z => SSP.hybridDistinguisherDep (real · κ) (ideal · κ)
        (absorbMultiHybrid C hCom2Hybrid Z κ z) j₀)
      hcomPartyPort (hcomPartyPort.sum subNet) := by
    have hF : ∀ i : {j : Fin 2 // j ≠ j₀},
        SSP.Package.IsPPT (fun κ => Game.hybridFamily (real · κ) (ideal · κ) j₀.val i.val)
          WordInterface.empty iSub := by
      rintro ⟨i, hi⟩
      fin_cases j₀ <;> fin_cases i
      exacts [absurd rfl hi, hReal1.toPackage C, hIdeal0.toPackage C, absurd rfl hi]
    have hRed := SSP.isPPT_hybridReductionDep j₀ (iE := fun _ : Fin 2 => iSub) hF
    obtain ⟨rc, hrc, hreach⟩ := hRed.replyCapOn_of_cost (∅ : Finset (Fin 0))
      (absorbMultiHybrid C hCom2Hybrid Z)
      ⟨B, hB_pt, fun κ z =>
        absorbMultiHybrid_hCom2Hybrid_isCostBounded subNet C Z κ z (B (κ, z)) (hB κ z)⟩
    exact Machine.isOraclePPTOn_lowerWith_link_of_reachable hAbs hRed (∅ : Finset (Fin 0))
      rc hrc hreach
  have hstep : ∀ j, Computational.Close
      (exec (P j) (dummyAdversary 2 _ _) C (fun κ z => SSP.hybridDistinguisherDep (real · κ)
        (ideal · κ) (absorbMultiHybrid C hCom2Hybrid Z κ z) j))
      (exec (fHComWord j cap).toProtocol (S j) C (fun κ z => SSP.hybridDistinguisherDep (real · κ)
        (ideal · κ) (absorbMultiHybrid C hCom2Hybrid Z κ z) j)) :=
    Fin.forall_fin_two.mpr ⟨h0.close C _ ⟨hhop 0, trivial⟩, h1.close C _ ⟨hhop 1, trivial⟩⟩
  have hpar := Computational.Close.parFinDep (real := real) (ideal := ideal)
    (A := absorbMultiHybrid C hCom2Hybrid Z) fun j =>
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_dummyAdversary]).trans (hstep j)
  exact (Computational.Close.of_eval_eq fun κ z =>
    congrArg _ (exec_composeFamily_dummy hCom2Hybrid P C Z κ z)).trans
    (hpar.trans (Computational.Close.of_eval_eq fun κ z =>
      (eval_exec_composeFamily_multiHybridSim _ _ S C Z κ z).symm))

/-- Intermediate step toward `#1212` (same model boundary as
`hCom2Hybrid_compose_execCut_dummyWitness`: dummy adversary only, `hCom2CostBoundedSource` testers
`#10521`, unconstrained per-session input testers, `AdversaryRequestCostBounded` session simulators
without `SteadyAdversaryAdmissible` `#5293`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): `composeFamily hCom2Hybrid P` emulates
`(fHCom2Word cap).toProtocol` into `hCom2BitOTExecCutTarget cap (hCom2RealNetPortOf subNet)` with
simulator `compSim hCom2Sim (multiHybridSim S)`. -/
theorem hCom2Hybrid_compose_fHCom2Word_execCut_dummyWitness {NQ NR : Type}
    (subNet : WordPort NQ NR) {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {srcAdv₀ srcAdv₁ : ExecAdversary 2 HComInput HComOutput NQ NR
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR) → Prop}
    (P : Fin 2 → Protocol 2 HComInput HComOutput NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hP1 : (P 1).IsPPT hcomPartyPort subNet)
    (hScost : ∀ j, AdversaryRequestCostBounded (hcomPartyPort.sum hcomBackPort)
      (hcomPartyPort.sum subNet) (S j))
    (h0 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      ⟨hcomPartyPort.sum subNet, srcAdv₀, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (P 0) (fHComWord 0 cap).toProtocol (dummyAdversary 2 _ _) (S 0))
    (h1 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      ⟨hcomPartyPort.sum subNet, srcAdv₁, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (P 1) (fHComWord 1 cap).toProtocol (dummyAdversary 2 _ _) (S 1)) :
    Computational.Witness hcomPartyPort (hCom2RealNetPortOf subNet)
      (hCom2CostBoundedSource subNet)
      (hCom2BitOTExecCutTarget cap (hCom2RealNetPortOf subNet))
      (composeFamily hCom2Hybrid P) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _) (compSim hCom2Sim (multiHybridSim S)) := by
  have w := hCom2Hybrid_compose_execCut_dummyWitness subNet hcap P S hP1 hScost h0 h1
  have hSpairCost := adversaryRequestCostBounded_hCom2_multiHybridSim subNet S hScost
  exact ⟨⟨isPPT_compSim_hCom2Sim w.eligible.1, trivial⟩,
    fun C Z hZ => ⟨hZ.1, execCap_fHCom2Word_compSim_of_cost cap hCom2Sim_isPPT
      steadyAdversaryAdmissible_hCom2Sim.requestCostBounded w.eligible.1 hSpairCost C Z hZ.2.2⟩,
    fun C Z hZ => (w.close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z =>
      eval_exec_hCom2Word_compSim_eq cap (multiHybridSim S) C Z κ z)⟩

/-- Intermediate step toward `#1212` (same model boundary as
`hCom2Hybrid_compose_execCut_dummyWitness`: dummy adversary only, `hCom2CostBoundedSource` testers
`#10521`, unconstrained per-session input tester, `AdversaryRequestCostBounded` simulator `S₀`
without `SteadyAdversaryAdmissible` `#5293`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): one strict-PPT dummy-adversary realization
`π₀` of `fHComWord 0 cap` and its party swap `π₀.embedPair 1 0 _` emulate
`(fHCom2Word cap).toProtocol` into `hCom2BitOTExecCutTarget cap (hCom2RealNetPortOf subNet)`. -/
theorem hCom2Hybrid_of_hCom0_execCut_dummyWitness {NQ NR : Type} (subNet : WordPort NQ NR)
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {srcAdv₀ : ExecAdversary 2 HComInput HComOutput NQ NR
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR) → Prop}
    (π₀ : Protocol 2 HComInput HComOutput NQ NR)
    (S₀ : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hπ₀ : π₀.IsPPT hcomPartyPort subNet)
    (hS₀cost : AdversaryRequestCostBounded (hcomPartyPort.sum hcomBackPort)
      (hcomPartyPort.sum subNet) S₀)
    (h0 : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      ⟨hcomPartyPort.sum subNet, srcAdv₀, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      π₀ (fHComWord 0 cap).toProtocol (dummyAdversary 2 _ _) S₀) :
    Computational.Witness hcomPartyPort (hCom2RealNetPortOf subNet)
      (hCom2CostBoundedSource subNet)
      (hCom2BitOTExecCutTarget cap (hCom2RealNetPortOf subNet))
      (composeFamily hCom2Hybrid ![π₀, π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)])
      (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _)
      (compSim hCom2Sim
        (multiHybridSim ![S₀, embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) S₀])) :=
  let ⟨cert⟩ := hπ₀
  hCom2Hybrid_compose_fHCom2Word_execCut_dummyWitness subNet hcap _ _
    ⟨cert.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)⟩
    (Fin.forall_fin_two.mpr
      ⟨hS₀cost, hS₀cost.embedDummySim hcomIn (1 : Fin 2) (0 : Fin 2) (by decide)⟩)
    h0 (hCom0_embedPair_dummyWitness subNet cap π₀ S₀ h0)

/-! ### 5. Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT `AdversaryRequestCostBounded` simulator `S` and adversary `A` (without
requiring `SteadyAdversaryAdmissible` or strict PPT of `compSim S A`) and every strict-PPT
environment `Z` with a polynomial-time computable unary `WordInterface.requestCost` bound, one
uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated ideal
execution of `(fHCom2Word cap).toProtocol` with `compSim S A` across every static corruption set
(#1212, #10521, #5293; not ITM UC [Canetti2020]). Absorbs `A` into `Z` along `exec_eq_exec_dummy`
and `absorbAdversary_compSim` (so `net` need not be routed), and requires only binary-output
`ComputableInPolyTime cap encUnary encNat` (no `PolynomiallyBounded cap`). -/
theorem isPPT_ideal_exec_fHCom2Word_compSim_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {NetQ NetR Q R : Type} {net : WordPort NetQ NetR} {control : WordPort Q R}
    {S : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) NetQ NetR}
    {A : Adversary 2 Q R NetQ NetR}
    (hS : S.IsPPT hCom2IdealNetPort net)
    (hScost : AdversaryRequestCostBounded hCom2IdealNetPort net S)
    (hA : A.IsPPT net control)
    (hAcost : AdversaryRequestCostBounded net control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : Z.IsPPT hcomPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool fun κ z =>
      exec (fHCom2Word cap).toProtocol (compSim S A) C Z κ z := by
  have hcaps := execCap_fHCom2Word_of_cost cap hS hScost C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary hcomPartyPort net control hAcost C Z hcost)
  have heq (κ z) : exec (fHCom2Word cap).toProtocol (compSim S A) C Z κ z =
      exec (fHCom2Word cap).toProtocol S C (absorbAdversary C A Z) κ z := by
    rw [exec_eq_exec_dummy, absorbAdversary_compSim, ← exec_eq_exec_dummy]
  simp only [heq]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomIn)
    (fHCom2Word_isPPT hcap).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := hcomPartyPort)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2

/-- For every pair of uniform strict-PPT session protocols `P : Fin 2 → Protocol ...` (including
`hCom2WordProtocol cap` via `fHComWord_isPPT`), every strict-PPT `AdversaryRequestCostBounded`
adversary `A` (without requiring `SteadyAdversaryAdmissible`), and every strict-PPT environment `Z`
with a polynomial-time computable unary `WordInterface.requestCost` bound, one uniform closed
strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated real execution of
`composeFamily hCom2Hybrid P` with `A` across every static corruption set (#1212, #10521, #5293;
not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_hCom2Hybrid_composeFamily_of_cost {NQ NR Q R : Type}
    {subNet : WordPort NQ NR} {control : WordPort Q R}
    {P : Fin 2 → Protocol 2 HComInput HComOutput NQ NR}
    (hP : ∀ j, (P j).IsPPT hcomPartyPort subNet)
    {A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ))
      (Empty ⊕ RoutedNetR HComOutput NR) Q R}
    (hA : A.IsPPT (hCom2RealNetPortOf subNet) control)
    (hAcost : AdversaryRequestCostBounded (hCom2RealNetPortOf subNet) control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : Z.IsPPT hcomPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool fun κ z => exec (composeFamily hCom2Hybrid P) A C Z κ z :=
  have hcaps := execCap_hCom2Hybrid_composeFamily_of_cost hP hA hAcost C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomIn)
    (hCom2Hybrid_composeFamily_isPPT hP) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
