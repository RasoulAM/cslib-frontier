/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveProtocolPPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Execution-capped computational adaptive UC composition

Original library infrastructure (no cited theorem) toward #6043, #8377, and #10521, mirroring
`CslibFrontier.Crypto.Protocols.UC.Computational` (`Computational.Profile.execCut`) for this
library's fixed-party, single-session, pull-based, snapshot adaptive-corruption UC model.

## Model and scope

* **Snapshot corruption model:** participants execute via `adaptiveExec` and `adaptiveRouter`
  (`UC.Adaptive`), with caller-supplied `view` snapshots and `PartyMemory` (`.erasing` vs
  `.nonErasing`). No equivalence is claimed to Canetti's ITM UC model, Theorem 3, Claim 11, or
  Section 7.1.1's write-once non-erasing storage and coin exposure ([Canetti2020]), nor to the
  call-budget predicates (`PolyBounded`) of `UC.Adaptive`.
* **Uniformity and initial corruption schedules:** `Computational.Close` quantifies over uniform
  strict-PPT auxiliary-input samplers, not non-uniform advice. Because `adaptiveRouter` initializes
  with `A.initial κ` and exposes it through `AdaptivePartyQ.status`, `AdaptiveProfile.execCut`
  requires `ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n)))` on eligible
  adversaries and simulators (discharged for constant sets by `ComputableInPolyTime.const`).
* **Tracked restrictions:** `adaptiveEmulatesOn_steady_execCut_iff_dummy` and
  `adaptiveCompose_steady_execCut_of_erasing` restrict outer adversaries to
  `AdaptiveAdversary.IsSteady` (reusing `SteadyAdversaryAdmissible` at `n = 0`) so
  `compAdaptiveSim` is strict PPT against arbitrary stateful simulators; removing steadiness for
  general stateful-callee `Machine.comp` remains tracked in #5293 (and
  `adaptiveEmulatesOn_execCut_of_dummy_subsingleton` removes it for subsingleton-state, reachably
  reply-bounded dummy simulators). Composition uses `AdaptiveAdversary.CorruptSync` for exact
  regrouping via `eval_adaptiveExec_compose_sim_of_corruptSync` (automatic for
  `adaptiveDummyAdversary` and, in `.static` mode, equivalent to `S_D.initial = C₀`); removing
  all-states `CorruptSync` in `.adaptive` mode is left to future work (related historical context:
  #6043, #8377). Closed `IsPPT`
  laws for `compAdaptiveSim` and `composeAdaptive` avoid `Machine.comp` certificates by regrouping
  into absorbed environments.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsSteady`: steadiness of an `AdaptiveAdversary`,
  reusing `SteadyAdversaryAdmissible` at `n = 0`.
* `Cslib.Crypto.Protocols.UC.Computational.AdaptiveAdversaryCap`,
  `Cslib.Crypto.Protocols.UC.Computational.AdaptiveProtocolCap`,
  `Cslib.Crypto.Protocols.UC.Computational.AdaptiveExecCap`,
  `Cslib.Crypto.Protocols.UC.Computational.AdaptiveParentCap`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveInnerTester`: reachable reply caps and absorbed
  subroutine tester.
* `Cslib.Crypto.Protocols.UC.Computational.AdaptiveProfile`,
  `Cslib.Crypto.Protocols.UC.Computational.AdaptiveProfile.execCut`,
  `Cslib.Crypto.Protocols.UC.Computational.AdaptiveProfile.steadyExecCut`,
  `Cslib.Crypto.Protocols.UC.Computational.AdaptiveWitness`,
  `Cslib.Crypto.Protocols.UC.Computational.AdaptiveEmulatesOn`,
  `Cslib.Crypto.Protocols.UC.Computational.AdaptiveBoundedEmulation`: adaptive computational
  profiles and emulation relations.

## Main results

* `Cslib.Crypto.Protocols.UC.absorbAdaptiveAdversary_compAdaptiveSim`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveAdversaryCap_dummy`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveAdversaryCap_compAdaptiveSim`,
  `Cslib.Crypto.Protocols.UC.Computational.AdaptiveExecCap.of_erasing_reachable`: absorption and
  reachable-only reply-cap composition.
* `Cslib.Crypto.Protocols.UC.Computational.isPPT_adaptiveExec_of_reachable`,
  `Cslib.Crypto.Protocols.UC.Computational.isPPT_adaptiveExec_compAdaptiveSim_of_reachable`,
  `Cslib.Crypto.Protocols.UC.Computational.AdaptiveWitness.isPPT_ideal_exec`,
  `Cslib.Crypto.Protocols.UC.Computational.AdaptiveBoundedEmulation.exists_efficient_exec`,
  `Cslib.Crypto.Protocols.UC.Computational.isPPT_adaptiveExec_composeAdaptive_of_cuts`,
  `Cslib.Crypto.Protocols.UC.Computational.isPPT_adaptiveExec_composeAdaptive_sim_of_cuts`: closed
  untruncated `IsPPT` execution laws.
* `Cslib.Crypto.Protocols.UC.Computational.AdaptiveWitness.of_dummy`,
  `Cslib.Crypto.Protocols.UC.Computational.AdaptiveWitness.of_dummy_execCut`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveEmulatesOn_steady_execCut_iff_dummy`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveEmulatesOn_execCut_of_dummy_subsingleton`:
  dummy-adversary lifting and equivalence under `AdaptiveProfile.execCut`.
* `Cslib.Crypto.Protocols.UC.Computational.adaptiveInnerTester_ppt_of_cuts`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveOneChildWitness_of_corruptSync`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveProtocolCap_composeAdaptive`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveComposeDummy_execCut_of_cuts`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveComposeDummy_execCut_of_erasing`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveCompose_steady_execCut_of_erasing`:
  execution-capped single-session `composeAdaptive` composition.

Sharp `#10521` echo-doubling, `PartyMemory.nonErasing` snapshot-history doubling, and
reachable-vs-total reply-cap separations (together with inline boundary and non-vacuity witnesses)
live in the companion module `CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut.Separations`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 2.3 (Theorem 3), 4.3 (Claim 11), and 7.1.1: model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Steadiness, absorption, and reachable reply-cap composition -/

/-- Steadiness of an `AdaptiveAdversary`, reusing `SteadyAdversaryAdmissible` at `n = 0` so that
`compAdaptiveSim` preserves strict PPT against arbitrary strict-PPT simulators. -/
abbrev AdaptiveAdversary.IsSteady {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (net : WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View))
    (control : WordPort AdvQ AdvR) : Prop :=
  SteadyAdversaryAdmissible (n := 0) net control (fun κ _ => A.machine κ)

/-- Absorbing `compAdaptiveSim S_D A` absorbs `A` first and then `S_D`. -/
theorem absorbAdaptiveAdversary_compAdaptiveSim
    {n : ℕ} {In Out NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ AdvQ AdvR : Type}
    (S_D : AdaptiveAdversary n In Out NQ₂ NR₂ View₂
      (AdaptiveNetQ n In NQ₁) (AdaptiveNetR Out NR₁ View₁))
    (A : AdaptiveAdversary n In Out NQ₁ NR₁ View₁ AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) :
    absorbAdaptiveAdversary (compAdaptiveSim S_D A) Z =
      absorbAdaptiveAdversary S_D (absorbAdaptiveAdversary A Z) := by
  funext κ z
  simp only [absorbAdaptiveAdversary, compAdaptiveSim, Machine.liftRight_comp, Machine.link_comp]

/-! ### 2. Adaptive reply caps, profiles, and emulation -/

namespace Computational

section Caps

variable {n : ℕ} {I O NQ NR View Q R : Type}

/-- Reachable replies on the adversary–environment link when absorbing an `AdaptiveAdversary`. -/
abbrev AdaptiveAdversaryCap (party : WordPort (Fin n × I) (Option O))
    (net : WordPort (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR View)) (control : WordPort Q R)
    (A : AdaptiveAdversary n I O NQ NR View Q R) (Z : AdaptiveEnvironment n I O Q R) : Prop :=
  ReplyCapOn (n := 0) (fun κ _ => liftAdaptiveAdversary (A.machine κ))
    (WordInterface.adaptiveExec party net) (WordInterface.adaptiveExec party control) ∅ Z

/-- Reachable replies of `adaptiveRouter mode P κ (A.initial κ)` against the absorbed environment
`absorbAdaptiveAdversary A Z`. -/
abbrev AdaptiveProtocolCap (mode : CorruptionMode) (party : WordPort (Fin n × I) (Option O))
    (net : WordPort NQ NR) {encView : View ↪ List Bool} (dView : Decoder encView)
    (P : AdaptiveProtocol n I O NQ NR View) (A : AdaptiveAdversary n I O NQ NR View Q R)
    (Z : AdaptiveEnvironment n I O Q R) : Prop :=
  ReplyCapOn (n := 0) (fun κ _ => adaptiveRouter mode P κ (A.initial κ)) WordInterface.empty
    (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) ∅
    (absorbAdaptiveAdversary A Z)

/-- Combined reachable reply caps on both interaction links of `adaptiveExec mode P A Z`. -/
abbrev AdaptiveExecCap (mode : CorruptionMode) (party : WordPort (Fin n × I) (Option O))
    (net : WordPort NQ NR) {encView : View ↪ List Bool} (dView : Decoder encView)
    (control : WordPort Q R) (P : AdaptiveProtocol n I O NQ NR View)
    (A : AdaptiveAdversary n I O NQ NR View Q R) (Z : AdaptiveEnvironment n I O Q R) : Prop :=
  AdaptiveAdversaryCap party (WordPort.adaptiveNet party net dView) control A Z ∧
    AdaptiveProtocolCap mode party net dView P A Z

/-- Reachable replies of `absorbAdaptiveMachine mode (C₀ κ) ρ κ` against outer environment `Z`. -/
abbrev AdaptiveParentCap {SubIn SubOut Viewρ SubNQ SubNR View₁ : Type}
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n I O NQ NR SubIn SubOut Viewρ)
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort SubNQ SubNR)
    {encViewρ : Viewρ ↪ List Bool} (dViewρ : Decoder encViewρ)
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (Z : AdaptiveEnvironment n I O (AdaptiveNetQ n I (NQ ⊕ RoutedNetQ n SubIn SubNQ))
      (AdaptiveNetR O (NR ⊕ RoutedNetR SubOut SubNR) (AdaptiveHybridView Viewρ View₁))) : Prop :=
  ReplyCapOn (n := 0) (fun κ _ => absorbAdaptiveMachine mode (C₀ κ) ρ κ)
    (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty subNet dView₁))
    (WordInterface.adaptiveExec party
      (adaptiveOuterNetPort party net subParty subNet dViewρ dView₁)) ∅ Z

/-- The subroutine-facing tester running `Z`, `A`, and `absorbAdaptiveMachine` for `ρ` at
`A.initial`. -/
abbrev adaptiveInnerTester {SubIn SubOut Viewρ SubNQ SubNR View₁ : Type}
    (mode : CorruptionMode) (ρ : AdaptiveHybridProtocol n I O NQ NR SubIn SubOut Viewρ)
    (A : AdaptiveAdversary n I O (NQ ⊕ RoutedNetQ n SubIn SubNQ)
      (NR ⊕ RoutedNetR SubOut SubNR) (AdaptiveHybridView Viewρ View₁) Q R)
    (Z : AdaptiveEnvironment n I O Q R) :
    AdaptiveEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn SubNQ)
      (AdaptiveNetR SubOut SubNR View₁) :=
  absorbAdaptiveHybrid mode A.initial ρ (absorbAdaptiveAdversary A Z)

/-- `adaptiveDummyAdversary` satisfies `AdaptiveAdversaryCap` unconditionally over any ports,
initial corruption schedule, and environment. -/
theorem adaptiveAdversaryCap_dummy (party : WordPort (Fin n × I) (Option O))
    (net : WordPort (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR View)) (C₀ : ℕ → Finset (Fin n))
    (Z : AdaptiveEnvironment n I O (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR View)) :
    AdaptiveAdversaryCap party net net (adaptiveDummyAdversary C₀ NQ NR) Z := by
  refine ReplyCapOn.of_global Z ∅ ?_
  simpa only [adaptiveDummyAdversary, liftAdaptiveAdversary, Machine.liftRight_id] using
    Machine.isReplyBounded_id (n := 0) (WordInterface.adaptiveExec party net)

/-- Reachable-only composition of `AdaptiveAdversaryCap` through `compAdaptiveSim`, requiring no
`Machine.IsReplyBounded` on either `S_D` or `A`. -/
theorem adaptiveAdversaryCap_compAdaptiveSim {NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ : Type}
    {party : WordPort (Fin n × I) (Option O)}
    {net₁ : WordPort (AdaptiveNetQ n I NQ₁) (AdaptiveNetR O NR₁ View₁)}
    {net₂ : WordPort (AdaptiveNetQ n I NQ₂) (AdaptiveNetR O NR₂ View₂)} {control : WordPort Q R}
    {S_D : AdaptiveAdversary n I O NQ₂ NR₂ View₂
      (AdaptiveNetQ n I NQ₁) (AdaptiveNetR O NR₁ View₁)}
    {A : AdaptiveAdversary n I O NQ₁ NR₁ View₁ Q R} {Z : AdaptiveEnvironment n I O Q R}
    (hA : AdaptiveAdversaryCap party net₁ control A Z)
    (hS : AdaptiveAdversaryCap party net₂ net₁ S_D (absorbAdaptiveAdversary A Z)) :
    AdaptiveAdversaryCap party net₂ control (compAdaptiveSim S_D A) Z := by
  simpa only [AdaptiveAdversaryCap, compAdaptiveSim, liftAdaptiveAdversary,
    Machine.liftRight_comp] using ReplyCapOn.comp hA hS

/-- Assemble `AdaptiveExecCap` from reachable reply bounds on an `.erasing` adaptive protocol and
an adaptive adversary. -/
theorem AdaptiveExecCap.of_erasing_reachable (mode : CorruptionMode)
    {party : WordPort (Fin n × I) (Option O)} {net : WordPort NQ NR}
    {encView : View ↪ List Bool} (dView : Decoder encView) {control : WordPort Q R}
    {P : AdaptiveProtocol n I O NQ NR View} {A : AdaptiveAdversary n I O NQ NR View Q R}
    (hP : P.IsReachableReplyBounded party net encView) (herasing : P.memory = .erasing)
    (hA : A.IsReachableReplyBounded (WordPort.adaptiveNet party net dView) control)
    (Z : AdaptiveEnvironment n I O Q R) :
    AdaptiveExecCap mode party net dView control P A Z :=
  ⟨(hA.liftRight (WordInterface.adaptiveParty party)).replyCapOn Z ∅,
    hP.replyCapOn_router dView herasing mode A.initial _⟩

end Caps

/-- Library construction (no cited definition): encoding of the routed adaptive network port and
additional admission conditions on adaptive adversaries and environments, mirroring `Profile`. -/
structure AdaptiveProfile (n : ℕ) (I O NQ NR View Q R : Type) where
  /-- Encoding used to certify adaptive adversaries at this endpoint. -/
  network : WordPort (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR View)
  /-- Additional admission condition on the adaptive adversary (including `A.initial`). -/
  adversary : AdaptiveAdversary n I O NQ NR View Q R → Prop
  /-- Additional admission condition on an adaptive environment paired with `A`. -/
  tester : AdaptiveAdversary n I O NQ NR View Q R → AdaptiveEnvironment n I O Q R → Prop

namespace AdaptiveProfile

variable {n : ℕ} {I O NQ NR View Q R : Type}

/-- The adaptive adversary is strict PPT and meets the profile's adversary condition. -/
@[expose] def Eligible (p : AdaptiveProfile n I O NQ NR View Q R) (control : WordPort Q R)
    (A : AdaptiveAdversary n I O NQ NR View Q R) : Prop :=
  A.IsPPT p.network control ∧ p.adversary A

/-- The adaptive environment is strict PPT and meets the profile's tester condition for `A`. -/
@[expose] def Tests (p : AdaptiveProfile n I O NQ NR View Q R)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (A : AdaptiveAdversary n I O NQ NR View Q R) (Z : AdaptiveEnvironment n I O Q R) : Prop :=
  Z.IsPPT party control ∧ p.tester A Z

/-- Unconstrained baseline adaptive profile imposing only strict PPT on adversaries and testers. -/
@[expose] def all (network : WordPort (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR View)) :
    AdaptiveProfile n I O NQ NR View Q R :=
  ⟨network, fun _ => True, fun _ _ => True⟩

/-- Strengthen an adaptive profile by conjoining an extra tester admission predicate. -/
@[expose] def andTester (p : AdaptiveProfile n I O NQ NR View Q R)
    (T : AdaptiveAdversary n I O NQ NR View Q R → AdaptiveEnvironment n I O Q R → Prop) :
    AdaptiveProfile n I O NQ NR View Q R :=
  { p with tester := fun A Z => p.tester A Z ∧ T A Z }

/-- Strengthen an adaptive profile by requiring `AdaptiveAdversaryCap` on each admitted `(A, Z)`. -/
@[expose] def withAdversaryCap (p : AdaptiveProfile n I O NQ NR View Q R)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R) :
    AdaptiveProfile n I O NQ NR View Q R :=
  p.andTester (fun A Z => AdaptiveAdversaryCap party p.network control A Z)

/-- Canonical execution-capped adaptive profile for `P` under `mode` (`#10521`, mirroring
`Profile.execCut`). Eligible adversaries are strict PPT with a polynomial-time computable initial
corruption schedule `A.initial` (since `adaptiveRouter` exposes `A.initial κ` via
`AdaptivePartyQ.status`), and admitted interactions satisfy `AdaptiveExecCap`. -/
@[expose] noncomputable def execCut (mode : CorruptionMode)
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    {encView : View ↪ List Bool} (dView : Decoder encView) (control : WordPort Q R)
    (P : AdaptiveProtocol n I O NQ NR View) : AdaptiveProfile n I O NQ NR View Q R where
  network := WordPort.adaptiveNet party net dView
  adversary A := ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n)))
  tester A Z := AdaptiveExecCap mode party net dView control P A Z

/-- Execution-capped adaptive profile further restricting eligible adversaries to
`AdaptiveAdversary.IsSteady` (for black-box `compAdaptiveSim` with arbitrary stateful simulators;
removing steadiness is tracked in #5293). -/
@[expose] noncomputable def steadyExecCut (mode : CorruptionMode)
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    {encView : View ↪ List Bool} (dView : Decoder encView) (control : WordPort Q R)
    (P : AdaptiveProtocol n I O NQ NR View) : AdaptiveProfile n I O NQ NR View Q R :=
  { execCut mode party net dView control P with
    adversary := fun A =>
      ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))) ∧
        A.IsSteady (WordPort.adaptiveNet party net dView) control }

end AdaptiveProfile

section SecurityDefs

variable {n : ℕ} {I O N₁ R₁ V₁ N₂ R₂ V₂ Q R : Type}

/-- Library construction (no cited definition): security of a designated adaptive simulator `S` for
`A` under `mode`, mirroring `Computational.Witness` in the snapshot adaptive-corruption model. -/
structure AdaptiveWitness (mode : CorruptionMode)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (p : AdaptiveProfile n I O N₁ R₁ V₁ Q R) (t : AdaptiveProfile n I O N₂ R₂ V₂ Q R)
    (X : AdaptiveProtocol n I O N₁ R₁ V₁) (F : AdaptiveProtocol n I O N₂ R₂ V₂)
    (A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R)
    (S : AdaptiveAdversary n I O N₂ R₂ V₂ Q R) : Prop where
  /-- The simulator qualifies as an eligible adversary at the ideal endpoint. -/
  eligible : t.Eligible control S
  /-- Every admitted real test remains admitted with the simulator. -/
  carry : ∀ Z, p.Tests party control A Z → t.Tests party control S Z
  /-- Every admitted real test has negligible distinguishing advantage over uniform PPT samplers. -/
  close : ∀ Z, p.Tests party control A Z →
    Close (adaptiveExec mode X A Z) (adaptiveExec mode F S Z)

/-- Library construction (no cited definition): computational adaptive UC emulation over
caller-given profiles, choosing one simulator per eligible adversary before the environment and
uniform strict-PPT auxiliary-input sampler. -/
@[expose] def AdaptiveEmulatesOn (mode : CorruptionMode)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (p : AdaptiveProfile n I O N₁ R₁ V₁ Q R) (t : AdaptiveProfile n I O N₂ R₂ V₂ Q R)
    (X : AdaptiveProtocol n I O N₁ R₁ V₁) (F : AdaptiveProtocol n I O N₂ R₂ V₂) : Prop :=
  ∀ A, p.Eligible control A → ∃ S, AdaptiveWitness mode party control p t X F A S

/-- Library construction (no cited definition): execution-bounded computational adaptive UC
emulation, mirroring `Computational.BoundedEmulation`. Both protocols are strict PPT, party-index
extraction is polynomial time, and `AdaptiveEmulatesOn` holds at matched `AdaptiveProfile.execCut`
profiles. -/
structure AdaptiveBoundedEmulation (mode : CorruptionMode)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (realNet : WordPort N₁ R₁) {encV₁ : V₁ ↪ List Bool} (dV₁ : Decoder encV₁)
    (idealNet : WordPort N₂ R₂) {encV₂ : V₂ ↪ List Bool} (dV₂ : Decoder encV₂)
    (X : AdaptiveProtocol n I O N₁ R₁ V₁) (F : AdaptiveProtocol n I O N₂ R₂ V₂) : Prop where
  /-- Extracting the `Fin n` party index from an encoded party request takes polynomial time. -/
  routing : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n))
  /-- Strict-PPT efficiency of the real adaptive protocol. -/
  real : X.IsPPT party realNet dV₁
  /-- Strict-PPT efficiency of the ideal adaptive protocol. -/
  ideal : F.IsPPT party idealNet dV₂
  /-- Emulation at the matched `AdaptiveProfile.execCut` profiles. -/
  emulates : AdaptiveEmulatesOn mode party control
    (AdaptiveProfile.execCut mode party realNet dV₁ control X)
    (AdaptiveProfile.execCut mode party idealNet dV₂ control F) X F

end SecurityDefs

section Security

variable {n : ℕ} {I O N₁ R₁ V₁ N₂ R₂ V₂ N₃ R₃ V₃ Q R : Type}
  {mode : CorruptionMode} {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
  {realNet : WordPort N₁ R₁} {encV₁ : V₁ ↪ List Bool} {dV₁ : Decoder encV₁}
  {idealNet : WordPort N₂ R₂} {encV₂ : V₂ ↪ List Bool} {dV₂ : Decoder encV₂}
  {p p' : AdaptiveProfile n I O N₁ R₁ V₁ Q R} {t t' : AdaptiveProfile n I O N₂ R₂ V₂ Q R}
  {u : AdaptiveProfile n I O N₃ R₃ V₃ Q R}
  {X : AdaptiveProtocol n I O N₁ R₁ V₁} {F : AdaptiveProtocol n I O N₂ R₂ V₂}
  {G : AdaptiveProtocol n I O N₃ R₃ V₃}
  {A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R} {S : AdaptiveAdversary n I O N₂ R₂ V₂ Q R}
  {T : AdaptiveAdversary n I O N₃ R₃ V₃ Q R}
  {S_D : AdaptiveAdversary n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)}
  {Z : AdaptiveEnvironment n I O Q R}

/-- Chain two designated adaptive witnesses through a shared middle adversary and profile. -/
theorem AdaptiveWitness.trans
    (first : AdaptiveWitness mode party control p t X F A S)
    (second : AdaptiveWitness mode party control t u F G S T) :
    AdaptiveWitness mode party control p u X G A T :=
  ⟨second.eligible, fun Z hz => second.carry Z (first.carry Z hz),
    fun Z hz => Game.Indistinguishable.trans (first.close Z hz)
      (second.close Z (first.carry Z hz))⟩

/-- Transitivity of `AdaptiveEmulatesOn` across a shared middle profile. -/
theorem AdaptiveEmulatesOn.trans
    (first : AdaptiveEmulatesOn mode party control p t X F)
    (second : AdaptiveEmulatesOn mode party control t u F G) :
    AdaptiveEmulatesOn mode party control p u X G := fun A hA =>
  let ⟨_, w₁⟩ := first A hA
  let ⟨T, w₂⟩ := second _ w₁.eligible
  ⟨T, w₁.trans w₂⟩

/-- Profile monotonicity of `AdaptiveWitness`. -/
theorem AdaptiveWitness.mono (w : AdaptiveWitness mode party control p t X F A S)
    (htE : t.Eligible control S → t'.Eligible control S)
    (hpT : ∀ Z, p'.Tests party control A Z → p.Tests party control A Z)
    (htT : ∀ Z, p'.Tests party control A Z →
      t.Tests party control S Z → t'.Tests party control S Z) :
    AdaptiveWitness mode party control p' t' X F A S :=
  ⟨htE w.eligible, fun Z hz => htT Z hz (w.carry Z (hpT Z hz)),
    fun Z hz => w.close Z (hpT Z hz)⟩

/-- Profile monotonicity of `AdaptiveEmulatesOn`. -/
theorem AdaptiveEmulatesOn.mono (h : AdaptiveEmulatesOn mode party control p t X F)
    (hpE : ∀ A, p'.Eligible control A → p.Eligible control A)
    (htE : ∀ S, t.Eligible control S → t'.Eligible control S)
    (hpT : ∀ A, p'.Eligible control A → ∀ Z,
      p'.Tests party control A Z → p.Tests party control A Z)
    (htT : ∀ A S, p'.Eligible control A → t.Eligible control S → ∀ Z,
      p'.Tests party control A Z → t.Tests party control S Z → t'.Tests party control S Z) :
    AdaptiveEmulatesOn mode party control p' t' X F := fun A hA =>
  let ⟨S, w⟩ := h A (hpE A hA)
  ⟨S, w.mono (htE S) (hpT A hA) (htT A S hA w.eligible)⟩

/-! ### 3. Closed `IsPPT` adaptive execution laws -/

/-- Library theorem (no cited result): untruncated `adaptiveExec m X A Z` is closed strict PPT in
`(1^κ, z)` when `X`, `A`, and `Z` are strict PPT, `A.initial` is polynomial-time computable in unary
`κ`, `party` exposes the party index in polynomial time, and both links satisfy `AdaptiveExecCap`.
Covers both `CorruptionMode`s and both `PartyMemory` settings. -/
theorem isPPT_adaptiveExec_of_reachable (m : CorruptionMode)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party realNet dV₁)
    (hA : A.IsPPT (WordPort.adaptiveNet party realNet dV₁) control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hZ : Z.IsPPT party control)
    (hcap : AdaptiveExecCap m party realNet dV₁ control X A Z) :
    IsPPT encBool (fun κ z => adaptiveExec m X A Z κ z) :=
  (isPPT_run_adaptiveRouter_of_reachable m hAinit hparty hX
    (hZ.absorbAdaptiveAdversary_of_reachable hA hcap.1) hcap.2).congr fun κ z => by
      rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_dummyAdversary]

/-- Library theorem (no cited result): untruncated `adaptiveExec` with `compAdaptiveSim S_D A` is
closed strict PPT without requiring a `Machine.comp` certificate or steadiness on `A`. -/
theorem isPPT_adaptiveExec_compAdaptiveSim_of_reachable (m : CorruptionMode)
    {net₁ : WordPort (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hF : F.IsPPT party idealNet dV₂)
    (hS : S_D.IsPPT (WordPort.adaptiveNet party idealNet dV₂) net₁)
    (hSinit : ComputableInPolyTime S_D.initial encUnary (encFinite (Finset (Fin n))))
    (hA : A.IsPPT net₁ control) (hZ : Z.IsPPT party control)
    (capA : AdaptiveAdversaryCap party net₁ control A Z)
    (capS : AdaptiveExecCap m party idealNet dV₂ net₁ F S_D (absorbAdaptiveAdversary A Z)) :
    IsPPT encBool (fun κ z => adaptiveExec m F (compAdaptiveSim S_D A) Z κ z) :=
  (isPPT_adaptiveExec_of_reachable m hparty hF hS hSinit
    (hZ.absorbAdaptiveAdversary_of_reachable hA capA) capS).congr fun κ z => by
      rw [adaptiveExec_compAdaptiveSim]

/-- An `AdaptiveWitness` whose target profile enforces `AdaptiveExecCap` and a polynomial-time
computable simulator initial schedule certifies a closed strict-PPT ideal execution law. -/
theorem AdaptiveWitness.isPPT_ideal_exec (w : AdaptiveWitness mode party control p t X F A S)
    (htnet : t.network = WordPort.adaptiveNet party idealNet dV₂)
    (hSinit : t.adversary S → ComputableInPolyTime S.initial encUnary (encFinite (Finset (Fin n))))
    (htcap : t.Tests party control S Z → AdaptiveExecCap mode party idealNet dV₂ control F S Z)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hF : F.IsPPT party idealNet dV₂) (hz : p.Tests party control A Z) :
    IsPPT encBool (fun κ z => adaptiveExec mode F S Z κ z) :=
  let hT := w.carry Z hz
  isPPT_adaptiveExec_of_reachable mode hparty hF (htnet ▸ w.eligible.1) (hSinit w.eligible.2)
    hT.1 (htcap hT)

/-- Library theorem (no cited result): `AdaptiveBoundedEmulation` yields one simulator per
`execCut`-eligible adversary such that both untruncated real and ideal adaptive executions are
closed strict PPT on every admitted test. -/
theorem AdaptiveBoundedEmulation.exists_efficient_exec
    (h : AdaptiveBoundedEmulation mode party control realNet dV₁ idealNet dV₂ X F)
    (A₀ : AdaptiveAdversary n I O N₁ R₁ V₁ Q R)
    (hA : (AdaptiveProfile.execCut mode party realNet dV₁ control X).Eligible control A₀) :
    ∃ S₀ : AdaptiveAdversary n I O N₂ R₂ V₂ Q R,
      AdaptiveWitness mode party control
        (AdaptiveProfile.execCut mode party realNet dV₁ control X)
        (AdaptiveProfile.execCut mode party idealNet dV₂ control F) X F A₀ S₀ ∧
      ∀ Z₀, (AdaptiveProfile.execCut mode party realNet dV₁ control X).Tests party control A₀ Z₀ →
        IsPPT encBool (fun κ z => adaptiveExec mode X A₀ Z₀ κ z) ∧
        IsPPT encBool (fun κ z => adaptiveExec mode F S₀ Z₀ κ z) := by
  obtain ⟨S₀, w⟩ := h.emulates A₀ hA
  exact ⟨S₀, w, fun Z₀ hz =>
    ⟨isPPT_adaptiveExec_of_reachable mode h.routing h.real hA.1 hA.2 hz.1 hz.2,
      w.isPPT_ideal_exec rfl id (fun ht => ht.2) h.routing h.ideal hz⟩⟩

/-! ### 4. Dummy-adversary lifting and equivalence under `AdaptiveProfile.execCut` -/

/-- Lift a designated adaptive dummy-adversary witness at `A.initial` to any control port via
`compAdaptiveSim`. Eligibility of `compAdaptiveSim S_D A` and both tester transports are
caller-supplied premises (mirroring `Computational.Witness.of_dummy`). -/
theorem AdaptiveWitness.of_dummy
    {net₁ : WordPort (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)}
    {pDum : AdaptiveProfile n I O N₁ R₁ V₁ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)}
    {tDum : AdaptiveProfile n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)}
    (child : AdaptiveWitness mode party net₁ pDum tDum X F
      (adaptiveDummyAdversary A.initial N₁ R₁) S_D)
    (hsim : t.Eligible control (compAdaptiveSim S_D A))
    (habsorb : ∀ Z, p.Tests party control A Z →
      pDum.Tests party net₁ (adaptiveDummyAdversary A.initial N₁ R₁) (absorbAdaptiveAdversary A Z))
    (hcarry : ∀ Z, p.Tests party control A Z →
      tDum.Tests party net₁ S_D (absorbAdaptiveAdversary A Z) →
      t.Tests party control (compAdaptiveSim S_D A) Z) :
    AdaptiveWitness mode party control p t X F A (compAdaptiveSim S_D A) :=
  ⟨hsim, fun Z hz => hcarry Z hz (child.carry _ (habsorb Z hz)), fun Z hz =>
    close_of_eval_congr (fun _ _ => by rw [adaptiveExec_eq_adaptiveExec_dummy])
      (fun _ _ => by rw [adaptiveExec_compAdaptiveSim]) (child.close _ (habsorb Z hz))⟩

/-- Lift an `AdaptiveProfile.execCut` dummy-adversary witness at `A.initial` to `A` via
`compAdaptiveSim`, transporting both `AdaptiveExecCap` links and the simulator's computable initial
schedule automatically with no `Machine.IsReplyBounded`. Strict PPT of `compAdaptiveSim S_D A` is
caller-supplied. -/
theorem AdaptiveWitness.of_dummy_execCut
    (child : AdaptiveWitness mode party (WordPort.adaptiveNet party realNet dV₁)
      (AdaptiveProfile.execCut mode party realNet dV₁ (WordPort.adaptiveNet party realNet dV₁) X)
      (AdaptiveProfile.execCut mode party idealNet dV₂ (WordPort.adaptiveNet party realNet dV₁) F)
      X F (adaptiveDummyAdversary A.initial N₁ R₁) S_D)
    (hA : A.IsPPT (WordPort.adaptiveNet party realNet dV₁) control)
    (hsim : (compAdaptiveSim S_D A).IsPPT (WordPort.adaptiveNet party idealNet dV₂) control) :
    AdaptiveWitness mode party control
      (AdaptiveProfile.execCut mode party realNet dV₁ control X)
      (AdaptiveProfile.execCut mode party idealNet dV₂ control F)
      X F A (compAdaptiveSim S_D A) :=
  child.of_dummy ⟨hsim, child.eligible.2⟩
    (fun _ ⟨hZ, capA, capX⟩ =>
      ⟨hZ.absorbAdaptiveAdversary_of_reachable hA capA,
        adaptiveAdversaryCap_dummy party _ A.initial _,
        by
          dsimp only [AdaptiveProtocolCap]
          rw [absorbAdaptiveAdversary_dummy]
          exact capX⟩)
    (fun _ ⟨hZ, capA, _⟩ ⟨_, capS, capF⟩ =>
      ⟨hZ, adaptiveAdversaryCap_compAdaptiveSim capA capS,
        by
          dsimp only [AdaptiveProtocolCap]
          rw [absorbAdaptiveAdversary_compAdaptiveSim]
          exact capF⟩)

/-- Library theorem (no cited result; not [Canetti2020] Claim 11): execution-capped adaptive
emulation against every `AdaptiveAdversary.IsSteady` adversary (with polynomial-time computable
`initial`) over every control port is equivalent to an `AdaptiveProfile.execCut` dummy-adversary
witness for every polynomial-time computable initial corruption schedule `C₀`. -/
theorem adaptiveEmulatesOn_steady_execCut_iff_dummy (m : CorruptionMode)
    (partyP : WordPort (Fin n × I) (Option O))
    (rNet : WordPort N₁ R₁) (dv₁ : Decoder encV₁)
    (iNet : WordPort N₂ R₂) (dv₂ : Decoder encV₂)
    (P : AdaptiveProtocol n I O N₁ R₁ V₁) (Q₀ : AdaptiveProtocol n I O N₂ R₂ V₂) :
    (∀ (AdvQ AdvR : Type) (ctrl : WordPort AdvQ AdvR),
      AdaptiveEmulatesOn m partyP ctrl
        (AdaptiveProfile.steadyExecCut m partyP rNet dv₁ ctrl P)
        (AdaptiveProfile.execCut m partyP iNet dv₂ ctrl Q₀) P Q₀) ↔
    (∀ C₀ : ℕ → Finset (Fin n),
      ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
      ∃ S₀, AdaptiveWitness m partyP (WordPort.adaptiveNet partyP rNet dv₁)
        (AdaptiveProfile.execCut m partyP rNet dv₁ (WordPort.adaptiveNet partyP rNet dv₁) P)
        (AdaptiveProfile.execCut m partyP iNet dv₂ (WordPort.adaptiveNet partyP rNet dv₁) Q₀)
        P Q₀ (adaptiveDummyAdversary C₀ N₁ R₁) S₀) := by
  let net₁ := WordPort.adaptiveNet partyP rNet dv₁
  constructor
  · intro h C₀ hC₀
    obtain ⟨S₀, w⟩ := h _ _ net₁ (adaptiveDummyAdversary C₀ N₁ R₁)
      ⟨Machine.isPPTFamily_id (WordInterface.net net₁), hC₀,
        steadyAdversaryAdmissible_dummy 0 net₁⟩
    exact ⟨S₀, w.mono id (fun _ hz => hz) (fun _ _ ht => ht)⟩
  · intro h _ _ ctrl A₀ ⟨hA, hAinit, hAsteady⟩
    obtain ⟨S₀, w⟩ := h A₀.initial hAinit
    have hsim : (compAdaptiveSim S₀ A₀).IsPPT (WordPort.adaptiveNet partyP iNet dv₂) ctrl :=
      SteadyAdversaryAdmissible.isPPT_compSim hAsteady w.eligible.1
    exact ⟨compAdaptiveSim S₀ A₀,
      (w.of_dummy_execCut hA hsim).mono id (fun _ hz => hz) (fun _ _ ht => ht)⟩

/-- Library theorem (no cited result): when every polynomial-time computable initial corruption
schedule admits a reachably reply-bounded, subsingleton-state dummy simulator, execution-capped
adaptive emulation lifts to all `AdaptiveProfile.execCut`-eligible adversaries without
steadiness. -/
theorem adaptiveEmulatesOn_execCut_of_dummy_subsingleton (m : CorruptionMode)
    (partyP : WordPort (Fin n × I) (Option O)) (ctrl : WordPort Q R)
    (rNet : WordPort N₁ R₁) (dv₁ : Decoder encV₁)
    (iNet : WordPort N₂ R₂) (dv₂ : Decoder encV₂)
    (P : AdaptiveProtocol n I O N₁ R₁ V₁) (Q₀ : AdaptiveProtocol n I O N₂ R₂ V₂)
    (hdum : ∀ C₀ : ℕ → Finset (Fin n),
      ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
      ∃ S₀, AdaptiveWitness m partyP (WordPort.adaptiveNet partyP rNet dv₁)
          (AdaptiveProfile.execCut m partyP rNet dv₁ (WordPort.adaptiveNet partyP rNet dv₁) P)
          (AdaptiveProfile.execCut m partyP iNet dv₂ (WordPort.adaptiveNet partyP rNet dv₁) Q₀)
          P Q₀ (adaptiveDummyAdversary C₀ N₁ R₁) S₀ ∧
        S₀.IsReachableReplyBounded (WordPort.adaptiveNet partyP iNet dv₂)
          (WordPort.adaptiveNet partyP rNet dv₁) ∧
        ∀ κ, Subsingleton (S₀.machine κ).State) :
    AdaptiveEmulatesOn m partyP ctrl
      (AdaptiveProfile.execCut m partyP rNet dv₁ ctrl P)
      (AdaptiveProfile.execCut m partyP iNet dv₂ ctrl Q₀) P Q₀ := by
  intro A₀ ⟨hA, hAinit⟩
  obtain ⟨S₀, w, hSR, hsub⟩ := hdum A₀.initial hAinit
  exact ⟨compAdaptiveSim S₀ A₀, w.of_dummy_execCut hA
    (Machine.IsPPTFamily.comp_of_replyBounded_subsingleton hA w.eligible.1
      (hSR.isReplyBounded_of_subsingleton (fun κ _ => hsub κ)) (fun κ _ => hsub κ))⟩

end Security

/-! ### 5. Execution-capped single-session `composeAdaptive` composition -/

section Compose

variable {n : ℕ} {I O N B J K XQ XR FQ FR Vρ V₁ V₂ Q R : Type}
  {ρ : AdaptiveHybridProtocol n I O N B J K Vρ}
  {π : AdaptiveProtocol n J K XQ XR V₁} {φ : AdaptiveProtocol n J K FQ FR V₂}
  {party : WordPort (Fin n × I) (Option O)} {raw : WordPort N B}
  {sub : WordPort (Fin n × J) (Option K)} {nq₁ : WordPort XQ XR} {nq₂ : WordPort FQ FR}
  {encVρ : Vρ ↪ List Bool} {dVρ : Decoder encVρ}
  {encV₁ : V₁ ↪ List Bool} {dV₁ : Decoder encV₁}
  {encV₂ : V₂ ↪ List Bool} {dV₂ : Decoder encV₂} {control : WordPort Q R}
  {S_D : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
  {A : AdaptiveAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR)
    (AdaptiveHybridView Vρ V₁) Q R}
  {Z : AdaptiveEnvironment n I O Q R}

/-- Absorbing an adaptive adversary and hybrid parent preserves `AdaptiveEnvironment.IsPPT` when
`A.initial` is polynomial-time computable, `party` exposes the party index in polynomial time, and
both links carry reachable reply caps. -/
theorem adaptiveInnerTester_ppt_of_cuts (mode : CorruptionMode) (dv₁ : Decoder encV₁)
    (hρ : ρ.IsPPT party raw sub dVρ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hA : A.IsPPT (adaptiveOuterNetPort party raw sub nq₁ dVρ dv₁) control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hZ : Z.IsPPT party control)
    (capA : AdaptiveAdversaryCap party (adaptiveOuterNetPort party raw sub nq₁ dVρ dv₁)
      control A Z)
    (capρ : AdaptiveParentCap mode A.initial ρ party raw sub nq₁ dVρ dv₁
      (absorbAdaptiveAdversary A Z)) :
    (adaptiveInnerTester mode ρ A Z).IsPPT sub (WordPort.adaptiveNet sub nq₁ dv₁) :=
  (hZ.absorbAdaptiveAdversary_of_reachable hA capA).absorbAdaptiveHybrid_of_reachable
    mode hAinit dv₁ hparty hρ capρ

/-- Lift a designated `CorruptSync` subroutine dummy-adversary witness through `composeAdaptive`
and `A` (step toward adaptive composition, not [Canetti2020] Theorem 3; mirrors
`Computational.oneChildWitness`). Simulator eligibility and both tester transports are
caller-supplied premises. -/
theorem adaptiveOneChildWitness_of_corruptSync (mode : CorruptionMode)
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    {subCtrl : WordPort (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    {p : AdaptiveProfile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR)
      (AdaptiveHybridView Vρ V₁) Q R}
    {t : AdaptiveProfile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR)
      (AdaptiveHybridView Vρ V₂) Q R}
    {pπ : AdaptiveProfile n J K XQ XR V₁ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    {pφ : AdaptiveProfile n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    (hSync : S_D.CorruptSync mode A.initial φ)
    (child : AdaptiveWitness mode sub subCtrl pπ pφ π φ
      (adaptiveDummyAdversary A.initial XQ XR) S_D)
    (sim : t.Eligible control (compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A))
    (absorb : ∀ Z, p.Tests party control A Z →
      pπ.Tests sub subCtrl (adaptiveDummyAdversary A.initial XQ XR)
        (adaptiveInnerTester mode ρ A Z))
    (carry : ∀ Z, p.Tests party control A Z →
      pφ.Tests sub subCtrl S_D (adaptiveInnerTester mode ρ A Z) →
      t.Tests party control (compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A) Z) :
    AdaptiveWitness mode party control p t (composeAdaptive ρ π) (composeAdaptive ρ φ)
      A (compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A) :=
  ⟨sim, fun Z hz => carry Z hz (child.carry _ (absorb Z hz)), fun Z hz =>
    close_of_eval_congr
      (fun _ _ => by
        rw [adaptiveExec_eq_adaptiveExec_dummy,
          adaptiveExec_compose_dummy mode A.initial ρ π hρ_view hπ_view])
      (fun _ _ => by
        rw [adaptiveExec_compAdaptiveSim, eval_adaptiveExec_compose_sim_of_corruptSync
          mode A.initial ρ φ hρ_view hφ_view S_D hSync])
      (child.close _ (absorb Z hz))⟩

/-- Library theorem (no cited result): `AdaptiveProtocolCap` for `composeAdaptive ρ π` follows from
a reachable `AdaptiveParentCap` on `ρ` and a reachable `AdaptiveProtocolCap` on `π` along the
absorbed tester, with no `Machine.IsReplyBounded`. -/
theorem adaptiveProtocolCap_composeAdaptive (mode : CorruptionMode)
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (capρ : AdaptiveParentCap mode A.initial ρ party raw sub nq₁ dVρ dV₁
      (absorbAdaptiveAdversary A Z))
    (capπ : AdaptiveProtocolCap mode sub nq₁ dV₁ π
      (adaptiveDummyAdversary A.initial XQ XR) (adaptiveInnerTester mode ρ A Z)) :
    AdaptiveProtocolCap mode party (WordPort.sum raw (WordPort.sum sub nq₁))
      (adaptiveHybridViewDecoder dVρ dV₁) (composeAdaptive ρ π) A Z := by
  have capπ' : ReplyCapOn (n := 0) (fun κ _ => adaptiveRouter mode π κ (A.initial κ))
      WordInterface.empty (WordInterface.adaptiveExec sub (WordPort.adaptiveNet sub nq₁ dV₁)) ∅
      (fun κ z => (absorbAdaptiveMachine mode (A.initial κ) ρ κ).link
        (absorbAdaptiveAdversary A Z κ z)) := by
    dsimp only [AdaptiveProtocolCap, adaptiveInnerTester, absorbAdaptiveHybrid] at capπ
    rw [absorbAdaptiveAdversary_dummy] at capπ
    exact capπ
  obtain ⟨cap, hcap, hfit⟩ := ReplyCapOn.comp capρ capπ'
  refine ⟨cap, hcap, fun e St o sO s₁ hs₁ =>
    RepliesFitOn.of_eval_run_eq (fun prog => ?_) hs₁ (hfit e St o sO)⟩
  have heq := adaptiveExec_compose_dummy mode A.initial ρ π hρ_view hπ_view
    (fun _ _ => prog) e.secParam []
  rw [adaptiveExec_dummyAdversary, adaptiveExec_dummyAdversary, absorbAdaptiveHybrid,
    ← Machine.run_comp] at heq
  exact congrArg ProbComp.eval heq

/-- Execution-capped dummy-adversary composition for `composeAdaptive` under `CorruptSync` and
five explicit caller-supplied reachable reply cuts (not [Canetti2020] Theorem 3). Accepts any
target profile `tSub` with `tSub.network = WordPort.adaptiveNet sub nq₂ dV₂` (for instance
`AdaptiveProfile.all`), avoiding any ideal-endpoint `execCut` `carry` obligation on `child`.
`adaptiveComposeDummy_execCut_of_erasing` discharges all five cuts and all three
`ViewStableOnCorrupt` premises for `.erasing`, reachably reply-bounded components. -/
theorem adaptiveComposeDummy_execCut_of_cuts (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw sub dVρ) (hSync : S_D.CorruptSync mode C₀ φ)
    {tSub : AdaptiveProfile n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    (child : AdaptiveWitness mode sub (WordPort.adaptiveNet sub nq₁ dV₁)
      (AdaptiveProfile.execCut mode sub nq₁ dV₁ (WordPort.adaptiveNet sub nq₁ dV₁) π) tSub
      π φ (adaptiveDummyAdversary C₀ XQ XR) S_D)
    (htnet : tSub.network = WordPort.adaptiveNet sub nq₂ dV₂)
    (hcuts : ∀ Z,
      (AdaptiveProfile.execCut mode party (WordPort.sum raw (WordPort.sum sub nq₁))
        (adaptiveHybridViewDecoder dVρ dV₁)
        (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) (composeAdaptive ρ π)).Tests
        party (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁)
        (adaptiveDummyAdversary C₀ _ _) Z →
      AdaptiveParentCap mode C₀ ρ party raw sub nq₁ dVρ dV₁ Z ∧
      AdaptiveProtocolCap mode sub nq₁ dV₁ π (adaptiveDummyAdversary C₀ XQ XR)
        (absorbAdaptiveHybrid mode C₀ ρ Z) ∧
      AdaptiveAdversaryCap party (adaptiveOuterNetPort party raw sub nq₂ dVρ dV₂)
        (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) (adaptiveHybridSim mode C₀ S_D) Z ∧
      AdaptiveParentCap mode C₀ ρ party raw sub nq₂ dVρ dV₂
        (absorbAdaptiveAdversary (adaptiveHybridSim mode C₀ S_D) Z) ∧
      AdaptiveProtocolCap mode sub nq₂ dV₂ φ (adaptiveDummyAdversary C₀ FQ FR)
        (absorbAdaptiveHybrid mode C₀ ρ
          (absorbAdaptiveAdversary (adaptiveHybridSim mode C₀ S_D) Z))) :
    AdaptiveWitness mode party (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁)
      (AdaptiveProfile.execCut mode party (WordPort.sum raw (WordPort.sum sub nq₁))
        (adaptiveHybridViewDecoder dVρ dV₁)
        (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) (composeAdaptive ρ π))
      (AdaptiveProfile.execCut mode party (WordPort.sum raw (WordPort.sum sub nq₂))
        (adaptiveHybridViewDecoder dVρ dV₂)
        (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) (composeAdaptive ρ φ))
      (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) := by
  let S_out := adaptiveHybridSim (In := I) (Out := O) (NetQ := N) (NetR := B) (Viewρ := Vρ)
    mode C₀ S_D
  refine ⟨⟨(htnet ▸ child.eligible.1).adaptiveHybridSim mode hC₀ party raw dVρ, hC₀⟩,
    fun Z hz => ?_, fun Z hz => ?_⟩
  · obtain ⟨_, _, capSim, capρ₂, capφ₂⟩ := hcuts Z hz
    exact ⟨hz.1, capSim, adaptiveProtocolCap_composeAdaptive mode hρ_view hφ_view
      (A := S_out) capρ₂ capφ₂⟩
  · obtain ⟨capρ₁, capπ, _, _, _⟩ := hcuts Z hz
    exact close_of_eval_congr
      (fun _ _ => by rw [adaptiveExec_compose_dummy mode C₀ ρ π hρ_view hπ_view])
      (eval_adaptiveExec_compose_sim_of_corruptSync mode C₀ ρ φ hρ_view hφ_view S_D hSync Z)
      (child.close (absorbAdaptiveHybrid mode C₀ ρ Z)
        ⟨hz.1.absorbAdaptiveHybrid_of_reachable mode hC₀ dV₁ hparty hρ capρ₁,
          adaptiveAdversaryCap_dummy sub _ C₀ _, capπ⟩)

/-- Library theorem (no cited result; not [Canetti2020] Theorem 3): execution-capped
dummy-adversary composition for `.erasing`, reachably reply-bounded `ρ`, `π`, `φ`, and a
`CorruptSync`, reachably reply-bounded dummy simulator `S_D`, discharging all parent, protocol,
and simulator reply caps without `Machine.IsReplyBounded`. -/
theorem adaptiveComposeDummy_execCut_of_erasing (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw sub dVρ)
    (hρE : ρ.memory = .erasing) (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw sub encVρ)
    (hπR : π.IsReachableReplyBounded sub nq₁ encV₁)
    (hφR : φ.IsReachableReplyBounded sub nq₂ encV₂)
    (hSR : S_D.IsReachableReplyBounded (WordPort.adaptiveNet sub nq₂ dV₂)
      (WordPort.adaptiveNet sub nq₁ dV₁))
    (hSync : S_D.CorruptSync mode C₀ φ)
    (child : AdaptiveWitness mode sub (WordPort.adaptiveNet sub nq₁ dV₁)
      (AdaptiveProfile.execCut mode sub nq₁ dV₁ (WordPort.adaptiveNet sub nq₁ dV₁) π)
      (AdaptiveProfile.execCut mode sub nq₂ dV₂ (WordPort.adaptiveNet sub nq₁ dV₁) φ)
      π φ (adaptiveDummyAdversary C₀ XQ XR) S_D) :
    AdaptiveWitness mode party (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁)
      (AdaptiveProfile.execCut mode party (WordPort.sum raw (WordPort.sum sub nq₁))
        (adaptiveHybridViewDecoder dVρ dV₁)
        (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) (composeAdaptive ρ π))
      (AdaptiveProfile.execCut mode party (WordPort.sum raw (WordPort.sum sub nq₂))
        (adaptiveHybridViewDecoder dVρ dV₂)
        (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) (composeAdaptive ρ φ))
      (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) :=
  adaptiveComposeDummy_execCut_of_cuts mode hC₀
    (.of_erasing hρE) (.of_erasing hπE) (.of_erasing hφE) hparty hρ hSync child rfl fun Z _ =>
      ⟨hρR.replyCapOn_absorb dVρ nq₁ dV₁ hρE mode C₀ Z,
        hπR.replyCapOn_router dV₁ hπE mode C₀ _,
        ((hSR.adaptiveHybridSim mode C₀ party raw dVρ).liftRight
          (WordInterface.adaptiveParty party)).replyCapOn Z ∅,
        hρR.replyCapOn_absorb dVρ nq₂ dV₂ hρE mode C₀ _,
        hφR.replyCapOn_router dV₂ hφE mode C₀ _⟩

/-- Library theorem (no cited result; not [Canetti2020] Theorem 3): execution-capped adaptive UC
composition against every `AdaptiveProfile.steadyExecCut`-eligible outer adversary over any control
port, for `.erasing`, reachably reply-bounded `ρ`, `π`, `φ` and per-schedule `CorruptSync`,
reachably reply-bounded subroutine dummy simulators. -/
theorem adaptiveCompose_steady_execCut_of_erasing (mode : CorruptionMode) (ctrl : WordPort Q R)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw sub dVρ)
    (hρE : ρ.memory = .erasing) (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw sub encVρ)
    (hπR : π.IsReachableReplyBounded sub nq₁ encV₁)
    (hφR : φ.IsReachableReplyBounded sub nq₂ encV₂)
    (hdum : ∀ C₀ : ℕ → Finset (Fin n),
      ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
      ∃ S₀, S₀.IsReachableReplyBounded (WordPort.adaptiveNet sub nq₂ dV₂)
          (WordPort.adaptiveNet sub nq₁ dV₁) ∧
        S₀.CorruptSync mode C₀ φ ∧
        AdaptiveWitness mode sub (WordPort.adaptiveNet sub nq₁ dV₁)
          (AdaptiveProfile.execCut mode sub nq₁ dV₁ (WordPort.adaptiveNet sub nq₁ dV₁) π)
          (AdaptiveProfile.execCut mode sub nq₂ dV₂ (WordPort.adaptiveNet sub nq₁ dV₁) φ)
          π φ (adaptiveDummyAdversary C₀ XQ XR) S₀) :
    AdaptiveEmulatesOn mode party ctrl
      (AdaptiveProfile.steadyExecCut mode party (WordPort.sum raw (WordPort.sum sub nq₁))
        (adaptiveHybridViewDecoder dVρ dV₁) ctrl (composeAdaptive ρ π))
      (AdaptiveProfile.execCut mode party (WordPort.sum raw (WordPort.sum sub nq₂))
        (adaptiveHybridViewDecoder dVρ dV₂) ctrl (composeAdaptive ρ φ))
      (composeAdaptive ρ π) (composeAdaptive ρ φ) :=
  (adaptiveEmulatesOn_steady_execCut_iff_dummy mode party
    (WordPort.sum raw (WordPort.sum sub nq₁)) (adaptiveHybridViewDecoder dVρ dV₁)
    (WordPort.sum raw (WordPort.sum sub nq₂)) (adaptiveHybridViewDecoder dVρ dV₂)
    (composeAdaptive ρ π) (composeAdaptive ρ φ)).mpr
    (fun _ hC₀ =>
      let ⟨S₀, hSR, hSync, w⟩ := hdum _ hC₀
      ⟨adaptiveHybridSim mode _ S₀, adaptiveComposeDummy_execCut_of_erasing mode hC₀ hparty hρ
        hρE hπE hφE hρR hπR hφR hSR hSync w⟩) Q R ctrl

/-- Library theorem (no cited result): closed untruncated `IsPPT` execution law for
`composeAdaptive ρ π` against `A` and `Z` from reachable reply cuts, without constructing a
`Machine.comp` certificate or `(composeAdaptive ρ π).IsPPT`. -/
theorem isPPT_adaptiveExec_composeAdaptive_of_cuts (mode : CorruptionMode)
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsub : ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw sub dVρ) (hπ : π.IsPPT sub nq₁ dV₁)
    (hA : A.IsPPT (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hZ : Z.IsPPT party control)
    (capA : AdaptiveAdversaryCap party (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁)
      control A Z)
    (capρ : AdaptiveParentCap mode A.initial ρ party raw sub nq₁ dVρ dV₁
      (absorbAdaptiveAdversary A Z))
    (capπ : AdaptiveProtocolCap mode sub nq₁ dV₁ π
      (adaptiveDummyAdversary A.initial XQ XR) (adaptiveInnerTester mode ρ A Z)) :
    IsPPT encBool (fun κ z => adaptiveExec mode (composeAdaptive ρ π) A Z κ z) :=
  (isPPT_run_adaptiveRouter_of_reachable mode hAinit hsub hπ
    (adaptiveInnerTester_ppt_of_cuts mode dV₁ hρ hparty hA hAinit hZ capA capρ)
    (by
      dsimp only [AdaptiveProtocolCap] at capπ
      rw [absorbAdaptiveAdversary_dummy] at capπ
      exact capπ)).congr fun _ _ => by
    rw [adaptiveExec_eq_adaptiveExec_dummy,
      adaptiveExec_compose_dummy mode A.initial ρ π hρ_view hπ_view, adaptiveExec_dummyAdversary]

/-- Library theorem (no cited result): closed untruncated `IsPPT` execution law for the composed
ideal execution `composeAdaptive ρ φ` against `compAdaptiveSim (adaptiveHybridSim mode A.initial
S_D) A` under `CorruptSync`, without constructing a `Machine.comp` certificate or requiring
steadiness on `A`. -/
theorem isPPT_adaptiveExec_composeAdaptive_sim_of_cuts (mode : CorruptionMode)
    (hρ_view : ρ.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode A.initial φ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsub : ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw sub dVρ) (hφ : φ.IsPPT sub nq₂ dV₂)
    (hS : S_D.IsPPT (WordPort.adaptiveNet sub nq₂ dV₂) (WordPort.adaptiveNet sub nq₁ dV₁))
    (hA : A.IsPPT (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hZ : Z.IsPPT party control)
    (capA : AdaptiveAdversaryCap party (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁)
      control A Z)
    (capρ : AdaptiveParentCap mode A.initial ρ party raw sub nq₁ dVρ dV₁
      (absorbAdaptiveAdversary A Z))
    (capS : AdaptiveExecCap mode sub nq₂ dV₂ (WordPort.adaptiveNet sub nq₁ dV₁) φ S_D
      (adaptiveInnerTester mode ρ A Z)) :
    IsPPT encBool (fun κ z => adaptiveExec mode (composeAdaptive ρ φ)
      (compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A) Z κ z) :=
  (isPPT_adaptiveExec_of_reachable mode hsub hφ hS (hSync.1.symm ▸ hAinit)
    (adaptiveInnerTester_ppt_of_cuts mode dV₁ hρ hparty hA hAinit hZ capA capρ) capS).congr
    fun _ _ => by
      rw [adaptiveExec_compAdaptiveSim,
        eval_adaptiveExec_compose_sim_of_corruptSync mode A.initial ρ φ hρ_view hφ_view S_D hSync]

end Compose

end Computational

end Cslib.Crypto.Protocols.UC
