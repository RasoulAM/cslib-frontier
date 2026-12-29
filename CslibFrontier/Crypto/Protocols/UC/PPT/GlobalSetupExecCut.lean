/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetupReachable
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-capped computational UC with global setup

Original library infrastructure (no cited theorem) toward #6043 and #10521: execution-capped
computational UC over an arbitrary shared `GlobalSetup` and `WordInterface`, extending
`CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetupReachable` and
`CslibFrontier.Crypto.Protocols.UC.Computational`.

## Model and scope

Fixed party count, static corruption sets, single-session `gCompose`, pull-based communication, and
one live shared setup wired directly to the environment without adversary or simulator interposition
(no simulator reprogramming of direct setup calls). `Computational.Close` quantifies over uniform
strict-PPT auxiliary-input samplers, not non-uniform advice. No equivalence is claimed to the ITM
GUC/EUC model of [CanettiDPW2007] (ePrint 2006/432, §2.2.2–§2.2.4, pp. 15–22) or [Canetti2020], nor
to call-bounded global-setup predicates; concrete runtime-budget profiles remain tracked in #11047,
and removing `GlobalSteadyAdversary` for arbitrary stateful-callee `Machine.comp` remains tracked
in #5293. Closed `GlobalExec` `IsPPT` laws for `gCompSim` and `gCompose` avoid `Machine.comp`
certificates via `GlobalEnvironment.IsPPT.gAbsorbAdversary_of_reachable` and
`GlobalEnvironment.IsPPT.gAbsorbHybrid_of_reachable`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.GlobalAdversaryCap`,
  `Cslib.Crypto.Protocols.UC.Computational.GlobalProtocolCap`,
  `Cslib.Crypto.Protocols.UC.Computational.GlobalSetupCap`,
  `Cslib.Crypto.Protocols.UC.Computational.GlobalParentCap`,
  `Cslib.Crypto.Protocols.UC.Computational.GlobalExecCap`,
  `Cslib.Crypto.Protocols.UC.Computational.gInnerTester`: reachable reply caps and absorbed tester.
* `Cslib.Crypto.Protocols.UC.Computational.GlobalProfile`,
  `Cslib.Crypto.Protocols.UC.Computational.GlobalProfile.execCut`,
  `Cslib.Crypto.Protocols.UC.Computational.GlobalWitness`,
  `Cslib.Crypto.Protocols.UC.Computational.GlobalEmulatesOn`,
  `Cslib.Crypto.Protocols.UC.Computational.GlobalBoundedEmulation`: profiles and emulation.
* `Cslib.Crypto.Protocols.UC.gEchoDoubleAdv`, `Cslib.Crypto.Protocols.UC.gEchoFeedbackEnv`,
  `Cslib.Crypto.Protocols.UC.gEchoDoubleSetup`, `Cslib.Crypto.Protocols.UC.gSetupEchoFeedbackEnv`:
  strict-PPT `#10521` echo-doubling witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.gAbsorbAdversary_gCompSim`,
  `Cslib.Crypto.Protocols.UC.Computational.GlobalExecCap.of_reachable`,
  `Cslib.Crypto.Protocols.UC.Computational.GlobalWitness.of_dummy_execCut`,
  `Cslib.Crypto.Protocols.UC.Computational.globalEmulatesOn_steady_execCut_iff_dummy`,
  `Cslib.Crypto.Protocols.UC.Computational.GlobalWitness.emulatesOn_execCut_of_subsingleton`:
  absorption, cap assembly, and dummy-adversary equivalence.
* `Cslib.Crypto.Protocols.UC.Computational.isPPT_globalExec_of_execCut`,
  `Cslib.Crypto.Protocols.UC.Computational.isPPT_globalExec_gCompSim_of_reachable`,
  `Cslib.Crypto.Protocols.UC.Computational.isPPT_globalExec_gCompose_of_cuts`,
  `Cslib.Crypto.Protocols.UC.Computational.isPPT_globalExec_gCompose_sim_of_cuts`,
  `Cslib.Crypto.Protocols.UC.Computational.GlobalBoundedEmulation.exists_efficient_exec`:
  closed untruncated `GlobalExec` `IsPPT` laws.
* `Cslib.Crypto.Protocols.UC.Computational.gOneChildWitness`,
  `Cslib.Crypto.Protocols.UC.Computational.globalProtocolCap_gCompose`,
  `Cslib.Crypto.Protocols.UC.Computational.globalSetupCap_gCompose_iff`,
  `Cslib.Crypto.Protocols.UC.Computational.globalProtocolCap_gHybridSim_swap_iff`,
  `Cslib.Crypto.Protocols.UC.Computational.globalSetupCap_gCompose_gHybridSim_iff`,
  `Cslib.Crypto.Protocols.UC.Computational.gComposeDummyWitness_execCut_of_cuts`,
  `Cslib.Crypto.Protocols.UC.Computational.gComposeDummyWitness_execCut_of_reachable`,
  `Cslib.Crypto.Protocols.UC.Computational.gCompose_steady_execCut_of_reachable`:
  shared-setup `gCompose` cap transport and composition.
* `Cslib.Crypto.Protocols.UC.gEchoDouble_repliesFitOn_iff`,
  `Cslib.Crypto.Protocols.UC.not_globalAdversaryCap_gEchoDouble`,
  `Cslib.Crypto.Protocols.UC.gEchoDouble_execCut_separation`,
  `Cslib.Crypto.Protocols.UC.not_globalSetupCap_gEchoDoubleSetup`,
  `Cslib.Crypto.Protocols.UC.gEchoDoubleSetup_execCut_separation`: sharp `#10521` separations.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (full version ePrint 2006/432, October 3, 2007, §2.2.2–§2.2.4,
  pp. 15–22; published TCC 2007 LNCS 4392 pagination not inspected): model context only.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Composed-simulator absorption -/

section GCompSim

variable {n : ℕ} {In Out Q₀ R₀ Q₁ R₁ Q R ιG : Type} {GSpec : ιG → Type}

/-- Absorbing `gCompSim D A` equals absorbing `A` first and then `D`. -/
theorem gAbsorbAdversary_gCompSim (C : Finset (Fin n)) (D : GlobalAdversary n Q₁ R₁ Q₀ R₀ GSpec)
    (A : GlobalAdversary n Q R Q₁ R₁ GSpec) (Z : GlobalEnvironment n In Out Q R GSpec) :
    gAbsorbAdversary C (gCompSim D A) Z = gAbsorbAdversary C D (gAbsorbAdversary C A Z) := by
  funext κ z
  simp only [gAbsorbAdversary, gCompSim, gLiftAdversary_comp, Machine.link_comp]

end GCompSim

/-! ### 2. Reachable `GlobalExec` caps, `GlobalProfile`, and computational emulation -/

namespace Computational

section Caps

variable {n : ℕ} {I O NQ NR Q R ιG : Type} {GSpec : ιG → Type}

/-- Reachable replies when a global-setup environment runs `A` internally via `gLiftAdversary`. -/
abbrev GlobalAdversaryCap {U V : Type} (party : WordPort (Fin n × I) (Option O))
    (net : WordPort U V) (control : WordPort Q R) (iG : WordInterface GSpec)
    (A : GlobalAdversary n Q R U V GSpec) (C : Finset (Fin n))
    (Z : GlobalEnvironment n I O Q R GSpec) : Prop :=
  ReplyCapOn (fun κ set => UC.gLiftAdversary (A κ set))
    ((WordInterface.exec party net).sum iG) ((WordInterface.exec party control).sum iG) C Z

/-- Reachable replies of `shareRight (routeCorrupt C (π κ C))` against `gAbsorbAdversary C A Z`. -/
abbrev GlobalProtocolCap (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    (iG : WordInterface GSpec) (π : GlobalProtocol n I O NQ NR GSpec)
    (A : GlobalExecAdversary n I O NQ NR Q R GSpec) (C : Finset (Fin n))
    (Z : GlobalEnvironment n I O Q R GSpec) : Prop :=
  ReplyCapOn (fun κ set => UC.shareRight (routeCorrupt set (π κ set)))
    iG ((WordInterface.exec party (WordPort.sum party net)).sum iG) C (gAbsorbAdversary C A Z)

/-- Reachable replies of `G` against the linked caller of `GlobalExec G π A C Z`. -/
abbrev GlobalSetupCap (iG : WordInterface GSpec) (G : GlobalSetup GSpec)
    (π : GlobalProtocol n I O NQ NR GSpec) (A : GlobalExecAdversary n I O NQ NR Q R GSpec)
    (C : Finset (Fin n)) (Z : GlobalEnvironment n I O Q R GSpec) : Prop :=
  ReplyCapOn (n := 0) (fun κ _ => G κ) WordInterface.empty iG ∅
    (fun κ z => (UC.shareRight (routeCorrupt C (π κ C))).link (gAbsorbAdversary C A Z κ z))

/-- Child-only global-setup tester absorbing `A` and the routed hybrid parent `ρ`. -/
abbrev gInnerTester {N B J K XQ XR : Type} (ρ : GlobalHybridProtocol n I O N B J K GSpec)
    (C : Finset (Fin n))
    (A : GlobalExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R GSpec)
    (Z : GlobalEnvironment n I O Q R GSpec) :
    GlobalEnvironment n J K (RoutedNetQ n J XQ) (RoutedNetR K XR) GSpec :=
  gAbsorbHybrid C ρ (gAbsorbAdversary C A Z)

/-- Reachable replies of the wrapped, routed global hybrid parent `ρ` after absorbing `A`. -/
abbrev GlobalParentCap {N B J K XQ XR : Type} (ρ : GlobalHybridProtocol n I O N B J K GSpec)
    (party : WordPort (Fin n × I) (Option O)) (raw : WordPort N B)
    (sub : WordPort (Fin n × J) (Option K)) (subNet : WordPort XQ XR) (iG : WordInterface GSpec)
    (A : GlobalExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R GSpec)
    (C : Finset (Fin n)) (Z : GlobalEnvironment n I O Q R GSpec) : Prop :=
  ReplyCapOn (fun κ set => UC.passRight (routeCorrupt set
      (UC.gHybridWrap (NQ := RoutedNetQ n J XQ) (NR := RoutedNetR K XR) (ρ κ set))))
    ((WordInterface.exec sub (WordPort.sum sub subNet)).sum iG)
    ((WordInterface.exec party (outerNetPort party raw sub subNet)).sum iG)
    C (gAbsorbAdversary C A Z)

/-- Combined reachable reply caps on all three links of `GlobalExec G π A C Z`. -/
structure GlobalExecCap (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    (control : WordPort Q R) (iG : WordInterface GSpec) (G : GlobalSetup GSpec)
    (π : GlobalProtocol n I O NQ NR GSpec) (A : GlobalExecAdversary n I O NQ NR Q R GSpec)
    (C : Finset (Fin n)) (Z : GlobalEnvironment n I O Q R GSpec) : Prop where
  /-- Reachable reply cap on the adversary–environment link. -/
  adversary : GlobalAdversaryCap party (WordPort.sum party net) control iG A C Z
  /-- Reachable reply cap on the routed protocol and pass-through setup link. -/
  protocol : GlobalProtocolCap party net iG π A C Z
  /-- Reachable reply cap on the shared global setup `G`. -/
  setup : GlobalSetupCap iG G π A C Z

/-- `gDummyAdversary` satisfies `GlobalAdversaryCap` unconditionally. -/
theorem globalAdversaryCap_dummy {U V : Type} (party : WordPort (Fin n × I) (Option O))
    (net : WordPort U V) (iG : WordInterface GSpec) (C : Finset (Fin n))
    (Z : GlobalEnvironment n I O U V GSpec) :
    GlobalAdversaryCap party net net iG (gDummyAdversary n U V GSpec) C Z :=
  ReplyCapOn.of_global Z C
    ((Machine.isReplyBounded_gDummyAdversary n net iG).gLiftAdversary (party := party))

/-- Reachable-only `GlobalAdversaryCap` for `gCompSim D A` (no `Machine.IsReplyBounded`). -/
theorem globalAdversaryCap_gCompSim {U₁ V₁ U₂ V₂ : Type}
    {party : WordPort (Fin n × I) (Option O)} {net₁ : WordPort U₁ V₁} {net₂ : WordPort U₂ V₂}
    {control : WordPort Q R} {iG : WordInterface GSpec}
    {D : GlobalAdversary n U₁ V₁ U₂ V₂ GSpec} {A : GlobalAdversary n Q R U₁ V₁ GSpec}
    {C : Finset (Fin n)} {Z : GlobalEnvironment n I O Q R GSpec}
    (hA : GlobalAdversaryCap party net₁ control iG A C Z)
    (hD : GlobalAdversaryCap party net₂ net₁ iG D C (gAbsorbAdversary C A Z)) :
    GlobalAdversaryCap party net₂ control iG (gCompSim D A) C Z := by
  simpa only [GlobalAdversaryCap, gCompSim, gLiftAdversary_comp] using hA.comp hD

/-- Assemble `GlobalExecCap` from an adversary cap and reachable-invariant bounds on `π` and `G`. -/
theorem GlobalExecCap.of_reachable {party : WordPort (Fin n × I) (Option O)} {net : WordPort NQ NR}
    {control : WordPort Q R} {iG : WordInterface GSpec} {G : GlobalSetup GSpec}
    {π : GlobalProtocol n I O NQ NR GSpec} {A : GlobalExecAdversary n I O NQ NR Q R GSpec}
    {C : Finset (Fin n)} {Z : GlobalEnvironment n I O Q R GSpec}
    (hA : GlobalAdversaryCap party (WordPort.sum party net) control iG A C Z)
    (hπ : Machine.IsReachableReplyBounded π iG (WordInterface.protocol party net))
    (hG : Machine.IsReachableReplyBounded (n := 0) (fun κ _ => G κ) WordInterface.empty iG) :
    GlobalExecCap party net control iG G π A C Z :=
  ⟨hA, hπ.routeCorrupt.shareRight.replyCapOn _ C, hG.replyCapOn _ ∅⟩

end Caps

/-- Global-setup counterpart of `Computational.Profile`. -/
structure GlobalProfile (n : ℕ) (I O NQ NR Q R : Type) {ιG : Type} (GSpec : ιG → Type) where
  /-- Encoding used to certify global-setup adversaries at this endpoint. -/
  network : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR)
  /-- Additional admission condition on the global-setup adversary family. -/
  adversary : GlobalExecAdversary n I O NQ NR Q R GSpec → Prop
  /-- Additional admission condition on a global-setup tester for this adversary and `C`. -/
  tester : GlobalExecAdversary n I O NQ NR Q R GSpec → Finset (Fin n) →
    GlobalEnvironment n I O Q R GSpec → Prop

namespace GlobalProfile

variable {n : ℕ} {I O NQ NR Q R ιG : Type} {GSpec : ιG → Type}
  (p : GlobalProfile n I O NQ NR Q R GSpec)
  (network : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR))
  (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR) (control : WordPort Q R)
  (iG : WordInterface GSpec) (G : GlobalSetup GSpec) (π : GlobalProtocol n I O NQ NR GSpec)
  (A : GlobalExecAdversary n I O NQ NR Q R GSpec) (C : Finset (Fin n))
  (Z : GlobalEnvironment n I O Q R GSpec)

/-- The global-setup adversary is strict PPT and satisfies `p.adversary`. -/
@[expose] def Eligible : Prop := A.IsPPT p.network control iG ∧ p.adversary A

/-- The global-setup environment is strict PPT and satisfies `p.tester A C Z`. -/
@[expose] def Tests : Prop := Z.IsPPT party control iG ∧ p.tester A C Z

/-- Unconstrained baseline global-setup profile imposing only strict PPT on participants. -/
@[expose] def all : GlobalProfile n I O NQ NR Q R GSpec :=
  ⟨network, fun _ => True, fun _ _ _ => True⟩

/-- Strengthen a profile by conjoining an adversary admission predicate. -/
@[expose] def andAdversary (P : GlobalExecAdversary n I O NQ NR Q R GSpec → Prop) :
    GlobalProfile n I O NQ NR Q R GSpec := { p with adversary := fun A => p.adversary A ∧ P A }

/-- Strengthen a profile by conjoining a tester admission predicate. -/
@[expose] def andTester (T : GlobalExecAdversary n I O NQ NR Q R GSpec → Finset (Fin n) →
      GlobalEnvironment n I O Q R GSpec → Prop) :
    GlobalProfile n I O NQ NR Q R GSpec :=
  { p with tester := fun A C Z => p.tester A C Z ∧ T A C Z }

/-- Strengthen a profile by requiring `GlobalAdversaryCap` on every admitted test. -/
@[expose] def withAdversaryCap : GlobalProfile n I O NQ NR Q R GSpec :=
  p.andTester fun A C Z => GlobalAdversaryCap party p.network control iG A C Z

/-- Canonical execution-capped global-setup profile for `(G, π)` (`#10521`, `#6043`). -/
@[expose] def execCut : GlobalProfile n I O NQ NR Q R GSpec :=
  ⟨WordPort.sum party net, fun _ => True, GlobalExecCap party net control iG G π⟩

/-- Eligibility under `GlobalProfile.all` is `GlobalAdversary.IsPPT`. -/
@[simp] theorem eligible_all_iff :
    (all (Q := Q) (R := R) network).Eligible control iG A ↔ A.IsPPT network control iG :=
  ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- Test admission under `GlobalProfile.all` is `GlobalEnvironment.IsPPT`. -/
@[simp] theorem tests_all_iff :
    (all (Q := Q) (R := R) network).Tests party control iG A C Z ↔ Z.IsPPT party control iG :=
  ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- Eligibility under `p.andAdversary P` decomposes into `p.Eligible` and `P`. -/
@[simp] theorem eligible_andAdversary_iff (P : GlobalExecAdversary n I O NQ NR Q R GSpec → Prop) :
    (p.andAdversary P).Eligible control iG A ↔ p.Eligible control iG A ∧ P A := and_assoc.symm

/-- Test admission under `p.andTester T` decomposes into `p.Tests` and `T`. -/
@[simp] theorem tests_andTester_iff (T : GlobalExecAdversary n I O NQ NR Q R GSpec →
      Finset (Fin n) → GlobalEnvironment n I O Q R GSpec → Prop) :
    (p.andTester T).Tests party control iG A C Z ↔ p.Tests party control iG A C Z ∧ T A C Z :=
  and_assoc.symm

/-- Test admission under `p.withAdversaryCap` adds `GlobalAdversaryCap`. -/
@[simp] theorem tests_withAdversaryCap_iff :
    (p.withAdversaryCap party control iG).Tests party control iG A C Z ↔
      p.Tests party control iG A C Z ∧ GlobalAdversaryCap party p.network control iG A C Z :=
  tests_andTester_iff p party control iG A C Z _

/-- Eligibility under `GlobalProfile.execCut` is `GlobalAdversary.IsPPT`. -/
@[simp] theorem eligible_execCut_iff :
    (execCut party net control iG G π).Eligible control iG A ↔
      A.IsPPT (WordPort.sum party net) control iG := ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- Test admission under `GlobalProfile.execCut` is `Z.IsPPT` and `GlobalExecCap`. -/
@[simp] theorem tests_execCut_iff :
    (execCut party net control iG G π).Tests party control iG A C Z ↔
      Z.IsPPT party control iG ∧ GlobalExecCap party net control iG G π A C Z := Iff.rfl

/-- `gDummyAdversary` is unconditionally eligible under `GlobalProfile.execCut`. -/
theorem execCut_eligible_dummy :
    (execCut party net (WordPort.sum party net) iG G π).Eligible (WordPort.sum party net) iG
      (gDummyAdversary n _ _ GSpec) :=
  ⟨GlobalAdversary.isPPT_gDummyAdversary n (WordPort.sum party net) iG, trivial⟩

/-- `gDummyAdversary` `execCut` admission reduces to `Z.IsPPT` plus protocol and setup caps. -/
theorem execCut_tests_dummy_iff
    (Z : GlobalEnvironment n I O (RoutedNetQ n I NQ) (RoutedNetR O NR) GSpec) :
    (execCut party net (WordPort.sum party net) iG G π).Tests party (WordPort.sum party net) iG
        (gDummyAdversary n _ _ GSpec) C Z ↔
      Z.IsPPT party (WordPort.sum party net) iG ∧
        GlobalProtocolCap party net iG π (gDummyAdversary n _ _ GSpec) C Z ∧
        GlobalSetupCap iG G π (gDummyAdversary n _ _ GSpec) C Z :=
  ⟨fun ⟨hZ, hc⟩ => ⟨hZ, hc.protocol, hc.setup⟩, fun ⟨hZ, hπ, hG⟩ =>
    ⟨hZ, ⟨globalAdversaryCap_dummy party (WordPort.sum party net) iG C Z, hπ, hG⟩⟩⟩

end GlobalProfile

private theorem close_of_eval_congr {x₁ x₂ y₁ y₂ : Run}
    (hx : ∀ κ z, (x₁ κ z).eval = (x₂ κ z).eval) (hy : ∀ κ z, (y₁ κ z).eval = (y₂ κ z).eval)
    (h : Close x₂ y₂) : Close x₁ y₁ := fun draw hdraw => by
  simpa only [sampled, hx, hy] using h draw hdraw

section Security

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ N₃ R₃ Q R ιG : Type} {GSpec : ιG → Type}

/-- Security of a designated global-setup simulator `S` for `A` sharing `G` and `iG`. -/
structure GlobalWitness (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (iG : WordInterface GSpec) (p : GlobalProfile n I O N₁ R₁ Q R GSpec)
    (t : GlobalProfile n I O N₂ R₂ Q R GSpec) (G : GlobalSetup GSpec)
    (π : GlobalProtocol n I O N₁ R₁ GSpec) (φ : GlobalProtocol n I O N₂ R₂ GSpec)
    (A : GlobalExecAdversary n I O N₁ R₁ Q R GSpec)
    (S : GlobalExecAdversary n I O N₂ R₂ Q R GSpec) : Prop where
  /-- The simulator qualifies as an adversary for the ideal endpoint. -/
  eligible : t.Eligible control iG S
  /-- Every admitted real test remains admitted with the simulator. -/
  carry : ∀ C Z, p.Tests party control iG A C Z → t.Tests party control iG S C Z
  /-- Every admitted real test has negligible distinguishing advantage on uniform PPT samplers. -/
  close : ∀ C Z, p.Tests party control iG A C Z →
    Close (GlobalExec G π A C Z) (GlobalExec G φ S C Z)

/-- Computational global-setup emulation: one simulator per eligible adversary, before `C`, `Z`. -/
@[expose] def GlobalEmulatesOn (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (iG : WordInterface GSpec) (p : GlobalProfile n I O N₁ R₁ Q R GSpec)
    (t : GlobalProfile n I O N₂ R₂ Q R GSpec) (G : GlobalSetup GSpec)
    (π : GlobalProtocol n I O N₁ R₁ GSpec) (φ : GlobalProtocol n I O N₂ R₂ GSpec) : Prop :=
  ∀ A, p.Eligible control iG A → ∃ S, GlobalWitness party control iG p t G π φ A S

/-- Execution-bounded computational global-setup emulation (mirroring `BoundedEmulation`). -/
structure GlobalBoundedEmulation (party : WordPort (Fin n × I) (Option O))
    (control : WordPort Q R) (realNet : WordPort N₁ R₁) (idealNet : WordPort N₂ R₂)
    (iG : WordInterface GSpec) (G : GlobalSetup GSpec)
    (π : GlobalProtocol n I O N₁ R₁ GSpec) (φ : GlobalProtocol n I O N₂ R₂ GSpec) : Prop where
  /-- Routing the party interface is polynomial time. -/
  routing : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n))
  /-- Strict-PPT efficiency of the shared global setup. -/
  setup : G.IsPPT iG
  /-- Strict-PPT efficiency of the real global-setup protocol. -/
  real : π.IsPPT party realNet iG
  /-- Strict-PPT efficiency of the ideal global-setup protocol. -/
  ideal : φ.IsPPT party idealNet iG
  /-- Emulation between matched `GlobalProfile.execCut` profiles. -/
  emulates : GlobalEmulatesOn party control iG
    (GlobalProfile.execCut party realNet control iG G π)
    (GlobalProfile.execCut party idealNet control iG G φ) G π φ

/-- Every global-setup protocol emulates itself on any profile using the identity simulator. -/
theorem GlobalEmulatesOn.refl (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (iG : WordInterface GSpec) (p : GlobalProfile n I O N₁ R₁ Q R GSpec)
    (G : GlobalSetup GSpec) (π : GlobalProtocol n I O N₁ R₁ GSpec) :
    GlobalEmulatesOn party control iG p p G π π :=
  fun A hA => ⟨A, ⟨hA, fun _ _ hz => hz, fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩⟩

variable {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
  {net₁ : WordPort N₁ R₁} {net₂ : WordPort N₂ R₂} {iG : WordInterface GSpec}
  {p p' : GlobalProfile n I O N₁ R₁ Q R GSpec} {t t' : GlobalProfile n I O N₂ R₂ Q R GSpec}
  {u : GlobalProfile n I O N₃ R₃ Q R GSpec} {G : GlobalSetup GSpec}
  {π π₁ : GlobalProtocol n I O N₁ R₁ GSpec} {φ π₂ : GlobalProtocol n I O N₂ R₂ GSpec}
  {π₃ : GlobalProtocol n I O N₃ R₃ GSpec} {A : GlobalExecAdversary n I O N₁ R₁ Q R GSpec}
  {S : GlobalExecAdversary n I O N₂ R₂ Q R GSpec} {T : GlobalExecAdversary n I O N₃ R₃ Q R GSpec}
  {D : GlobalExecAdversary n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁) GSpec}
  {C : Finset (Fin n)} {Z : GlobalEnvironment n I O Q R GSpec}

/-- Chain two designated global-setup simulations sharing `G`. -/
theorem GlobalWitness.trans (first : GlobalWitness party control iG p t G π₁ π₂ A S)
    (second : GlobalWitness party control iG t u G π₂ π₃ S T) :
    GlobalWitness party control iG p u G π₁ π₃ A T :=
  ⟨second.eligible, fun C Z hz => second.carry C Z (first.carry C Z hz), fun C Z hz =>
    Game.Indistinguishable.trans (first.close C Z hz) (second.close C Z (first.carry C Z hz))⟩

/-- Transitivity of `GlobalEmulatesOn` sharing `G`. -/
theorem GlobalEmulatesOn.trans (first : GlobalEmulatesOn party control iG p t G π₁ π₂)
    (second : GlobalEmulatesOn party control iG t u G π₂ π₃) :
    GlobalEmulatesOn party control iG p u G π₁ π₃ := fun A hA =>
  let ⟨_, w₁⟩ := first A hA
  let ⟨T, w₂⟩ := second _ w₁.eligible
  ⟨T, w₁.trans w₂⟩

/-- Monotonicity of `GlobalWitness` in its source and target profiles. -/
theorem GlobalWitness.mono (w : GlobalWitness party control iG p t G π φ A S)
    (htE : t.Eligible control iG S → t'.Eligible control iG S)
    (hpT : ∀ C Z, p'.Tests party control iG A C Z → p.Tests party control iG A C Z)
    (htT : ∀ C Z, p'.Tests party control iG A C Z →
      t.Tests party control iG S C Z → t'.Tests party control iG S C Z) :
    GlobalWitness party control iG p' t' G π φ A S :=
  ⟨htE w.eligible, fun C Z hz => htT C Z hz (w.carry C Z (hpT C Z hz)),
    fun C Z hz => w.close C Z (hpT C Z hz)⟩

/-- Monotonicity of `GlobalEmulatesOn`: contravariant on source, covariant on target. -/
theorem GlobalEmulatesOn.mono (h : GlobalEmulatesOn party control iG p t G π φ)
    (hpE : ∀ A, p'.Eligible control iG A → p.Eligible control iG A)
    (htE : ∀ S, t.Eligible control iG S → t'.Eligible control iG S)
    (hpT : ∀ A, p'.Eligible control iG A → ∀ C Z,
      p'.Tests party control iG A C Z → p.Tests party control iG A C Z)
    (htT : ∀ A S, p'.Eligible control iG A → t.Eligible control iG S → ∀ C Z,
      p'.Tests party control iG A C Z → t.Tests party control iG S C Z →
      t'.Tests party control iG S C Z) :
    GlobalEmulatesOn party control iG p' t' G π φ := fun A hA =>
  let ⟨S, w⟩ := h A (hpE A hA)
  ⟨S, w.mono (htE S) (hpT A hA) (htT A S hA w.eligible)⟩

/-- Closed untruncated `GlobalExec` strict-PPT law for any `GlobalProfile.execCut` interaction. -/
theorem isPPT_globalExec_of_execCut
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hG : G.IsPPT iG) (hπ : π.IsPPT party net₁ iG)
    (hA : (GlobalProfile.execCut party net₁ control iG G π).Eligible control iG A)
    (hZ : (GlobalProfile.execCut party net₁ control iG G π).Tests party control iG A C Z) :
    IsPPT encBool (fun κ z => GlobalExec G π A C Z κ z) :=
  isPPT_globalExec_of_reachable hparty hG hπ hA.1 hZ.1 C
    hZ.2.adversary hZ.2.protocol hZ.2.setup

/-- Closed untruncated `GlobalExec` strict-PPT law for `gCompSim D A`, requiring neither
`(gCompSim D A).IsPPT`, nor steadiness on `A`, nor `Machine.IsReplyBounded`. -/
theorem isPPT_globalExec_gCompSim_of_reachable
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hG : G.IsPPT iG) (hφ : φ.IsPPT party net₂ iG)
    (hD : D.IsPPT (WordPort.sum party net₂) (WordPort.sum party net₁) iG)
    (hA : A.IsPPT (WordPort.sum party net₁) control iG) (hZ : Z.IsPPT party control iG)
    (capA : GlobalAdversaryCap party (WordPort.sum party net₁) control iG A C Z)
    (capD : GlobalExecCap party net₂ (WordPort.sum party net₁) iG G φ D C
      (gAbsorbAdversary C A Z)) :
    IsPPT encBool (fun κ z => GlobalExec G φ (gCompSim D A) C Z κ z) :=
  (isPPT_globalExec_of_reachable hparty hG hφ hD (hZ.gAbsorbAdversary_of_reachable hA C capA) C
    capD.adversary capD.protocol capD.setup).congr fun κ z => by rw [gExec_gCompSim]

/-- One simulator serves all admitted tests, with both untruncated `GlobalExec` laws `IsPPT`. -/
theorem GlobalBoundedEmulation.exists_efficient_exec
    (h : GlobalBoundedEmulation party control net₁ net₂ iG G π φ)
    (A : GlobalExecAdversary n I O N₁ R₁ Q R GSpec)
    (hA : A.IsPPT (WordPort.sum party net₁) control iG) :
    ∃ S : GlobalExecAdversary n I O N₂ R₂ Q R GSpec,
      GlobalWitness party control iG (GlobalProfile.execCut party net₁ control iG G π)
        (GlobalProfile.execCut party net₂ control iG G φ) G π φ A S ∧
      ∀ C Z, (GlobalProfile.execCut party net₁ control iG G π).Tests party control iG A C Z →
        IsPPT encBool (fun κ z => GlobalExec G π A C Z κ z) ∧
        IsPPT encBool (fun κ z => GlobalExec G φ S C Z κ z) :=
  let ⟨S, w⟩ := h.emulates A ⟨hA, trivial⟩
  ⟨S, w, fun C Z hz =>
    ⟨isPPT_globalExec_of_execCut h.routing h.setup h.real ⟨hA, trivial⟩ hz,
      isPPT_globalExec_of_execCut h.routing h.setup h.ideal w.eligible (w.carry C Z hz)⟩⟩

/-! ### 3. Dummy-adversary equivalence and shared-setup `gCompose` composition -/

/-- Lift a designated global-setup dummy witness via `gCompSim D A` given caller-supplied resource
premises `hsim`, `habsorb`, and `hcarry`. -/
theorem GlobalWitness.of_dummy {rnet : WordPort (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {pDum : GlobalProfile n I O N₁ R₁ (RoutedNetQ n I N₁) (RoutedNetR O R₁) GSpec}
    {tDum : GlobalProfile n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁) GSpec}
    (child : GlobalWitness party rnet iG pDum tDum G π φ (gDummyAdversary n _ _ GSpec) D)
    (hsim : t.Eligible control iG (gCompSim D A))
    (habsorb : ∀ C Z, p.Tests party control iG A C Z →
      pDum.Tests party rnet iG (gDummyAdversary n _ _ GSpec) C (gAbsorbAdversary C A Z))
    (hcarry : ∀ C Z, p.Tests party control iG A C Z →
      tDum.Tests party rnet iG D C (gAbsorbAdversary C A Z) →
      t.Tests party control iG (gCompSim D A) C Z) :
    GlobalWitness party control iG p t G π φ A (gCompSim D A) :=
  ⟨hsim, fun C Z hz => hcarry C Z hz (child.carry C _ (habsorb C Z hz)), fun C Z hz =>
    close_of_eval_congr (fun _ _ => by rw [gExec_eq_gExec_dummy])
      (fun _ _ => by rw [gExec_gCompSim]) (child.close C _ (habsorb C Z hz))⟩

/-- Lift a `GlobalProfile.execCut` dummy witness to any strict-PPT `A` given only
`(gCompSim D A).IsPPT`; all three `GlobalExecCap` links transport automatically with no
`Machine.IsReplyBounded`. -/
theorem GlobalWitness.of_dummy_execCut
    (child : GlobalWitness party (WordPort.sum party net₁) iG
      (GlobalProfile.execCut party net₁ (WordPort.sum party net₁) iG G π)
      (GlobalProfile.execCut party net₂ (WordPort.sum party net₁) iG G φ)
      G π φ (gDummyAdversary n _ _ GSpec) D)
    (hA : A.IsPPT (WordPort.sum party net₁) control iG)
    (hsim : (gCompSim D A).IsPPT (WordPort.sum party net₂) control iG) :
    GlobalWitness party control iG (GlobalProfile.execCut party net₁ control iG G π)
      (GlobalProfile.execCut party net₂ control iG G φ) G π φ A (gCompSim D A) :=
  child.of_dummy ⟨hsim, trivial⟩
    (fun C Z ⟨hZ, hc⟩ => ⟨hZ.gAbsorbAdversary_of_reachable hA C hc.adversary,
      ⟨globalAdversaryCap_dummy party (WordPort.sum party net₁) iG C _,
        by simpa only [GlobalProtocolCap, gAbsorbAdversary_dummy] using hc.protocol,
        by simpa only [GlobalSetupCap, gAbsorbAdversary_dummy] using hc.setup⟩⟩)
    (fun C Z ⟨hZ, hc⟩ ⟨_, hD⟩ => ⟨hZ, ⟨globalAdversaryCap_gCompSim hc.adversary hD.adversary,
      by simpa only [GlobalProtocolCap, gAbsorbAdversary_gCompSim] using hD.protocol,
      by simpa only [GlobalSetupCap, gAbsorbAdversary_gCompSim] using hD.setup⟩⟩)

/-- Dummy-adversary equivalence for `GlobalSteadyAdversary` under `GlobalProfile.execCut` (word-port
static-corruption uniform strict-PPT model, not ITM GUC/EUC [CanettiDPW2007]; #5293 tracks removing
steadiness), with no `Machine.IsReplyBounded` on `G`, `π`, `φ`, or the simulator. -/
theorem globalEmulatesOn_steady_execCut_iff_dummy (party : WordPort (Fin n × I) (Option O))
    (net₁ : WordPort N₁ R₁) (net₂ : WordPort N₂ R₂) (iG : WordInterface GSpec)
    (G : GlobalSetup GSpec) (π : GlobalProtocol n I O N₁ R₁ GSpec)
    (φ : GlobalProtocol n I O N₂ R₂ GSpec) :
    (∀ (AQ AR : Type) (control : WordPort AQ AR),
      GlobalEmulatesOn party control iG
        ((GlobalProfile.execCut party net₁ control iG G π).andAdversary
          (GlobalSteadyAdversary (WordPort.sum party net₁) control iG))
        (GlobalProfile.execCut party net₂ control iG G φ) G π φ) ↔
    ∃ D, GlobalWitness party (WordPort.sum party net₁) iG
      (GlobalProfile.execCut party net₁ (WordPort.sum party net₁) iG G π)
      (GlobalProfile.execCut party net₂ (WordPort.sum party net₁) iG G φ)
      G π φ (gDummyAdversary n _ _ GSpec) D := by
  constructor
  · intro h
    obtain ⟨D, w⟩ := h _ _ (WordPort.sum party net₁) (gDummyAdversary n _ _ GSpec)
      ⟨GlobalAdversary.isPPT_gDummyAdversary n _ iG, trivial,
        globalSteadyAdversary_dummy n (WordPort.sum party net₁) iG⟩
    exact ⟨D, ⟨w.eligible, w.carry, w.close⟩⟩
  · rintro ⟨D, w⟩ AQ AR control A ⟨hA, _, hsteady⟩
    have w' := w.of_dummy_execCut hA (hsteady.isPPT_gCompSim w.eligible.1)
    exact ⟨gCompSim D A, ⟨w'.eligible, w'.carry, w'.close⟩⟩

/-- Lift a `GlobalProfile.execCut` dummy witness with a reachably reply-bounded, subsingleton-state
simulator `D` to unrestricted `GlobalProfile.execCut` emulation (no steadiness on `A`). -/
theorem GlobalWitness.emulatesOn_execCut_of_subsingleton
    (child : GlobalWitness party (WordPort.sum party net₁) iG
      (GlobalProfile.execCut party net₁ (WordPort.sum party net₁) iG G π)
      (GlobalProfile.execCut party net₂ (WordPort.sum party net₁) iG G φ)
      G π φ (gDummyAdversary n _ _ GSpec) D)
    (hDR : Machine.IsReachableReplyBounded D ((WordInterface.net (WordPort.sum party net₂)).sum iG)
      (WordInterface.net (WordPort.sum party net₁)))
    (hsub : ∀ κ C, Subsingleton (D κ C).State) (control : WordPort Q R) :
    GlobalEmulatesOn party control iG (GlobalProfile.execCut party net₁ control iG G π)
      (GlobalProfile.execCut party net₂ control iG G φ) G π φ := fun A ⟨hA, _⟩ =>
  ⟨gCompSim D A, child.of_dummy_execCut hA (hA.comp_of_replyBounded_subsingleton
    child.eligible.1.passRight (hDR.isReplyBounded_of_subsingleton hsub).passRight hsub)⟩

end Security

section OneChild

variable {n : ℕ} {I O N B J K XQ XR FQ FR Q R ιG : Type} {GSpec : ιG → Type}
  {G : GlobalSetup GSpec} {ρ : GlobalHybridProtocol n I O N B J K GSpec}
  {π σ : GlobalProtocol n J K XQ XR GSpec} {φ : GlobalProtocol n J K FQ FR GSpec}
  {D : GlobalExecAdversary n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR) GSpec}
  {party : WordPort (Fin n × I) (Option O)} {raw : WordPort N B}
  {sub : WordPort (Fin n × J) (Option K)} {subNet subNet₁ : WordPort XQ XR}
  {subNet₂ : WordPort FQ FR} {control : WordPort Q R} {iG : WordInterface GSpec}
  {A : GlobalExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R GSpec}
  {C : Finset (Fin n)} {Z : GlobalEnvironment n I O Q R GSpec}

/-- Absorbing a strict-PPT global adversary and hybrid parent preserves `GlobalEnvironment.IsPPT`
under reachable caps on both links. -/
theorem gInnerTester_ppt_of_cuts (hρ : ρ.IsPPT party raw sub iG)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hA : A.IsPPT (outerNetPort party raw sub subNet) control iG) (hZ : Z.IsPPT party control iG)
    (capA : GlobalAdversaryCap party (outerNetPort party raw sub subNet) control iG A C Z)
    (capρ : GlobalParentCap ρ party raw sub subNet iG A C Z) :
    (gInnerTester ρ C A Z).IsPPT sub (WordPort.sum sub subNet) iG :=
  (hZ.gAbsorbAdversary_of_reachable hA C capA).gAbsorbHybrid_of_reachable hparty hρ C capρ

/-- Lift a child dummy witness through `gCompose ρ` and outer adversary `A` (mirroring
`Computational.oneChildWitness`); `sim`, `absorb`, and `carry` are caller-supplied. -/
theorem gOneChildWitness {childControl : WordPort (RoutedNetQ n J XQ) (RoutedNetR K XR)}
    {p : GlobalProfile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R GSpec}
    {t : GlobalProfile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR) Q R GSpec}
    {px : GlobalProfile n J K XQ XR (RoutedNetQ n J XQ) (RoutedNetR K XR) GSpec}
    {pf : GlobalProfile n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR) GSpec}
    (child : GlobalWitness sub childControl iG px pf G π φ (gDummyAdversary n _ _ GSpec) D)
    (sim : t.Eligible control iG (gCompSim (gHybridSim D) A))
    (absorb : ∀ C Z, p.Tests party control iG A C Z →
      px.Tests sub childControl iG (gDummyAdversary n _ _ GSpec) C (gInnerTester ρ C A Z))
    (carry : ∀ C Z, p.Tests party control iG A C Z →
      pf.Tests sub childControl iG D C (gInnerTester ρ C A Z) →
      t.Tests party control iG (gCompSim (gHybridSim D) A) C Z) :
    GlobalWitness party control iG p t G (gCompose ρ π) (gCompose ρ φ)
      A (gCompSim (gHybridSim D) A) :=
  ⟨sim, fun C Z hz => carry C Z hz (child.carry C _ (absorb C Z hz)), fun C Z hz =>
    close_of_eval_congr (fun _ _ => by rw [gExec_eq_gExec_dummy, gExec_gCompose_dummy])
      (fun _ _ => by rw [gExec_gCompSim, eval_gExec_gCompose_gHybridSim])
      (child.close C _ (absorb C Z hz))⟩

private abbrev gParentWrap (C : Finset (Fin n)) (NQ NR : Type)
    (M : Machine (partySpec n J K ⊕ₒ GSpec) (protocolSpec n I O N B)) :=
  UC.passRight (routeCorrupt C
    (UC.gHybridWrap (NQ := RoutedNetQ n J NQ) (NR := RoutedNetR K NR) M))

/-- Reachable-only `GlobalProtocolCap` for `gCompose ρ σ` from parent and child caps. -/
theorem globalProtocolCap_gCompose (hρ : GlobalParentCap ρ party raw sub subNet iG A C Z)
    (hσ : GlobalProtocolCap sub subNet iG σ (gDummyAdversary n _ _ GSpec) C
      (gInnerTester ρ C A Z)) :
    GlobalProtocolCap party (WordPort.sum raw (WordPort.sum sub subNet)) iG
      (gCompose ρ σ) A C Z := by
  have hσ' : ReplyCapOn (fun κ set => UC.shareRight (routeCorrupt set (σ κ set))) iG
      ((WordInterface.exec sub (WordPort.sum sub subNet)).sum iG) C
      (fun κ z => (gParentWrap C XQ XR (ρ κ C)).link (gAbsorbAdversary C A Z κ z)) := by
    rw [GlobalProtocolCap, gAbsorbAdversary_dummy] at hσ
    exact hσ
  simpa only [GlobalProtocolCap, gCompose, routeCorrupt_comp, shareRight_comp_shareRight] using
    hρ.comp hσ'

/-- `GlobalSetupCap` for `gCompose ρ σ` equals `GlobalSetupCap` for `σ` on `gInnerTester`. -/
theorem globalSetupCap_gCompose_iff (iG : WordInterface GSpec) (G : GlobalSetup GSpec)
    (ρ : GlobalHybridProtocol n I O N B J K GSpec) (σ : GlobalProtocol n J K XQ XR GSpec)
    (A : GlobalExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R GSpec)
    (C : Finset (Fin n)) (Z : GlobalEnvironment n I O Q R GSpec) :
    GlobalSetupCap iG G (gCompose ρ σ) A C Z ↔
      GlobalSetupCap iG G σ (gDummyAdversary n _ _ GSpec) C (gInnerTester ρ C A Z) := by
  simp only [GlobalSetupCap, gCompose, routeCorrupt_comp, shareRight_comp_shareRight,
    Machine.link_comp, gAbsorbAdversary_dummy, gInnerTester, gAbsorbHybrid]

private theorem runFrom_gHybridSim_swap (C : Finset (Fin n))
    (M : Machine (partySpec n J K ⊕ₒ GSpec) (protocolSpec n I O N B))
    (S : Machine (netSpec (RoutedNetQ n J FQ) (RoutedNetR K FR) ⊕ₒ GSpec)
      (netSpec (RoutedNetQ n J XQ) (RoutedNetR K XR)))
    (prog : ProbOracleComp (execSpec n I O (RoutedNetQ n I (N ⊕ RoutedNetQ n J XQ))
      (RoutedNetR O (B ⊕ RoutedNetR K XR)) ⊕ₒ GSpec) Bool) (sρ : M.State) (sS : S.State) :
    Prod.fst <$> ((gLiftAdversary (n := n) (In := I) (Out := O)
        (gHybridSimMachine S)).comp (gParentWrap C FQ FR M)).runFrom prog (sS, sρ) =
      Prod.fst <$> ((gParentWrap C XQ XR M).comp
        (gLiftAdversary (n := n) (In := J) (Out := K) S)).runFrom prog (sρ, sS) := by
  have h := Machine.runFrom_map_state
    ((gLiftAdversary (n := n) (In := I) (Out := O)
      (gHybridSimMachine S)).comp (gParentWrap C FQ FR M))
    ((gParentWrap C XQ XR M).comp (gLiftAdversary (n := n) (In := J) (Out := K) S))
    Prod.swap (fun q ⟨s₁, s₂⟩ => handle_swap_g C M S q s₁ s₂) prog (sρ, sS)
  exact (congrArg (Prod.fst <$> ·) h).trans (Functor.map_map _ _ _)

/-- Swapping `gHybridSim D` past the wrapped parent `ρ` preserves `GlobalProtocolCap` on `φ`. -/
theorem globalProtocolCap_gHybridSim_swap_iff (sub : WordPort (Fin n × J) (Option K))
    (subNet₂ : WordPort FQ FR) (iG : WordInterface GSpec)
    (ρ : GlobalHybridProtocol n I O N B J K GSpec) (φ : GlobalProtocol n J K FQ FR GSpec)
    (D : GlobalExecAdversary n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR) GSpec)
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n I O (RoutedNetQ n I (N ⊕ RoutedNetQ n J XQ))
      (RoutedNetR O (B ⊕ RoutedNetR K XR)) GSpec) :
    GlobalProtocolCap sub subNet₂ iG φ (gDummyAdversary n _ _ GSpec) C
        (gInnerTester ρ C (gHybridSim D) Z) ↔
      GlobalProtocolCap sub subNet₂ iG φ D C (gAbsorbHybrid C ρ Z) := by
  refine exists_congr fun _ => and_congr_right fun _ => forall_congr' fun e =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [gAbsorbAdversary_dummy]
  simp only [gInnerTester, gAbsorbHybrid, gAbsorbAdversary, gHybridSim, ← Machine.link_comp]
  simp only [Machine.link, Machine.comp, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
    bind_assoc, pure_bind, RepliesFitOn.bind_sample_iff]
  exact forall₂_comm.trans (forall₂_congr fun sS _ => forall₂_congr fun sρ _ =>
    Eq.to_iff (congrArg (fun p => RepliesFitOn _ _ _ _ _ _ p _ _)
      (runFrom_gHybridSim_swap C (ρ e.secParam C) (D e.secParam C) (Z e.secParam e.aux) sρ sS)))

/-- `GlobalSetupCap` for `(gCompose ρ φ, gHybridSim D)` matches `(φ, D)` on `gAbsorbHybrid`. -/
theorem globalSetupCap_gCompose_gHybridSim_iff (iG : WordInterface GSpec) (G : GlobalSetup GSpec)
    (ρ : GlobalHybridProtocol n I O N B J K GSpec) (φ : GlobalProtocol n J K FQ FR GSpec)
    (D : GlobalExecAdversary n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR) GSpec)
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n I O (RoutedNetQ n I (N ⊕ RoutedNetQ n J XQ))
      (RoutedNetR O (B ⊕ RoutedNetR K XR)) GSpec) :
    GlobalSetupCap iG G (gCompose ρ φ) (gHybridSim D) C Z ↔
      GlobalSetupCap iG G φ D C (gAbsorbHybrid C ρ Z) := by
  refine exists_congr fun _ => and_congr_right fun _ => forall_congr' fun e =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  let Pφ := UC.shareRight (routeCorrupt C (φ e.secParam C))
  simp only [gCompose, routeCorrupt_comp, shareRight_comp_shareRight, Machine.link_comp,
    gAbsorbHybrid, gAbsorbAdversary, gHybridSim]
  rw [← Machine.link_comp (gLiftAdversary (gHybridSimMachine (D e.secParam C))),
    ← Machine.link_comp (gParentWrap C XQ XR (ρ e.secParam C))]
  change RepliesFitOn _ _ _ _ _ _ (Pφ.link (Machine.link _ _)) _ _ ↔
    RepliesFitOn _ _ _ _ _ _ (Pφ.link (Machine.link _ _)) _ _
  simp only [Machine.link, Machine.comp, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
    bind_assoc, pure_bind, Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind,
    RepliesFitOn.bind_sample_iff]
  exact forall₂_congr fun sφ _ => forall₂_comm.trans (forall₂_congr fun sS _ =>
    forall₂_congr fun sρ _ => Eq.to_iff (congrArg
      (fun p => RepliesFitOn _ _ _ _ _ _ (Prod.fst <$> Pφ.runFrom p sφ) _ _)
      (runFrom_gHybridSim_swap C (ρ e.secParam C) (D e.secParam C) (Z e.secParam e.aux) sρ sS)))

/-- Shared-setup `gCompose` dummy witness into `GlobalProfile.execCut` from caller-supplied
reachable cuts (no `Machine.IsReplyBounded` or `Machine.IsReachableReplyBounded`). Ideal child
protocol and setup caps are derived automatically; `gComposeDummyWitness_execCut_of_reachable`
discharges all cuts from reachable invariants on `ρ`, `π`, and `D`. -/
theorem gComposeDummyWitness_execCut_of_cuts
    {p : GlobalProfile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR)
      (RoutedNetQ n I (N ⊕ RoutedNetQ n J XQ)) (RoutedNetR O (B ⊕ RoutedNetR K XR)) GSpec}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw sub iG)
    (child : GlobalWitness sub (WordPort.sum sub subNet₁) iG
      (GlobalProfile.execCut sub subNet₁ (WordPort.sum sub subNet₁) iG G π)
      (GlobalProfile.execCut sub subNet₂ (WordPort.sum sub subNet₁) iG G φ)
      G π φ (gDummyAdversary n _ _ GSpec) D)
    (hsetup : ∀ C Z, p.Tests party (outerNetPort party raw sub subNet₁) iG
        (gDummyAdversary n _ _ GSpec) C Z →
      GlobalSetupCap iG G (gCompose ρ π) (gDummyAdversary n _ _ GSpec) C Z)
    (hcapρ₁ : ∀ C Z, p.Tests party (outerNetPort party raw sub subNet₁) iG
        (gDummyAdversary n _ _ GSpec) C Z →
      GlobalParentCap ρ party raw sub subNet₁ iG (gDummyAdversary n _ _ GSpec) C Z)
    (hcapρ₂ : ∀ C Z, p.Tests party (outerNetPort party raw sub subNet₁) iG
        (gDummyAdversary n _ _ GSpec) C Z →
      GlobalParentCap ρ party raw sub subNet₂ iG (gHybridSim D) C Z)
    (hcapπ : ∀ C Z, p.Tests party (outerNetPort party raw sub subNet₁) iG
        (gDummyAdversary n _ _ GSpec) C Z →
      GlobalProtocolCap sub subNet₁ iG π (gDummyAdversary n _ _ GSpec) C (gAbsorbHybrid C ρ Z))
    (hcapHS : ∀ C Z, p.Tests party (outerNetPort party raw sub subNet₁) iG
        (gDummyAdversary n _ _ GSpec) C Z →
      GlobalAdversaryCap party (outerNetPort party raw sub subNet₂)
        (outerNetPort party raw sub subNet₁) iG (gHybridSim D) C Z) :
    GlobalWitness party (outerNetPort party raw sub subNet₁) iG p
      (GlobalProfile.execCut party (WordPort.sum raw (WordPort.sum sub subNet₂))
        (outerNetPort party raw sub subNet₁) iG G (gCompose ρ φ))
      G (gCompose ρ π) (gCompose ρ φ) (gDummyAdversary n _ _ GSpec) (gHybridSim D) := by
  have habs : ∀ C Z, p.Tests party (outerNetPort party raw sub subNet₁) iG
        (gDummyAdversary n _ _ GSpec) C Z →
      (GlobalProfile.execCut sub subNet₁ (WordPort.sum sub subNet₁) iG G π).Tests
        sub (WordPort.sum sub subNet₁) iG (gDummyAdversary n _ _ GSpec) C (gAbsorbHybrid C ρ Z) :=
    fun C Z hz => by
      have hρZ := hcapρ₁ C Z hz
      rw [GlobalParentCap, gAbsorbAdversary_dummy] at hρZ
      have hGZ := (globalSetupCap_gCompose_iff iG G ρ π _ C Z).mp (hsetup C Z hz)
      rw [gInnerTester, gAbsorbAdversary_dummy] at hGZ
      exact ⟨hz.1.gAbsorbHybrid_of_reachable hparty hρ C hρZ,
        ⟨globalAdversaryCap_dummy sub (WordPort.sum sub subNet₁) iG C _, hcapπ C Z hz, hGZ⟩⟩
  refine ⟨⟨child.eligible.1.gHybridSim party raw, trivial⟩, fun C Z hz => ?_, fun C Z hz =>
    close_of_eval_congr (fun _ _ => by rw [gExec_gCompose_dummy])
      (eval_gExec_gCompose_gHybridSim G ρ φ D C Z) (child.close C _ (habs C Z hz))⟩
  obtain ⟨_, hD⟩ := child.carry C _ (habs C Z hz)
  exact ⟨hz.1, ⟨hcapHS C Z hz, globalProtocolCap_gCompose (hcapρ₂ C Z hz)
      ((globalProtocolCap_gHybridSim_swap_iff sub subNet₂ iG ρ φ D C Z).mpr hD.protocol),
    (globalSetupCap_gCompose_gHybridSim_iff iG G ρ φ D C Z).mpr hD.setup⟩⟩

/-- Shared-setup `gCompose` dummy witness between matched `GlobalProfile.execCut` profiles under
`Machine.IsReachableReplyBounded` on `ρ`, `π`, and `D` (no `Machine.IsReplyBounded` anywhere, and no
reply-bound assumption on `G` or `φ` beyond `child` and the source `execCut`). -/
theorem gComposeDummyWitness_execCut_of_reachable
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw sub iG)
    (hρR : Machine.IsReachableReplyBounded ρ ((WordInterface.net sub).sum iG)
      (WordInterface.protocol party raw))
    (hπR : Machine.IsReachableReplyBounded π iG (WordInterface.protocol sub subNet₁))
    (hDR : Machine.IsReachableReplyBounded D ((WordInterface.net (WordPort.sum sub subNet₂)).sum iG)
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (child : GlobalWitness sub (WordPort.sum sub subNet₁) iG
      (GlobalProfile.execCut sub subNet₁ (WordPort.sum sub subNet₁) iG G π)
      (GlobalProfile.execCut sub subNet₂ (WordPort.sum sub subNet₁) iG G φ)
      G π φ (gDummyAdversary n _ _ GSpec) D) :
    GlobalWitness party (outerNetPort party raw sub subNet₁) iG
      (GlobalProfile.execCut party (WordPort.sum raw (WordPort.sum sub subNet₁))
        (outerNetPort party raw sub subNet₁) iG G (gCompose ρ π))
      (GlobalProfile.execCut party (WordPort.sum raw (WordPort.sum sub subNet₂))
        (outerNetPort party raw sub subNet₁) iG G (gCompose ρ φ))
      G (gCompose ρ π) (gCompose ρ φ) (gDummyAdversary n _ _ GSpec) (gHybridSim D) :=
  gComposeDummyWitness_execCut_of_cuts hparty hρ child (fun _ _ hz => hz.2.setup)
    (fun C _ _ =>
      (hρR.gHybridWrap (nq := WordPort.sum sub subNet₁)).routeCorrupt.passRight.replyCapOn _ C)
    (fun C _ _ =>
      (hρR.gHybridWrap (nq := WordPort.sum sub subNet₂)).routeCorrupt.passRight.replyCapOn _ C)
    (fun C _ _ => hπR.routeCorrupt.shareRight.replyCapOn _ C)
    (fun C Z _ => (hDR.gHybridSim party raw).gLiftAdversary.replyCapOn Z C)

/-- Single-session shared-setup `gCompose` composition into `GlobalProfile.execCut` for every
`GlobalSteadyAdversary` over any control port (word-port model, not ITM GUC [CanettiDPW2007];
#5293 tracks removing steadiness), using only `Machine.IsReachableReplyBounded` on `ρ`, `π`, `D`. -/
theorem gCompose_steady_execCut_of_reachable
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw sub iG)
    (hρR : Machine.IsReachableReplyBounded ρ ((WordInterface.net sub).sum iG)
      (WordInterface.protocol party raw))
    (hπR : Machine.IsReachableReplyBounded π iG (WordInterface.protocol sub subNet₁))
    (hDR : Machine.IsReachableReplyBounded D ((WordInterface.net (WordPort.sum sub subNet₂)).sum iG)
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (child : GlobalWitness sub (WordPort.sum sub subNet₁) iG
      (GlobalProfile.execCut sub subNet₁ (WordPort.sum sub subNet₁) iG G π)
      (GlobalProfile.execCut sub subNet₂ (WordPort.sum sub subNet₁) iG G φ)
      G π φ (gDummyAdversary n _ _ GSpec) D)
    (control : WordPort Q R) :
    GlobalEmulatesOn party control iG
      ((GlobalProfile.execCut party (WordPort.sum raw (WordPort.sum sub subNet₁))
          control iG G (gCompose ρ π)).andAdversary
        (GlobalSteadyAdversary (outerNetPort party raw sub subNet₁) control iG))
      (GlobalProfile.execCut party (WordPort.sum raw (WordPort.sum sub subNet₂))
        control iG G (gCompose ρ φ))
      G (gCompose ρ π) (gCompose ρ φ) :=
  (globalEmulatesOn_steady_execCut_iff_dummy party (WordPort.sum raw (WordPort.sum sub subNet₁))
    (WordPort.sum raw (WordPort.sum sub subNet₂)) iG G (gCompose ρ π) (gCompose ρ φ)).mpr
    ⟨gHybridSim D, gComposeDummyWitness_execCut_of_reachable hparty hρ hρR hπR hDR child⟩
    Q R control

/-- Closed untruncated `GlobalExec` strict-PPT law for `gCompose ρ π` under reachable cuts, without
requiring `(gCompose ρ π).IsPPT` or `Machine.IsReplyBounded`. -/
theorem isPPT_globalExec_gCompose_of_cuts
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsub : ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hG : G.IsPPT iG) (hρ : ρ.IsPPT party raw sub iG) (hπ : π.IsPPT sub subNet iG)
    (hA : A.IsPPT (outerNetPort party raw sub subNet) control iG) (hZ : Z.IsPPT party control iG)
    (capA : GlobalAdversaryCap party (outerNetPort party raw sub subNet) control iG A C Z)
    (capρ : GlobalParentCap ρ party raw sub subNet iG A C Z)
    (capπ : GlobalProtocolCap sub subNet iG π (gDummyAdversary n _ _ GSpec) C
      (gInnerTester ρ C A Z))
    (capG : GlobalSetupCap iG G (gCompose ρ π) A C Z) :
    IsPPT encBool (fun κ z => GlobalExec G (gCompose ρ π) A C Z κ z) :=
  (isPPT_globalExec_of_reachable hsub hG hπ
    (GlobalAdversary.isPPT_gDummyAdversary n (WordPort.sum sub subNet) iG)
    (gInnerTester_ppt_of_cuts hρ hparty hA hZ capA capρ) C
    (globalAdversaryCap_dummy sub (WordPort.sum sub subNet) iG C _) capπ
    ((globalSetupCap_gCompose_iff iG G ρ π A C Z).mp capG)).congr
    fun κ z => by rw [gExec_eq_gExec_dummy G (gCompose ρ π) A C Z κ z, gExec_gCompose_dummy]

/-- Closed `GlobalExec` strict-PPT law for `GlobalExec G (gCompose ρ φ) (gCompSim (gHybridSim D) A)`
under reachable cuts, without `(gCompose ρ φ).IsPPT`, `(gCompSim (gHybridSim D) A).IsPPT`, or
`Machine.IsReplyBounded`. -/
theorem isPPT_globalExec_gCompose_sim_of_cuts
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsub : ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hG : G.IsPPT iG) (hρ : ρ.IsPPT party raw sub iG) (hφ : φ.IsPPT sub subNet₂ iG)
    (hD : D.IsPPT (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁) iG)
    (hA : A.IsPPT (outerNetPort party raw sub subNet₁) control iG) (hZ : Z.IsPPT party control iG)
    (capA : GlobalAdversaryCap party (outerNetPort party raw sub subNet₁) control iG A C Z)
    (capρ : GlobalParentCap ρ party raw sub subNet₁ iG A C Z)
    (capD : GlobalExecCap sub subNet₂ (WordPort.sum sub subNet₁) iG G φ D C
      (gInnerTester ρ C A Z)) :
    IsPPT encBool (fun κ z => GlobalExec G (gCompose ρ φ) (gCompSim (gHybridSim D) A) C Z κ z) :=
  (isPPT_globalExec_of_reachable hsub hG hφ hD
    (gInnerTester_ppt_of_cuts hρ hparty hA hZ capA capρ) C
    capD.adversary capD.protocol capD.setup).congr
    fun _ _ => by rw [gExec_gCompSim, eval_gExec_gCompose_gHybridSim]

end OneChild

end Computational

/-! ### 4. Sharp `#10521` global-setup echo-doubling separations -/

section EchoDouble

variable {n : ℕ} {In Out NetQ NetR NQ NR AdvQ AdvR ιG : Type} {GSpec : ιG → Type}

private theorem isPPTFamily_echoDouble {ιI : Type} {I : ιI → Type} (iI : WordInterface I) :
    Machine.IsPPTFamily (n := n)
      (fun _ _ =>
        { State := PUnit, init := pure PUnit.unit
          handle := fun (w : List Bool) _ => pure (w ++ w, PUnit.unit) })
      iI (WordInterface.net (WordPort.ofDecoder Decoder.bits Decoder.bits)) := by
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := by
      simp only [punitWordCodec, map_pure]
      realize_ppt
    handle := ?_
    normalize := by realize_ppt [punitWordCodec]
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩
  have hdbl : ComputableInPolyTime
      (fun (⟨_, ⟨_, w⟩, _⟩ : PPTParam n × (Unit × List Bool) × List Bool) =>
        (w ++ w, ([] : List Bool)))
      (encHandlerCall (encPPTParam n) (encFinite Unit) encBits) (encProd encBits encBits) := by
    unfold encHandlerCall
    realize_ppt
  exact hdbl.isOraclePPTOn.congr fun _ _ _ _ => rfl

private theorem isOraclePPTOn_echoLoop {ιE : Type} {E : ιE → Type} (iE : WordInterface E)
    (ch : iE.Channel) (step : List Bool → ProbOracleComp E (List Bool))
    (hstepEq : ∀ (b : ℕ) (w : List Bool), ProbOracleComp.lowerWith iE b (step w) =
      List.take b <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool) (ch, w)) :
    IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool fun e : EnvParam =>
      ProbOracleComp.lowerWith iE e.replyBound
        (OracleComp.iterate (e.secParam + 1) step [true] >>= fun _ => pure true) := by
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep := IsOraclePPTOn.query_take (Operation := iE.Channel) ch
    (.snd encEnvParam encBits) (limit := fun p : EnvParam × List Bool => p.1.replyBound)
    (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (stateEncoding := encBits)
    (step := fun (e : EnvParam) (w : List Bool) => List.take e.replyBound <$>
      ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool) (ch, w))
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (ComputableInPolyTime.const [true])
    hstep (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length) (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    map_eq_bind_pure_comp, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate]
  exact (hstepEq e.replyBound w).symm

private theorem echoLoop_repliesFitOn_iff {ιI ιE State : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E} {M : Machine I E} {b L : ℕ}
    {o : iI.Channel × List Bool → StateT State PMF (List Bool)}
    (qOf : List Bool → ιE) (toBits : ∀ w, E (qOf w) → List Bool)
    (ofBits : ∀ w, List Bool → E (qOf w)) (hto : ∀ w u, toBits w (ofBits w u) = u)
    (hlen : ∀ w u, (iE.reply (qOf w) (ofBits w u)).length = u.length)
    (hM : ∀ w s, (M.handle (qOf w)).run s = pure (ofBits w (w ++ w), s))
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State) (sO : State) :
    RepliesFitOn M iI iE b L o
      (OracleComp.iterate k (fun u => toBits u <$> ProbOracleComp.query (qOf u)) w >>=
        fun _ => pure true) s sO ↔ 2 ^ k * w.length ≤ L := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc, bind_map_left]
    have hrun : ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith iI b ((M.handle (qOf w)).run s)) sO =
        PMF.pure ((ofBits w (w ++ w), s), sO) := by
      rw [hM, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
    have hstep : RepliesFitOn M iI iE b L o (ProbOracleComp.query (qOf w) >>= fun r =>
          OracleComp.iterate k (fun u => toBits u <$> ProbOracleComp.query (qOf u)) (toBits w r) >>=
            fun _ => pure true) s sO ↔
        (w ++ w).length ≤ L ∧ RepliesFitOn M iI iE b L o
          (OracleComp.iterate k (fun u => toBits u <$> ProbOracleComp.query (qOf u)) (w ++ w) >>=
            fun _ => pure true) s sO := by
      refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => .query (fun x hx => ?_) (fun x hx => ?_)⟩
      · cases h with
        | query fits next =>
          have hm : ((ofBits w (w ++ w), s), sO) ∈ _ :=
            hrun.symm ▸ (PMF.mem_support_pure_iff _ _).mpr rfl
          exact ⟨hlen w (w ++ w) ▸ fits _ hm,
            by simpa only [PFunctor.FreeM.pure_bind, hto] using next _ hm⟩
      · rw [hrun, PMF.mem_support_pure_iff] at hx
        subst hx
        exact (hlen w (w ++ w)).le.trans h1
      · rw [hrun, PMF.mem_support_pure_iff] at hx
        subst hx
        simpa only [PFunctor.FreeM.pure_bind, hto] using h2
    rw [hstep]
    rcases k.eq_zero_or_pos with rfl | hk'
    · simp only [OracleComp.iterate_zero, pure_bind, List.length_append, Nat.zero_add, pow_one,
        two_mul, and_iff_left_iff_imp]
      exact fun _ => .pure true s sO
    · rw [ih hk' (w ++ w), List.length_append, ← two_mul, ← mul_assoc, ← pow_succ,
        and_iff_right_iff_imp]
      intro hbig
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos k)
      exact (Nat.mul_le_mul_right w.length hpow).trans hbig

private theorem not_computable_ge_two_pow {cap : EnvParam → ℕ}
    (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (hge : ∀ κ : ℕ, 2 ^ (κ + 1) ≤ cap ⟨κ, 0, []⟩) : False := by
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  have h2 := hge κ
  rw [pow_succ] at h2
  omega

/-- Stateless global-setup adversary doubling every control-port bitstring (`#10521`). -/
@[expose] def gEchoDoubleAdv (n : ℕ) (NetQ NetR : Type) (GSpec : ιG → Type) :
    GlobalAdversary n (List Bool) (List Bool) NetQ NetR GSpec := fun _ _ =>
  { State := PUnit, init := pure PUnit.unit, handle := fun w _ => pure (w ++ w, PUnit.unit) }

/-- Global-setup environment feeding control-port replies back for `κ + 1` rounds (`#10521`). -/
@[expose] def gEchoFeedbackEnv (n : ℕ) (In Out : Type) (GSpec : ιG → Type) :
    GlobalEnvironment n In Out (List Bool) (List Bool) GSpec := fun κ _ =>
  OracleComp.iterate (κ + 1) (fun w => ProbOracleComp.query
    (spec := execSpec n In Out (List Bool) (List Bool) ⊕ₒ GSpec) (.inl (.inr w))) [true] >>=
    fun _ => pure true

/-- `gEchoDoubleAdv` is uniform strict PPT over any network port and shared setup interface. -/
theorem gEchoDoubleAdv_isPPT (n : ℕ) (net : WordPort NetQ NetR) (iG : WordInterface GSpec) :
    (gEchoDoubleAdv n NetQ NetR GSpec).IsPPT net
      (WordPort.ofDecoder Decoder.bits Decoder.bits) iG :=
  isPPTFamily_echoDouble ((WordInterface.net net).sum iG)

/-- `gEchoFeedbackEnv` is uniform strict PPT over any party port and shared setup interface. -/
theorem gEchoFeedbackEnv_isPPT (party : WordPort (Fin n × In) (Option Out))
    (iG : WordInterface GSpec) :
    (gEchoFeedbackEnv n In Out GSpec).IsPPT party
      (WordPort.ofDecoder Decoder.bits Decoder.bits) iG :=
  isOraclePPTOn_echoLoop
    ((WordInterface.exec party (WordPort.ofDecoder Decoder.bits Decoder.bits)).sum iG)
    (.inl (.inr ())) _ fun _ _ => ProbOracleComp.simulate_query _ _

/-- Exact reply-cap threshold for `(gEchoDoubleAdv, gEchoFeedbackEnv)`: `2 ^ (κ + 1) ≤ L`. -/
theorem gEchoDouble_repliesFitOn_iff {State : Type} (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NetQ NetR) (iG : WordInterface GSpec) (κ b L : ℕ) (C : Finset (Fin n))
    (z : List Bool) (o : ((WordInterface.exec party net).sum iG).Channel × List Bool →
      StateT State PMF (List Bool)) (sO : State) :
    RepliesFitOn (gLiftAdversary (gEchoDoubleAdv n NetQ NetR GSpec κ C))
      ((WordInterface.exec party net).sum iG)
      ((WordInterface.exec party (WordPort.ofDecoder Decoder.bits Decoder.bits)).sum iG)
      b L o (gEchoFeedbackEnv n In Out GSpec κ z) PUnit.unit sO ↔ 2 ^ (κ + 1) ≤ L := by
  simpa only [gEchoFeedbackEnv, id_map', List.length_singleton, mul_one] using
    echoLoop_repliesFitOn_iff
      (M := gLiftAdversary (n := n) (In := In) (Out := Out)
        (gEchoDoubleAdv n NetQ NetR GSpec κ C))
      (iI := (WordInterface.exec party net).sum iG)
      (iE := (WordInterface.exec party (WordPort.ofDecoder Decoder.bits Decoder.bits)).sum iG)
      (b := b) (L := L) (o := o) (fun w => .inl (.inr w)) (fun _ r => r) (fun _ r => r)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ ⟨⟩ => rfl)
      (κ + 1) κ.succ_pos [true] PUnit.unit sO

/-- `(gEchoDoubleAdv, gEchoFeedbackEnv)` violates `Computational.GlobalAdversaryCap` (`#10521`). -/
theorem not_globalAdversaryCap_gEchoDouble (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NetQ NetR) (iG : WordInterface GSpec) (C : Finset (Fin n)) :
    ¬ Computational.GlobalAdversaryCap party net (WordPort.ofDecoder Decoder.bits Decoder.bits) iG
        (gEchoDoubleAdv n NetQ NetR GSpec) C (gEchoFeedbackEnv n In Out GSpec) := by
  rintro ⟨cap, hcap, hreach⟩
  exact not_computable_ge_two_pow hcap fun κ =>
    (gEchoDouble_repliesFitOn_iff party net iG κ 0 (cap ⟨κ, 0, []⟩) C []
      (fun _ => (pure [] : StateT PUnit PMF (List Bool))) PUnit.unit).mp
      (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit PUnit.unit (by
        change PUnit.unit ∈ (ProbComp.eval (pure PUnit.unit)).support
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff]))

/-- Control-port `#10521` separation: `gEchoDoubleAdv` is `execCut`-eligible and `GlobalProfile.all`
admits `gEchoFeedbackEnv`, while `GlobalProfile.execCut` rejects the pair. -/
theorem gEchoDouble_execCut_separation (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NQ NR) (iG : WordInterface GSpec) (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NQ NR GSpec) (C : Finset (Fin n)) :
    let ctl := WordPort.ofDecoder Decoder.bits Decoder.bits
    let A := gEchoDoubleAdv n (RoutedNetQ n In NQ) (RoutedNetR Out NR) GSpec
    let Z := gEchoFeedbackEnv n In Out GSpec
    (Computational.GlobalProfile.execCut party net ctl iG G π).Eligible ctl iG A ∧
      (Computational.GlobalProfile.all (WordPort.sum party net)).Tests party ctl iG A C Z ∧
      ¬ (Computational.GlobalProfile.execCut party net ctl iG G π).Tests party ctl iG A C Z :=
  ⟨⟨gEchoDoubleAdv_isPPT n (WordPort.sum party net) iG, trivial⟩,
    ⟨gEchoFeedbackEnv_isPPT party iG, trivial⟩,
    fun h => not_globalAdversaryCap_gEchoDouble party (WordPort.sum party net) iG C h.2.adversary⟩

/-- Stateless shared global setup doubling every bitstring query (`#10521`). -/
@[expose] def gEchoDoubleSetup : GlobalSetup (netSpec (List Bool) (List Bool)) := fun _ =>
  { State := PUnit, init := pure PUnit.unit, handle := fun w _ => pure (w ++ w, PUnit.unit) }

/-- Global-setup environment feeding direct setup replies back for `κ + 1` rounds (`#10521`). -/
@[expose] def gSetupEchoFeedbackEnv (n : ℕ) (In Out AdvQ AdvR : Type) :
    GlobalEnvironment n In Out AdvQ AdvR (netSpec (List Bool) (List Bool)) := fun κ _ =>
  OracleComp.iterate (κ + 1) (fun w => ProbOracleComp.query
    (spec := execSpec n In Out AdvQ AdvR ⊕ₒ netSpec (List Bool) (List Bool)) (.inr w)) [true] >>=
    fun _ => pure true

/-- `gEchoDoubleSetup` is uniform strict PPT on the raw bitstring word interface. -/
theorem gEchoDoubleSetup_isPPT :
    gEchoDoubleSetup.IsPPT (WordInterface.net (WordPort.ofDecoder Decoder.bits Decoder.bits)) :=
  isPPTFamily_echoDouble (n := 0) WordInterface.empty

/-- `gSetupEchoFeedbackEnv` is uniform strict PPT over any party and control ports. -/
theorem gSetupEchoFeedbackEnv_isPPT (party : WordPort (Fin n × In) (Option Out))
    (control : WordPort AdvQ AdvR) :
    (gSetupEchoFeedbackEnv n In Out AdvQ AdvR).IsPPT party control
      (WordInterface.net (WordPort.ofDecoder Decoder.bits Decoder.bits)) :=
  isOraclePPTOn_echoLoop ((WordInterface.exec party control).sum
      (WordInterface.net (WordPort.ofDecoder Decoder.bits Decoder.bits)))
    (.inr ()) _ fun _ _ => ProbOracleComp.simulate_query _ _

/-- Direct shared-setup echo-doubling violates `Computational.GlobalSetupCap` (`#10521`). -/
theorem not_globalSetupCap_gEchoDoubleSetup
    (π : GlobalProtocol n In Out NQ NR (netSpec (List Bool) (List Bool))) (C : Finset (Fin n)) :
    ¬ Computational.GlobalSetupCap
        (WordInterface.net (WordPort.ofDecoder Decoder.bits Decoder.bits))
        gEchoDoubleSetup π (gDummyAdversary n _ _ _) C
        (gSetupEchoFeedbackEnv n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) := by
  rintro ⟨cap, hcap, hreach⟩
  have hfwd : ∀ {ιE : Type} {E : ιE → Type} (M : Machine (netSpec (List Bool) (List Bool)) E)
      (k : ℕ) (w : List Bool) (s : (shareRight M).State),
      Prod.fst <$> (shareRight M).runFrom (OracleComp.iterate k (fun u => ProbOracleComp.query
          (spec := E ⊕ₒ netSpec (List Bool) (List Bool)) (.inr u)) w >>= fun _ => pure true) s =
        OracleComp.iterate k (fun u => ProbOracleComp.query
          (spec := netSpec (List Bool) (List Bool)) u) w >>= fun _ => pure true := by
    intro ιE E M k
    induction k with
    | zero =>
      intro _ _
      rw [OracleComp.iterate_zero, OracleComp.iterate_zero, pure_bind, pure_bind]
      rfl
    | succ k ih =>
      intro w s
      rw [OracleComp.iterate_succ_bind, bind_assoc, Machine.runFrom_bind, Machine.runFrom_query]
      change Prod.fst <$> ((StateT.lift (ProbOracleComp.query w)).run s >>= _) = _
      rw [StateT.run_lift, bind_assoc, map_bind, OracleComp.iterate_succ_bind, bind_assoc]
      exact bind_congr fun r => by simpa only [pure_bind] using ih r s
  refine not_computable_ge_two_pow hcap fun κ => ?_
  obtain ⟨sπ, hsπ⟩ := (shareRight (routeCorrupt C (π κ C))).init.eval.support_nonempty
  have hfit := hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit PUnit.unit (by
    change PUnit.unit ∈ (ProbComp.eval (pure PUnit.unit)).support
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff])
  rw [gAbsorbAdversary_dummy] at hfit
  have hfit' := (RepliesFitOn.bind_sample_iff.mp hfit) sπ hsπ
  dsimp only at hfit'
  rw [gSetupEchoFeedbackEnv, hfwd] at hfit'
  have hiff := echoLoop_repliesFitOn_iff (M := gEchoDoubleSetup κ) (iI := WordInterface.empty)
    (iE := WordInterface.net (WordPort.ofDecoder Decoder.bits Decoder.bits)) (b := 0)
    (L := cap ⟨κ, 0, []⟩) (o := fun _ => (pure [] : StateT PUnit PMF (List Bool)))
    (fun u => u) (fun _ r => r) (fun _ r => r) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ ⟨⟩ => rfl) (κ + 1) κ.succ_pos [true] PUnit.unit PUnit.unit
  simpa only [id_map', List.length_singleton, mul_one] using
    hiff.mp (by simpa only [id_map'] using hfit')

/-- Direct setup `#10521` separation: `GlobalSetupCap` is independent of the other two caps. -/
theorem gEchoDoubleSetup_execCut_separation (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NQ NR) (π : GlobalProtocol n In Out NQ NR (netSpec (List Bool) (List Bool)))
    (hπR : Machine.IsReachableReplyBounded π
      (WordInterface.net (WordPort.ofDecoder Decoder.bits Decoder.bits))
      (WordInterface.protocol party net)) (C : Finset (Fin n)) :
    let iG := WordInterface.net (WordPort.ofDecoder Decoder.bits Decoder.bits)
    let ctl := WordPort.sum party net
    let D := gDummyAdversary n (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (netSpec (List Bool) (List Bool))
    let Z := gSetupEchoFeedbackEnv n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)
    (Computational.GlobalProfile.execCut party net ctl iG gEchoDoubleSetup π).Eligible ctl iG D ∧
      ((Computational.GlobalProfile.all ctl).withAdversaryCap party ctl iG).Tests
        party ctl iG D C Z ∧
      Computational.GlobalProtocolCap party net iG π D C Z ∧
      ¬ (Computational.GlobalProfile.execCut party net ctl iG gEchoDoubleSetup π).Tests
        party ctl iG D C Z :=
  let iG := WordInterface.net (WordPort.ofDecoder Decoder.bits Decoder.bits)
  ⟨Computational.GlobalProfile.execCut_eligible_dummy party net iG gEchoDoubleSetup π,
    ⟨gSetupEchoFeedbackEnv_isPPT party (WordPort.sum party net), trivial,
      Computational.globalAdversaryCap_dummy party (WordPort.sum party net) iG C _⟩,
    hπR.routeCorrupt.shareRight.replyCapOn _ C,
    fun h => not_globalSetupCap_gEchoDoubleSetup π C h.2.setup⟩

end EchoDouble

/-! ### 5. Inline boundary, non-vacuity, and separation witnesses -/

section BoundaryWitnesses
open Computational
open scoped NNReal

private abbrev bwBits := WordPort.ofDecoder Decoder.bits Decoder.bits
private abbrev bwUnit := WordPort.ofDecoder Decoder.unit Decoder.unit
private abbrev bwBool := WordPort.ofDecoder Decoder.unit Decoder.bool
private abbrev bwParty : WordPort (Fin 1 × Unit) (Option Unit) := WordPort.party bwUnit
private abbrev bwBitsI := WordInterface.net bwBits
private def bwLatch : GlobalSetup (netSpec (List Bool) (List Bool)) :=
  fun _ => ⟨List Bool, pure [], fun _ s => pure (s, s)⟩
private def bwSilent : GlobalProtocol 1 Unit Unit Unit Unit (netSpec (List Bool) (List Bool)) :=
  fun _ _ => ⟨PUnit, pure .unit, fun | .inl _ => pure none | .inr _ => pure ()⟩

private theorem bwLatch_isPPT : bwLatch.IsPPT bwBitsI := by
  have hs : ComputableInPolyTime (fun x : PPTParam 0 × (Unit × List Bool) × List Bool =>
      (x.2.2, x.2.2)) (encHandlerCall (encPPTParam 0) (encFinite Unit) encBits)
      (encProd encBits encBits) := by
    unfold encHandlerCall
    realize_ppt
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
      simp only [bwLatch, map_pure]
      rfl
    handle := hs.isOraclePPTOn.congr fun _ _ _ _ => rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun _ _ => 0, growth_poly := PolyBounded.const 0
    preserve := fun _ ⟨⟨⟩, _⟩ _ _ hr => by
      obtain ⟨_, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      cases OracleComp.eq_of_mem_supportWith_pure hy
      exact le_rfl }⟩

private theorem bwLatch_isReachable :
    Machine.IsReachableReplyBounded (n := 0) (fun κ _ => bwLatch κ) WordInterface.empty bwBitsI :=
  ⟨fun _ => 0, fun _ (s : List Bool) => s = [], PolyBounded.const 0,
    fun _ => by
      dsimp only [bwLatch]
      intro _ hs
      exact (PMF.mem_support_pure_iff _ _).mp (by rwa [ProbComp.eval_pure] at hs),
    fun _ _ => by
      dsimp only [bwLatch]
      rintro _ rfl _ hx
      rw [StateT.run, ProbOracleComp.lowerWith_pure] at hx
      cases OracleComp.eq_of_mem_supportWith_pure hx
      exact ⟨le_rfl, rfl⟩⟩

private theorem bwSilent_isPPT : bwSilent.IsPPT bwParty bwUnit bwBitsI := by
  let iOut := WordInterface.protocol bwParty bwUnit
  have htag : ComputableInPolyTime (fun x : PPTParam 1 × (iOut.Channel × List Bool) × List Bool =>
      x.2.1.1) (encHandlerCall (encPPTParam 1) (encFinite iOut.Channel) encBits)
      (encFinite iOut.Channel) := by
    unfold encHandlerCall
    fun_prop
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
      simp only [bwSilent, map_pure]
      rfl
    handle := (IsOraclePPTOn.finite_cases (branch := fun ch _ =>
        pure (if ch.isLeft then bwParty.reply none else [], ([] : List Bool))) htag
      fun _ => (ComputableInPolyTime.const _).isOraclePPTOn).congr
        fun ⟨_, ⟨ch, _⟩, _⟩ _ _ _ => by rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
    normalize := by realize_ppt [punitWordCodec]
    growth := fun _ _ => 0, growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hr => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact le_rfl }⟩

private theorem bwSilent_isReachable :
    Machine.IsReachableReplyBounded bwSilent bwBitsI (WordInterface.protocol bwParty bwUnit) :=
  Machine.IsReplyBounded.isReachableReplyBounded ⟨fun _ => 1, PolyBounded.const 1,
    fun _ q _ ⟨r, _⟩ _ => by
      rcases q with _ | ⟨⟩
      · change (bwParty.reply r).length ≤ 1
        rcases r with _ | ⟨⟨⟩⟩ <;> decide
      · exact Nat.zero_le 1⟩

private theorem bwCoinDist_isPPT {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (coinDistinguisherEnv (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT
      (WordPort.party bwBool) adv (WordInterface.net bwBool) := by
  let party := WordPort.party (n := 1) bwBool
  let iE := (WordInterface.exec party adv).sum (WordInterface.net bwBool)
  have hq (q : (Fin 1 × Unit ⊕ AdvQ) ⊕ Unit) := iE.isOraclePPTOn_lowerWith_query
    (input := encEnvParam) (query := fun _ => q) (limit := EnvParam.replyBound)
    (.const _) (.const _) (by fun_prop)
  let decOut : (EnvParam × List Bool) → List Bool → Bool := fun pair wG =>
    decide (party.replyDecoder.decode pair.2 = some (Decoder.bool.decode wG))
  have hpost : ComputableInPolyTime (fun p : (EnvParam × List Bool) × List Bool => decOut p.1 p.2)
      (encProd (encProd encEnvParam encBits) encBits) encBool := by
    have := party.replyDecoder.computableInPolyTime
    have := Decoder.bool.computableInPolyTime
    unfold decOut
    realize_ppt [party, WordPort.party, bwBool, WordPort.ofDecoder]
  have hdecP (r : Option Bool) :
      party.replyDecoder.decode (iE.reply (.inl (.inl ((0 : Fin 1), ()))) r) = r :=
    party.replyDecoder.decode_enc r
  have hdecG (b : Bool) : Decoder.bool.decode (iE.reply (.inr ()) b) = b :=
    Decoder.bool.decode_enc b
  refine ((hq (.inl (.inl ((0 : Fin 1), ())))).bind_with (second := fun e wP => decOut (e, wP) <$>
      (iE.reply (.inr ()) <$> ProbOracleComp.lowerWith iE e.replyBound (ProbOracleComp.query
        (spec := execSpec 1 Unit Bool AdvQ AdvR ⊕ₒ netSpec Unit Bool) (.inr ()))))
    (((hq (.inr ())).preprocess (.fst encEnvParam encBits)).map_with (f := decOut) hpost)).congr
    fun _ _ _ _ => ?_
  simp only [decOut, coinDistinguisherEnv, iE, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_apply, hdecP, hdecG]
  rfl

/- Sharp `#10521` control-port threshold (`2 ^ (κ + 1)` vs `2 ^ (κ + 1) - 1`); `gEchoDoubleAdv` is
`GlobalSteadyAdversary` and admitted by `GlobalProfile.all`, yet rejected by `execCut`. -/
private example (κ : ℕ) (C : Finset (Fin 1)) :
    let rU := WordPort.sum bwParty bwUnit
    let A := gEchoDoubleAdv 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit)
      (netSpec (List Bool) (List Bool))
    let Z := gEchoFeedbackEnv 1 Unit Unit (netSpec (List Bool) (List Bool))
    let iI := (WordInterface.exec bwParty rU).sum bwBitsI
    let iE := (WordInterface.exec bwParty bwBits).sum bwBitsI
    let o : iI.Channel × List Bool → StateT PUnit PMF (List Bool) := fun _ => pure []
    GlobalSteadyAdversary rU bwBits bwBitsI A ∧
      (GlobalProfile.all rU).Tests bwParty bwBits bwBitsI A C Z ∧
      RepliesFitOn (gLiftAdversary (A κ C)) iI iE 0 (2 ^ (κ + 1)) o (Z κ []) .unit .unit ∧
      ¬ RepliesFitOn (gLiftAdversary (A κ C)) iI iE 0 (2 ^ (κ + 1) - 1) o (Z κ []) .unit .unit ∧
      ¬ (GlobalProfile.execCut bwParty bwUnit bwBits bwBitsI bwLatch bwSilent).Tests
        bwParty bwBits bwBitsI A C Z := by
  intro rU A Z iI iE o
  obtain ⟨_, hAll, hRej⟩ := gEchoDouble_execCut_separation bwParty bwUnit bwBitsI bwLatch bwSilent C
  have hpos : 0 < 2 ^ (κ + 1) := Nat.two_pow_pos (κ + 1)
  refine ⟨⟨let ⟨c⟩ := gEchoDoubleAdv_isPPT 1 rU bwBitsI
      c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit.{1}),
    ⟨fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩⟩, hAll,
    (gEchoDouble_repliesFitOn_iff bwParty rU bwBitsI κ 0 _ C [] o .unit).mpr le_rfl, fun h => ?_,
    hRej⟩
  have := (gEchoDouble_repliesFitOn_iff bwParty rU bwBitsI κ 0 _ C [] o .unit).mp h
  omega

/- Direct-setup boundary: `bwLatch` fails `Machine.IsReplyBounded` yet gives a closed `IsPPT`
`GlobalExec` against `gSetupEchoFeedbackEnv`; `gEchoDoubleSetup` fails only `GlobalSetupCap`. -/
private example (C : Finset (Fin 1)) :
    let ctl := WordPort.sum bwParty bwUnit
    let D := gDummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit)
      (netSpec (List Bool) (List Bool))
    let Z := gSetupEchoFeedbackEnv 1 Unit Unit (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit)
    ¬ Machine.IsReplyBounded (n := 0) (fun κ _ => bwLatch κ) WordInterface.empty bwBitsI ∧
      IsPPT encBool (fun κ z => GlobalExec bwLatch bwSilent D C Z κ z) ∧
      ((GlobalProfile.all ctl).withAdversaryCap bwParty ctl bwBitsI).Tests bwParty ctl bwBitsI
        D C Z ∧
      GlobalProtocolCap bwParty bwUnit bwBitsI bwSilent D C Z ∧
      ¬ (GlobalProfile.execCut bwParty bwUnit ctl bwBitsI gEchoDoubleSetup bwSilent).Tests
        bwParty ctl bwBitsI D C Z := by
  intro ctl D Z
  obtain ⟨_, hW, hP, hR⟩ := gEchoDoubleSetup_execCut_separation bwParty bwUnit bwSilent
    bwSilent_isReachable C
  refine ⟨fun ⟨bound, _, hle⟩ => ?_,
    isPPT_globalExec_of_execCut (WordPort.computable_partyIndex bwUnit) bwLatch_isPPT bwSilent_isPPT
      (GlobalProfile.execCut_eligible_dummy bwParty bwUnit bwBitsI bwLatch bwSilent)
      ⟨gSetupEchoFeedbackEnv_isPPT bwParty ctl, GlobalExecCap.of_reachable
        (globalAdversaryCap_dummy bwParty ctl bwBitsI C Z) bwSilent_isReachable
        bwLatch_isReachable⟩, hW, hP, hR⟩
  let big := List.replicate (bound ⟨0, 0, ∅⟩ + 1) false
  have h : big.length ≤ bound ⟨0, 0, ∅⟩ := hle ⟨0, 0, ∅⟩ [] big (big, big) (by
    change (big, big) ∈ OracleComp.supportWith (fun _ => Set.univ)
      (ProbOracleComp.lowerWith WordInterface.empty 0 (pure (big, big)))
    simp only [ProbOracleComp.lowerWith_pure, OracleComp.supportWith_pure, Set.mem_singleton_iff])
  simp only [big, List.length_replicate] at h
  omega

/- Positive non-vacuity of `GlobalBoundedEmulation` and closed `gCompose` `IsPPT` laws over
`bwLatch` (not `IsReplyBounded`) with parent `Machine.id` querying both subroutine and setup. -/
private example (C : Finset (Fin 1)) :
    let rU := WordPort.sum bwParty bwUnit
    let oU := outerNetPort bwParty bwBits bwParty bwUnit
    let ρ : GlobalHybridProtocol 1 Unit Unit (List Bool) (List Bool) Unit Unit
        (netSpec (List Bool) (List Bool)) :=
      fun _ _ => Machine.id (partySpec 1 Unit Unit ⊕ₒ netSpec (List Bool) (List Bool))
    let pC := GlobalProfile.execCut bwParty (WordPort.sum bwBits rU) oU bwBitsI bwLatch
      (gCompose ρ bwSilent)
    let A := gDummyAdversary 1 _ _ (netSpec (List Bool) (List Bool))
    let Z := gSetupEchoFeedbackEnv 1 Unit Unit _ _
    GlobalBoundedEmulation bwParty rU bwUnit bwUnit bwBitsI bwLatch bwSilent bwSilent ∧
      GlobalEmulatesOn bwParty oU bwBitsI (pC.andAdversary (GlobalSteadyAdversary oU oU bwBitsI))
        pC bwLatch (gCompose ρ bwSilent) (gCompose ρ bwSilent) ∧
      IsPPT encBool (fun κ z => GlobalExec bwLatch (gCompose ρ bwSilent) A C Z κ z) ∧
      IsPPT encBool (fun κ z => GlobalExec bwLatch (gCompose ρ bwSilent)
        (gCompSim (gHybridSim (gDummyAdversary 1 _ _ _)) A) C Z κ z) := by
  intro rU oU ρ pC A Z
  have hp := WordPort.computable_partyIndex (n := 1) bwUnit
  have hρ : ρ.IsPPT bwParty bwBits bwParty bwBitsI := Machine.isPPTFamily_id _
  have hρR := (Machine.isReplyBounded_id (n := 1)
    ((WordInterface.net bwParty).sum bwBitsI)).isReachableReplyBounded
  have hD := GlobalAdversary.isPPT_gDummyAdversary 1 rU bwBitsI
  have hA := GlobalAdversary.isPPT_gDummyAdversary 1 oU bwBitsI
  have hZ := gSetupEchoFeedbackEnv_isPPT bwParty oU
  have capA := globalAdversaryCap_dummy bwParty oU bwBitsI C Z
  have capρ := (hρR.gHybridWrap (nq := rU)).routeCorrupt.passRight.replyCapOn
    (gAbsorbAdversary C A Z) C
  exact ⟨⟨hp, bwLatch_isPPT, bwSilent_isPPT, bwSilent_isPPT,
      GlobalEmulatesOn.refl bwParty rU bwBitsI _ bwLatch bwSilent⟩,
    gCompose_steady_execCut_of_reachable hp hρ hρR bwSilent_isReachable
      (Machine.isReplyBounded_gDummyAdversary 1 rU bwBitsI).isReachableReplyBounded
      ⟨⟨hD, trivial⟩, fun _ _ hz => hz, fun _ _ _ => Close.of_eval_eq fun _ _ => rfl⟩ oU,
    isPPT_globalExec_gCompose_of_cuts hp hp bwLatch_isPPT hρ bwSilent_isPPT hA hZ capA capρ
      (bwSilent_isReachable.routeCorrupt.shareRight.replyCapOn _ C)
      (bwLatch_isReachable.replyCapOn _ ∅),
    isPPT_globalExec_gCompose_sim_of_cuts hp hp bwLatch_isPPT hρ bwSilent_isPPT hD hA hZ capA capρ
      (GlobalExecCap.of_reachable (globalAdversaryCap_dummy bwParty rU bwBitsI C _)
        bwSilent_isReachable bwLatch_isReachable)⟩

/- Non-programmability refutation: `coinReaderProto` fails to emulate
`indepCoinFunc.toGlobalProtocol` over `coinSetup` even against `GlobalSteadyAdversary`. -/
private example :
    let party := WordPort.party (n := 1) bwBool
    let iG := WordInterface.net bwBool
    let rU := WordPort.sum party bwUnit
    ¬ GlobalEmulatesOn party rU iG
        ((GlobalProfile.execCut party bwUnit rU iG coinSetup coinReaderProto).andAdversary
          (GlobalSteadyAdversary rU rU iG))
        (GlobalProfile.execCut party bwBool rU iG coinSetup indepCoinFunc.toGlobalProtocol)
        coinSetup coinReaderProto indepCoinFunc.toGlobalProtocol := by
  intro party iG rU hEm
  have hπR : Machine.IsReachableReplyBounded coinReaderProto iG
      (WordInterface.protocol party bwUnit) :=
    Machine.IsReplyBounded.isReachableReplyBounded ⟨fun _ => 2, PolyBounded.const 2,
      fun _ q _ ⟨r, _⟩ _ => by
        rcases q with _ | ⟨⟩
        · change (party.reply r).length ≤ 2
          rcases r with _ | (_ | _) <;> decide
        · exact Nat.zero_le 2⟩
  have hGR : Machine.IsReachableReplyBounded (n := 0) (fun κ _ => coinSetup κ)
      WordInterface.empty iG :=
    Machine.IsReplyBounded.isReachableReplyBounded ⟨fun _ => 1, PolyBounded.const 1,
      fun _ _ _ ⟨b, _⟩ _ => by cases b <;> exact le_rfl⟩
  obtain ⟨S, w⟩ := hEm (gDummyAdversary 1 _ _ _)
    ⟨GlobalAdversary.isPPT_gDummyAdversary 1 rU iG, trivial, globalSteadyAdversary_dummy 1 rU iG⟩
  have hneg := w.close ∅ coinDistinguisherEnv ⟨bwCoinDist_isPPT rU, GlobalExecCap.of_reachable
      (globalAdversaryCap_dummy party rU iG ∅ coinDistinguisherEnv) hπR hGR⟩
    (fun _ => pure []) (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have heq : (fun κ => Game.advantage
      (sampled (GlobalExec coinSetup coinReaderProto (gDummyAdversary 1 _ _ _) ∅
        coinDistinguisherEnv) (fun _ => pure []) κ)
      (sampled (GlobalExec coinSetup indepCoinFunc.toGlobalProtocol S ∅
        coinDistinguisherEnv) (fun _ => pure []) κ)) = fun _ => (1 / 2 : ℝ≥0) := funext fun κ => by
    simp only [sampled, ProbComp.eval_pure, PMF.pure_bind]
    exact gAdvantage_coinSetup_eq_half S κ []
  rw [heq] at hneg
  obtain ⟨m, hm⟩ := (negligible_iff _).mp hneg 0 (1 / 2 : ℝ≥0) (half_pos one_pos)
  exact lt_irrefl _ (by simpa only [pow_zero, one_mul] using hm m le_rfl)

end BoundaryWitnesses

end Cslib.Crypto.Protocols.UC
