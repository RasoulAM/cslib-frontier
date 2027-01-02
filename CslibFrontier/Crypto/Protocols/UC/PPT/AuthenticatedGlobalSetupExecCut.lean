/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AuthenticatedGlobalSetupExecCut.Views
public import CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetupExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.AuthenticatedGlobalSetupExecCut.Internal

/-!
# Execution-capped computational UC with authenticated global setup

Original library infrastructure (no cited theorem) toward #6043 and #10521: lifts authenticated
shared global-setup UC (`GlobalSetup.Authenticated`, `GlobalSetup.AuthenticatedConcrete`) into
execution-capped computational UC (`PPT.GlobalSetupExecCut`), reusing `Computational.GlobalProfile`,
`Computational.GlobalWitness`, and `Computational.GlobalEmulatesOn` directly. Word-port views,
`PolySet`, `stampedInterface`, `IsAccessRouted`, and `IsOutsideEnv` are publicly re-exported from
`AuthenticatedGlobalSetupExecCut.Views`.

## Model and scope

Fixed party count `n`, static corruption sets `C : Finset (Fin n)`, static position reservations
`D E : Set I` with ownership map `owner : I → Option (Fin n)` (`none` is never delegated),
single-session `GlobalPort.compose`, pull-based communication, and one live shared
`GlobalSetup (Stamped I B)` wired directly to the environment without adversary or simulator
interposition. `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers,
not non-uniform advice. Every profile, emulation, composition, closed `IsPPT`, and
`GlobalWitness.of_authWithinCalls` theorem holds for an arbitrary `WordInterface (Stamped I B)` and
arbitrary `D`, `E`, and `owner` (including empty or infinite sets).

Concrete finite-control runtime-budget profiles for `GlobalSetup` stay tracked in #11047, and
removing `GlobalSteadyAdversary` for arbitrary stateful-callee `Machine.comp` stays tracked in
#5293. No equivalence is claimed to the ITM GUC/EUC model of [CanettiDPW2007] (ePrint 2006/432,
§2.2.2–§2.2.4, pp. 15–22) or [Canetti2020].

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.GlobalProfile.withAuth`, `GlobalProfile.authExecCut`,
  `AuthGlobalBoundedEmulation`: authenticated execution-capped profiles and bounded emulation
  bundle.

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.GlobalExecCap.replyCapOn_gExecMachine`,
  `isPPT_routeAccess_authCompSim`, `isPPT_routeAccess_authHybridSim`,
  `isPPT_bindTarget_compose_of_subsingleton`, `isPPT_globalExec_of_authExecCut`,
  `isPPT_globalExec_authCompSim_of_reachable`, `isPPT_globalExec_authCompose_of_cuts`,
  `isPPT_globalExec_authCompose_sim_of_cuts`, `AuthGlobalBoundedEmulation.exists_efficient_exec`:
  cap composition, simulator/composite certificates, and closed untruncated `GlobalExec` `IsPPT`.
* `Cslib.Crypto.Protocols.UC.Computational.GlobalWitness.of_dummy_authExecCut`,
  `authEmulatesOn_steady_execCut_iff_dummy`, `GlobalWitness.authEmulatesOn_execCut_of_subsingleton`,
  `GlobalWitness.auth_application`, `authComposeDummyWitness_execCut_of_cuts`,
  `authComposeDummyWitness_execCut_of_reachable`, `authCompose_steady_execCut_of_reachable`,
  `authCompose_children_steady_execCut_of_reachable`, `authCompose_execCut_of_subsingleton`:
  asymptotic dummy-adversary, application-boundary, and disjoint-reservation composition.
* `Cslib.Crypto.Protocols.UC.Computational.GlobalWitness.of_authWithinCalls`:
  statistical-to-computational bridge.
* `Cslib.Crypto.Protocols.UC.Computational.authEchoDouble_execCut_separation`,
  `authSetupEchoDouble_execCut_separation`, `authBoundedEmulation_tagWrite_tagIdle`,
  `not_globalEmulatesOn_execCut_tagWrite_tagIdle`, `not_authCompose_execCut_overlap`:
  sharp #10521 echo-doubling and reservation-isolation separations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: model context only.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (full version ePrint 2006/432, October 3, 2007, §2.2.2–§2.2.4,
  pp. 15–22; published TCC 2007 LNCS 4392 pagination not inspected): model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM GlobalPort AuthGlobalExecCut.Internal
open scoped NNReal

/-! ### 1. `GlobalProfile.authExecCut`, `AuthGlobalBoundedEmulation`, and closed `IsPPT` laws -/

/-- Compose the three links of `GlobalExecCap` into a single `ReplyCapOn` for `gExecMachine`. -/
theorem GlobalExecCap.replyCapOn_gExecMachine {n : ℕ} {In Out NQ NR AQ AR ιG : Type}
    {GSpec : ιG → Type} {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NQ NR}
    {control : WordPort AQ AR} {iG : WordInterface GSpec} {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NQ NR GSpec} {A : GlobalExecAdversary n In Out NQ NR AQ AR GSpec}
    {C : Finset (Fin n)} {Z : GlobalEnvironment n In Out AQ AR GSpec}
    (h : GlobalExecCap party net control iG G π A C Z) :
    ReplyCapOn (gExecMachine G π A) WordInterface.empty
      ((WordInterface.exec party control).sum iG) C Z := by
  obtain ⟨cap, hcap, hf⟩ := h.setup
  refine (h.adversary.comp h.protocol).comp ⟨cap, hcap, fun e St o sO s0 hs0 => ?_⟩
  simpa only [Machine.link_comp, gAbsorbAdversary] using hf e St o sO s0 hs0

section Profiles

variable {I Q : Type} {B : Q → Type} {n : ℕ} {In Out NQ NR AQ AR : Type}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR) (control : WordPort AQ AR)
  (iG : WordInterface (Stamped I B)) (G : GlobalSetup (Stamped I B))
  (D : Set I) (owner : I → Option (Fin n)) (π : GlobalProtocol n In Out NQ NR (Inside D B))

/-- Restrict any `GlobalProfile` over `Stamped I B` to `IsAccessRouted` adversaries and
`IsOutsideEnv` environments for static reservation `D` and ownership map `owner`. -/
@[expose] def GlobalProfile.withAuth (p : GlobalProfile n In Out NQ NR AQ AR (Stamped I B))
    (D : Set I) (owner : I → Option (Fin n)) : GlobalProfile n In Out NQ NR AQ AR (Stamped I B) :=
  (p.andAdversary (IsAccessRouted D owner)).andTester fun _ C Z => IsOutsideEnv D owner C Z

/-- Canonical execution-capped authenticated global-setup profile for `(G, D, owner, π)`. -/
@[expose] def GlobalProfile.authExecCut : GlobalProfile n In Out NQ NR AQ AR (Stamped I B) :=
  (GlobalProfile.execCut party net control iG G
    (bindTarget (B := Stamped I B) (inside D) π)).withAuth D owner

/-- Eligibility under `GlobalProfile.authExecCut` is strict PPT plus `IsAccessRouted`. -/
@[simp] theorem GlobalProfile.eligible_authExecCut_iff
    (A : GlobalExecAdversary n In Out NQ NR AQ AR (Stamped I B)) :
    (GlobalProfile.authExecCut party net control iG G D owner π).Eligible control iG A ↔
      A.IsPPT (party.sum net) control iG ∧ IsAccessRouted D owner A :=
  ⟨fun ⟨hA, _, hr⟩ => ⟨hA, hr⟩, fun ⟨hA, hr⟩ => ⟨hA, trivial, hr⟩⟩

/-- Test admission under `GlobalProfile.authExecCut` is strict PPT, `GlobalExecCap`, and
`IsOutsideEnv`. -/
@[simp] theorem GlobalProfile.tests_authExecCut_iff
    (A : GlobalExecAdversary n In Out NQ NR AQ AR (Stamped I B))
    (C : Finset (Fin n)) (Z : GlobalEnvironment n In Out AQ AR (Stamped I B)) :
    (GlobalProfile.authExecCut party net control iG G D owner π).Tests party control iG A C Z ↔
      Z.IsPPT party control iG ∧
        GlobalExecCap party net control iG G (bindTarget (B := Stamped I B) (inside D) π) A C Z ∧
        IsOutsideEnv D owner C Z := Iff.rfl

/-- `gDummyAdversary` is unconditionally eligible under `GlobalProfile.authExecCut`. -/
theorem GlobalProfile.authExecCut_eligible_dummy :
    (GlobalProfile.authExecCut party net (party.sum net) iG G D owner π).Eligible
      (party.sum net) iG (gDummyAdversary n _ _ (Stamped I B)) :=
  ⟨GlobalAdversary.isPPT_gDummyAdversary n (party.sum net) iG, trivial,
    isAccessRouted_dummy D owner⟩

/-- Authenticated counterpart of `GlobalBoundedEmulation` on matched `GlobalProfile.authExecCut`
profiles (fixed `n`, static corruption, static `D` and `owner`, uniform strict-PPT samplers; no
equivalence to ITM GUC/EUC [CanettiDPW2007] is claimed). -/
structure AuthGlobalBoundedEmulation {N₁ R₁ N₂ R₂ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (control : WordPort AQ AR)
    (realNet : WordPort N₁ R₁) (idealNet : WordPort N₂ R₂)
    (iG : WordInterface (Stamped I B)) (G : GlobalSetup (Stamped I B))
    (D : Set I) (owner : I → Option (Fin n)) (π : GlobalProtocol n In Out N₁ R₁ (Inside D B))
    (φ : GlobalProtocol n In Out N₂ R₂ (Inside D B)) : Prop where
  /-- Extracting the party index from a party-port request word is polynomial time. -/
  routing : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n))
  /-- Strict-PPT efficiency of the shared stamped global setup. -/
  setup : G.IsPPT iG
  /-- Strict-PPT efficiency of the bound real protocol. -/
  real : (bindTarget (B := Stamped I B) (inside D) π).IsPPT party realNet iG
  /-- Strict-PPT efficiency of the bound ideal protocol. -/
  ideal : (bindTarget (B := Stamped I B) (inside D) φ).IsPPT party idealNet iG
  /-- Emulation between matched `GlobalProfile.authExecCut` profiles. -/
  emulates : GlobalEmulatesOn party control iG
    (GlobalProfile.authExecCut party realNet control iG G D owner π)
    (GlobalProfile.authExecCut party idealNet control iG G D owner φ)
    G (bindTarget (B := Stamped I B) (inside D) π) (bindTarget (B := Stamped I B) (inside D) φ)

end Profiles

open GlobalProfile (authExecCut)

section CertsAndExec

variable {I Q : Type} {B : Q → Type} {D E : Set I} {n : ℕ} {owner : I → Option (Fin n)}
  {In Out NQ NR X Y N₁ R₁ N₂ R₂ AQ AR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NQ NR}
  {sub : WordPort (Fin n × X) (Option Y)} {net₁ : WordPort N₁ R₁} {net₂ : WordPort N₂ R₂}
  {control : WordPort AQ AR} {iG : WordInterface (Stamped I B)} {G : GlobalSetup (Stamped I B)}
  {π : GlobalProtocol n In Out N₁ R₁ (Inside D B)} {φ : GlobalProtocol n In Out N₂ R₂ (Inside D B)}
  {ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B)}
  {σ : GlobalProtocol n X Y N₁ R₁ (Inside D B)} {ψ : GlobalProtocol n X Y N₂ R₂ (Inside D B)}
  {S_D : ScopedAdv D owner (RoutedNetQ n In N₁) (RoutedNetR Out R₁)
    (RoutedNetQ n In N₂) (RoutedNetR Out R₂) B}
  {A_s : ScopedAdv D owner AQ AR (RoutedNetQ n In N₁) (RoutedNetR Out R₁) B}
  {S_sub : ScopedAdv D owner (RoutedNetQ n X N₁) (RoutedNetR Y R₁)
    (RoutedNetQ n X N₂) (RoutedNetR Y R₂) B}
  {C : Finset (Fin n)} {Z : GlobalEnvironment n In Out AQ AR (Stamped I B)}
  (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (hsub : ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1) encBits (encFinite (Fin n)))
  (hG : G.IsPPT iG) (hρ : (bindOuter (B := Stamped I B) (inside E) ρ).IsPPT party raw sub iG)

/-- `routeAccess (authCompSim S_D A_s)` is strict PPT when `routeAccess A_s` is steady and
`routeAccess S_D` is strict PPT. -/
theorem isPPT_routeAccess_authCompSim
    (hA : GlobalSteadyAdversary (party.sum net₁) control iG (routeAccess A_s))
    (hS : (routeAccess S_D).IsPPT (party.sum net₂) (party.sum net₁) iG) :
    (routeAccess (authCompSim S_D A_s)).IsPPT (party.sum net₂) control iG :=
  routeAccess_authCompSim S_D A_s ▸ hA.isPPT_gCompSim hS

/-- `routeAccess (authHybridSim D E owner S_sub)` is strict PPT whenever `routeAccess S_sub` is. -/
theorem isPPT_routeAccess_authHybridSim (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NQ NR) (hS : (routeAccess S_sub).IsPPT (sub.sum net₂) (sub.sum net₁) iG) :
    (routeAccess (authHybridSim (In := In) (Out := Out) (NQ := NQ) (NR := NR)
      D E owner S_sub)).IsPPT
      (outerNetPort party raw sub net₂) (outerNetPort party raw sub net₁) iG :=
  routeAccess_authHybridSim D E owner S_sub ▸ hS.gHybridSim party raw

include hsub hρ in
/-- Strict-PPT certificate for `bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ σ)` when `σ` is
strict PPT, reachably reply-bounded, and has subsingleton state. -/
theorem isPPT_bindTarget_compose_of_subsingleton
    (hσ : (bindTarget (B := Stamped I B) (inside D) σ).IsPPT sub net₁ iG)
    (hσR : Machine.IsReachableReplyBounded (bindTarget (B := Stamped I B) (inside D) σ) iG
      (WordInterface.protocol sub net₁)) (hstate : ∀ κ C, Subsingleton (σ κ C).State) :
    (bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ σ)).IsPPT
      party (raw.sum (sub.sum net₁)) iG := by
  rw [bindTarget_inside_compose]
  exact (hρ.gHybridWrap (nq := sub.sum net₁)).comp_of_replyBounded_subsingleton
    (hσ.routeCorrupt hsub).shareRight
    (hσR.isReplyBounded_of_subsingleton hstate).routeCorrupt.shareRight hstate

include hparty hG in
/-- Closed untruncated `GlobalExec` strict-PPT law for any `GlobalProfile.authExecCut` test. -/
theorem isPPT_globalExec_of_authExecCut
    {A : GlobalExecAdversary n In Out N₁ R₁ AQ AR (Stamped I B)}
    (hπ : (bindTarget (B := Stamped I B) (inside D) π).IsPPT party net₁ iG)
    (hA : (authExecCut party net₁ control iG G D owner π).Eligible control iG A)
    (hZ : (authExecCut party net₁ control iG G D owner π).Tests party control iG A C Z) :
    IsPPT encBool (fun κ z =>
      GlobalExec G (bindTarget (B := Stamped I B) (inside D) π) A C Z κ z) :=
  let ⟨hZppt, hcap, _⟩ := hZ
  isPPT_globalExec_of_execCut hparty hG hπ ⟨hA.1, trivial⟩ ⟨hZppt, hcap⟩

include hparty hG in
/-- Closed untruncated `GlobalExec` strict-PPT law for `routeAccess (authCompSim S_D A_s)` without
requiring steadiness or a standalone `Machine.comp` certificate. -/
theorem isPPT_globalExec_authCompSim_of_reachable
    (hφ : (bindTarget (B := Stamped I B) (inside D) φ).IsPPT party net₂ iG)
    (hS : (routeAccess S_D).IsPPT (party.sum net₂) (party.sum net₁) iG)
    (hA : (routeAccess A_s).IsPPT (party.sum net₁) control iG) (hZ : Z.IsPPT party control iG)
    (capA : GlobalAdversaryCap party (party.sum net₁) control iG (routeAccess A_s) C Z)
    (capS : GlobalExecCap party net₂ (party.sum net₁) iG G
      (bindTarget (B := Stamped I B) (inside D) φ) (routeAccess S_D) C
      (gAbsorbAdversary C (routeAccess A_s) Z)) :
    IsPPT encBool (fun κ z => GlobalExec G (bindTarget (B := Stamped I B) (inside D) φ)
      (routeAccess (authCompSim S_D A_s)) C Z κ z) := by
  rw [routeAccess_authCompSim]
  exact isPPT_globalExec_gCompSim_of_reachable hparty hG hφ hS hA hZ capA capS

include hparty hsub hG hρ in
/-- Closed untruncated `GlobalExec` strict-PPT law for `GlobalPort.compose ρ σ` under reachable
cuts, without requiring a `Machine.comp` certificate on `GlobalPort.compose ρ σ`. -/
theorem isPPT_globalExec_authCompose_of_cuts
    {A : GlobalExecAdversary n In Out (NQ ⊕ RoutedNetQ n X N₁) (NR ⊕ RoutedNetR Y R₁) AQ AR
      (Stamped I B)}
    (hσ : (bindTarget (B := Stamped I B) (inside D) σ).IsPPT sub net₁ iG)
    (hA : A.IsPPT (outerNetPort party raw sub net₁) control iG) (hZ : Z.IsPPT party control iG)
    (capA : GlobalAdversaryCap party (outerNetPort party raw sub net₁) control iG A C Z)
    (capρ : GlobalParentCap (bindOuter (B := Stamped I B) (inside E) ρ) party raw sub net₁ iG A C Z)
    (capσ : GlobalProtocolCap sub net₁ iG (bindTarget (B := Stamped I B) (inside D) σ)
      (gDummyAdversary n _ _ _) C (gInnerTester (bindOuter (B := Stamped I B) (inside E) ρ) C A Z))
    (capG : GlobalSetupCap iG G (bindTarget (B := Stamped I B) (inside (D ∪ E))
      (GlobalPort.compose ρ σ)) A C Z) :
    IsPPT encBool (fun κ z => GlobalExec G (bindTarget (B := Stamped I B) (inside (D ∪ E))
      (GlobalPort.compose ρ σ)) A C Z κ z) := by
  rw [bindTarget_inside_compose] at capG ⊢
  exact isPPT_globalExec_gCompose_of_cuts hparty hsub hG hρ hσ hA hZ capA capρ capσ capG

include hparty hsub hG hρ in
/-- Closed untruncated `GlobalExec` strict-PPT law for the composed ideal world
`(GlobalPort.compose ρ ψ, authCompSim (authHybridSim D E owner S_sub) A)` under reachable cuts. -/
theorem isPPT_globalExec_authCompose_sim_of_cuts
    {A : ScopedAdv (D ∪ E) owner AQ AR (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X N₁))
      (RoutedNetR Out (NR ⊕ RoutedNetR Y R₁)) B}
    (hψ : (bindTarget (B := Stamped I B) (inside D) ψ).IsPPT sub net₂ iG)
    (hS : (routeAccess S_sub).IsPPT (sub.sum net₂) (sub.sum net₁) iG)
    (hA : (routeAccess A).IsPPT (outerNetPort party raw sub net₁) control iG)
    (hZ : Z.IsPPT party control iG)
    (capA : GlobalAdversaryCap party (outerNetPort party raw sub net₁) control iG
      (routeAccess A) C Z)
    (capρ : GlobalParentCap (bindOuter (B := Stamped I B) (inside E) ρ) party raw sub net₁ iG
      (routeAccess A) C Z)
    (capS : GlobalExecCap sub net₂ (sub.sum net₁) iG G
      (bindTarget (B := Stamped I B) (inside D) ψ) (routeAccess S_sub) C
      (gInnerTester (bindOuter (B := Stamped I B) (inside E) ρ) C (routeAccess A) Z)) :
    IsPPT encBool (fun κ z => GlobalExec G (bindTarget (B := Stamped I B) (inside (D ∪ E))
      (GlobalPort.compose ρ ψ)) (routeAccess (authCompSim (authHybridSim D E owner S_sub) A))
      C Z κ z) := by
  rw [bindTarget_inside_compose, routeAccess_authCompSim, routeAccess_authHybridSim]
  exact isPPT_globalExec_gCompose_sim_of_cuts hparty hsub hG hρ hψ hS hA hZ capA capρ capS

/-- One `ScopedAdv` simulator serves all `authExecCut`-admitted tests, with both untruncated
`GlobalExec` output laws strict PPT. -/
theorem AuthGlobalBoundedEmulation.exists_efficient_exec
    (h : AuthGlobalBoundedEmulation party control net₁ net₂ iG G D owner π φ)
    (A : ScopedAdv D owner AQ AR (RoutedNetQ n In N₁) (RoutedNetR Out R₁) B)
    (hA : (routeAccess A).IsPPT (party.sum net₁) control iG) :
    ∃ S : ScopedAdv D owner AQ AR (RoutedNetQ n In N₂) (RoutedNetR Out R₂) B,
      GlobalWitness party control iG (authExecCut party net₁ control iG G D owner π)
        (authExecCut party net₂ control iG G D owner φ)
        G (bindTarget (B := Stamped I B) (inside D) π)
        (bindTarget (B := Stamped I B) (inside D) φ) (routeAccess A) (routeAccess S) ∧
      ∀ C Z, (authExecCut party net₁ control iG G D owner π).Tests
          party control iG (routeAccess A) C Z →
        IsPPT encBool (fun κ z => GlobalExec G (bindTarget (B := Stamped I B) (inside D) π)
          (routeAccess A) C Z κ z) ∧
        IsPPT encBool (fun κ z => GlobalExec G (bindTarget (B := Stamped I B) (inside D) φ)
          (routeAccess S) C Z κ z) := by
  obtain ⟨_, w⟩ := h.emulates (routeAccess A) ⟨hA, trivial, A, rfl⟩
  obtain ⟨_, _, S, rfl⟩ := w.eligible
  exact ⟨S, w, fun C Z hz =>
    ⟨isPPT_globalExec_of_authExecCut h.routing h.setup h.real ⟨hA, trivial, A, rfl⟩ hz,
      isPPT_globalExec_of_authExecCut h.routing h.setup h.ideal w.eligible (w.carry C Z hz)⟩⟩

end CertsAndExec

/-! ### 2. Asymptotic dummy-adversary, application-boundary, and disjoint composition -/

section Asymptotic

variable {I Q : Type} {B : Q → Type} {D E : Set I} {n : ℕ} {owner : I → Option (Fin n)}
  {In Out NQ NR X Y N₁ R₁ N₂ R₂ AQ AR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NQ NR}
  {sub : WordPort (Fin n × X) (Option Y)} {net₁ : WordPort N₁ R₁} {net₂ : WordPort N₂ R₂}
  {control : WordPort AQ AR} {iG : WordInterface (Stamped I B)} {G : GlobalSetup (Stamped I B)}
  {π : GlobalProtocol n In Out N₁ R₁ (Inside D B)} {φ : GlobalProtocol n In Out N₂ R₂ (Inside D B)}
  {S_D : ScopedAdv D owner (RoutedNetQ n In N₁) (RoutedNetR Out R₁)
    (RoutedNetQ n In N₂) (RoutedNetR Out R₂) B}

/-- Lift an `authExecCut` dummy witness to a strict-PPT `A : ScopedAdv` given a caller-supplied
`hsim : (routeAccess (authCompSim S_D A)).IsPPT` (#5293 tracks removing steadiness in general). -/
theorem GlobalWitness.of_dummy_authExecCut
    {A : ScopedAdv D owner AQ AR (RoutedNetQ n In N₁) (RoutedNetR Out R₁) B}
    (child : GlobalWitness party (party.sum net₁) iG
      (authExecCut party net₁ (party.sum net₁) iG G D owner π)
      (authExecCut party net₂ (party.sum net₁) iG G D owner φ)
      G (bindTarget (B := Stamped I B) (inside D) π) (bindTarget (B := Stamped I B) (inside D) φ)
      (gDummyAdversary n _ _ _) (routeAccess S_D))
    (hA : (routeAccess A).IsPPT (party.sum net₁) control iG)
    (hsim : (routeAccess (authCompSim S_D A)).IsPPT (party.sum net₂) control iG) :
    GlobalWitness party control iG (authExecCut party net₁ control iG G D owner π)
      (authExecCut party net₂ control iG G D owner φ)
      G (bindTarget (B := Stamped I B) (inside D) π) (bindTarget (B := Stamped I B) (inside D) φ)
      (routeAccess A) (routeAccess (authCompSim S_D A)) := by
  rw [routeAccess_authCompSim] at hsim ⊢
  exact child.of_dummy ⟨hsim, trivial, IsAccessRouted.gCompSim ⟨S_D, rfl⟩ ⟨A, rfl⟩⟩
    (fun C _ ⟨hZ, hc, ho⟩ => ⟨hZ.gAbsorbAdversary_of_reachable hA C hc.adversary,
      absorb_adv_execCap hc, ho.gAbsorbAdversary ⟨A, rfl⟩⟩)
    (fun _ _ ⟨hZ, hc, ho⟩ ⟨_, hS, _⟩ => ⟨hZ, ⟨globalAdversaryCap_gCompSim hc.adversary hS.adversary,
        by simpa only [GlobalProtocolCap, gAbsorbAdversary_gCompSim] using hS.protocol,
        by simpa only [GlobalSetupCap, gAbsorbAdversary_gCompSim] using hS.setup⟩, ho⟩)

/-- Authenticated dummy-adversary equivalence for `GlobalSteadyAdversary` under
`GlobalProfile.authExecCut` (not ITM GUC/EUC [CanettiDPW2007]; #5293 tracks steadiness). -/
theorem authEmulatesOn_steady_execCut_iff_dummy
    (party : WordPort (Fin n × In) (Option Out)) (net₁ : WordPort N₁ R₁) (net₂ : WordPort N₂ R₂)
    (iG : WordInterface (Stamped I B)) (G : GlobalSetup (Stamped I B))
    (D : Set I) (owner : I → Option (Fin n)) (π : GlobalProtocol n In Out N₁ R₁ (Inside D B))
    (φ : GlobalProtocol n In Out N₂ R₂ (Inside D B)) :
    (∀ (AQ AR : Type) (control : WordPort AQ AR), GlobalEmulatesOn party control iG
        ((authExecCut party net₁ control iG G D owner π).andAdversary
          (GlobalSteadyAdversary (party.sum net₁) control iG))
        (authExecCut party net₂ control iG G D owner φ)
        G (bindTarget (B := Stamped I B) (inside D) π)
        (bindTarget (B := Stamped I B) (inside D) φ)) ↔
    ∃ S_D : ScopedAdv D owner (RoutedNetQ n In N₁) (RoutedNetR Out R₁)
        (RoutedNetQ n In N₂) (RoutedNetR Out R₂) B,
      GlobalWitness party (party.sum net₁) iG
        (authExecCut party net₁ (party.sum net₁) iG G D owner π)
        (authExecCut party net₂ (party.sum net₁) iG G D owner φ)
        G (bindTarget (B := Stamped I B) (inside D) π) (bindTarget (B := Stamped I B) (inside D) φ)
        (gDummyAdversary n _ _ _) (routeAccess S_D) := by
  constructor
  · intro h
    obtain ⟨_, w⟩ := h _ _ (party.sum net₁) (gDummyAdversary n _ _ _)
      ⟨GlobalAdversary.isPPT_gDummyAdversary n _ iG, ⟨trivial, isAccessRouted_dummy D owner⟩,
        globalSteadyAdversary_dummy n (party.sum net₁) iG⟩
    obtain ⟨_, _, S_D, rfl⟩ := w.eligible
    exact ⟨S_D, w.eligible, w.carry, w.close⟩
  · rintro ⟨S_D, w⟩ AQ AR control _ ⟨hA, ⟨_, A, rfl⟩, hsteady⟩
    have w' := w.of_dummy_authExecCut hA (isPPT_routeAccess_authCompSim hsteady w.eligible.1)
    exact ⟨routeAccess (authCompSim S_D A), w'.eligible, w'.carry, w'.close⟩

/-- Lift an `authExecCut` dummy witness with a reachably reply-bounded, subsingleton-state
simulator to unrestricted `authExecCut` emulation (no steadiness on `A`). -/
theorem GlobalWitness.authEmulatesOn_execCut_of_subsingleton
    (child : GlobalWitness party (party.sum net₁) iG
      (authExecCut party net₁ (party.sum net₁) iG G D owner π)
      (authExecCut party net₂ (party.sum net₁) iG G D owner φ)
      G (bindTarget (B := Stamped I B) (inside D) π) (bindTarget (B := Stamped I B) (inside D) φ)
      (gDummyAdversary n _ _ _) (routeAccess S_D))
    (hSR : Machine.IsReachableReplyBounded (routeAccess S_D)
      ((WordInterface.net (party.sum net₂)).sum iG) (WordInterface.net (party.sum net₁)))
    (hsub : ∀ κ C, Subsingleton (S_D κ C).State) (control : WordPort AQ AR) :
    GlobalEmulatesOn party control iG (authExecCut party net₁ control iG G D owner π)
      (authExecCut party net₂ control iG G D owner φ)
      G (bindTarget (B := Stamped I B) (inside D) π)
      (bindTarget (B := Stamped I B) (inside D) φ) := by
  rintro _ ⟨hA, _, A, rfl⟩
  refine ⟨routeAccess (authCompSim S_D A), child.of_dummy_authExecCut hA ?_⟩
  rw [routeAccess_authCompSim]
  exact hA.comp_of_replyBounded_subsingleton child.eligible.1.passRight
    (hSR.isReplyBounded_of_subsingleton hsub).passRight hsub

/-- Application-boundary specialization of an `authExecCut` witness along any `ViewMap` for
`Prod.mk .environment`. -/
theorem GlobalWitness.auth_application {iB : WordInterface B}
    {A : GlobalExecAdversary n In Out N₁ R₁ AQ AR (Stamped I B)}
    {S : GlobalExecAdversary n In Out N₂ R₂ AQ AR (Stamped I B)}
    (w : GlobalWitness party control iG (authExecCut party net₁ control iG G D owner π)
      (authExecCut party net₂ control iG G D owner φ)
      G (bindTarget (B := Stamped I B) (inside D) π)
      (bindTarget (B := Stamped I B) (inside D) φ) A S)
    (vEnv : ViewMap (B := Stamped I B) (Prod.mk .environment) iB iG)
    (C : Finset (Fin n)) {Z : GlobalEnvironment n In Out AQ AR B} (hZ : Z.IsPPT party control iB)
    (hcap : GlobalExecCap party net₁ control iG G (bindTarget (B := Stamped I B) (inside D) π) A C
      (bindEnv (B := Stamped I B) (Prod.mk .environment) Z)) :
    GlobalExecCap party net₂ control iG G (bindTarget (B := Stamped I B) (inside D) φ) S C
        (bindEnv (B := Stamped I B) (Prod.mk .environment) Z) ∧
      Close (GlobalExec G (bindTarget (B := Stamped I B) (inside D) π) A C
          (bindEnv (B := Stamped I B) (Prod.mk .environment) Z))
        (GlobalExec G (bindTarget (B := Stamped I B) (inside D) φ) S C
          (bindEnv (B := Stamped I B) (Prod.mk .environment) Z)) := by
  have ht : (authExecCut party net₁ control iG G D owner π).Tests party control iG
      A C _ := ⟨vEnv.isPPT_bindEnv hZ, hcap, isOutsideEnv_environment D owner C Z⟩
  obtain ⟨_, hcapS, _⟩ := w.carry C _ ht
  exact ⟨hcapS, w.close C _ ht⟩

section Compose

variable {ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B)}
  {π' : GlobalProtocol n X Y N₁ R₁ (Inside D B)} {φ' : GlobalProtocol n X Y N₂ R₂ (Inside D B)}
  {S_sub : ScopedAdv D owner (RoutedNetQ n X N₁) (RoutedNetR Y R₁)
    (RoutedNetQ n X N₂) (RoutedNetR Y R₂) B}
  (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (hρ : (bindOuter (B := Stamped I B) (inside E) ρ).IsPPT party raw sub iG)
  (child : GlobalWitness sub (sub.sum net₁) iG (authExecCut sub net₁ (sub.sum net₁) iG G D owner π')
    (authExecCut sub net₂ (sub.sum net₁) iG G D owner φ')
    G (bindTarget (B := Stamped I B) (inside D) π') (bindTarget (B := Stamped I B) (inside D) φ')
    (gDummyAdversary n _ _ _) (routeAccess S_sub))

include hparty hρ child in
/-- Disjoint-reservation `GlobalPort.compose` dummy witness into `GlobalProfile.authExecCut` from
caller-supplied reachable cuts (discharged in `authComposeDummyWitness_execCut_of_reachable`). -/
theorem authComposeDummyWitness_execCut_of_cuts
    {p : GlobalProfile n In Out (NQ ⊕ RoutedNetQ n X N₁) (NR ⊕ RoutedNetR Y R₁)
      (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X N₁)) (RoutedNetR Out (NR ⊕ RoutedNetR Y R₁))
      (Stamped I B)} (hd : Disjoint D E)
    (hout : ∀ C Z, p.Tests party (outerNetPort party raw sub net₁) iG
      (gDummyAdversary n _ _ _) C Z → IsOutsideEnv (D ∪ E) owner C Z)
    (hsetup : ∀ C Z, p.Tests party (outerNetPort party raw sub net₁) iG
      (gDummyAdversary n _ _ _) C Z → GlobalSetupCap iG G
        (bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ π'))
        (gDummyAdversary n _ _ _) C Z)
    (hcapρ₁ : ∀ C Z, p.Tests party (outerNetPort party raw sub net₁) iG
      (gDummyAdversary n _ _ _) C Z → GlobalParentCap (bindOuter (B := Stamped I B) (inside E) ρ)
        party raw sub net₁ iG (gDummyAdversary n _ _ _) C Z)
    (hcapρ₂ : ∀ C Z, p.Tests party (outerNetPort party raw sub net₁) iG
      (gDummyAdversary n _ _ _) C Z → GlobalParentCap (bindOuter (B := Stamped I B) (inside E) ρ)
        party raw sub net₂ iG (routeAccess (authHybridSim D E owner S_sub)) C Z)
    (hcapπ : ∀ C Z, p.Tests party (outerNetPort party raw sub net₁) iG
      (gDummyAdversary n _ _ _) C Z → GlobalProtocolCap sub net₁ iG
        (bindTarget (B := Stamped I B) (inside D) π') (gDummyAdversary n _ _ _) C
        (gAbsorbHybrid C (bindOuter (B := Stamped I B) (inside E) ρ) Z))
    (hcapHS : ∀ C Z, p.Tests party (outerNetPort party raw sub net₁) iG
      (gDummyAdversary n _ _ _) C Z → GlobalAdversaryCap party (outerNetPort party raw sub net₂)
        (outerNetPort party raw sub net₁) iG (routeAccess (authHybridSim D E owner S_sub)) C Z) :
    GlobalWitness party (outerNetPort party raw sub net₁) iG p
      (authExecCut party (raw.sum (sub.sum net₂))
        (outerNetPort party raw sub net₁) iG G (D ∪ E) owner (GlobalPort.compose ρ φ'))
      G (bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ π'))
      (bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ φ'))
      (gDummyAdversary n _ _ _) (routeAccess (authHybridSim D E owner S_sub)) := by
  have hsim := routeAccess_authHybridSim (In := In) (Out := Out) (NQ := NQ) (NR := NR)
    D E owner S_sub
  have habs C Z hz : (authExecCut sub net₁ (sub.sum net₁) iG G D owner π'
      ).Tests sub (sub.sum net₁) iG (gDummyAdversary n _ _ _) C
      (gAbsorbHybrid C (bindOuter (B := Stamped I B) (inside E) ρ) Z) :=
    let ⟨hZ', hc'⟩ := absorb_hybrid_execCap hparty hρ hz.1 (hcapρ₁ C Z hz) (hcapπ C Z hz)
      (bindTarget_inside_compose ρ π' ▸ hsetup C Z hz)
    ⟨hZ', hc', (hout C Z hz).gAbsorbHybrid hd ρ⟩
  refine ⟨⟨isPPT_routeAccess_authHybridSim party raw child.eligible.1, trivial,
      authHybridSim D E owner S_sub, rfl⟩, fun C Z hz => ?_, fun C Z hz draw hdraw => ?_⟩
  · obtain ⟨_, hS, _⟩ := child.carry C _ (habs C Z hz)
    refine ⟨hz.1, ?_, hout C Z hz⟩
    rw [bindTarget_inside_compose, hsim]
    exact ⟨hsim ▸ hcapHS C Z hz, globalProtocolCap_gCompose (hsim ▸ hcapρ₂ C Z hz)
        ((globalProtocolCap_gHybridSim_swap_iff sub net₂ iG _ _ _ C Z).mpr hS.protocol),
      (globalSetupCap_gCompose_gHybridSim_iff iG G _ _ _ C Z).mpr hS.setup⟩
  · simpa only [sampled, bindTarget_inside_compose, hsim, gExec_gCompose_dummy,
      eval_gExec_gCompose_gHybridSim] using child.close C _ (habs C Z hz) draw hdraw

variable (hρR : Machine.IsReachableReplyBounded (bindOuter (B := Stamped I B) (inside E) ρ)
    ((WordInterface.net sub).sum iG) (WordInterface.protocol party raw))
  (hπR : Machine.IsReachableReplyBounded (bindTarget (B := Stamped I B) (inside D) π')
    iG (WordInterface.protocol sub net₁))
  (hSR : Machine.IsReachableReplyBounded (routeAccess S_sub)
    ((WordInterface.net (sub.sum net₂)).sum iG) (WordInterface.net (sub.sum net₁)))

include hparty hρ child hρR hπR hSR

/-- Disjoint-reservation `GlobalPort.compose` dummy witness between matched `authExecCut` profiles
from `Machine.IsReachableReplyBounded` on `ρ`, `π'`, and `S_sub` (no bound on `G` or `φ'`). -/
theorem authComposeDummyWitness_execCut_of_reachable (hd : Disjoint D E) :
    GlobalWitness party (outerNetPort party raw sub net₁) iG
      (authExecCut party (raw.sum (sub.sum net₁))
        (outerNetPort party raw sub net₁) iG G (D ∪ E) owner (GlobalPort.compose ρ π'))
      (authExecCut party (raw.sum (sub.sum net₂))
        (outerNetPort party raw sub net₁) iG G (D ∪ E) owner (GlobalPort.compose ρ φ'))
      G (bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ π'))
      (bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ φ'))
      (gDummyAdversary n _ _ _) (routeAccess (authHybridSim D E owner S_sub)) :=
  authComposeDummyWitness_execCut_of_cuts hparty hρ child hd
    (fun _ _ ⟨_, _, ho⟩ => ho) (fun _ _ ⟨_, hc, _⟩ => hc.setup)
    (fun C _ _ => (hρR.gHybridWrap (nq := sub.sum net₁)).routeCorrupt.passRight.replyCapOn _ C)
    (fun C _ _ => (hρR.gHybridWrap (nq := sub.sum net₂)).routeCorrupt.passRight.replyCapOn _ C)
    (fun C _ _ => hπR.routeCorrupt.shareRight.replyCapOn _ C)
    (fun C Z _ => routeAccess_authHybridSim (In := In) (Out := Out) (NQ := NQ) (NR := NR)
      D E owner S_sub ▸ (hSR.gHybridSim party raw).gLiftAdversary.replyCapOn Z C)

/-- Single-session disjoint-reservation authenticated global-setup composition into `authExecCut`
for every `GlobalSteadyAdversary` (not ITM GUC [CanettiDPW2007]; #5293 tracks steadiness). -/
theorem authCompose_steady_execCut_of_reachable (hd : Disjoint D E) (control : WordPort AQ AR) :
    GlobalEmulatesOn party control iG ((authExecCut party (raw.sum (sub.sum net₁))
          control iG G (D ∪ E) owner (GlobalPort.compose ρ π')).andAdversary
        (GlobalSteadyAdversary (outerNetPort party raw sub net₁) control iG))
      (authExecCut party (raw.sum (sub.sum net₂)) control iG G (D ∪ E) owner
        (GlobalPort.compose ρ φ'))
      G (bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ π'))
      (bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ φ')) :=
  (authEmulatesOn_steady_execCut_iff_dummy party _ _ iG G (D ∪ E) owner _ _).mpr
    ⟨authHybridSim D E owner S_sub,
      authComposeDummyWitness_execCut_of_reachable hparty hρ child hρR hπR hSR hd⟩ AQ AR control

/-- Sibling-`SessionPath` specialization of `authCompose_steady_execCut_of_reachable`. -/
theorem authCompose_children_steady_execCut_of_reachable {Root Label : Type}
    {p : SessionPath Root Label} {i j : Label} (path : I → SessionPath Root Label) (hne : i ≠ j)
    (hd : Set.MapsTo path D (p.child i).subtree) (he : Set.MapsTo path E (p.child j).subtree)
    (control : WordPort AQ AR) :
    GlobalEmulatesOn party control iG ((authExecCut party (raw.sum (sub.sum net₁))
          control iG G (D ∪ E) owner (GlobalPort.compose ρ π')).andAdversary
        (GlobalSteadyAdversary (outerNetPort party raw sub net₁) control iG))
      (authExecCut party (raw.sum (sub.sum net₂)) control iG G (D ∪ E) owner
        (GlobalPort.compose ρ φ'))
      G (bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ π'))
      (bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ φ')) :=
  authCompose_steady_execCut_of_reachable hparty hρ child hρR hπR hSR
    (((p.disjoint_children hne).preimage path).mono hd he) control

/-- Steadiness-free single-session disjoint-reservation composition into `authExecCut` when `S_sub`
has subsingleton state. -/
theorem authCompose_execCut_of_subsingleton (hd : Disjoint D E)
    (hsub : ∀ κ C, Subsingleton (S_sub κ C).State) (control : WordPort AQ AR) :
    GlobalEmulatesOn party control iG (authExecCut party (raw.sum (sub.sum net₁))
        control iG G (D ∪ E) owner (GlobalPort.compose ρ π'))
      (authExecCut party (raw.sum (sub.sum net₂))
        control iG G (D ∪ E) owner (GlobalPort.compose ρ φ'))
      G (bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ π'))
      (bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ φ')) :=
  (authComposeDummyWitness_execCut_of_reachable hparty hρ child hρR hπR hSR
    hd).authEmulatesOn_execCut_of_subsingleton
    (routeAccess_authHybridSim (In := In) (Out := Out) (NQ := NQ) (NR := NR) D E owner S_sub ▸
      hSR.gHybridSim party raw) hsub control

end Compose

end Asymptotic

/-! ### 3. Statistical-to-computational `authWithinCalls` bridge -/

section Concrete

variable {I Q : Type} {B : Q → Type} {D : Set I} {n : ℕ} {owner : I → Option (Fin n)}
  {X Y N₁ R₁ N₂ R₂ AQ AR : Type}
  {sub : WordPort (Fin n × X) (Option Y)} {net₁ : WordPort N₁ R₁} {net₂ : WordPort N₂ R₂}
  {control : WordPort AQ AR} {iG : WordInterface (Stamped I B)} {G : GlobalSetup (Stamped I B)}
  {π : GlobalProtocol n X Y N₁ R₁ (Inside D B)} {φ : GlobalProtocol n X Y N₂ R₂ (Inside D B)}
  {ε : ℕ → ℕ → ℝ≥0}

/-- **Statistical-to-computational bridge:** lift any `authWithinCalls`
`Game.IndistinguishableWithin` bound (negligible on every polynomially bounded call schedule; no
monotonicity on `ε` and no `PolySet` on `D`) to an `authExecCut` `GlobalWitness`. -/
theorem GlobalWitness.of_authWithinCalls
    {A : GlobalExecAdversary n X Y N₁ R₁ AQ AR (Stamped I B)}
    {S : GlobalExecAdversary n X Y N₂ R₂ AQ AR (Stamped I B)}
    (hS : (authExecCut sub net₂ control iG G D owner φ).Eligible control iG S)
    (hcarry : ∀ C Z, (authExecCut sub net₁ control iG G D owner π).Tests sub control iG A C Z →
      (authExecCut sub net₂ control iG G D owner φ).Tests sub control iG S C Z)
    (hInd : Game.IndistinguishableWithin (authGame owner G π A) (authGame owner G φ S)
      (authWithinCalls owner) ε)
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible (fun κ => ε κ (q κ))) :
    GlobalWitness sub control iG (authExecCut sub net₁ control iG G D owner π)
      (authExecCut sub net₂ control iG G D owner φ)
      G (bindTarget (B := Stamped I B) (inside D) π)
      (bindTarget (B := Stamped I B) (inside D) φ) A S :=
  ⟨hS, hcarry, fun C _ hz => by
    obtain ⟨_, hcap₂, _⟩ := hcarry C _ hz
    obtain ⟨hZ, hcap₁, Z₀, rfl⟩ := hz
    exact close_of_queryBounded_advantage (P := outside D owner C) ⟨.environment, trivial⟩ hZ
      hcap₁.replyCapOn_gExecMachine hcap₂.replyCapOn_gExecMachine
      (fun κ q Zq hZq => hInd κ q ⟨C, fun _ _ => Zq, []⟩ hZq) hneg⟩

end Concrete

/-! ### 4. Sharp `#10521` echo-doubling and reservation-isolation separations -/

section Separations

variable {I Q : Type} {B : Q → Type} {n : ℕ} {In Out NQ NR : Type}

/-- Control-port `#10521` separation: `gEchoDoubleAdv` is `authExecCut`-eligible and
`(GlobalProfile.all _).withAuth` admits `gEchoFeedbackEnv`, while `authExecCut` rejects it. -/
theorem authEchoDouble_execCut_separation (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NQ NR) (iG : WordInterface (Stamped I B)) (G : GlobalSetup (Stamped I B))
    (D : Set I) (owner : I → Option (Fin n)) (π : GlobalProtocol n In Out NQ NR (Inside D B))
    (C : Finset (Fin n)) :
    let ctl := WordPort.ofDecoder Decoder.bits Decoder.bits
    let A := gEchoDoubleAdv n (RoutedNetQ n In NQ) (RoutedNetR Out NR) (Stamped I B)
    let Z := gEchoFeedbackEnv n In Out (Stamped I B)
    (authExecCut party net ctl iG G D owner π).Eligible ctl iG A ∧
      ((GlobalProfile.all (party.sum net)).withAuth D owner).Tests party ctl iG A C Z ∧
      ¬ (authExecCut party net ctl iG G D owner π).Tests party ctl iG A C Z := by
  obtain ⟨hE, hAll, hRej⟩ := gEchoDouble_execCut_separation party net iG G
    (bindTarget (B := Stamped I B) (inside D) π) C
  exact ⟨⟨hE.1, trivial, _, (routeAccess_gEchoDoubleAdv D owner _ _).symm⟩,
    ⟨hAll.1, trivial, gEchoFeedbackEnv n In Out _,
      (bindEnv_gEchoFeedbackEnv (B := Stamped I B) (install (outside D owner C)) n In Out).symm⟩,
    fun ⟨hZ, hc, _⟩ => hRej ⟨hZ, hc⟩⟩

/-- Direct stamped-setup `#10521` separation: over strict-PPT `ignoreStamp I gEchoDoubleSetup`,
`.environment`-stamped `gSetupEchoFeedbackEnv` passes `withAuth`, `GlobalAdversaryCap`, and
`GlobalProtocolCap`, yet fails `GlobalProfile.authExecCut` solely via `GlobalSetupCap`. -/
theorem authSetupEchoDouble_execCut_separation {encI : I ↪ List Bool} (decI : Decoder encI)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    (D : Set I) (owner : I → Option (Fin n))
    (π : GlobalProtocol n In Out NQ NR (Inside D (netSpec (List Bool) (List Bool))))
    (hπR : Machine.IsReachableReplyBounded (bindTarget (B := Stamped I _) (inside D) π)
      (stampedInterface decI (WordInterface.net (WordPort.ofDecoder Decoder.bits Decoder.bits)))
      (WordInterface.protocol party net)) (C : Finset (Fin n)) :
    let iG := stampedInterface decI (WordInterface.net (WordPort.ofDecoder Decoder.bits .bits))
    let ctl := party.sum net
    let G := ignoreStamp I gEchoDoubleSetup
    let A := gDummyAdversary n (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (Stamped I (netSpec (List Bool) (List Bool)))
    let Z := bindEnv (B := Stamped I (netSpec (List Bool) (List Bool))) (Prod.mk .environment)
      (gSetupEchoFeedbackEnv n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR))
    G.IsPPT iG ∧ (authExecCut party net ctl iG G D owner π).Eligible ctl iG A ∧
      (((GlobalProfile.all ctl).withAdversaryCap party ctl iG).withAuth D owner).Tests
        party ctl iG A C Z ∧
      GlobalProtocolCap party net iG (bindTarget (B := Stamped I _) (inside D) π) A C Z ∧
      ¬ (authExecCut party net ctl iG G D owner π).Tests party ctl iG A C Z :=
  ⟨isPPT_ignoreStamp decI gEchoDoubleSetup_isPPT,
    GlobalProfile.authExecCut_eligible_dummy party net _ _ D owner π,
    ⟨(ViewMap.tag (callerDecoder decI) _ .environment).isPPT_bindEnv
        (gSetupEchoFeedbackEnv_isPPT party (party.sum net)),
      ⟨trivial, globalAdversaryCap_dummy party _ _ C _⟩, isOutsideEnv_environment D owner C _⟩,
    hπR.routeCorrupt.shareRight.replyCapOn _ C,
    fun ⟨_, hc, _⟩ => not_globalSetupCap_ignoreStamp_echo _ (fun _ _ => rfl) _ C hc.setup⟩

private theorem tagWrite_dummyWitness (iG : WordInterface (Stamped Bool tagBoolSpec)) :
    GlobalWitness tagPartyPort tagRoutedPort iG
      (authExecCut tagPartyPort tagUnitPort tagRoutedPort iG tagFlagSetup {false}
        (fun _ => none) tagWriteProto)
      (authExecCut tagPartyPort tagUnitPort tagRoutedPort iG tagFlagSetup {false}
        (fun _ => none) tagIdleProto)
      tagFlagSetup (bindTarget (B := Stamped Bool tagBoolSpec) (inside {false}) tagWriteProto)
      (bindTarget (B := Stamped Bool tagBoolSpec) (inside {false}) tagIdleProto)
      (gDummyAdversary 1 _ _ _)
      (routeAccess (tagDummyScoped {false} (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))) := by
  rw [show routeAccess (tagDummyScoped {false} _ _) = gDummyAdversary 1 _ _ _ from
    routeAccess_gDummyAdversary _ _]
  exact GlobalWitness.of_authWithinCalls (ε := fun _ _ => 0)
    (GlobalProfile.authExecCut_eligible_dummy tagPartyPort tagUnitPort iG tagFlagSetup _ _ _)
    (fun C Z ⟨hZ, _, ho⟩ => ⟨hZ, GlobalExecCap.of_reachable
      (globalAdversaryCap_dummy tagPartyPort tagRoutedPort iG C Z) (tagProto_isReachable iG _)
      (tagFlagSetup_isReachable iG), ho⟩)
    (tagWrite_indist_zero _) (fun _ _ => negligible_zero)

/-- Positive reservation-isolation witness: `tagWriteProto` satisfies `AuthGlobalBoundedEmulation`
against `tagIdleProto` over `tagFlagSetup` at `D = {false}`, `owner = fun _ => none`. -/
theorem authBoundedEmulation_tagWrite_tagIdle {AQ AR : Type}
    (iG : WordInterface (Stamped Bool (fun _ : Bool => Bool))) (control : WordPort AQ AR) :
    let party := WordPort.party (n := 1) (WordPort.ofDecoder Decoder.unit Decoder.bool)
    let unitP := WordPort.ofDecoder Decoder.unit Decoder.unit
    AuthGlobalBoundedEmulation party control unitP unitP iG tagFlagSetup {false} (fun _ => none)
      tagWriteProto tagIdleProto :=
  ⟨WordPort.computable_partyIndex _, tagFlagSetup_isPPT iG, tagWriteProto_isPPT iG,
    tagIdleProto_isPPT iG, (tagWrite_dummyWitness iG).authEmulatesOn_execCut_of_subsingleton
      (tagDummyScoped_isReachable iG) (fun _ _ => inferInstanceAs (Subsingleton PUnit.{1})) control⟩

/-- Unscoped `GlobalProfile.execCut` fails for `tagWriteProto` vs `tagIdleProto` over
`tagFlagSetup` (even against `GlobalSteadyAdversary`, advantage `1`). -/
theorem not_globalEmulatesOn_execCut_tagWrite_tagIdle
    (iG : WordInterface (Stamped Bool (fun _ : Bool => Bool))) :
    let party := WordPort.party (n := 1) (WordPort.ofDecoder Decoder.unit Decoder.bool)
    let unitP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let rU := party.sum unitP
    let π := bindTarget (B := Stamped Bool (fun _ : Bool => Bool)) (inside {false}) tagWriteProto
    let φ := bindTarget (B := Stamped Bool (fun _ : Bool => Bool)) (inside {false}) tagIdleProto
    ¬ GlobalEmulatesOn party rU iG
        ((GlobalProfile.execCut party unitP rU iG tagFlagSetup π).andAdversary
          (GlobalSteadyAdversary rU rU iG))
        (GlobalProfile.execCut party unitP rU iG tagFlagSetup φ) tagFlagSetup π φ := by
  intro party unitP rU π φ hEm
  obtain ⟨S, w⟩ := hEm (gDummyAdversary 1 _ _ _)
    ⟨GlobalAdversary.isPPT_gDummyAdversary 1 rU iG, trivial, globalSteadyAdversary_dummy 1 rU iG⟩
  exact not_close_of_advantage_one (gAdvantage_tagForge_eq_one S)
    (w.close ∅ (tagForgeEnv _ _) ⟨tagForgeEnv_isPPT rU iG, GlobalExecCap.of_reachable
      (globalAdversaryCap_dummy party rU iG ∅ _) (tagProto_isReachable iG _)
      (tagFlagSetup_isReachable iG)⟩)

/-- Sharpness of `Disjoint D E`: composing `tagWriteProto` vs `tagIdleProto` with overlapping
`tagReadHybrid {false} ⟨false, rfl⟩` fails `authExecCut` even against `GlobalSteadyAdversary`. -/
theorem not_authCompose_execCut_overlap
    (iG : WordInterface (Stamped Bool (fun _ : Bool => Bool))) :
    let party := WordPort.party (n := 1) (WordPort.ofDecoder Decoder.unit Decoder.bool)
    let unitP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let oNet := unitP.sum (party.sum unitP)
    let oU := outerNetPort party unitP party unitP
    let ρ := tagReadHybrid ({false} : Set Bool) ⟨false, rfl⟩
    let D₂ : Set Bool := {false} ∪ {false}
    ¬ GlobalEmulatesOn party oU iG ((authExecCut party oNet oU iG tagFlagSetup D₂ (fun _ => none)
            (GlobalPort.compose ρ tagWriteProto)).andAdversary (GlobalSteadyAdversary oU oU iG))
        (authExecCut party oNet oU iG tagFlagSetup D₂ (fun _ => none)
          (GlobalPort.compose ρ tagIdleProto)) tagFlagSetup
        (bindTarget (B := Stamped Bool (fun _ : Bool => Bool)) (inside D₂)
          (GlobalPort.compose ρ tagWriteProto))
        (bindTarget (B := Stamped Bool (fun _ : Bool => Bool)) (inside D₂)
          (GlobalPort.compose ρ tagIdleProto)) := by
  intro party unitP oNet oU ρ D₂ hEm
  obtain ⟨S, w⟩ := hEm (gDummyAdversary 1 _ _ _)
    ⟨GlobalAdversary.isPPT_gDummyAdversary 1 oU iG, ⟨trivial, isAccessRouted_dummy D₂ _⟩,
      globalSteadyAdversary_dummy 1 oU iG⟩
  let Z := bindEnv (B := Stamped Bool tagBoolSpec) (Prod.mk .environment)
    (tagPollEnv (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
  have hcapP : GlobalProtocolCap party oNet iG
      (bindTarget (B := Stamped Bool tagBoolSpec) (inside D₂) (GlobalPort.compose ρ tagWriteProto))
      (gDummyAdversary 1 _ _ _) ∅ Z := by
    rw [bindTarget_inside_compose]
    exact globalProtocolCap_gCompose (((tagProto_isReachable _ _).gHybridWrap
        (nq := party.sum unitP)).routeCorrupt.passRight.replyCapOn _ ∅)
      ((tagProto_isReachable iG _).routeCorrupt.shareRight.replyCapOn _ ∅)
  have hZ : Z = fun _ _ => do
      let out ← ProbOracleComp.query
        (spec := execSpec 1 Unit Bool _ _ ⊕ₒ Stamped Bool tagBoolSpec)
        (Sum.inl (Sum.inl ((0 : Fin 1), ())))
      return out.getD false := by
    funext _ _
    simp only [Z, bindEnv, tagPollEnv, GlobalPort.rename, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, onRight_inl]
  exact not_close_of_advantage_one (fun κ => hZ ▸ gAdvantage_tagOverlap_eq_one S κ)
    (w.close ∅ Z ⟨tagPollEnv_bound_isPPT oU iG, ⟨globalAdversaryCap_dummy party oU iG ∅ Z, hcapP,
        (tagFlagSetup_isReachable iG).replyCapOn _ ∅⟩,
      isOutsideEnv_environment D₂ _ ∅ _⟩)

/- (a) Positive non-vacuous disjoint-reservation & sibling-`SessionPath` composition on
`D = {false}`, `E = {true}` with closed `IsPPT` execution. -/
private example :
    let iG := stampedInterface Decoder.bool tagBoolI
    let ρ := tagReadHybrid ({true} : Set Bool) ⟨true, rfl⟩
    let D₂ : Set Bool := {false} ∪ {true}
    let Z := bindEnv (B := Stamped Bool tagBoolSpec) (Prod.mk .environment) (tagPollEnv _ _)
    AuthGlobalBoundedEmulation tagPartyPort tagOuterPort tagOuterNet tagOuterNet iG tagFlagSetup D₂
        (fun _ => none) (GlobalPort.compose ρ tagWriteProto) (GlobalPort.compose ρ tagIdleProto) ∧
      IsPPT encBool (fun κ z => GlobalExec tagFlagSetup
        (bindTarget (B := Stamped Bool tagBoolSpec) (inside D₂)
          (GlobalPort.compose ρ tagWriteProto)) (gDummyAdversary 1 _ _ _) ∅ Z κ z) := by
  intro iG ρ D₂ Z
  have hp := WordPort.computable_partyIndex (n := 1) (WordPort.ofDecoder Decoder.unit Decoder.bool)
  have hρ := tagReadHybrid_isPPT iG {true} ⟨true, rfl⟩
  have hρR := tagProto_isReachable ((WordInterface.net tagPartyPort).sum iG)
    (bindOuter (B := Stamped Bool tagBoolSpec) (inside {true}) ρ)
  have _ := authCompose_children_steady_execCut_of_reachable hp hρ (tagWrite_dummyWitness iG) hρR
    (tagProto_isReachable iG _) (tagDummyScoped_isReachable iG) (SessionPath.mk () []).child
    Bool.false_ne_true (fun | _, rfl => SessionPath.mem_subtree _)
    (fun | _, rfl => SessionPath.mem_subtree _) tagOuterPort
  exact ⟨⟨hp, tagFlagSetup_isPPT iG,
      isPPT_bindTarget_compose_of_subsingleton hp hρ (tagWriteProto_isPPT iG)
        (tagProto_isReachable iG _) (fun _ _ => inferInstanceAs (Subsingleton Unit)),
      isPPT_bindTarget_compose_of_subsingleton hp hρ (tagIdleProto_isPPT iG)
        (tagProto_isReachable iG _) (fun _ _ => inferInstanceAs (Subsingleton Unit)),
      authCompose_execCut_of_subsingleton hp hρ (tagWrite_dummyWitness iG) hρR
        (tagProto_isReachable iG _) (tagDummyScoped_isReachable iG) (by simp)
        (fun _ _ => inferInstanceAs (Subsingleton PUnit.{1})) tagOuterPort⟩,
    isPPT_globalExec_authCompose_of_cuts hp hp (tagFlagSetup_isPPT iG) hρ (tagWriteProto_isPPT iG)
      (GlobalAdversary.isPPT_gDummyAdversary 1 tagOuterPort iG) (tagPollEnv_bound_isPPT _ iG)
      (globalAdversaryCap_dummy tagPartyPort tagOuterPort iG ∅ Z)
      ((hρR.gHybridWrap (nq := tagRoutedPort)).routeCorrupt.passRight.replyCapOn _ ∅)
      ((tagProto_isReachable iG _).routeCorrupt.shareRight.replyCapOn _ ∅)
      ((tagFlagSetup_isReachable iG).replyCapOn _ ∅)⟩

/- (b) `#10521` control-port (exact `2 ^ (κ + 1)` vs `2 ^ (κ + 1) - 1`) and direct stamped-setup
echo-doubling separations with an `atPosition` leaf protocol. -/
private example (κ : ℕ) :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let iG := stampedInterface Decoder.bool (WordInterface.net bits)
    let rU := tagPartyPort.sum tagUnitPort
    let π := atPosition (D := ({false} : Set Bool)) ⟨false, rfl⟩ tagSilentBitsProto
    let G := ignoreStamp Bool gEchoDoubleSetup
    let A := gEchoDoubleAdv 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (Stamped Bool (netSpec (List Bool) (List Bool)))
    let Z := gEchoFeedbackEnv 1 Unit Bool (Stamped Bool (netSpec (List Bool) (List Bool)))
    let o : ((WordInterface.exec tagPartyPort rU).sum iG).Channel × List Bool →
      StateT PUnit PMF (List Bool) := fun _ => pure []
    (bindTarget (B := Stamped Bool _) (inside {false}) π).IsPPT tagPartyPort tagUnitPort iG ∧
      RepliesFitOn (gLiftAdversary (A κ ∅)) _ ((WordInterface.exec tagPartyPort bits).sum iG)
        0 (2 ^ (κ + 1)) o (Z κ []) .unit .unit ∧
      ¬ RepliesFitOn (gLiftAdversary (A κ ∅)) _ ((WordInterface.exec tagPartyPort bits).sum iG)
        0 (2 ^ (κ + 1) - 1) o (Z κ []) .unit .unit ∧
      ¬ (authExecCut tagPartyPort tagUnitPort bits iG G {false} (fun _ => none)
          π).Tests tagPartyPort bits iG A ∅ Z ∧
      ¬ (authExecCut tagPartyPort tagUnitPort rU iG G {false} (fun _ => none)
          π).Tests tagPartyPort rU iG (gDummyAdversary 1 _ _ _) ∅
          (bindEnv (B := Stamped Bool _) (Prod.mk .environment)
            (gSetupEchoFeedbackEnv 1 Unit Bool _ _)) := by
  intro bits iG rU π G A Z o
  obtain ⟨_, _, hRej⟩ := authEchoDouble_execCut_separation tagPartyPort tagUnitPort iG G
    {false} (fun _ => none) π ∅
  obtain ⟨_, _, _, _, hSRej⟩ := authSetupEchoDouble_execCut_separation Decoder.bool tagPartyPort
    tagUnitPort {false} (fun _ => none) π (tagProto_isReachable iG _) ∅
  have hpos : 0 < 2 ^ (κ + 1) := Nat.two_pow_pos (κ + 1)
  refine ⟨isPPT_bindTarget_atPosition Decoder.bool _ ⟨false, rfl⟩ tagSilentBitsProto_isPPT,
    (gEchoDouble_repliesFitOn_iff tagPartyPort rU iG κ 0 _ ∅ [] o .unit).mpr le_rfl, fun h => ?_,
    hRej, hSRej⟩
  have := (gEchoDouble_repliesFitOn_iff tagPartyPort rU iG κ 0 _ ∅ [] o .unit).mp h
  omega

/- (c) Reservation-isolation, overlap, and overlapping-reader strict-PPT boundary on
`stampedInterface Decoder.bool tagBoolI`. -/
private example :
    let iG := stampedInterface Decoder.bool tagBoolI
    (bindOuter (B := Stamped Bool tagBoolSpec) (inside {false})
      (tagReadHybrid {false} ⟨false, rfl⟩)).IsPPT tagPartyPort tagUnitPort tagPartyPort iG := by
  intro iG
  have _ := And.intro (authBoundedEmulation_tagWrite_tagIdle iG tagRoutedPort)
    (And.intro (not_globalEmulatesOn_execCut_tagWrite_tagIdle iG)
      (not_authCompose_execCut_overlap iG))
  exact tagReadHybrid_isPPT iG {false} ⟨false, rfl⟩

/- (d) Authenticated-position non-forgery & static-corruption delegation boundary. -/
private example :
    let iG := stampedInterface Decoder.bool tagBoolI
    let forger := oneQueryAdv (Stamped Bool tagBoolSpec) (RoutedNetQ 1 Unit Unit)
      (RoutedNetR Bool Unit) (.component false, true)
    let deleg := tagDelegatedAdv (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
    let pNone := authExecCut tagPartyPort tagUnitPort tagUnitPort iG tagFlagSetup
      {false} (fun _ => none) tagWriteProto
    let pOwn := authExecCut tagPartyPort tagUnitPort tagUnitPort iG tagFlagSetup
      {false} (fun _ => some 0) tagWriteProto
    (GlobalProfile.execCut tagPartyPort tagUnitPort tagUnitPort iG tagFlagSetup
        (bindTarget (B := Stamped Bool tagBoolSpec) (inside {false}) tagWriteProto)).Eligible
        tagUnitPort iG forger ∧
      ¬ pNone.Eligible tagUnitPort iG forger ∧ ¬ pOwn.Eligible tagUnitPort iG forger ∧
      pOwn.Eligible tagUnitPort iG (routeAccess deleg) ∧
      ¬ pNone.Eligible tagUnitPort iG (routeAccess deleg) := by
  intro iG forger deleg pNone pOwn
  let rU := tagPartyPort.sum tagUnitPort
  have hdel : (routeAccess deleg).IsPPT rU tagUnitPort iG :=
    (isPPT_routeAccess_iff Decoder.bool tagBoolI (PolySet.ofFinite encBool {false})
      (fun _ => some 0) (.of_finite _) rU tagUnitPort deleg).mpr fun _ => oneQueryAdv_isPPT rU _ _
  exact ⟨⟨oneQueryAdv_isPPT rU iG _, trivial⟩,
    fun ⟨_, _, hr⟩ => not_queriesSatisfy_oneQueryAdv (fun _ => none) ∅ (by simp [access])
      (hr.queriesSatisfy 0 ∅ () ()),
    fun ⟨_, _, hr⟩ => not_queriesSatisfy_oneQueryAdv (fun _ => some 0) ∅ (by simp [access])
      (hr.queriesSatisfy 0 ∅ () ()),
    ⟨hdel, trivial, deleg, rfl⟩, fun ⟨_, _, hr⟩ => not_queriesSatisfy_tagDelegatedAdv_unowned _ _
      (hr.queriesSatisfy 0 {0} () ())⟩

end Separations

end Cslib.Crypto.Protocols.UC.Computational
