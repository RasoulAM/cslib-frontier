/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCutConcrete.Core
import CslibFrontier.Crypto.Protocols.UC.AdaptiveCompositionConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveHybridSim
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Concrete runtime-budget execution-capped adaptive UC theorems

Original library infrastructure (no cited theorem), lifting concrete call-bounded adaptive UC
(`AdaptiveConcrete`, `AdaptiveCompositionConcrete`) into execution-capped computational adaptive UC
(`AdaptiveProfile.execCut`, `AdaptiveProfile.steadyExecCut`, `AdaptiveBoundedEmulation`) indexed by
`RuntimeBudget`. See `AdaptiveExecCutConcrete.Core` for the profile layer, reachable reply-bound
closures, `HasBoundedStatePPT`, and `RuntimeBudget` bridge, and
`AdaptiveExecCutConcrete.Separations` for sharpness separations and inline non-vacuity witnesses.

## Model and scope

Lives in this library's fixed-`n`-party, single-session, pull-only, word-port snapshot
adaptive-corruption UC model (`adaptiveExec`, `adaptiveRouter`, `CorruptionMode`, `PartyMemory`).
No equivalence is claimed to Canetti's ITM UC model or Section 7.1.1 write-once non-erasing storage
and coin exposure ([Canetti2020]). Generic `(composeAdaptive ρ σ).IsPPT` is not assumed or proved;
asymptotic `composeAdaptive` theorems follow `AdaptiveExecCut` by returning `AdaptiveWitness` at
matched `execCut` profiles paired with closed untruncated `IsPPT encBool` execution laws on both
endpoints. Uniform runtime theorems use `AdaptiveConcreteProfile.ofRuntime`, bounding `(Z, draw)`
while leaving `A`'s concrete resource bounds explicit (`IsBounded`, `Machine.RepliesWithin`,
`IsReachableReplyBounded`, `IsSteady`, or `HasBoundedStatePPT`).

## Main results

All theorems below live in `Cslib.Crypto.Protocols.UC.Computational`:
* `adaptiveConcreteWitness_of_dummy_execCut_runtime_of_erasing`,
  `adaptiveConcreteEmulates_steadyExecCut_runtime_of_dummy`,
  `adaptiveConcreteEmulates_execCut_runtime_of_dummy_boundedState`,
  `adaptiveConcreteWitness_dummy_of_steadyExecCut_runtime`: concrete `RuntimeBudget`
  execution-capped adaptive dummy-adversary lifts and converse projection.
* `adaptiveBoundedEmulation_of_dummy_adaptiveEnvWithin_boundedState`,
  `adaptiveBoundedEmulation_of_dummy_adaptiveEnvWithin_subsingleton`: asymptotic
  `AdaptiveBoundedEmulation` lifts from `AdaptiveEnvWithin` without `IsBounded` on `A`, `S_D`, `Z`.
* `composeAdaptive_dummy_execCut_runtime_of_corruptSync`,
  `composeAdaptive_execCut_runtime_of_erasing`,
  `composeAdaptive_execCut_runtime_of_corruptSync`,
  `composeAdaptive_universal_execCut_runtime`,
  `composeAdaptive_trans_execCut_runtime`: concrete `RuntimeBudget` execution-capped single-session
  `composeAdaptive` universal composition and two-step sequential composition with explicit
  `ε₁ + ε₂` and simulator call/reply overhead.
* `composeAdaptive_steadyExecCut_of_adaptiveEnvWithin`,
  `composeAdaptive_execCut_of_adaptiveEnvWithin_boundedState`: asymptotic `execCut`
  `composeAdaptive` lifts paired with closed `IsPPT encBool` execution laws.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM
open AdaptiveConcreteProfile (ofRuntime execCutRuntime)
open scoped NNReal

/-! ### 1. Concrete and asymptotic execution-capped dummy-adversary lifting -/

section DummyLift

variable {n : ℕ} {I O N₁ R₁ V₁ N₂ R₂ V₂ Q R : Type}
  {mode : CorruptionMode} {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
  {net₁ : WordPort N₁ R₁} {encV₁ : V₁ ↪ List Bool} {dV₁ : Decoder encV₁}
  {net₂ : WordPort N₂ R₂} {encV₂ : V₂ ↪ List Bool} {dV₂ : Decoder encV₂}
  {P : AdaptiveProtocol n I O N₁ R₁ V₁} {F : AdaptiveProtocol n I O N₂ R₂ V₂}

private theorem execCut_carry_compAdaptiveSim
    {A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R}
    {S_D : AdaptiveAdversary n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)}
    {Z : AdaptiveEnvironment n I O Q R}
    (hcapX : AdaptiveExecCap mode party net₁ dV₁ control P A Z)
    (hcapS : AdaptiveExecCap mode party net₂ dV₂ (WordPort.adaptiveNet party net₁ dV₁) F S_D
      (absorbAdaptiveAdversary A Z)) :
    AdaptiveExecCap mode party net₂ dV₂ control F (compAdaptiveSim S_D A) Z :=
  ⟨adaptiveAdversaryCap_compAdaptiveSim hcapX.1 hcapS.1, by
    dsimp only [AdaptiveProtocolCap]
    rw [absorbAdaptiveAdversary_compAdaptiveSim]
    exact hcapS.2⟩

/-- Concrete `RuntimeBudget` execution-capped dummy-adversary lift for a steady adversary `A` of
call budget `qA`: compiles dummy simulator `S_D` (budget `qD`) to `compAdaptiveSim S_D A` of call
budget `adaptiveCompSimBound (qD κ) (qA κ)` and error
`ε κ (adaptiveAbsorbBound (2 * b.env.steps) (qA κ))`, transferring `AdaptiveExecCap`. -/
private theorem adaptiveConcreteWitness_of_dummy_execCut_runtime
    {minCap₁ minCap₂ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R)
    {S_D : AdaptiveAdversary n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)}
    (hAsteady : A.IsSteady (WordPort.adaptiveNet party net₁ dV₁) control)
    (hSD_ppt : S_D.IsPPT (WordPort.adaptiveNet party net₂ dV₂)
      (WordPort.adaptiveNet party net₁ dV₁))
    (hSD_init : ComputableInPolyTime S_D.initial encUnary (encFinite (Finset (Fin n))))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode P (adaptiveDummyAdversary A.initial N₁ R₁))
      (adaptiveWorld mode F S_D) AdaptiveEnvWithin ε)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hcapS : ∀ Z, AdaptiveExecCap mode party net₁ dV₁ control P A Z →
      AdaptiveExecCap mode party net₂ dV₂ (WordPort.adaptiveNet party net₁ dV₁) F S_D
        (absorbAdaptiveAdversary A Z))
    (hbdP : ∀ κ Z, AdaptiveExecCap mode party net₁ dV₁ control P A Z →
      AdaptiveExecReplyBoundedOn mode party control P A κ (minCap₁ κ))
    (hbdF : ∀ κ Z, AdaptiveExecCap mode party net₁ dV₁ control P A Z →
      AdaptiveExecReplyBoundedOn mode party control F (compAdaptiveSim S_D A) κ (minCap₁ κ)) :
    (∀ κ, ((compAdaptiveSim S_D A).machine κ).IsBounded (adaptiveCompSimBound (qD κ) (qA κ))) ∧
      AdaptiveConcreteWitness mode
        (execCutRuntime mode party net₁ dV₁ control P minCap₁)
        (execCutRuntime mode party net₂ dV₂ control F minCap₂)
        P F A (compAdaptiveSim S_D A)
        (fun _ b => b) (fun κ b => ε κ (adaptiveAbsorbBound (2 * b.env.steps) (qA κ))) :=
  let ⟨hsimB, hInd⟩ := compAdaptiveSim_indistinguishableWithin A hSD hA hReal
  ⟨hsimB, AdaptiveConcreteWitness.of_adaptiveEnvWithin_runtime hInd
    ⟨SteadyAdversaryAdmissible.isPPT_compSim hAsteady hSD_ppt, hSD_init⟩
    hmin (fun _ h => execCut_carry_compAdaptiveSim h (hcapS _ h)) hbdP hbdF⟩

/-- Concrete `RuntimeBudget` execution-capped dummy-adversary lift for `.erasing`, reachably
reply-bounded protocols `P`, `F`: extracts polynomially bounded protocol-only dummy-execution reply
caps `netCap₁`, `netCap₂` before adversary and error quantification, and for any reachably
reply-bounded `A`, `S_D` preserves `IsReachableReplyBounded` on `compAdaptiveSim S_D A` and
produces a polynomially bounded `minCap` dominating `netCap₁` and `netCap₂` ahead of `{qD, qA}`,
`{ε}`, and `hReal`, tracking `adaptiveCompSimBound (qD κ) (qA κ)`. -/
theorem adaptiveConcreteWitness_of_dummy_execCut_runtime_of_erasing
    (hPE : P.memory = .erasing) (hFE : F.memory = .erasing)
    (hPR : P.IsReachableReplyBounded party net₁ encV₁)
    (hFR : F.IsReachableReplyBounded party net₂ encV₂) :
    ∃ netCap₁ netCap₂ : ℕ → ℕ, PolynomiallyBounded netCap₁ ∧ PolynomiallyBounded netCap₂ ∧
      (∀ (C₀ : ℕ → Finset (Fin n)) (κ : ℕ),
        AdaptiveExecReplyBoundedOn mode party (WordPort.adaptiveNet party net₁ dV₁)
          P (adaptiveDummyAdversary C₀ N₁ R₁) κ (netCap₁ κ) ∧
        AdaptiveExecReplyBoundedOn mode party (WordPort.adaptiveNet party net₂ dV₂)
          F (adaptiveDummyAdversary C₀ N₂ R₂) κ (netCap₂ κ)) ∧
      ∀ (A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R)
        {S_D : AdaptiveAdversary n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)},
        A.IsReachableReplyBounded (WordPort.adaptiveNet party net₁ dV₁) control →
        S_D.IsReachableReplyBounded (WordPort.adaptiveNet party net₂ dV₂)
          (WordPort.adaptiveNet party net₁ dV₁) →
        (compAdaptiveSim S_D A).IsReachableReplyBounded
          (WordPort.adaptiveNet party net₂ dV₂) control ∧
        ∃ minCap : ℕ → ℕ, PolynomiallyBounded minCap ∧
          (∀ κ, netCap₁ κ ≤ minCap κ) ∧ (∀ κ, netCap₂ κ ≤ minCap κ) ∧
          ∀ {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0},
            A.IsSteady (WordPort.adaptiveNet party net₁ dV₁) control →
            S_D.IsPPT (WordPort.adaptiveNet party net₂ dV₂)
              (WordPort.adaptiveNet party net₁ dV₁) →
            ComputableInPolyTime S_D.initial encUnary (encFinite (Finset (Fin n))) →
            (∀ κ, (S_D.machine κ).IsBounded (qD κ)) →
            (∀ κ, (A.machine κ).IsBounded (qA κ)) →
            Game.IndistinguishableWithin
              (adaptiveWorld mode P (adaptiveDummyAdversary A.initial N₁ R₁))
              (adaptiveWorld mode F S_D) AdaptiveEnvWithin ε →
            (∀ κ, ((compAdaptiveSim S_D A).machine κ).IsBounded
              (adaptiveCompSimBound (qD κ) (qA κ))) ∧
            AdaptiveConcreteWitness mode
              (execCutRuntime mode party net₁ dV₁ control P minCap)
              (execCutRuntime mode party net₂ dV₂ control F minCap)
              P F A (compAdaptiveSim S_D A)
              (fun _ b => b)
              (fun κ b => ε κ (adaptiveAbsorbBound (2 * b.env.steps) (qA κ))) := by
  obtain ⟨netCap₁, hnet₁, hR₁⟩ := AdaptiveExecReplyBoundedOn.of_erasing_repliesWithin dV₁ hPR hPE
  obtain ⟨netCap₂, hnet₂, hR₂⟩ := AdaptiveExecReplyBoundedOn.of_erasing_repliesWithin dV₂ hFR hFE
  refine ⟨netCap₁, netCap₂, hnet₁, hnet₂, fun C₀ κ =>
    ⟨hR₁ mode _ (adaptiveDummyAdversary C₀ N₁ R₁) (fun _ => le_rfl)
        (Machine.repliesWithin_id _ _) κ,
      hR₂ mode _ (adaptiveDummyAdversary C₀ N₂ R₂) (fun _ => le_rfl)
        (Machine.repliesWithin_id _ _) κ⟩,
    fun A {S_D} hAR hSR => ?_⟩
  obtain ⟨cP, hcP, hbdP⟩ := AdaptiveExecReplyBoundedOn.of_erasing_reachable dV₁ hPR hPE hAR
  have hSimR := hSR.compAdaptiveSim hAR
  obtain ⟨cF, hcF, hbdF⟩ := AdaptiveExecReplyBoundedOn.of_erasing_reachable dV₂ hFR hFE hSimR
  let minCap (κ : ℕ) := (cP κ + cF κ) + (netCap₁ κ + netCap₂ κ)
  refine ⟨hSimR, minCap, (hcP.add hcF).add (hnet₁.add hnet₂),
    fun κ => (Nat.le_add_right _ _).trans (Nat.le_add_left _ _),
    fun κ => (Nat.le_add_left _ _).trans (Nat.le_add_left _ _),
    fun {qD qA ε} hAsteady hSD_ppt hSD_init hSD hA hReal =>
      adaptiveConcreteWitness_of_dummy_execCut_runtime A hAsteady hSD_ppt hSD_init hSD hA hReal
        (minCap₁ := minCap) (minCap₂ := minCap) (fun _ => le_rfl)
        (fun _ _ => AdaptiveExecCap.of_erasing_reachable mode dV₂ hFR hFE hSR _)
        (fun κ _ _ => (hbdP mode κ).mono ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
        (fun κ _ _ => (hbdF mode κ).mono ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))⟩

private theorem adaptiveConcreteEmulates_execCut_runtime_of_dummy_aux
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (advPred : AdaptiveAdversary n I O N₁ R₁ V₁ Q R → Prop)
    (hPE : P.memory = .erasing) (hFE : F.memory = .erasing)
    (hPR : P.IsReachableReplyBounded party net₁ encV₁)
    (hFR : F.IsReachableReplyBounded party net₂ encV₂) :
    ∃ netCap₁ netCap₂ : ℕ → ℕ, PolynomiallyBounded netCap₁ ∧ PolynomiallyBounded netCap₂ ∧
      ∀ (simCap minCap : ℕ → ℕ),
        (∀ κ, netCap₁ κ ≤ simCap κ) → (∀ κ, netCap₂ κ ≤ minCap κ) → (∀ κ, netCap₁ κ ≤ minCap κ) →
        (∀ C₀ : ℕ → Finset (Fin n), ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
          ∃ S_D : AdaptiveAdversary n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁),
            ComputableInPolyTime S_D.initial encUnary (encFinite (Finset (Fin n))) ∧
            (∀ κ, (S_D.machine κ).IsBounded (qD κ)) ∧
            S_D.IsReachableReplyBounded (WordPort.adaptiveNet party net₂ dV₂)
              (WordPort.adaptiveNet party net₁ dV₁) ∧
            Machine.RepliesWithin (n := 0) (fun κ _ => S_D.machine κ)
              (WordInterface.net (WordPort.adaptiveNet party net₂ dV₂))
              (WordInterface.net (WordPort.adaptiveNet party net₁ dV₁)) netCap₂ simCap ∧
            (∀ A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R,
              A.IsPPT (WordPort.adaptiveNet party net₁ dV₁) control → advPred A →
              (compAdaptiveSim S_D A).IsPPT (WordPort.adaptiveNet party net₂ dV₂) control) ∧
            Game.IndistinguishableWithin
              (adaptiveWorld mode P (adaptiveDummyAdversary C₀ N₁ R₁))
              (adaptiveWorld mode F S_D) AdaptiveEnvWithin ε) →
        AdaptiveConcreteEmulates mode
          (ofRuntime party control
            ((AdaptiveProfile.execCut mode party net₁ dV₁ control P).withAdversary fun A =>
              advPred A ∧ (∀ κ, (A.machine κ).IsBounded (qA κ)) ∧
              Machine.RepliesWithin (n := 0) (fun κ _ => A.machine κ)
                (WordInterface.net (WordPort.adaptiveNet party net₁ dV₁))
                (WordInterface.net control) simCap minCap) minCap)
          (ofRuntime party control
            ((AdaptiveProfile.execCut mode party net₂ dV₂ control F).withAdversary fun S =>
              (∀ κ, (S.machine κ).IsBounded (adaptiveCompSimBound (qD κ) (qA κ))) ∧
              Machine.RepliesWithin (n := 0) (fun κ _ => S.machine κ)
                (WordInterface.net (WordPort.adaptiveNet party net₂ dV₂))
                (WordInterface.net control) netCap₂ minCap) minCap)
          P F (fun _ b => b) (fun κ b => ε κ (adaptiveAbsorbBound (2 * b.env.steps) (qA κ))) := by
  obtain ⟨c₁, hc₁, hR₁⟩ := AdaptiveExecReplyBoundedOn.of_erasing_repliesWithin dV₁ hPR hPE
  obtain ⟨c₂, hc₂, hR₂⟩ := AdaptiveExecReplyBoundedOn.of_erasing_repliesWithin dV₂ hFR hFE
  refine ⟨c₁, c₂, hc₁, hc₂, fun simCap minCap h1s h2m h1m hD A ⟨hAppt, hAinit, hAp, hAq, hAr⟩ => ?_⟩
  obtain ⟨S_D, hSDi, hSDq, hSDR, hSDrw, hcompPPT, hReal⟩ := hD A.initial hAinit
  obtain ⟨hsimB, hInd⟩ := compAdaptiveSim_indistinguishableWithin A hSDq hAq hReal
  have hArw₁ : Machine.RepliesWithin (n := 0) (fun κ _ => A.machine κ)
      (WordInterface.net (WordPort.adaptiveNet party net₁ dV₁))
      (WordInterface.net control) c₁ minCap :=
    fun κ _ q s x hx => hAr κ ∅ q s x (OracleComp.supportWith_mono (fun
      | .inl _ => Set.subset_univ _
      | .inr _ => fun _ hr => hr.trans (h1s κ)) _ hx)
  have hSimRW := Machine.RepliesWithin.comp hAr hSDrw
  exact ⟨compAdaptiveSim S_D A, AdaptiveConcreteWitness.of_adaptiveEnvWithin_runtime hInd
    ⟨hcompPPT A hAppt hAp, hSDi, hsimB, hSimRW⟩ (fun _ => le_rfl)
    (fun _ h => execCut_carry_compAdaptiveSim h
      (AdaptiveExecCap.of_erasing_reachable mode dV₂ hFR hFE hSDR _))
    (fun κ _ _ => hR₁ mode control A h1m hArw₁ κ)
    (fun κ _ _ => hR₂ mode control (compAdaptiveSim S_D A) h2m hSimRW κ)⟩

/-- Uniform concrete `RuntimeBudget` execution-capped dummy-adversary lift over all steady outer
adversaries with call budget `qA` and reply cap `Machine.RepliesWithin ... simCap minCap`, yielding
composed simulators of call budget `adaptiveCompSimBound (qD κ) (qA κ)` and reply cap
`Machine.RepliesWithin ... netCap₂ minCap`. -/
theorem adaptiveConcreteEmulates_steadyExecCut_runtime_of_dummy
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hPE : P.memory = .erasing) (hFE : F.memory = .erasing)
    (hPR : P.IsReachableReplyBounded party net₁ encV₁)
    (hFR : F.IsReachableReplyBounded party net₂ encV₂) :
    ∃ netCap₁ netCap₂ : ℕ → ℕ, PolynomiallyBounded netCap₁ ∧ PolynomiallyBounded netCap₂ ∧
      ∀ (simCap minCap : ℕ → ℕ),
        (∀ κ, netCap₁ κ ≤ simCap κ) → (∀ κ, netCap₂ κ ≤ minCap κ) → (∀ κ, netCap₁ κ ≤ minCap κ) →
        (∀ C₀ : ℕ → Finset (Fin n), ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
          ∃ S_D : AdaptiveAdversary n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁),
            S_D.IsPPT (WordPort.adaptiveNet party net₂ dV₂) (WordPort.adaptiveNet party net₁ dV₁) ∧
            ComputableInPolyTime S_D.initial encUnary (encFinite (Finset (Fin n))) ∧
            (∀ κ, (S_D.machine κ).IsBounded (qD κ)) ∧
            S_D.IsReachableReplyBounded (WordPort.adaptiveNet party net₂ dV₂)
              (WordPort.adaptiveNet party net₁ dV₁) ∧
            Machine.RepliesWithin (n := 0) (fun κ _ => S_D.machine κ)
              (WordInterface.net (WordPort.adaptiveNet party net₂ dV₂))
              (WordInterface.net (WordPort.adaptiveNet party net₁ dV₁)) netCap₂ simCap ∧
            Game.IndistinguishableWithin
              (adaptiveWorld mode P (adaptiveDummyAdversary C₀ N₁ R₁))
              (adaptiveWorld mode F S_D) AdaptiveEnvWithin ε) →
        AdaptiveConcreteEmulates mode
          (ofRuntime party control
            ((AdaptiveProfile.steadyExecCut mode party net₁ dV₁ control P).withAdversary fun A =>
              (∀ κ, (A.machine κ).IsBounded (qA κ)) ∧
              Machine.RepliesWithin (n := 0) (fun κ _ => A.machine κ)
                (WordInterface.net (WordPort.adaptiveNet party net₁ dV₁))
                (WordInterface.net control) simCap minCap) minCap)
          (ofRuntime party control
            ((AdaptiveProfile.execCut mode party net₂ dV₂ control F).withAdversary fun S =>
              (∀ κ, (S.machine κ).IsBounded (adaptiveCompSimBound (qD κ) (qA κ))) ∧
              Machine.RepliesWithin (n := 0) (fun κ _ => S.machine κ)
                (WordInterface.net (WordPort.adaptiveNet party net₂ dV₂))
                (WordInterface.net control) netCap₂ minCap) minCap)
          P F (fun _ b => b) (fun κ b => ε κ (adaptiveAbsorbBound (2 * b.env.steps) (qA κ))) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hmain⟩ := adaptiveConcreteEmulates_execCut_runtime_of_dummy_aux
    (mode := mode) (party := party) (control := control) (net₁ := net₁) (dV₁ := dV₁)
    (net₂ := net₂) (dV₂ := dV₂) (qD := qD) (qA := qA) (ε := ε)
    (fun A => A.IsSteady (WordPort.adaptiveNet party net₁ dV₁) control) hPE hFE hPR hFR
  refine ⟨c₁, c₂, hc₁, hc₂, fun simCap minCap h1s h2m h1m hD => ?_⟩
  exact (hmain simCap minCap h1s h2m h1m fun C₀ hC₀ =>
    let ⟨S_D, hSppt, hSDi, hSDq, hSDR, hSDrw, hReal⟩ := hD C₀ hC₀
    ⟨S_D, hSDi, hSDq, hSDR, hSDrw, fun _ _ hAst => SteadyAdversaryAdmissible.isPPT_compSim hAst
      hSppt, hReal⟩).mono (fun _ b => b) (fun _ b => b) _
    (fun _ ⟨hp, ⟨hi, hs⟩, hq, hr⟩ => ⟨hp, hi, hs, hq, hr⟩) (fun _ h => h)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ h => h) (fun _ _ => le_rfl)

/-- Uniform concrete `RuntimeBudget` execution-capped dummy-adversary lift without `IsSteady`, when
each dummy simulator is globally reply-bounded and has `HasBoundedStatePPT`. -/
theorem adaptiveConcreteEmulates_execCut_runtime_of_dummy_boundedState
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hPE : P.memory = .erasing) (hFE : F.memory = .erasing)
    (hPR : P.IsReachableReplyBounded party net₁ encV₁)
    (hFR : F.IsReachableReplyBounded party net₂ encV₂) :
    ∃ netCap₁ netCap₂ : ℕ → ℕ, PolynomiallyBounded netCap₁ ∧ PolynomiallyBounded netCap₂ ∧
      ∀ (simCap minCap : ℕ → ℕ),
        (∀ κ, netCap₁ κ ≤ simCap κ) → (∀ κ, netCap₂ κ ≤ minCap κ) → (∀ κ, netCap₁ κ ≤ minCap κ) →
        (∀ C₀ : ℕ → Finset (Fin n), ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
          ∃ S_D : AdaptiveAdversary n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁),
            S_D.HasBoundedStatePPT (WordPort.adaptiveNet party net₂ dV₂)
              (WordPort.adaptiveNet party net₁ dV₁) ∧
            Machine.IsReplyBounded (n := 0) (fun κ _ => S_D.machine κ)
              (WordInterface.net (WordPort.adaptiveNet party net₂ dV₂))
              (WordInterface.net (WordPort.adaptiveNet party net₁ dV₁)) ∧
            ComputableInPolyTime S_D.initial encUnary (encFinite (Finset (Fin n))) ∧
            (∀ κ, (S_D.machine κ).IsBounded (qD κ)) ∧
            Machine.RepliesWithin (n := 0) (fun κ _ => S_D.machine κ)
              (WordInterface.net (WordPort.adaptiveNet party net₂ dV₂))
              (WordInterface.net (WordPort.adaptiveNet party net₁ dV₁)) netCap₂ simCap ∧
            Game.IndistinguishableWithin
              (adaptiveWorld mode P (adaptiveDummyAdversary C₀ N₁ R₁))
              (adaptiveWorld mode F S_D) AdaptiveEnvWithin ε) →
        AdaptiveConcreteEmulates mode
          (ofRuntime party control
            ((AdaptiveProfile.execCut mode party net₁ dV₁ control P).withAdversary fun A =>
              (∀ κ, (A.machine κ).IsBounded (qA κ)) ∧
              Machine.RepliesWithin (n := 0) (fun κ _ => A.machine κ)
                (WordInterface.net (WordPort.adaptiveNet party net₁ dV₁))
                (WordInterface.net control) simCap minCap) minCap)
          (ofRuntime party control
            ((AdaptiveProfile.execCut mode party net₂ dV₂ control F).withAdversary fun S =>
              (∀ κ, (S.machine κ).IsBounded (adaptiveCompSimBound (qD κ) (qA κ))) ∧
              Machine.RepliesWithin (n := 0) (fun κ _ => S.machine κ)
                (WordInterface.net (WordPort.adaptiveNet party net₂ dV₂))
                (WordInterface.net control) netCap₂ minCap) minCap)
          P F (fun _ b => b) (fun κ b => ε κ (adaptiveAbsorbBound (2 * b.env.steps) (qA κ))) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hmain⟩ := adaptiveConcreteEmulates_execCut_runtime_of_dummy_aux
    (mode := mode) (party := party) (control := control) (net₁ := net₁) (dV₁ := dV₁)
    (net₂ := net₂) (dV₂ := dV₂) (qD := qD) (qA := qA) (ε := ε) (fun _ => True) hPE hFE hPR hFR
  refine ⟨c₁, c₂, hc₁, hc₂, fun simCap minCap h1s h2m h1m hD => ?_⟩
  exact (hmain simCap minCap h1s h2m h1m fun C₀ hC₀ =>
    let ⟨S_D, hBS, hSRB, hSDi, hSDq, hSDrw, hReal⟩ := hD C₀ hC₀
    ⟨S_D, hSDi, hSDq, hSRB.isReachableReplyBounded, hSDrw,
      fun _ hAppt _ => hBS.isPPT_compAdaptiveSim hSRB hAppt, hReal⟩).mono
    (fun _ b => b) (fun _ b => b) _ (fun _ ⟨hp, hi, hq, hr⟩ => ⟨hp, hi, trivial, hq, hr⟩)
    (fun _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ h => h) (fun _ _ => le_rfl)

/-- Converse dummy-adversary projection: any uniform steady `RuntimeBudget` `execCut` emulation
covering `qA` (`1 ≤ qA κ`) and `RepliesWithin simCap minCap` (`simCap κ ≤ minCap κ`) specializes to
`adaptiveDummyAdversary C₀` for every polynomial-time computable initial schedule `C₀`. -/
theorem adaptiveConcreteWitness_dummy_of_steadyExecCut_runtime
    {t : AdaptiveConcreteProfile n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)
      RuntimeBudget}
    {qA simCap minCap : ℕ → ℕ} {Φ : ℕ → RuntimeBudget → RuntimeBudget}
    {ε : ℕ → RuntimeBudget → ℝ≥0}
    (hqA : ∀ κ, 1 ≤ qA κ) (hcap : ∀ κ, simCap κ ≤ minCap κ)
    (h : AdaptiveConcreteEmulates mode
      (ofRuntime party (WordPort.adaptiveNet party net₁ dV₁)
        ((AdaptiveProfile.steadyExecCut mode party net₁ dV₁
            (WordPort.adaptiveNet party net₁ dV₁) P).withAdversary fun A =>
          (∀ κ, (A.machine κ).IsBounded (qA κ)) ∧
          Machine.RepliesWithin (n := 0) (fun κ _ => A.machine κ)
            (WordInterface.net (WordPort.adaptiveNet party net₁ dV₁))
            (WordInterface.net (WordPort.adaptiveNet party net₁ dV₁)) simCap minCap) minCap)
      t P F Φ ε)
    {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n)))) :
    ∃ S_D, AdaptiveConcreteWitness mode
      (execCutRuntime mode party net₁ dV₁ (WordPort.adaptiveNet party net₁ dV₁) P minCap)
      t P F (adaptiveDummyAdversary C₀ N₁ R₁) S_D Φ ε := by
  let aNet₁ := WordPort.adaptiveNet party net₁ dV₁
  obtain ⟨S_D, w⟩ := h (adaptiveDummyAdversary C₀ N₁ R₁)
    ⟨Machine.isPPTFamily_id (WordInterface.net aNet₁), ⟨hC₀,
      steadyAdversaryAdmissible_dummy 0 aNet₁⟩,
      fun κ => (Machine.isBounded_id _).mono (hqA κ),
      (Machine.repliesWithin_id (WordInterface.net aNet₁) simCap).mono hcap⟩
  exact ⟨S_D, w.mono (fun _ b => b) Φ ε id (fun _ _ _ _ ht => ht) (fun _ _ _ _ _ ht => ht)
    (fun _ _ => le_rfl)⟩

/-- Lift per-schedule `AdaptiveEnvWithin` dummy-adversary witnesses with reply-bounded,
bounded-state strict-PPT simulators directly to full `AdaptiveBoundedEmulation` (dropping steadiness
and all `IsBounded` hypotheses on `A`, `S_D`, and `Z`). -/
theorem adaptiveBoundedEmulation_of_dummy_adaptiveEnvWithin_boundedState
    (hrouting : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hP : P.IsPPT party net₁ dV₁) (hF : F.IsPPT party net₂ dV₂)
    (hFE : F.memory = .erasing) (hFR : F.IsReachableReplyBounded party net₂ encV₂)
    (hdum : ∀ C₀ : ℕ → Finset (Fin n),
      ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
      ∃ (S_D : AdaptiveAdversary n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁))
        (ε : ℕ → ℕ → ℝ≥0),
        S_D.HasBoundedStatePPT (WordPort.adaptiveNet party net₂ dV₂)
          (WordPort.adaptiveNet party net₁ dV₁) ∧
        Machine.IsReplyBounded (n := 0) (fun κ _ => S_D.machine κ)
          (WordInterface.net (WordPort.adaptiveNet party net₂ dV₂))
          (WordInterface.net (WordPort.adaptiveNet party net₁ dV₁)) ∧
        ComputableInPolyTime S_D.initial encUnary (encFinite (Finset (Fin n))) ∧
        Game.IndistinguishableWithin
          (adaptiveWorld mode P (adaptiveDummyAdversary C₀ N₁ R₁))
          (adaptiveWorld mode F S_D) AdaptiveEnvWithin ε ∧
        ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible (fun κ => ε κ (q κ))) :
    AdaptiveBoundedEmulation mode party control net₁ dV₁ net₂ dV₂ P F := by
  refine ⟨hrouting, hP, hF, fun A ⟨hAppt, hAinit⟩ => ?_⟩
  obtain ⟨S_D, _, hBS, hSR, hSDi, hInd, hneg⟩ := hdum A.initial hAinit
  have hDumW := adaptiveWitness_execCut_of_adaptiveEnvWithin (net₁ := net₁) (dV₁ := dV₁)
    ⟨hBS.isPPT, hSDi⟩
    (fun _ _ => AdaptiveExecCap.of_erasing_reachable mode dV₂ hFR hFE hSR.isReachableReplyBounded _)
    hInd hneg
  exact ⟨compAdaptiveSim S_D A, hDumW.of_dummy_execCut hAppt (hBS.isPPT_compAdaptiveSim hSR hAppt)⟩

/-- Lift per-schedule `AdaptiveEnvWithin` dummy-adversary witnesses with reachably reply-bounded,
subsingleton-state strict-PPT simulators directly to full `AdaptiveBoundedEmulation`. -/
theorem adaptiveBoundedEmulation_of_dummy_adaptiveEnvWithin_subsingleton
    (hrouting : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hP : P.IsPPT party net₁ dV₁) (hF : F.IsPPT party net₂ dV₂)
    (hFE : F.memory = .erasing) (hFR : F.IsReachableReplyBounded party net₂ encV₂)
    (hdum : ∀ C₀ : ℕ → Finset (Fin n),
      ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
      ∃ (S_D : AdaptiveAdversary n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁))
        (ε : ℕ → ℕ → ℝ≥0),
        S_D.IsPPT (WordPort.adaptiveNet party net₂ dV₂) (WordPort.adaptiveNet party net₁ dV₁) ∧
        S_D.IsReachableReplyBounded (WordPort.adaptiveNet party net₂ dV₂)
          (WordPort.adaptiveNet party net₁ dV₁) ∧
        (∀ κ, Subsingleton (S_D.machine κ).State) ∧
        ComputableInPolyTime S_D.initial encUnary (encFinite (Finset (Fin n))) ∧
        Game.IndistinguishableWithin
          (adaptiveWorld mode P (adaptiveDummyAdversary C₀ N₁ R₁))
          (adaptiveWorld mode F S_D) AdaptiveEnvWithin ε ∧
        ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible (fun κ => ε κ (q κ))) :
    AdaptiveBoundedEmulation mode party control net₁ dV₁ net₂ dV₂ P F :=
  adaptiveBoundedEmulation_of_dummy_adaptiveEnvWithin_boundedState hrouting hP hF hFE hFR
    fun C₀ hC₀ =>
      let ⟨S_D, ε, hSppt, hSR, hsub, hSDi, hInd, hneg⟩ := hdum C₀ hC₀
      ⟨S_D, ε, AdaptiveAdversary.HasBoundedStatePPT.of_subsingleton hSppt hsub,
        hSR.isReplyBounded_of_subsingleton (fun κ _ => hsub κ), hSDi, hInd, hneg⟩

end DummyLift

/-! ### 2. Concrete and asymptotic execution-capped `composeAdaptive` universal composition -/

section ComposeConcrete

variable {n : ℕ} {I O N B J K XQ XR FQ FR GQ GR Vρ V₁ V₂ V₃ Q R : Type}
  {mode : CorruptionMode} {party : WordPort (Fin n × I) (Option O)} {raw : WordPort N B}
  {sub : WordPort (Fin n × J) (Option K)} {nq₁ : WordPort XQ XR} {nq₂ : WordPort FQ FR}
  {nq₃ : WordPort GQ GR} {encVρ : Vρ ↪ List Bool} {dVρ : Decoder encVρ}
  {encV₁ : V₁ ↪ List Bool} {dV₁ : Decoder encV₁}
  {encV₂ : V₂ ↪ List Bool} {dV₂ : Decoder encV₂}
  {encV₃ : V₃ ↪ List Bool} {dV₃ : Decoder encV₃} {control : WordPort Q R}
  {ρ : AdaptiveHybridProtocol n I O N B J K Vρ}
  {π : AdaptiveProtocol n J K XQ XR V₁} {φ : AdaptiveProtocol n J K FQ FR V₂}

private theorem execCut_carry_composeAdaptive_erasing
    {A : AdaptiveAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR)
      (AdaptiveHybridView Vρ V₁) Q R}
    {S_D : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    (hρE : ρ.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw sub encVρ)
    (hφR : φ.IsReachableReplyBounded sub nq₂ encV₂)
    (hSR : S_D.IsReachableReplyBounded (WordPort.adaptiveNet sub nq₂ dV₂)
      (WordPort.adaptiveNet sub nq₁ dV₁))
    {Z : AdaptiveEnvironment n I O Q R}
    (hcapX : AdaptiveExecCap mode party (WordPort.sum raw (WordPort.sum sub nq₁))
      (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π) A Z) :
    AdaptiveExecCap mode party (WordPort.sum raw (WordPort.sum sub nq₂))
      (adaptiveHybridViewDecoder dVρ dV₂) control (composeAdaptive ρ φ)
      (compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A) Z :=
  execCut_carry_compAdaptiveSim (P := composeAdaptive ρ π) (F := composeAdaptive ρ φ) hcapX
    ⟨((hSR.adaptiveHybridSim mode A.initial party raw dVρ).liftRight
        (WordInterface.adaptiveParty party)).replyCapOn _ ∅,
      adaptiveProtocolCap_composeAdaptive mode (.of_erasing hρE) (.of_erasing hφE)
        (hρR.replyCapOn_absorb dVρ nq₂ dV₂ hρE mode A.initial _)
        (hφR.replyCapOn_router dV₂ hφE mode A.initial _)⟩

/-- Concrete `RuntimeBudget` execution-capped dummy-adversary `composeAdaptive` composition under
`CorruptSync` for `.erasing` `ρ`, `φ` and `π.ViewStableOnCorrupt` (given explicit real and ideal
`AdaptiveExecReplyBoundedOn` bounds), achieving simulator budget `qD κ + 1` and error
`ε κ (adaptiveAbsorbBound (2 * b.env.steps) (qρ κ))`. -/
theorem composeAdaptive_dummy_execCut_runtime_of_corruptSync {C₀ : ℕ → Finset (Fin n)}
    {minCap₁ minCap₂ qρ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    {S_D : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (hρE : ρ.memory = .erasing) (hπ_view : π.ViewStableOnCorrupt) (hφE : φ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw sub encVρ)
    (hφR : φ.IsReachableReplyBounded sub nq₂ encV₂)
    (hSR : S_D.IsReachableReplyBounded (WordPort.adaptiveNet sub nq₂ dV₂)
      (WordPort.adaptiveNet sub nq₁ dV₁))
    (hSD_ppt : S_D.IsPPT (WordPort.adaptiveNet sub nq₂ dV₂) (WordPort.adaptiveNet sub nq₁ dV₁))
    (hSync : S_D.CorruptSync mode C₀ φ)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode π (adaptiveDummyAdversary C₀ XQ XR))
      (adaptiveWorld mode φ S_D) AdaptiveEnvWithin ε)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hbdReal : ∀ κ, AdaptiveExecReplyBoundedOn mode party
      (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁)
      (composeAdaptive ρ π) (adaptiveDummyAdversary C₀ _ _) κ (minCap₁ κ))
    (hbdIdeal : ∀ κ, AdaptiveExecReplyBoundedOn mode party
      (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁)
      (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) κ (minCap₁ κ)) :
    (∀ κ, ((adaptiveHybridSim (In := I) (Out := O) (NetQ := N) (NetR := B) (Viewρ := Vρ)
        mode C₀ S_D).machine κ).IsBounded (qD κ + 1)) ∧
      AdaptiveConcreteWitness mode
        (execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₁))
          (adaptiveHybridViewDecoder dVρ dV₁) (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁)
          (composeAdaptive ρ π) minCap₁)
        (execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₂))
          (adaptiveHybridViewDecoder dVρ dV₂) (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁)
          (composeAdaptive ρ φ) minCap₂)
        (composeAdaptive ρ π) (composeAdaptive ρ φ)
        (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D)
        (fun _ b => b) (fun κ b => ε κ (adaptiveAbsorbBound (2 * b.env.steps) (qρ κ))) :=
  let ⟨hHD, hInd⟩ := composeAdaptive_dummy_indistinguishableWithin_of_corruptSync
    (.of_erasing hρE) hπ_view (.of_erasing hφE) hSync hρ hSD hReal
  ⟨hHD, AdaptiveConcreteWitness.of_adaptiveEnvWithin_runtime hInd
    ⟨hSD_ppt.adaptiveHybridSim mode hC₀ party raw dVρ, hC₀⟩ hmin
    (fun _ _ => ⟨((hSR.adaptiveHybridSim mode C₀ party raw dVρ).liftRight
        (WordInterface.adaptiveParty party)).replyCapOn _ ∅,
      adaptiveProtocolCap_composeAdaptive mode (.of_erasing hρE) (.of_erasing hφE)
        (hρR.replyCapOn_absorb dVρ nq₂ dV₂ hρE mode C₀ _)
        (hφR.replyCapOn_router dV₂ hφE mode C₀ _)⟩)
    (fun κ _ _ => hbdReal κ) (fun κ _ _ => hbdIdeal κ)⟩

private theorem composeAdaptive_execCut_runtime_of_ind
    {qD qA : ℕ → ℕ} {ε_out : ℕ → ℕ → ℝ≥0}
    (A : AdaptiveAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR)
      (AdaptiveHybridView Vρ V₁) Q R)
    {S_D : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hρE : ρ.memory = .erasing) (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw sub encVρ)
    (hπR : π.IsReachableReplyBounded sub nq₁ encV₁)
    (hφR : φ.IsReachableReplyBounded sub nq₂ encV₂)
    (hAR : A.IsReachableReplyBounded (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) control)
    (hSR : S_D.IsReachableReplyBounded (WordPort.adaptiveNet sub nq₂ dV₂)
      (WordPort.adaptiveNet sub nq₁ dV₁))
    (hsimPPT : (compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A).IsPPT
      (adaptiveOuterNetPort party raw sub nq₂ dVρ dV₂) control)
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hInd : Game.IndistinguishableWithin
      (adaptiveWorld mode (composeAdaptive ρ π) A)
      (adaptiveWorld mode (composeAdaptive ρ φ)
        (compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A))
      AdaptiveEnvWithin ε_out) :
    let S_out := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A
    (∀ κ, (S_out.machine κ).IsBounded (adaptiveCompSimBound (qD κ + 1) (qA κ))) ∧
      S_out.IsReachableReplyBounded (adaptiveOuterNetPort party raw sub nq₂ dVρ dV₂) control ∧
      ∃ minCap : ℕ → ℕ, PolynomiallyBounded minCap ∧
        AdaptiveConcreteWitness mode
          (execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₁))
            (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π) minCap)
          (execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₂))
            (adaptiveHybridViewDecoder dVρ dV₂) control (composeAdaptive ρ φ) minCap)
          (composeAdaptive ρ π) (composeAdaptive ρ φ) A S_out
          (fun _ b => b) (fun κ b => ε_out κ (2 * b.env.steps)) := by
  let S_out := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A
  have hSimR : S_out.IsReachableReplyBounded
      (adaptiveOuterNetPort party raw sub nq₂ dVρ dV₂) control :=
    (hSR.adaptiveHybridSim mode A.initial party raw dVρ).compAdaptiveSim hAR
  obtain ⟨c₁, hc₁, hbd₁⟩ := AdaptiveExecReplyBoundedOn.of_erasing_reachable
    (adaptiveHybridViewDecoder dVρ dV₁) (hρR.composeAdaptive hρE hπR hπE) rfl hAR
  obtain ⟨c₂, hc₂, hbd₂⟩ := AdaptiveExecReplyBoundedOn.of_erasing_reachable
    (adaptiveHybridViewDecoder dVρ dV₂) (hρR.composeAdaptive hρE hφR hφE) rfl hSimR
  refine ⟨fun κ => compAdaptiveSim_isBounded (adaptiveHybridSim_isBounded_at mode A.initial (hSD κ))
      (hA κ),
    hSimR, fun κ => c₁ κ + c₂ κ, hc₁.add hc₂,
    AdaptiveConcreteWitness.of_adaptiveEnvWithin_runtime hInd ⟨hsimPPT, hAinit⟩ (fun _ => le_rfl)
      (fun _ h => execCut_carry_composeAdaptive_erasing hρE hφE hρR hφR hSR h)
      (fun κ _ _ => (hbd₁ mode κ).mono (Nat.le_add_right _ _))
      (fun κ _ _ => (hbd₂ mode κ).mono (Nat.le_add_left _ _))⟩

/-- Concrete `RuntimeBudget` execution-capped `composeAdaptive` composition without `CorruptSync`
for a steady, reachably reply-bounded outer adversary `A` and `.erasing`, reachably reply-bounded
components. Discharges `AdaptiveExecCap`, `IsReachableReplyBounded` of `S_out`, and a polynomially
bounded `minCap`. -/
theorem composeAdaptive_execCut_runtime_of_erasing
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (A : AdaptiveAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR)
      (AdaptiveHybridView Vρ V₁) Q R)
    {S_D : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hAst : A.IsSteady (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) control)
    (hρE : ρ.memory = .erasing) (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw sub encVρ)
    (hπR : π.IsReachableReplyBounded sub nq₁ encV₁)
    (hφR : φ.IsReachableReplyBounded sub nq₂ encV₂)
    (hAR : A.IsReachableReplyBounded (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) control)
    (hSR : S_D.IsReachableReplyBounded (WordPort.adaptiveNet sub nq₂ dV₂)
      (WordPort.adaptiveNet sub nq₁ dV₁))
    (hSD_ppt : S_D.IsPPT (WordPort.adaptiveNet sub nq₂ dV₂) (WordPort.adaptiveNet sub nq₁ dV₁))
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode π (adaptiveDummyAdversary A.initial XQ XR))
      (adaptiveWorld mode φ S_D) AdaptiveEnvWithin ε) :
    let S_out := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A
    (∀ κ, (S_out.machine κ).IsBounded (adaptiveCompSimBound (qD κ + 1) (qA κ))) ∧
      S_out.IsReachableReplyBounded (adaptiveOuterNetPort party raw sub nq₂ dVρ dV₂) control ∧
      ∃ minCap : ℕ → ℕ, PolynomiallyBounded minCap ∧
        AdaptiveConcreteWitness mode
          (execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₁))
            (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π) minCap)
          (execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₂))
            (adaptiveHybridViewDecoder dVρ dV₂) control (composeAdaptive ρ φ) minCap)
          (composeAdaptive ρ π) (composeAdaptive ρ φ) A S_out (fun _ b => b)
          (fun κ b =>
            ε κ (absorbAdaptiveCheckBound (adaptiveAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ))) :=
  composeAdaptive_execCut_runtime_of_ind A hAinit hρE hπE hφE hρR hπR hφR hAR hSR
    (SteadyAdversaryAdmissible.isPPT_compSim hAst
      (hSD_ppt.adaptiveHybridSim mode hAinit party raw dVρ)) hSD hA
    (composeAdaptive_indistinguishableWithin A (.of_erasing hρE) (.of_erasing hπE)
      (.of_erasing hφE) hρ hSD hA hReal).2

/-- Tighter `CorruptSync` concrete `RuntimeBudget` execution-capped `composeAdaptive` composition,
eliminating the `.status` probe overhead by replacing `absorbAdaptiveCheckBound` with
`adaptiveAbsorbBound`. -/
theorem composeAdaptive_execCut_runtime_of_corruptSync
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (A : AdaptiveAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR)
      (AdaptiveHybridView Vρ V₁) Q R)
    {S_D : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hAst : A.IsSteady (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) control)
    (hρE : ρ.memory = .erasing) (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw sub encVρ)
    (hπR : π.IsReachableReplyBounded sub nq₁ encV₁)
    (hφR : φ.IsReachableReplyBounded sub nq₂ encV₂)
    (hAR : A.IsReachableReplyBounded (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) control)
    (hSR : S_D.IsReachableReplyBounded (WordPort.adaptiveNet sub nq₂ dV₂)
      (WordPort.adaptiveNet sub nq₁ dV₁))
    (hSD_ppt : S_D.IsPPT (WordPort.adaptiveNet sub nq₂ dV₂) (WordPort.adaptiveNet sub nq₁ dV₁))
    (hSync : S_D.CorruptSync mode A.initial φ)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode π (adaptiveDummyAdversary A.initial XQ XR))
      (adaptiveWorld mode φ S_D) AdaptiveEnvWithin ε) :
    let S_out := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A
    (∀ κ, (S_out.machine κ).IsBounded (adaptiveCompSimBound (qD κ + 1) (qA κ))) ∧
      S_out.IsReachableReplyBounded (adaptiveOuterNetPort party raw sub nq₂ dVρ dV₂) control ∧
      ∃ minCap : ℕ → ℕ, PolynomiallyBounded minCap ∧
        AdaptiveConcreteWitness mode
          (execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₁))
            (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π) minCap)
          (execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₂))
            (adaptiveHybridViewDecoder dVρ dV₂) control (composeAdaptive ρ φ) minCap)
          (composeAdaptive ρ π) (composeAdaptive ρ φ) A S_out (fun _ b => b)
          (fun κ b =>
            ε κ (adaptiveAbsorbBound (adaptiveAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ))) :=
  composeAdaptive_execCut_runtime_of_ind A hAinit hρE hπE hφE hρR hπR hφR hAR hSR
    (SteadyAdversaryAdmissible.isPPT_compSim hAst
      (hSD_ppt.adaptiveHybridSim mode hAinit party raw dVρ)) hSD hA
    (composeAdaptive_indistinguishableWithin_of_corruptSync A (.of_erasing hρE) (.of_erasing hπE)
      (.of_erasing hφE) hSync hρ hSD hA hReal).2

/-- Concrete `RuntimeBudget` execution-capped universal composition
`composeAdaptive ρ π → composeAdaptive ρ φ → G` with explicit error sum `ε₁ + ε₂`, combining a
`CorruptSync` subroutine replacement with an outer `AdaptiveConcreteEmulates` premise `outer`. -/
theorem composeAdaptive_universal_execCut_runtime
    {G : AdaptiveProtocol n I O GQ GR V₃}
    {qρ qD qA minCapOut minCapG : ℕ → ℕ} {Φ_out : ℕ → RuntimeBudget → RuntimeBudget}
    {ε₁ : ℕ → ℕ → ℝ≥0} {ε₂ : ℕ → RuntimeBudget → ℝ≥0}
    (A : AdaptiveAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR)
      (AdaptiveHybridView Vρ V₁) Q R)
    {S_D : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hAst : A.IsSteady (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) control)
    (hρE : ρ.memory = .erasing) (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw sub encVρ)
    (hπR : π.IsReachableReplyBounded sub nq₁ encV₁)
    (hφR : φ.IsReachableReplyBounded sub nq₂ encV₂)
    (hAR : A.IsReachableReplyBounded (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) control)
    (hSR : S_D.IsReachableReplyBounded (WordPort.adaptiveNet sub nq₂ dV₂)
      (WordPort.adaptiveNet sub nq₁ dV₁))
    (hSD_ppt : S_D.IsPPT (WordPort.adaptiveNet sub nq₂ dV₂) (WordPort.adaptiveNet sub nq₁ dV₁))
    (hSync : S_D.CorruptSync mode A.initial φ)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hSub : Game.IndistinguishableWithin
      (adaptiveWorld mode π (adaptiveDummyAdversary A.initial XQ XR))
      (adaptiveWorld mode φ S_D) AdaptiveEnvWithin ε₁)
    (hcapOut : PolynomiallyBounded minCapOut)
    (outer : AdaptiveConcreteEmulates mode
      (execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₂))
        (adaptiveHybridViewDecoder dVρ dV₂) control (composeAdaptive ρ φ) minCapOut)
      (execCutRuntime mode party nq₃ dV₃ control G minCapG)
      (composeAdaptive ρ φ) G Φ_out ε₂) :
    let S_mid := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A
    (∀ κ, (S_mid.machine κ).IsBounded (adaptiveCompSimBound (qD κ + 1) (qA κ))) ∧
      ∃ (minCap : ℕ → ℕ) (T : AdaptiveAdversary n I O GQ GR V₃ Q R),
        PolynomiallyBounded minCap ∧
        AdaptiveConcreteWitness mode
          (execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₁))
            (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π) minCap)
          (execCutRuntime mode party nq₃ dV₃ control G minCapG)
          (composeAdaptive ρ π) G A T Φ_out
          (fun κ b =>
            ε₁ κ (adaptiveAbsorbBound (adaptiveAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ)) +
              ε₂ κ b) := by
  obtain ⟨hmidB, _, c₁, hc₁, w₁⟩ := composeAdaptive_execCut_runtime_of_corruptSync A hAinit hAst
    hρE hπE hφE hρR hπR hφR hAR hSR hSD_ppt hSync hρ hSD hA hSub
  obtain ⟨T, w₂⟩ := outer _ w₁.eligible
  let minCap (κ : ℕ) := c₁ κ + minCapOut κ
  have w₁' := w₁.mono (fun _ b => b) (fun _ b => b) _ id
    (p' := execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₁))
      (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π) minCap)
    (t' := execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₂))
      (adaptiveHybridViewDecoder dVρ dV₂) control (composeAdaptive ρ φ) minCapOut)
    (fun κ _ _ _ ⟨hp, hc, hr⟩ => ⟨hp, (Nat.le_add_right _ _).trans hc, hr⟩)
    (fun κ _ _ _ ⟨_, hc, _⟩ ⟨ht, _, hr⟩ => ⟨ht, (Nat.le_add_left _ _).trans hc, hr⟩)
    (fun _ _ => le_rfl)
  exact ⟨hmidB, minCap, T, hc₁.add hcapOut, w₁'.trans w₂⟩

/-- Two-step sequential concrete `RuntimeBudget` execution-capped `composeAdaptive` composition
`composeAdaptive ρ π → composeAdaptive ρ φ → composeAdaptive ρ ψ` without `CorruptSync`, using a
reply-bounded bounded-state second simulator `S_D₂`, with explicit error sum `ε₁ + ε₂` and nested
simulator call budget `adaptiveCompSimBound (qD₂ κ + 1) (adaptiveCompSimBound (qD₁ κ + 1) (qA κ))`.
-/
theorem composeAdaptive_trans_execCut_runtime
    {ψ : AdaptiveProtocol n J K GQ GR V₃}
    {qρ qD₁ qD₂ qA : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℕ → ℝ≥0}
    (A : AdaptiveAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR)
      (AdaptiveHybridView Vρ V₁) Q R)
    {S_D₁ : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    {S_D₂ : AdaptiveAdversary n J K GQ GR V₃ (AdaptiveNetQ n J FQ) (AdaptiveNetR K FR V₂)}
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hAst : A.IsSteady (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) control)
    (hρE : ρ.memory = .erasing) (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hψE : ψ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw sub encVρ)
    (hπR : π.IsReachableReplyBounded sub nq₁ encV₁)
    (hφR : φ.IsReachableReplyBounded sub nq₂ encV₂)
    (hψR : ψ.IsReachableReplyBounded sub nq₃ encV₃)
    (hAR : A.IsReachableReplyBounded (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) control)
    (hSR₁ : S_D₁.IsReachableReplyBounded (WordPort.adaptiveNet sub nq₂ dV₂)
      (WordPort.adaptiveNet sub nq₁ dV₁))
    (hSR₂ : Machine.IsReplyBounded (n := 0) (fun κ _ => S_D₂.machine κ)
      (WordInterface.net (WordPort.adaptiveNet sub nq₃ dV₃))
      (WordInterface.net (WordPort.adaptiveNet sub nq₂ dV₂)))
    (hSD₁_ppt : S_D₁.IsPPT (WordPort.adaptiveNet sub nq₂ dV₂) (WordPort.adaptiveNet sub nq₁ dV₁))
    (hSD₂_bs : S_D₂.HasBoundedStatePPT (WordPort.adaptiveNet sub nq₃ dV₃)
      (WordPort.adaptiveNet sub nq₂ dV₂))
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD₁ : ∀ κ, (S_D₁.machine κ).IsBounded (qD₁ κ))
    (hSD₂ : ∀ κ, (S_D₂.machine κ).IsBounded (qD₂ κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (h₁₂ : Game.IndistinguishableWithin
      (adaptiveWorld mode π (adaptiveDummyAdversary A.initial XQ XR))
      (adaptiveWorld mode φ S_D₁) AdaptiveEnvWithin ε₁)
    (h₂₃ : Game.IndistinguishableWithin
      (adaptiveWorld mode φ (adaptiveDummyAdversary A.initial FQ FR))
      (adaptiveWorld mode ψ S_D₂) AdaptiveEnvWithin ε₂) :
    let S₁ := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D₁) A
    let S₂ := adaptiveHybridSim mode A.initial S_D₂
    (∀ κ, ((compAdaptiveSim S₂ S₁).machine κ).IsBounded
      (adaptiveCompSimBound (qD₂ κ + 1) (adaptiveCompSimBound (qD₁ κ + 1) (qA κ)))) ∧
      (compAdaptiveSim S₂ S₁).IsReachableReplyBounded
        (adaptiveOuterNetPort party raw sub nq₃ dVρ dV₃) control ∧
      ∃ minCap : ℕ → ℕ, PolynomiallyBounded minCap ∧
        AdaptiveConcreteWitness mode
          (execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₁))
            (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π) minCap)
          (execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₃))
            (adaptiveHybridViewDecoder dVρ dV₃) control (composeAdaptive ρ ψ) minCap)
          (composeAdaptive ρ π) (composeAdaptive ρ ψ) A (compAdaptiveSim S₂ S₁) (fun _ b => b)
          (fun κ b =>
            ε₁ κ (absorbAdaptiveCheckBound (adaptiveAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ)) +
            ε₂ κ (absorbAdaptiveCheckBound
              (adaptiveAbsorbBound (2 * b.env.steps) (adaptiveCompSimBound (qD₁ κ + 1) (qA κ)))
              (qρ κ))) := by
  let S₁ := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D₁) A
  let S₂ := adaptiveHybridSim (In := I) (Out := O) (NetQ := N) (NetR := B) (Viewρ := Vρ)
    mode A.initial S_D₂
  have hS₁R := (hSR₁.adaptiveHybridSim mode A.initial party raw dVρ).compAdaptiveSim hAR
  have hS₂RB := hSR₂.adaptiveHybridSim mode party raw (dViewρ := dVρ) (dView₁ := dV₂)
    (dView₂ := dV₃) A.initial
  have hS₂BS := hSD₂_bs.adaptiveHybridSim mode hAinit party raw dVρ dV₂ dV₃
  have hS₁PPT := SteadyAdversaryAdmissible.isPPT_compSim hAst
    (hSD₁_ppt.adaptiveHybridSim mode hAinit party raw dVρ)
  obtain ⟨hS₁B, _, c₁, hc₁, w₁⟩ := composeAdaptive_execCut_runtime_of_erasing A hAinit hAst
    hρE hπE hφE hρR hπR hφR hAR hSR₁ hSD₁_ppt hρ hSD₁ hA h₁₂
  have hS₁init : ComputableInPolyTime S₁.initial encUnary (encFinite (Finset (Fin n))) := hAinit
  obtain ⟨hS₂B, hS₁₂R, c₂, hc₂, w₂⟩ := composeAdaptive_execCut_runtime_of_ind S₁ hS₁init
    hρE hφE hψE hρR hφR hψR hS₁R hSR₂.isReachableReplyBounded
    (hS₂BS.isPPT_compAdaptiveSim hS₂RB hS₁PPT) hSD₂ hS₁B
    (composeAdaptive_indistinguishableWithin S₁ (.of_erasing hρE) (.of_erasing hφE)
      (.of_erasing hψE) hρ hSD₂ hS₁B h₂₃).2
  let minCap (κ : ℕ) := c₁ κ + c₂ κ
  have w₁' := w₁.mono (fun _ b => b) (fun _ b => b) _ id
    (p' := execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₁))
      (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π) minCap)
    (t' := execCutRuntime mode party (WordPort.sum raw (WordPort.sum sub nq₂))
      (adaptiveHybridViewDecoder dVρ dV₂) control (composeAdaptive ρ φ) c₂)
    (fun κ _ _ _ ⟨hp, hc, hr⟩ => ⟨hp, (Nat.le_add_right _ _).trans hc, hr⟩)
    (fun κ _ _ _ ⟨_, hc, _⟩ ⟨ht, _, hr⟩ => ⟨ht, (Nat.le_add_left _ _).trans hc, hr⟩)
    (fun _ _ => le_rfl)
  refine ⟨hS₂B, hS₁₂R, minCap, hc₁.add hc₂,
    (w₁'.trans w₂).mono (fun _ b => b) (fun _ b => b) _ id (fun _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, hc, _⟩ ⟨ht, _, hr⟩ => ⟨ht, hc, hr⟩) (fun _ _ => le_rfl)⟩

private theorem isPPT_composeAdaptive_pair
    {A : AdaptiveAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR)
      (AdaptiveHybridView Vρ V₁) Q R}
    {S₀ : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁)}
    {Z : AdaptiveEnvironment n I O Q R}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsub : ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw sub dVρ) (hπ : π.IsPPT sub nq₁ dV₁) (hφ : φ.IsPPT sub nq₂ dV₂)
    (hρE : ρ.memory = .erasing) (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw sub encVρ)
    (hπR : π.IsReachableReplyBounded sub nq₁ encV₁)
    (hφR : φ.IsReachableReplyBounded sub nq₂ encV₂)
    (hAppt : A.IsPPT (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hSppt : S₀.IsPPT (WordPort.adaptiveNet sub nq₂ dV₂) (WordPort.adaptiveNet sub nq₁ dV₁))
    (hSR : S₀.IsReachableReplyBounded (WordPort.adaptiveNet sub nq₂ dV₂)
      (WordPort.adaptiveNet sub nq₁ dV₁))
    (hSync : S₀.CorruptSync mode A.initial φ)
    (hZ : Z.IsPPT party control)
    (capA : AdaptiveAdversaryCap party (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁)
      control A Z) :
    IsPPT encBool (fun κ z => adaptiveExec mode (composeAdaptive ρ π) A Z κ z) ∧
      IsPPT encBool (fun κ z => adaptiveExec mode (composeAdaptive ρ φ)
        (compAdaptiveSim (adaptiveHybridSim mode A.initial S₀) A) Z κ z) :=
  ⟨isPPT_adaptiveExec_composeAdaptive_of_cuts mode (.of_erasing hρE) (.of_erasing hπE)
      hparty hsub hρ hπ hAppt hAinit hZ capA (hρR.replyCapOn_absorb dVρ nq₁ dV₁ hρE mode _ _)
      (hπR.replyCapOn_router dV₁ hπE mode _ _),
    isPPT_adaptiveExec_composeAdaptive_sim_of_cuts mode (.of_erasing hρE) (.of_erasing hφE)
      hSync hparty hsub hρ hφ hSppt hAppt hAinit hZ capA
      (hρR.replyCapOn_absorb dVρ nq₁ dV₁ hρE mode _ _)
      (AdaptiveExecCap.of_erasing_reachable mode dV₂ hφR hφE hSR _)⟩

/-- Lift per-schedule `AdaptiveEnvWithin` subroutine dummy-adversary witnesses under `CorruptSync`
directly to asymptotic `AdaptiveWitness` at `steadyExecCut → execCut` with closed untruncated
`IsPPT encBool` execution laws on both endpoints (no `IsBounded` premise on `ρ`, `A`, `S_D`, or `Z`,
and no generic `(composeAdaptive ρ σ).IsPPT` assumption). -/
theorem composeAdaptive_steadyExecCut_of_adaptiveEnvWithin
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsub : ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw sub dVρ) (hπ : π.IsPPT sub nq₁ dV₁) (hφ : φ.IsPPT sub nq₂ dV₂)
    (hρE : ρ.memory = .erasing) (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw sub encVρ)
    (hπR : π.IsReachableReplyBounded sub nq₁ encV₁)
    (hφR : φ.IsReachableReplyBounded sub nq₂ encV₂)
    (hdum : ∀ C₀ : ℕ → Finset (Fin n),
      ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
      ∃ (S₀ : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁))
        (ε : ℕ → ℕ → ℝ≥0),
        S₀.IsPPT (WordPort.adaptiveNet sub nq₂ dV₂) (WordPort.adaptiveNet sub nq₁ dV₁) ∧
        S₀.IsReachableReplyBounded (WordPort.adaptiveNet sub nq₂ dV₂)
          (WordPort.adaptiveNet sub nq₁ dV₁) ∧
        S₀.CorruptSync mode C₀ φ ∧
        Game.IndistinguishableWithin
          (adaptiveWorld mode π (adaptiveDummyAdversary C₀ XQ XR))
          (adaptiveWorld mode φ S₀) AdaptiveEnvWithin ε ∧
        ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible (fun κ => ε κ (q κ))) :
    ∀ A, (AdaptiveProfile.steadyExecCut mode party (WordPort.sum raw (WordPort.sum sub nq₁))
        (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π)).Eligible control A →
      ∃ S, AdaptiveWitness mode party control
          (AdaptiveProfile.steadyExecCut mode party (WordPort.sum raw (WordPort.sum sub nq₁))
            (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π))
          (AdaptiveProfile.execCut mode party (WordPort.sum raw (WordPort.sum sub nq₂))
            (adaptiveHybridViewDecoder dVρ dV₂) control (composeAdaptive ρ φ))
          (composeAdaptive ρ π) (composeAdaptive ρ φ) A S ∧
        ∀ Z, (AdaptiveProfile.execCut mode party (WordPort.sum raw (WordPort.sum sub nq₁))
            (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π)).Tests
              party control A Z →
          IsPPT encBool (fun κ z => adaptiveExec mode (composeAdaptive ρ π) A Z κ z) ∧
          IsPPT encBool (fun κ z => adaptiveExec mode (composeAdaptive ρ φ) S Z κ z) := by
  rintro A ⟨hAppt, hAinit, hAst⟩
  obtain ⟨S₀, _, hSppt, hSR, hSync, hInd, hneg⟩ := hdum A.initial hAinit
  have hS₀init : ComputableInPolyTime S₀.initial encUnary (encFinite (Finset (Fin n))) :=
    hSync.1.symm ▸ hAinit
  have hSubW := adaptiveWitness_execCut_of_adaptiveEnvWithin (net₁ := nq₁) (dV₁ := dV₁)
    ⟨hSppt, hS₀init⟩
    (fun _ _ => AdaptiveExecCap.of_erasing_reachable mode dV₂ hφR hφE hSR _) hInd hneg
  have hDumW := adaptiveComposeDummy_execCut_of_erasing mode hAinit hparty hρ hρE hπE hφE
    hρR hπR hφR hSR hSync hSubW
  have hW := hDumW.of_dummy_execCut hAppt
    (SteadyAdversaryAdmissible.isPPT_compSim hAst hDumW.eligible.1)
  exact ⟨compAdaptiveSim (adaptiveHybridSim mode A.initial S₀) A,
    hW.mono id (fun _ hz => hz) (fun _ _ ht => ht), fun _ ⟨hZ, capA, _⟩ =>
      isPPT_composeAdaptive_pair hparty hsub hρ hπ hφ hρE hπE hφE hρR hπR hφR
        hAppt hAinit hSppt hSR hSync hZ capA⟩

/-- Full `execCut → execCut` `composeAdaptive` composition from `AdaptiveEnvWithin` subroutine dummy
witnesses with `CorruptSync`, globally reply-bounded, bounded-state strict-PPT simulators: drops
`IsSteady` on `A` and all `IsBounded` hypotheses, and pairs `AdaptiveWitness` with closed
untruncated `IsPPT encBool` execution laws on both endpoints. -/
theorem composeAdaptive_execCut_of_adaptiveEnvWithin_boundedState
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsub : ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw sub dVρ) (hπ : π.IsPPT sub nq₁ dV₁) (hφ : φ.IsPPT sub nq₂ dV₂)
    (hρE : ρ.memory = .erasing) (hπE : π.memory = .erasing) (hφE : φ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw sub encVρ)
    (hπR : π.IsReachableReplyBounded sub nq₁ encV₁)
    (hφR : φ.IsReachableReplyBounded sub nq₂ encV₂)
    (hdum : ∀ C₀ : ℕ → Finset (Fin n),
      ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
      ∃ (S₀ : AdaptiveAdversary n J K FQ FR V₂ (AdaptiveNetQ n J XQ) (AdaptiveNetR K XR V₁))
        (ε : ℕ → ℕ → ℝ≥0),
        S₀.HasBoundedStatePPT (WordPort.adaptiveNet sub nq₂ dV₂)
          (WordPort.adaptiveNet sub nq₁ dV₁) ∧
        Machine.IsReplyBounded (n := 0) (fun κ _ => S₀.machine κ)
          (WordInterface.net (WordPort.adaptiveNet sub nq₂ dV₂))
          (WordInterface.net (WordPort.adaptiveNet sub nq₁ dV₁)) ∧
        S₀.CorruptSync mode C₀ φ ∧
        Game.IndistinguishableWithin
          (adaptiveWorld mode π (adaptiveDummyAdversary C₀ XQ XR))
          (adaptiveWorld mode φ S₀) AdaptiveEnvWithin ε ∧
        ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible (fun κ => ε κ (q κ))) :
    ∀ A, (AdaptiveProfile.execCut mode party (WordPort.sum raw (WordPort.sum sub nq₁))
        (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π)).Eligible control A →
      ∃ S, AdaptiveWitness mode party control
          (AdaptiveProfile.execCut mode party (WordPort.sum raw (WordPort.sum sub nq₁))
            (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π))
          (AdaptiveProfile.execCut mode party (WordPort.sum raw (WordPort.sum sub nq₂))
            (adaptiveHybridViewDecoder dVρ dV₂) control (composeAdaptive ρ φ))
          (composeAdaptive ρ π) (composeAdaptive ρ φ) A S ∧
        ∀ Z, (AdaptiveProfile.execCut mode party (WordPort.sum raw (WordPort.sum sub nq₁))
            (adaptiveHybridViewDecoder dVρ dV₁) control (composeAdaptive ρ π)).Tests
              party control A Z →
          IsPPT encBool (fun κ z => adaptiveExec mode (composeAdaptive ρ π) A Z κ z) ∧
          IsPPT encBool (fun κ z => adaptiveExec mode (composeAdaptive ρ φ) S Z κ z) := by
  rintro A ⟨hAppt, hAinit⟩
  obtain ⟨S₀, _, hBS, hSR, hSync, hInd, hneg⟩ := hdum A.initial hAinit
  have hS₀init : ComputableInPolyTime S₀.initial encUnary (encFinite (Finset (Fin n))) :=
    hSync.1.symm ▸ hAinit
  have hSubW := adaptiveWitness_execCut_of_adaptiveEnvWithin (net₁ := nq₁) (dV₁ := dV₁)
    ⟨hBS.isPPT, hS₀init⟩
    (fun _ _ => AdaptiveExecCap.of_erasing_reachable mode dV₂ hφR hφE hSR.isReachableReplyBounded _)
    hInd hneg
  have hDumW := adaptiveComposeDummy_execCut_of_erasing mode hAinit hparty hρ hρE hπE hφE
    hρR hπR hφR hSR.isReachableReplyBounded hSync hSubW
  have hHybBS := hBS.adaptiveHybridSim mode hAinit party raw dVρ dV₁ dV₂
  have hHybRB := hSR.adaptiveHybridSim mode party raw (dViewρ := dVρ) (dView₁ := dV₁)
    (dView₂ := dV₂) A.initial
  exact ⟨compAdaptiveSim (adaptiveHybridSim mode A.initial S₀) A,
    hDumW.of_dummy_execCut hAppt (hHybBS.isPPT_compAdaptiveSim hHybRB hAppt),
    fun _ ⟨hZ, capA, _⟩ =>
      isPPT_composeAdaptive_pair hparty hsub hρ hπ hφ hρE hπE hφE hρR hπR hφR
        hAppt hAinit hBS.isPPT hSR.isReachableReplyBounded hSync hZ capA⟩

end ComposeConcrete

end Cslib.Crypto.Protocols.UC.Computational
