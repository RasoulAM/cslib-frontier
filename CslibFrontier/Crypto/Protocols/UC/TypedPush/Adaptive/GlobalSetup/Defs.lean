/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup.Defs
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup.Defs
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Push-Semantics Adaptive UC with a Shared Global Setup: Definitions and Budgets

Four-role call-bounded statistical push-semantics emulation over `gExecSystem`, with the open
adaptive corruption router, setup-query budgets, and push-protocol wrapper for
`UC.AdaptiveGlobalProtocol`. The environment, routed protocol, and adversary/simulator share one
live setup node `G` on the distinct static wires of `gPushWiring`.

## Model and scope

Original library infrastructure (no cited theorem) in the statistical, unbounded-local-computation,
call-bounded, single-token push runtime with static wiring and `UC.AdaptiveGlobalSetup`. Budgets
count sampling calls, reply-cascade rounds, external setup queries (`UC.Machine.IsExtQueryBounded`),
and environment emissions, not Turing-machine or Word-RAM time; not the PPT ITM models of
[CanettiDPW2007] or [Canetti2020]. `adaptiveGProtoComp` and `adaptiveGPushProtocol` are
`noncomputable` solely for classical `Sigma GSpec` tag checks without `DecidableEq ιG`.

## Main definitions

* `GPushSetup`, `GPushProtocol`, `GPushAdversary`, `GPushEnvironment`,
  `GPushAdversary.PolyBounded`, `GPushEnvironment.PolyBounded`: indexed four-role push families.
* `gPushBurstFuel`, `gPushExecFuel`, `gPushExec`, `gPushAdvantage`, `gPushDummyAdversary`: burst and
  execution fuel, execution, advantage, and stateless dummy adversary wrapping `gDummyAdvComp`.
* `PushGEmulatesWithin`, `PushGEmulates`, `PushGEmulatesDummyWithin`, `PushGEmulatesDummy`:
  concrete and asymptotic four-role push-semantics emulation relations.
* `adaptiveGEnvSig`, `adaptiveGAdvSig`, `adaptiveGProtoSig`, `adaptiveGNodeSig`, `adaptiveGWiring`,
  `adaptiveGApplyInit`, `adaptiveGCorruptionReport`, `packAdaptiveGState`, `adaptiveGOpenRouter`,
  `adaptiveGComposeQueryBound`, `AdaptiveGProtoState`, `adaptiveGProtoPartyAction`,
  `adaptiveGProtoNetAction`, `adaptiveGProtoComp`, `adaptiveGPushProtocol`: adaptive global-setup
  wiring, open corruption router, composed setup-query bound, and push-protocol embedding.

## Main results

* `applyInitialCorruptions_close`, `adaptiveRouter_close_handle_eq`: factorization of
  `UC.adaptiveRouter` on `UC.AdaptiveGlobalProtocol.close` through `adaptiveGOpenRouter`.
* `isExtQueryBounded_adaptiveGOpenRouter`, `isExtQueryBounded_adaptiveGCompose`,
  `cascadeBounded_adaptiveGProtoComp`: routing, composition, and cascade budgets.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: background for shared non-programmable global setup.
* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 and §7.1: background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Four-role push-semantics global-setup UC interface -/

section Interface

/-- Security-parameter-indexed shared global setup component in the four-role push runtime. -/
abbrev GPushSetup (GIn GOut : Type) : Type 1 := ℕ → PushComponent (gPushSetupSig GIn GOut)

/-- Security-parameter-indexed push protocol accessing a shared setup `(GIn, GOut)`. -/
abbrev GPushProtocol (PIn POut NIn NOut GIn GOut : Type) : Type 1 :=
  ℕ → PushComponent (gPushProtoSig PIn POut NIn NOut GIn GOut)

/-- Security-parameter-indexed push adversary or simulator accessing a shared setup. -/
abbrev GPushAdversary (AIn AOut NIn NOut GIn GOut : Type) : Type 1 :=
  ℕ → PushComponent (gPushAdvSig AIn AOut NIn NOut GIn GOut)

/-- Security-parameter-indexed push environment with direct access to a shared setup. -/
abbrev GPushEnvironment (PIn POut AIn AOut GIn GOut : Type) : Type 1 :=
  ℕ → EnvComponent (gPushEnvSig PIn POut AIn AOut GIn GOut)

variable {PIn POut AIn AOut NIn NOut NIn₁ NOut₁ NIn₂ NOut₂ GIn GOut : Type}

/-- Polynomial sampling-call and downward reply-cascade budget (`gPushAdvCascadeSpec`, covering both
`.netQuery` and `.globalQuery`) for a `GPushAdversary`. -/
@[expose] def GPushAdversary.PolyBounded (A : GPushAdversary AIn AOut NIn NOut GIn GOut)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ, (A κ).IsBounded (p.eval κ) ∧
    (A κ).CascadeBounded (gPushAdvCascadeSpec AIn AOut NIn NOut GIn GOut) (p.eval κ)

/-- Polynomial sampling-call and emission budget (across `.partyQuery`, `.advQuery`, and
`.globalQuery`) for a `GPushEnvironment`. -/
@[expose] def GPushEnvironment.PolyBounded (Z : GPushEnvironment PIn POut AIn AOut GIn GOut)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ, (Z κ).IsBounded (p.eval κ) ∧ (Z κ).EmitBounded (p.eval κ)

/-- Monotonicity of `GPushAdversary.PolyBounded` under pointwise polynomial comparison. -/
theorem GPushAdversary.PolyBounded.mono {A : GPushAdversary AIn AOut NIn NOut GIn GOut}
    {p q : Polynomial ℕ} (h : A.PolyBounded p) (hpq : ∀ κ, p.eval κ ≤ q.eval κ) :
    A.PolyBounded q := fun κ => ⟨(h κ).1.mono (hpq κ), (h κ).2.mono (hpq κ)⟩

/-- Per-emission non-environment burst budget `(2 * qP + 2) * (tA + 1) + 1` in `gExecSystem` for
adversary cascade budget `tA` and protocol per-activation setup-query budget `qP`. -/
@[expose] def gPushBurstFuel (tA qP : ℕ) : ℕ := (2 * qP + 2) * (tA + 1) + 1

/-- Four-role scheduler step budget `reactiveGlobalFuel m (gPushBurstFuel tA qP)`. -/
@[expose] def gPushExecFuel (m tA qP : ℕ) : ℕ := reactiveGlobalFuel m (gPushBurstFuel tA qP)

/-- `gPushExecFuel` is monotone in all three budgets. -/
theorem gPushExecFuel_mono {m₁ m₂ t₁ t₂ q₁ q₂ : ℕ} (hm : m₁ ≤ m₂) (ht : t₁ ≤ t₂) (hq : q₁ ≤ q₂) :
    gPushExecFuel m₁ t₁ q₁ ≤ gPushExecFuel m₂ t₂ q₂ := by
  simp only [gPushExecFuel, gPushBurstFuel, reactiveGlobalFuel]
  exact Nat.add_le_add_right (Nat.mul_le_mul hm (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul (by omega) (by omega)) 1) 1)) 1

/-- With zero protocol setup queries, `gPushExecFuel` coincides with `pushExecFuel`. -/
@[simp, typed_push_simps]
theorem gPushExecFuel_zero_right (m tA : ℕ) : gPushExecFuel m tA 0 = pushExecFuel m tA := by
  simp only [gPushExecFuel, gPushBurstFuel, pushExecFuel, reactiveGlobalFuel]
  ring

/-- At `qP = tP + 1`, `gPushExecFuel` matches the reactive four-role fuel for cascade bound `tP`. -/
theorem gPushExecFuel_succ_right (m tA tP : ℕ) :
    gPushExecFuel m tA (tP + 1) = reactiveGlobalFuel m (gReactiveBurstFuel tA tP) := by
  simp only [gPushExecFuel, gPushBurstFuel, gReactiveBurstFuel, reactiveGlobalFuel]
  ring

/-- `gPushExecFuel m tA qP` equals `ucGPullBridgeFuel m (tA + 1) qP`. -/
theorem gPushExecFuel_eq_ucGPullBridgeFuel (m tA qP : ℕ) :
    gPushExecFuel m tA qP = ucGPullBridgeFuel m (tA + 1) qP := by
  have hmax : max qP ((tA + 1) * (qP + 1)) = (tA + 1) * (qP + 1) := max_eq_right (by nlinarith)
  simp only [gPushExecFuel, gPushBurstFuel, reactiveGlobalFuel, ucGPullBridgeFuel, hmax]
  ring

/-- Execute a four-role push UC experiment `(G, π, A, Z)` via `gExecSystem`. -/
@[expose] def gPushExec (G : GPushSetup GIn GOut) (π : GPushProtocol PIn POut NIn NOut GIn GOut)
    (A : GPushAdversary AIn AOut NIn NOut GIn GOut)
    (Z : GPushEnvironment PIn POut AIn AOut GIn GOut) (κ : ℕ) (aux : List Bool) (fuel : ℕ) :
    ProbComp Bool := exec (gExecSystem (G κ) (π κ) (A κ) (Z κ)) aux fuel

/-- Distinguishing advantage of `Z` between `(π, A)` and `(φ, S)` sharing `G` in `gPushExec`. -/
-- game-spelling: exempt[bespoke-advantage-def] (thin wrapper around canonical Game.advantage)
@[expose] noncomputable def gPushAdvantage (G : GPushSetup GIn GOut)
    (π : GPushProtocol PIn POut NIn₁ NOut₁ GIn GOut)
    (φ : GPushProtocol PIn POut NIn₂ NOut₂ GIn GOut)
    (A : GPushAdversary AIn AOut NIn₁ NOut₁ GIn GOut)
    (S : GPushAdversary AIn AOut NIn₂ NOut₂ GIn GOut)
    (Z : GPushEnvironment PIn POut AIn AOut GIn GOut) (κ : ℕ) (aux : List Bool) (fuel : ℕ) : ℝ≥0 :=
  Game.advantage (gPushExec G π A Z κ aux fuel).eval (gPushExec G φ S Z κ aux fuel).eval

/-- Stateless four-role dummy adversary wrapping `gDummyAdvComp` (never queries the setup). -/
@[expose] def gPushDummyAdversary (NIn NOut GIn GOut : Type) :
    GPushAdversary NIn NOut NIn NOut GIn GOut := fun _ => gDummyAdvComp NIn NOut GIn GOut

/-- `gPushDummyAdversary` has zero sampling-call and zero reply-cascade budget. -/
theorem gPushDummyAdversary_polyBounded (NIn NOut GIn GOut : Type) :
    (gPushDummyAdversary NIn NOut GIn GOut).PolyBounded 0 := fun _ => by
  rw [Polynomial.eval_zero]
  exact ⟨isBounded_gDummyAdvComp NIn NOut GIn GOut, cascadeBounded_gDummyAdvComp NIn NOut GIn GOut⟩

section EmulationDefs

variable (G : GPushSetup GIn GOut) (π : GPushProtocol PIn POut NIn₁ NOut₁ GIn GOut)
  (φ : GPushProtocol PIn POut NIn₂ NOut₂ GIn GOut) (qπ qφ : ℕ → ℕ)

/-- Concrete call-bounded statistical four-role push-semantics UC emulation with shared setup `G`
and setup-query fuel schedules `qπ`, `qφ` (not the PPT ITM GUC/EUC model of [CanettiDPW2007]). -/
@[expose] def PushGEmulatesWithin (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AIn AOut : Type) (A : GPushAdversary AIn AOut NIn₁ NOut₁ GIn GOut) (pA : Polynomial ℕ),
    A.PolyBounded pA → ∃ (S : GPushAdversary AIn AOut NIn₂ NOut₂ GIn GOut) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ UC.SimPolyBound g pA pS ∧
        ∀ (Z : GPushEnvironment PIn POut AIn AOut GIn GOut) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (aux : List Bool) (fuel : ℕ),
            gPushExecFuel (pZ.eval κ) (pA.eval κ) (qπ κ) ≤ fuel →
            gPushExecFuel (pZ.eval κ) (pS.eval κ) (qφ κ) ≤ fuel →
            gPushAdvantage G π φ A S Z κ aux fuel ≤ ε pA pZ κ

/-- Asymptotic call-bounded statistical four-role push-semantics UC emulation with shared setup `G`
and negligible error (not the PPT ITM GUC/EUC model of [CanettiDPW2007]). -/
@[expose] def PushGEmulates : Prop :=
  ∀ (AIn AOut : Type) (A : GPushAdversary AIn AOut NIn₁ NOut₁ GIn GOut) (pA : Polynomial ℕ),
    A.PolyBounded pA → ∃ (S : GPushAdversary AIn AOut NIn₂ NOut₂ GIn GOut) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
        ∀ (Z : GPushEnvironment PIn POut AIn AOut GIn GOut), Z.PolyBounded pZ →
          ∀ (κ : ℕ) (aux : List Bool) (fuel : ℕ),
            gPushExecFuel (pZ.eval κ) (pA.eval κ) (qπ κ) ≤ fuel →
            gPushExecFuel (pZ.eval κ) (pS.eval κ) (qφ κ) ≤ fuel →
            gPushAdvantage G π φ A S Z κ aux fuel ≤ ν κ

/-- Concrete four-role push-semantics UC emulation against `gPushDummyAdversary`. -/
@[expose] def PushGEmulatesDummyWithin (pD : Polynomial ℕ)
    (ε : Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∃ S_D : GPushAdversary NIn₁ NOut₁ NIn₂ NOut₂ GIn GOut, S_D.PolyBounded pD ∧
    ∀ (Z : GPushEnvironment PIn POut NIn₁ NOut₁ GIn GOut) (pZ : Polynomial ℕ),
      Z.PolyBounded pZ → ∀ (κ : ℕ) (aux : List Bool) (fuel : ℕ),
        gPushExecFuel (pZ.eval κ) 0 (qπ κ) ≤ fuel →
        gPushExecFuel (pZ.eval κ) (pD.eval κ) (qφ κ) ≤ fuel →
        gPushAdvantage G π φ (gPushDummyAdversary NIn₁ NOut₁ GIn GOut) S_D Z κ aux fuel ≤ ε pZ κ

/-- Asymptotic four-role push-semantics UC emulation against `gPushDummyAdversary`. -/
@[expose] def PushGEmulatesDummy : Prop :=
  ∃ (S_D : GPushAdversary NIn₁ NOut₁ NIn₂ NOut₂ GIn GOut) (pD : Polynomial ℕ),
    S_D.PolyBounded pD ∧ ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
      ∀ (Z : GPushEnvironment PIn POut NIn₁ NOut₁ GIn GOut),
        Z.PolyBounded pZ → ∀ (κ : ℕ) (aux : List Bool) (fuel : ℕ),
          gPushExecFuel (pZ.eval κ) 0 (qπ κ) ≤ fuel →
          gPushExecFuel (pZ.eval κ) (pD.eval κ) (qφ κ) ≤ fuel →
          gPushAdvantage G π φ (gPushDummyAdversary NIn₁ NOut₁ GIn GOut) S_D Z κ aux fuel ≤ ν κ

end EmulationDefs

variable {G : GPushSetup GIn GOut} {π : GPushProtocol PIn POut NIn₁ NOut₁ GIn GOut}
  {φ : GPushProtocol PIn POut NIn₂ NOut₂ GIn GOut} {qπ qφ : ℕ → ℕ} {g : Polynomial ℕ}
  {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}

/-- Reflexivity of `PushGEmulatesWithin` with identity simulator and zero error. -/
theorem PushGEmulatesWithin.refl (G : GPushSetup GIn GOut)
    (π : GPushProtocol PIn POut NIn NOut GIn GOut) (qπ : ℕ → ℕ) :
    PushGEmulatesWithin G π π qπ qπ Polynomial.X (fun _ _ _ => 0) :=
  fun _ _ A pA hA => ⟨A, pA, hA, .refl pA, fun _ _ _ _ _ _ _ _ => (Game.advantage_self _).le⟩

/-- Concrete four-role push emulation with negligible error implies `PushGEmulates`. -/
theorem PushGEmulatesWithin.pushGEmulates (h : PushGEmulatesWithin G π φ qπ qφ g ε)
    (hε : ∀ pA pZ, Negligible (ε pA pZ)) : PushGEmulates G π φ qπ qφ := fun AIn AOut A pA hA =>
  let ⟨S, pS, hS, _, hadv⟩ := h AIn AOut A pA hA
  ⟨S, pS, hS, fun pZ => ⟨ε pA pZ, hε pA pZ, fun Z hZ => hadv Z pZ hZ⟩⟩

/-- Reflexivity of `PushGEmulates`. -/
theorem PushGEmulates.refl (G : GPushSetup GIn GOut)
    (π : GPushProtocol PIn POut NIn NOut GIn GOut) (qπ : ℕ → ℕ) : PushGEmulates G π π qπ qπ :=
  (PushGEmulatesWithin.refl G π qπ).pushGEmulates fun _ _ => negligible_zero

/-- Concrete four-role push emulation specializes to `gPushDummyAdversary` (budget `0`). -/
theorem PushGEmulatesWithin.pushGEmulatesDummyWithin (h : PushGEmulatesWithin G π φ qπ qφ g ε) :
    PushGEmulatesDummyWithin G π φ qπ qφ g (fun pZ => ε 0 pZ) := by
  obtain ⟨S_D, pS, hS, hSg, hadv⟩ := h _ _ (gPushDummyAdversary NIn₁ NOut₁ GIn GOut) 0
    (gPushDummyAdversary_polyBounded NIn₁ NOut₁ GIn GOut)
  have hle : ∀ κ, pS.eval κ ≤ g.eval κ := fun κ => by
    simpa only [Polynomial.eval_zero, add_zero] using hSg κ
  exact ⟨S_D, hS.mono hle, fun Z pZ hZ κ aux fuel hf₁ hf₂ =>
    hadv Z pZ hZ κ aux fuel (by simpa only [Polynomial.eval_zero] using hf₁)
      ((gPushExecFuel_mono le_rfl (hle κ) le_rfl).trans hf₂)⟩

/-- Asymptotic four-role push emulation specializes to `gPushDummyAdversary`. -/
theorem PushGEmulates.pushGEmulatesDummy (h : PushGEmulates G π φ qπ qφ) :
    PushGEmulatesDummy G π φ qπ qφ := by
  obtain ⟨S_D, pD, hS, hadv⟩ := h _ _ (gPushDummyAdversary NIn₁ NOut₁ GIn GOut) 0
    (gPushDummyAdversary_polyBounded NIn₁ NOut₁ GIn GOut)
  refine ⟨S_D, pD, hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hb⟩ := hadv pZ
  exact ⟨ν, hν, fun Z hZ κ aux fuel hf₁ hf₂ =>
    hb Z hZ κ aux fuel (by simpa only [Polynomial.eval_zero] using hf₁) hf₂⟩

end Interface

/-! ### Adaptive global-setup port signatures and open corruption router -/

section Sigs
variable (n : ℕ) (In Out NetQ NetR View AdvQ AdvR : Type) {ιG : Type} (GSpec : ιG → Type)

/-- Environment port signature for snapshot adaptive UC with a shared global setup `GSpec`. -/
abbrev adaptiveGEnvSig : PortSig :=
  gPushEnvSig (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AdvQ AdvR ιG (Sigma GSpec)

/-- Adversary/simulator port signature for snapshot adaptive UC with a shared global setup. -/
abbrev adaptiveGAdvSig : PortSig :=
  gPushAdvSig AdvQ AdvR (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View) ιG (Sigma GSpec)

/-- Routed protocol port signature for snapshot adaptive UC with a shared global setup. -/
abbrev adaptiveGProtoSig : PortSig :=
  gPushProtoSig (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out)
    (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View) ιG (Sigma GSpec)

/-- Non-environment `GPushRole`-indexed port signature family for adaptive global-setup runs. -/
abbrev adaptiveGNodeSig : GPushRole → PortSig :=
  gPushNodeSig (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AdvQ AdvR
    (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View) ιG (Sigma GSpec)

/-- Canonical four-role static wiring for snapshot adaptive UC with a shared global setup. -/
abbrev adaptiveGWiring : Wiring (adaptiveGEnvSig n In Out AdvQ AdvR GSpec)
    (adaptiveGNodeSig n In Out NetQ NetR View AdvQ AdvR GSpec) :=
  gPushWiring (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AdvQ AdvR
    (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View) ιG (Sigma GSpec)
end Sigs

section OpenRouter

variable {n : ℕ} {In Out NetQ NetR View SubIn SubOut Viewρ NQ NR ιG : Type} {GSpec : ιG → Type}

/-- Apply `P.onCorrupt κ i` in `List.finRange n` order for every `i ∈ C₀` on `P`'s state alone. -/
@[expose] def adaptiveGApplyInit (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec)
    (κ : ℕ) (C₀ : Finset (Fin n)) (s : (P.machine κ).State) : (P.machine κ).State :=
  (List.finRange n).foldl (fun acc i => if i ∈ C₀ then P.onCorrupt κ i acc else acc) s

/-- Build party `i`'s snapshot corruption report from an open adaptive router state. -/
@[expose] def adaptiveGCorruptionReport
    (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (κ : ℕ) (i : Fin n)
    (s : UC.AdaptiveRouterState (P.machine κ).State View n) : UC.CorruptionReport View :=
  ⟨P.view κ i s.inner, if P.memory = .nonErasing then some (s.trace i) else none⟩

/-- Combine an open adaptive router state with a separate setup state `sG`. -/
@[expose] def packAdaptiveGState {S SG V : Type} (sP : UC.AdaptiveRouterState S V n) (sG : SG) :
    UC.AdaptiveRouterState (S × SG) V n := ⟨(sP.inner, sG), sP.corrupted, sP.trace⟩

/-- Open snapshot adaptive corruption router for `P`, leaving `GSpec` queries open for `.setup`. -/
@[expose] def adaptiveGOpenRouter (mode : UC.CorruptionMode)
    (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (κ : ℕ) (C₀ : Finset (Fin n)) :
    UC.Machine GSpec (UC.adaptiveProtocolSpec n In Out NetQ NetR View) where
  State := UC.AdaptiveRouterState (P.machine κ).State View n
  init := do
    let s₁ := adaptiveGApplyInit P κ C₀ (← (P.machine κ).init)
    return { inner := s₁, corrupted := C₀, trace := fun i => [P.view κ i s₁] }
  handle
    | .inl (.party i x) => fun s =>
        if i ∈ s.corrupted then pure (none, s) else P.step κ (.inl (i, x)) s
    | .inl .status => fun s => pure (s.corrupted, s)
    | .inr (.party i x) => fun s =>
        if i ∈ s.corrupted then Prod.map .party id <$> P.step κ (.inl (i, x)) s
        else pure (.party none, s)
    | .inr (.corrupt i) => fun s => match mode with
        | .static =>
            if i ∈ s.corrupted then pure (.corrupt (some (adaptiveGCorruptionReport P κ i s)), s)
            else pure (.corrupt none, s)
        | .adaptive =>
            let s' : UC.AdaptiveRouterState (P.machine κ).State View n :=
              if i ∈ s.corrupted then s
              else ⟨P.onCorrupt κ i s.inner, insert i s.corrupted, s.trace⟩
            pure (.corrupt (some (adaptiveGCorruptionReport P κ i s')), s')
    | .inr (.net q) => fun s => Prod.map .net id <$> P.step κ (.inr q) s

/-- Initial corruptions on `P.close G` act only on `P`'s state and leave `G`'s state unchanged. -/
theorem applyInitialCorruptions_close (G : UC.GlobalSetup GSpec)
    (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (κ : ℕ) (C₀ : Finset (Fin n))
    (s₀ : (P.machine κ).State) (sG : (G κ).State) :
    (P.close G).applyInitialCorruptions κ C₀ (s₀, sG) = (adaptiveGApplyInit P κ C₀ s₀, sG) := by
  have hfold : ∀ (l : List (Fin n)) (a : (P.machine κ).State),
      l.foldl (fun (acc : (P.machine κ).State × (G κ).State) i =>
          if i ∈ C₀ then (P.onCorrupt κ i acc.1, acc.2) else acc) (a, sG) =
        (l.foldl (fun acc i => if i ∈ C₀ then P.onCorrupt κ i acc else acc) a, sG) := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons i l ih =>
      intro a
      by_cases hi : i ∈ C₀ <;> simp only [List.foldl_cons, hi, ↓reduceIte] <;> exact ih _
  exact hfold (List.finRange n) s₀

/-- Every activation of `UC.adaptiveRouter mode (P.close G)` factors through `adaptiveGOpenRouter`
and the live setup machine `G κ`. -/
theorem adaptiveRouter_close_handle_eq (mode : UC.CorruptionMode) (G : UC.GlobalSetup GSpec)
    (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (κ : ℕ) (C₀ : Finset (Fin n))
    (q : UC.AdaptivePartyQ n In ⊕ UC.AdaptiveNetQ n In NetQ)
    (sP : UC.AdaptiveRouterState (P.machine κ).State View n) (sG : (G κ).State) :
    ((UC.adaptiveRouter mode (P.close G) κ C₀).handle q).run (packAdaptiveGState sP sG) =
      (fun ⟨⟨r, sP'⟩, sG'⟩ => (r, packAdaptiveGState sP' sG')) <$>
        (G κ).runFrom (((adaptiveGOpenRouter mode P κ C₀).handle q).run sP) sG := by
  match q with
  | .inl .status => rfl
  | .inl (.party i _) | .inr (.party i _) =>
    by_cases hi : i ∈ sP.corrupted <;>
      uc_norm [UC.adaptiveRouter, adaptiveGOpenRouter, UC.AdaptiveGlobalProtocol.close,
        UC.AdaptiveGlobalProtocol.step, UC.AdaptiveProtocol.recordSnapshot, UC.Machine.comp,
        packAdaptiveGState, StateT.run, hi, ↓reduceIte, Equiv.prodAssoc_apply, Prod.map_apply,
        bind_pure_comp]
  | .inr (.corrupt i) =>
    cases mode <;> by_cases hi : i ∈ sP.corrupted <;>
      simp only [UC.adaptiveRouter, adaptiveGOpenRouter, UC.AdaptiveGlobalProtocol.close,
        UC.AdaptiveProtocol.corruptionReport, adaptiveGCorruptionReport, packAdaptiveGState,
        StateT.run, hi, ↓reduceIte] <;> rfl
  | .inr (.net _) =>
    uc_norm [UC.adaptiveRouter, adaptiveGOpenRouter, UC.AdaptiveGlobalProtocol.close,
      UC.AdaptiveGlobalProtocol.step, UC.AdaptiveProtocol.recordSnapshot, UC.Machine.comp,
      packAdaptiveGState, StateT.run, Equiv.prodAssoc_apply, Prod.map_apply, bind_pure_comp]

/-- `adaptiveGOpenRouter` preserves the per-activation external setup-query budget of `P`. -/
theorem isExtQueryBounded_adaptiveGOpenRouter (mode : UC.CorruptionMode)
    {P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec} {κ qP : ℕ}
    (C₀ : Finset (Fin n)) (hP : (P.machine κ).IsExtQueryBounded qP) :
    (adaptiveGOpenRouter mode P κ C₀).IsExtQueryBounded qP := by
  have hstep : ∀ q s, ProbOracleComp.IsQueryBounded (P.step κ q s) qP := fun q s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hP q s.inner)
  rintro ((⟨i, _⟩ | _) | (⟨i, _⟩ | i | _)) s
  · by_cases hi : i ∈ s.corrupted <;>
      simp only [adaptiveGOpenRouter, StateT.run, hi, ↓reduceIte]
    exacts [.pure _ _, hstep _ s]
  · exact .pure _ _
  · by_cases hi : i ∈ s.corrupted <;>
      simp only [adaptiveGOpenRouter, StateT.run, hi, ↓reduceIte]
    exacts [(OracleComp.isCostBounded_map_iff _ _ _).mpr (hstep _ s), .pure _ _]
  · cases mode <;> by_cases hi : i ∈ s.corrupted <;>
      simp only [adaptiveGOpenRouter, StateT.run, hi, ↓reduceIte] <;> exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hstep _ s)

/-- Per-activation external setup-query budget of `UC.adaptiveGCompose ρ σ`. -/
@[expose] def adaptiveGComposeQueryBound (qρ qσ : ℕ) : ℕ := max (qρ * max qσ 1) qσ

/-- External setup-query budget for `UC.adaptiveGCompose ρ σ`. -/
theorem isExtQueryBounded_adaptiveGCompose
    {ρ : UC.AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec}
    {σ : UC.AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec} {κ qρ qσ : ℕ}
    (hρ : (ρ.machine κ).IsExtQueryBounded qρ) (hσ : (σ.machine κ).IsExtQueryBounded qσ) :
    ((UC.adaptiveGCompose ρ σ).machine κ).IsExtQueryBounded
      (adaptiveGComposeQueryBound qρ qσ) := by
  have hstep : ∀ q s, ProbOracleComp.IsQueryBounded (σ.step κ q s) qσ := fun q s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hσ q s.inner)
  have hsub : (UC.adaptiveGSubParty σ κ).IsExtQueryBounded (max qσ 1) := by
    rintro ⟨j, x | g⟩ s <;> by_cases hj : j ∈ s.corrupted <;>
      simp only [UC.adaptiveGSubParty, StateT.run, hj, ↓reduceIte]
    exacts [.pure _ _, (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((hstep _ s).mono (le_max_left _ _)), .pure _ _,
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((ProbOracleComp.IsQueryBounded.query g).mono (le_max_right _ _))]
  have houter : ∀ {α β : Type} (w : α → β) prog s, ProbOracleComp.IsQueryBounded prog qρ →
      ProbOracleComp.IsQueryBounded (UC.adaptiveGOuterStep ρ σ κ w prog s)
        (adaptiveGComposeQueryBound qρ qσ) := fun w prog s hp =>
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (UC.Machine.isExtQueryBounded_runFrom hsub hp s.sub)).mono
        ((Nat.mul_comm _ _).le.trans (le_max_left _ _))
  rintro (⟨i, x⟩ | (q | (⟨j, _⟩ | q))) s
  · exact houter id _ s (hρ (.inl (i, x)) s.outer.inner)
  · exact houter Sum.inl _ s (hρ (.inr q) s.outer.inner)
  · by_cases hj : j ∈ s.sub.corrupted <;>
      simp only [UC.adaptiveGCompose, StateT.run, hj, ↓reduceIte]
    exacts [(OracleComp.isCostBounded_map_iff _ _ _).mpr ((hstep _ s.sub).mono (le_max_right _ _)),
      .pure _ _]
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((hstep _ s.sub).mono (le_max_right _ _))

end OpenRouter

/-! ### Four-role push-protocol wrapper for `UC.AdaptiveGlobalProtocol` -/

/-- State of `adaptiveGProtoComp`: idle or suspended on a `GSpec` query. -/
inductive AdaptiveGProtoState (n : ℕ) (Out NetR View StateP : Type) {ιG : Type}
    (GSpec : ιG → Type) : Type where
  /-- Ready to accept a new `.partyQuery` or `.netQuery`. -/
  | idle (sP : StateP)
  /-- Suspended on setup query `g` during an environment party activation. -/
  | waitingParty (g : ιG) (cont : GSpec g → ProbOracleComp GSpec (AdaptivePartyR n Out × StateP))
  /-- Suspended on setup query `g` during an adversary network activation. -/
  | waitingNet (g : ιG)
      (cont : GSpec g → ProbOracleComp GSpec (UC.AdaptiveNetR Out NetR View × StateP))

section ProtoComp

variable {n : ℕ} {In Out NetQ NetR View StateP ιG : Type} {GSpec : ιG → Type}

/-- Convert a party-activation `UC.CompStep` into a `PushOutcome` and next state. -/
@[expose] def adaptiveGProtoPartyAction :
    UC.CompStep GSpec (AdaptivePartyR n Out × StateP) →
      PushOutcome (adaptiveGProtoSig n In Out NetQ NetR View GSpec) ×
        AdaptiveGProtoState n Out NetR View StateP GSpec
  | .done (r, sP') => (.emit .partyReply r, .idle sP')
  | .wait g cont => (.emit .globalQuery g, .waitingParty g cont)

/-- Convert a network-activation `UC.CompStep` into a `PushOutcome` and next state. -/
@[expose] def adaptiveGProtoNetAction :
    UC.CompStep GSpec (UC.AdaptiveNetR Out NetR View × StateP) →
      PushOutcome (adaptiveGProtoSig n In Out NetQ NetR View GSpec) ×
        AdaptiveGProtoState n Out NetR View StateP GSpec
  | .done (r, sP') => (.emit .netReply r, .idle sP')
  | .wait g cont => (.emit .globalQuery g, .waitingNet g cont)

open Classical in
/-- Four-role `PushComponent` wrapping `adaptiveGOpenRouter mode P κ C₀`. `noncomputable` solely for
classical `Sigma GSpec` tag matching without `DecidableEq ιG`. -/
@[expose] noncomputable def adaptiveGProtoComp (mode : UC.CorruptionMode)
    (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (κ : ℕ) (C₀ : Finset (Fin n)) :
    PushComponent (adaptiveGProtoSig n In Out NetQ NetR View GSpec) where
  State := AdaptiveGProtoState n Out NetR View
    (UC.AdaptiveRouterState (P.machine κ).State View n) GSpec
  init := .idle <$> (adaptiveGOpenRouter mode P κ C₀).init
  handle inp st := match inp, st with
    | ⟨.partyQuery, pq⟩, .idle sP =>
      adaptiveGProtoPartyAction <$> UC.advance (Prod.map (AdaptivePartyR.ofSpec pq) id <$>
        ((adaptiveGOpenRouter mode P κ C₀).handle (.inl pq)).run sP)
    | ⟨.netQuery, nq⟩, .idle sP =>
      adaptiveGProtoNetAction <$> UC.advance
        (((adaptiveGOpenRouter mode P κ C₀).handle (.inr nq)).run sP)
    | ⟨.globalReply, ⟨g', r⟩⟩, .waitingParty g cont =>
      if h : g' = g then adaptiveGProtoPartyAction <$> UC.advance (cont (h ▸ r))
      else pure (.yield, st)
    | ⟨.globalReply, ⟨g', r⟩⟩, .waitingNet g cont =>
      if h : g' = g then adaptiveGProtoNetAction <$> UC.advance (cont (h ▸ r))
      else pure (.yield, st)
    | _, _ => pure (.yield, st)

/-- Routed adaptive global-setup protocol `P` with initial schedule `C₀` as a `GPushProtocol`. -/
@[expose] noncomputable def adaptiveGPushProtocol (mode : UC.CorruptionMode)
    (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (C₀ : ℕ → Finset (Fin n)) :
    GPushProtocol (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out)
      (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View) ιG (Sigma GSpec) :=
  fun κ => adaptiveGProtoComp mode P κ (C₀ κ)

/-- **Cascade bound for `adaptiveGProtoComp`.** A `qP`-query-bounded `P.machine κ` yields
`gPushProtoCascadeSpec` budget `qP - 1`. -/
theorem cascadeBounded_adaptiveGProtoComp (mode : UC.CorruptionMode)
    {P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec} {κ qP : ℕ}
    (C₀ : Finset (Fin n)) (hP : (P.machine κ).IsExtQueryBounded qP) :
    (adaptiveGProtoComp mode P κ C₀).CascadeBounded (gPushProtoCascadeSpec ..) (qP - 1) := by
  have hR := isExtQueryBounded_adaptiveGOpenRouter mode C₀ hP
  let Inv : ℕ → (adaptiveGProtoComp mode P κ C₀).State → Prop
    | k, .idle _ => k ≤ qP - 1
    | k, .waitingParty _ c | k, .waitingNet _ c =>
        k ≤ qP - 1 ∧ ∀ r, ProbOracleComp.IsQueryBounded (c r) k
  have hadv : ∀ {α β : Type} {prog : ProbOracleComp GSpec α} {k : ℕ}
      {act : UC.CompStep GSpec α → β} {y : β}, ProbOracleComp.IsQueryBounded prog k →
      y ∈ (act <$> UC.advance prog).eval.support → (∃ a, y = act (.done a)) ∨
        ∃ g c, y = act (.wait g c) ∧ 1 ≤ k ∧ ∀ r, ProbOracleComp.IsQueryBounded (c r) (k - 1) := by
    intro α β prog k act y hp hy
    supp_cases hy with ⟨cs, hcs, rfl⟩
    rcases cs with a | ⟨g, c⟩
    exacts [.inl ⟨a, rfl⟩,
      .inr ⟨g, c, rfl, by simpa using UC.mem_support_advance_wait_isCostBounded hp hcs⟩]
  refine ⟨Inv, fun s hs => ?_, fun {k s inp out s'} hI hm => ?_⟩
  · have hs' : s ∈ (AdaptiveGProtoState.idle <$>
        (adaptiveGOpenRouter mode P κ C₀).init).eval.support := hs
    rw [ProbComp.eval_map] at hs'
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
    exact le_rfl
  · rcases inp with ⟨p, m⟩
    cases p <;> cases s <;> dsimp only [adaptiveGProtoComp, gPushProtoCascadeSpec] at hm ⊢
    case partyQuery.idle sP =>
      rcases hadv ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hR (.inl m) sP)) hm with
        ⟨⟨_, _⟩, h⟩ | ⟨_, _, h, _, hc⟩ <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exacts [le_rfl, ⟨le_rfl, hc⟩]
    case netQuery.idle sP =>
      rcases hadv (hR (.inr m) sP) hm with
        ⟨⟨_, _⟩, h⟩ | ⟨_, _, h, _, hc⟩ <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exacts [le_rfl, ⟨le_rfl, hc⟩]
    case globalReply.waitingParty g c | globalReply.waitingNet g c =>
      rcases m with ⟨g', r⟩
      by_cases hg : g' = g
      · rw [dite_eq_left hg] at hm
        rcases hadv (hI.2 (hg ▸ r)) hm with
          ⟨⟨_, _⟩, h⟩ | ⟨_, _, h, h1, hc⟩ <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exacts [le_rfl, ⟨h1, (Nat.sub_le k 1).trans hI.1, hc⟩]
      · rw [dite_eq_right hg] at hm
        supp_cases hm
        exact ⟨le_rfl, fun r => (hI.2 r).mono hI.1⟩
    all_goals
      supp_cases hm
      first | exact le_rfl | exact ⟨le_rfl, fun r => (hI.2 r).mono hI.1⟩

end ProtoComp

end Cslib.Crypto.Protocols.UC.TypedPush
