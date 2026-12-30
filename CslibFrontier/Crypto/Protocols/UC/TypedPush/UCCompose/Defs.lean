/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.SubBurstSim
import CslibFrontier.Tactic.SuppCases

/-!
# Three-Role Push-Semantics UC Interface and Combinators

This module defines the protocol, adversary, simulator, environment, and hybrid-protocol
vocabulary for call-bounded statistical UC emulation in the statically typed single-token push
runtime `Cslib.Crypto.Protocols.UC.TypedPush`, directly reusing `execSystem`, `reactiveGlobalFuel`,
`SubSystem`, `SubContext`, `AmbientContext`, `plugSystem`, `SubSystem.runBurst`, and `ucProtoComp`.

All definitions and theorems are original library infrastructure (independent formulation; no
claimed correspondence to a cited theorem). They operate strictly in the **statistical,
unbounded-local-computation, call-bounded, single-token push runtime** with fixed static port
wiring and a single subroutine slot (background context: [Canetti2020], §3.1.2, §4, and §6.1;
closed historical issues `#8377`, `#6043`, and `#10521`). This is **not** Canetti's probabilistic
polynomial-time interactive Turing machine (PPT ITM) UC model: local computation, state size, and
message sizes of adversaries, simulators, and environments are unbounded; budgets bound only
per-activation sampling calls (`IsBounded`), adversary/hybrid reply-cascade rounds
(`CascadeBounded`), and environment emissions (`EmitBounded`); there are no cumulative import
tokens, dynamic ITI creation, or multi-session replacement.

Burst-exit, collapse-coupling, and polynomial-budget certificates live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Budgets.lean`, the dummy-adversary
equivalence and emulation separation witnesses in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Dummy.lean`, dummy-adversary
pull-to-push lifting in `CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/PullLift.lean`, and
the push-semantics UC composition theorems, full pull-to-push lifting corollaries, and inline
composition non-vacuity witness in `CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.PushProtocol`, `PushAdversary`, `PushEnvironment`,
  `PushAdversary.PolyBounded`, `PushEnvironment.PolyBounded`: security-parameter-indexed
  three-role push families and polynomial sampling/cascade/emission budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushExecFuel`, `pushExec`, `pushAdvantage`,
  `pushDummyAdversary`: sufficient three-role scheduler fuel, execution over `execSystem`,
  distinguishing advantage, and stateless forwarding dummy adversary.
* `Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesWithin`, `PushEmulates`,
  `PushEmulatesDummyWithin`, `PushEmulatesDummy`: concrete and asymptotic call-bounded statistical
  push-semantics UC emulation (general and dummy-adversary).
* `Cslib.Crypto.Protocols.UC.TypedPush.singletonSub`, `SubSystem.collapse`, `pairSub`,
  `protoHoleCtx`, `advHoleCtx`: one-node subsystem wrapper, budgeted burst collapse to a single
  `PushComponent`, and three-role subsystem/context adapters.
* `Cslib.Crypto.Protocols.UC.TypedPush.CompAdvRole`, `compAdvRoleEquivFin2`, `compAdvNodeSig`,
  `compAdvSub`, `compPushSim`, `pushCompSimPoly`, `pushAbsorbAdvPoly`, `advAbsorbCtx`,
  `absorbPushAdv`: black-box simulator composition and adversary absorption.
* `Cslib.Crypto.Protocols.UC.TypedPush.PushHybridIn`, `PushHybridOut`, `pushHybridSig`,
  `pushHybridCascadeSpec`, `PushHybridProtocol`, `PushHybridProtocol.PolyBounded`,
  `PushNetRouterIn`, `PushNetRouterOut`, `pushNetRouterSig`, `pushNetRouterComp`, `PushHybridNode`,
  `pushHybridNodeEquivFin2`, `pushHybridNodeSig`, `hybridSubCtx`, `composeProtoSub`,
  `hybridPlugSystem`, `composePush`, `HybridSimState`, `liftHybridSimOutcome`, `hybridPushSimComp`,
  `hybridPushSim`, `hybridAbsorbCtx`, `absorbPushHybrid`, `pushAbsorbHybridPoly`,
  `ucPushProtocol`, `pushPullEnvPoly`: hybrid protocols, stateless sum-network router, uncollapsed
  and collapsed subroutine replacement, hybrid simulator, hybrid-protocol absorption, and pull
  protocol/environment wrappers.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesWithin.trans`,
  `Cslib.Crypto.Protocols.UC.TypedPush.PushEmulates.trans`: transitivity of concrete and asymptotic
  push-semantics UC emulation via fuel stabilization at the intermediate simulator's threshold.
* `Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesWithin.pushEmulates`: concrete push emulation
  with negligible error yields asymptotic `PushEmulates`.

## Interface lemmas

`PushAdversary.PolyBounded.mono`, `PushEnvironment.PolyBounded.mono`, `pushExecFuel_mono`,
`eval_run_execSystem_none_eq_zero`, `eval_exec_execSystem_eq_of_fuel`,
`pushDummyAdversary_polyBounded`, `PushEmulatesWithin.mono`, `PushEmulatesWithin.refl`,
`PushEmulates.refl`, `singletonSub_entersNode`, `pairSub_close`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2, §4, and §6.1 (background
  motivation only; independent statistical call-bounded typed-push formulation).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Section 1: Three-role push UC interface -/

section Interface

/-- A security-parameter-indexed push-semantics protocol with party interface `(PIn, POut)` and
network interface `(NIn, NOut)`. -/
abbrev PushProtocol (PIn POut NIn NOut : Type) : Type 1 :=
  ℕ → PushComponent (pushProtoSig PIn POut NIn NOut)

/-- A security-parameter-indexed push-semantics adversary or simulator mediating `(AIn, AOut)`
(facing the environment) and `(NIn, NOut)` (facing the protocol network). -/
abbrev PushAdversary (AIn AOut NIn NOut : Type) : Type 1 :=
  ℕ → PushComponent (pushAdvSig AIn AOut NIn NOut)

/-- A security-parameter-indexed push-semantics environment interacting with party interface
`(PIn, POut)` and adversary interface `(AIn, AOut)`. -/
abbrev PushEnvironment (PIn POut AIn AOut : Type) : Type 1 :=
  ℕ → EnvComponent (pushEnvSig PIn POut AIn AOut)

variable {PIn POut AIn AOut NIn NOut NIn₁ NOut₁ NIn₂ NOut₂ NIn₃ NOut₃ : Type}

/-- Polynomial call-and-cascade budget for a `PushAdversary`: at every `κ`, initialization and
each activation make at most `p.eval κ` sampling calls, and each reply cascade to the protocol
network takes at most `p.eval κ` rounds (`pushAdvCascadeSpec`). Local computation is unbounded. -/
@[expose] def PushAdversary.PolyBounded (A : PushAdversary AIn AOut NIn NOut)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ, (A κ).IsBounded (p.eval κ) ∧
    (A κ).CascadeBounded (pushAdvCascadeSpec AIn AOut NIn NOut) (p.eval κ)

/-- Polynomial call-and-emission budget for a `PushEnvironment`: at every `κ`, initialization and
each activation make at most `p.eval κ` sampling calls, and `Z κ` emits at most `p.eval κ` times
before deciding. Local computation is unbounded. -/
@[expose] def PushEnvironment.PolyBounded (Z : PushEnvironment PIn POut AIn AOut)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ, (Z κ).IsBounded (p.eval κ) ∧ (Z κ).EmitBounded (p.eval κ)

/-- Monotonicity of `PushAdversary.PolyBounded` under pointwise polynomial comparison. -/
theorem PushAdversary.PolyBounded.mono {A : PushAdversary AIn AOut NIn NOut}
    {p q : Polynomial ℕ} (h : A.PolyBounded p) (hpq : ∀ κ, p.eval κ ≤ q.eval κ) :
    A.PolyBounded q :=
  fun κ => ⟨(h κ).1.mono (hpq κ), (h κ).2.mono (hpq κ)⟩

/-- Monotonicity of `PushEnvironment.PolyBounded` under pointwise polynomial comparison. -/
theorem PushEnvironment.PolyBounded.mono {Z : PushEnvironment PIn POut AIn AOut}
    {p q : Polynomial ℕ} (h : Z.PolyBounded p) (hpq : ∀ κ, p.eval κ ≤ q.eval κ) :
    Z.PolyBounded q :=
  fun κ => ⟨(h κ).1.mono (hpq κ), (h κ).2.mono (hpq κ)⟩

/-- Sufficient three-role scheduler fuel `reactiveGlobalFuel m (2 * t + 3)` guaranteeing zero
timeout probability in `execSystem P A Z` for an `m`-emission-bounded environment `Z` and a
`t`-cascade-bounded adversary `A`. -/
@[expose] def pushExecFuel (m t : ℕ) : ℕ :=
  reactiveGlobalFuel m (2 * t + 3)

/-- `pushExecFuel` is monotone in both the emission budget and the cascade budget. -/
theorem pushExecFuel_mono {m₁ m₂ t₁ t₂ : ℕ} (hm : m₁ ≤ m₂) (ht : t₁ ≤ t₂) :
    pushExecFuel m₁ t₁ ≤ pushExecFuel m₂ t₂ := by
  simp only [pushExecFuel, reactiveGlobalFuel]
  exact Nat.add_le_add_right (Nat.mul_le_mul hm (by omega)) 1

private theorem pushExecFuel_max_le {m a b F : ℕ}
    (ha : pushExecFuel m a ≤ F) (hb : pushExecFuel m b ≤ F) :
    pushExecFuel m (max a b) ≤ F := by
  rcases le_total a b with h | h
  · exact (max_eq_right h).symm ▸ hb
  · exact (max_eq_left h).symm ▸ ha

/-- Execute a three-role push UC experiment `(π, A, Z)` at security parameter `κ`, auxiliary input
`aux`, and scheduler step budget `fuel` via `execSystem`. -/
@[expose] def pushExec (π : PushProtocol PIn POut NIn NOut) (A : PushAdversary AIn AOut NIn NOut)
    (Z : PushEnvironment PIn POut AIn AOut) (κ : ℕ) (aux : List Bool) (fuel : ℕ) :
    ProbComp Bool :=
  exec (execSystem (π κ) (A κ) (Z κ)) aux fuel

/-- Distinguishing advantage of environment `Z` between `(π, A)` and `(φ, S)` in `pushExec` at
security parameter `κ`, auxiliary input `aux`, and scheduler step budget `fuel`. -/
-- game-spelling: exempt[bespoke-advantage-def] (thin wrapper around canonical Game.advantage)
@[expose] noncomputable def pushAdvantage (π : PushProtocol PIn POut NIn₁ NOut₁)
    (φ : PushProtocol PIn POut NIn₂ NOut₂) (A : PushAdversary AIn AOut NIn₁ NOut₁)
    (S : PushAdversary AIn AOut NIn₂ NOut₂) (Z : PushEnvironment PIn POut AIn AOut)
    (κ : ℕ) (aux : List Bool) (fuel : ℕ) : ℝ≥0 :=
  Game.advantage (pushExec π A Z κ aux fuel).eval (pushExec φ S Z κ aux fuel).eval

/-- Zero timeout probability for `execSystem P A Z` once `fuel ≥ pushExecFuel m tA`. -/
theorem eval_run_execSystem_none_eq_zero (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) {m tA fuel : ℕ}
    (hZ : Z.EmitBounded m) (hA : A.CascadeBounded (pushAdvCascadeSpec AIn AOut NIn NOut) tA)
    (hfuel : pushExecFuel m tA ≤ fuel) (aux : List Bool) :
    (run (execSystem P A Z) aux fuel).eval none = 0 :=
  eval_run_none_eq_zero_of_support_output_isSome (execSystem P A Z) aux fuel
    fun _ _ hmem => support_runFull_output_isSome_execSystem P A Z hZ hA hfuel aux hmem

/-- Exact output-distribution stabilization for `execSystem P A Z` across any two fuels at least
`pushExecFuel m tA`. -/
theorem eval_exec_execSystem_eq_of_fuel (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) {m tA f₁ f₂ : ℕ}
    (hZ : Z.EmitBounded m) (hA : A.CascadeBounded (pushAdvCascadeSpec AIn AOut NIn NOut) tA)
    (hf₁ : pushExecFuel m tA ≤ f₁) (hf₂ : pushExecFuel m tA ≤ f₂) (aux : List Bool) :
    (exec (execSystem P A Z) aux f₁).eval = (exec (execSystem P A Z) aux f₂).eval := by
  have h0 := eval_run_execSystem_none_eq_zero P A Z hZ hA le_rfl aux
  rw [eval_exec_eq_of_none_eq_zero _ aux h0 hf₁, eval_exec_eq_of_none_eq_zero _ aux h0 hf₂]

/-- The stateless dummy push adversary: forwards every `.advQuery` from the environment to
`.netQuery` and every `.netReply` from the protocol back to `.advReply`, never yielding or
halting. -/
@[expose] def pushDummyAdversary (NIn NOut : Type) : PushAdversary NIn NOut NIn NOut :=
  fun _ => PushComponent.stateless fun
    | ⟨.advQuery, q⟩ => .emit .netQuery q
    | ⟨.netReply, r⟩ => .emit .advReply r

/-- The dummy push adversary has zero sampling-call and zero reply-cascade budget. -/
theorem pushDummyAdversary_polyBounded (NIn NOut : Type) :
    (pushDummyAdversary NIn NOut).PolyBounded 0 := by
  intro _
  rw [Polynomial.eval_zero]
  refine ⟨PushComponent.isBounded_ofPure _ _ _, fun _ _ => True, fun _ _ => trivial, ?_⟩
  rintro _ _ ⟨_ | _, _⟩ out _ _ hmem
  · trivial
  · supp_cases hmem [pushDummyAdversary, PushComponent.stateless, PushComponent.ofPure]
    trivial

/-- Concrete call-bounded statistical push-semantics UC emulation (independent library formulation;
not Canetti's PPT ITM UC emulation, [Canetti2020] Definition 15): for every `pA`-bounded push
adversary `A`, there is a `pS`-bounded (computationally unbounded) push simulator `S` with
`UC.SimPolyBound g pA pS` such that every `pZ`-bounded push environment `Z` distinguishes `(π, A)`
from `(φ, S)` with advantage at most `ε pA pZ κ` at every `κ`, every auxiliary input `aux`, and
every scheduler fuel at least `pushExecFuel (pZ.eval κ) (max (pA.eval κ) (pS.eval κ))`. -/
@[expose] def PushEmulatesWithin (π : PushProtocol PIn POut NIn₁ NOut₁)
    (φ : PushProtocol PIn POut NIn₂ NOut₂) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AIn AOut : Type) (A : PushAdversary AIn AOut NIn₁ NOut₁)
    (pA : Polynomial ℕ), A.PolyBounded pA →
    ∃ (S : PushAdversary AIn AOut NIn₂ NOut₂) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ UC.SimPolyBound g pA pS ∧
        ∀ (Z : PushEnvironment PIn POut AIn AOut) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (aux : List Bool) (fuel : ℕ),
            pushExecFuel (pZ.eval κ) (max (pA.eval κ) (pS.eval κ)) ≤ fuel →
            pushAdvantage π φ A S Z κ aux fuel ≤ ε pA pZ κ

/-- Asymptotic call-bounded statistical push-semantics UC emulation with negligible error
(independent library formulation; not Canetti's PPT ITM UC emulation, [Canetti2020] Definition 9).
Local computation of adversaries, simulators, and environments is unbounded; only sampling calls,
reply-cascade rounds, and environment emissions are polynomially bounded. -/
@[expose] def PushEmulates (π : PushProtocol PIn POut NIn₁ NOut₁)
    (φ : PushProtocol PIn POut NIn₂ NOut₂) : Prop :=
  ∀ (AIn AOut : Type) (A : PushAdversary AIn AOut NIn₁ NOut₁)
    (pA : Polynomial ℕ), A.PolyBounded pA →
    ∃ (S : PushAdversary AIn AOut NIn₂ NOut₂) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (Z : PushEnvironment PIn POut AIn AOut),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (aux : List Bool) (fuel : ℕ),
              pushExecFuel (pZ.eval κ) (max (pA.eval κ) (pS.eval κ)) ≤ fuel →
              pushAdvantage π φ A S Z κ aux fuel ≤ ν κ

/-- Concrete call-bounded statistical push-semantics UC emulation with respect to
`pushDummyAdversary` (independent library formulation; statistical, unbounded local computation,
single-token push runtime). -/
@[expose] def PushEmulatesDummyWithin (π : PushProtocol PIn POut NIn₁ NOut₁)
    (φ : PushProtocol PIn POut NIn₂ NOut₂) (pD : Polynomial ℕ)
    (ε : Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∃ S_D : PushAdversary NIn₁ NOut₁ NIn₂ NOut₂,
    S_D.PolyBounded pD ∧
      ∀ (Z : PushEnvironment PIn POut NIn₁ NOut₁) (pZ : Polynomial ℕ),
        Z.PolyBounded pZ → ∀ (κ : ℕ) (aux : List Bool) (fuel : ℕ),
          pushExecFuel (pZ.eval κ) (pD.eval κ) ≤ fuel →
          pushAdvantage π φ (pushDummyAdversary NIn₁ NOut₁) S_D Z κ aux fuel ≤ ε pZ κ

/-- Asymptotic call-bounded statistical push-semantics UC emulation with respect to
`pushDummyAdversary` with negligible error (independent library formulation; statistical,
unbounded local computation, single-token push runtime). -/
@[expose] def PushEmulatesDummy (π : PushProtocol PIn POut NIn₁ NOut₁)
    (φ : PushProtocol PIn POut NIn₂ NOut₂) : Prop :=
  ∃ (S_D : PushAdversary NIn₁ NOut₁ NIn₂ NOut₂) (pD : Polynomial ℕ),
    S_D.PolyBounded pD ∧
      ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
        ∀ (Z : PushEnvironment PIn POut NIn₁ NOut₁),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (aux : List Bool) (fuel : ℕ),
            pushExecFuel (pZ.eval κ) (pD.eval κ) ≤ fuel →
            pushAdvantage π φ (pushDummyAdversary NIn₁ NOut₁) S_D Z κ aux fuel ≤ ν κ

private theorem pushAdvantage_triangle_of_fuel
    (π₁ : PushProtocol PIn POut NIn₁ NOut₁) (π₂ : PushProtocol PIn POut NIn₂ NOut₂)
    (π₃ : PushProtocol PIn POut NIn₃ NOut₃) (A : PushAdversary AIn AOut NIn₁ NOut₁)
    (S₂ : PushAdversary AIn AOut NIn₂ NOut₂) (S₃ : PushAdversary AIn AOut NIn₃ NOut₃)
    (Z : PushEnvironment PIn POut AIn AOut) {κ m tA t₂ tMid t₃ fuel : ℕ} {e₁ e₂ : ℝ≥0}
    (hZ : (Z κ).EmitBounded m)
    (hA : (A κ).CascadeBounded (pushAdvCascadeSpec AIn AOut NIn₁ NOut₁) tA)
    (hS₃ : (S₃ κ).CascadeBounded (pushAdvCascadeSpec AIn AOut NIn₃ NOut₃) t₃)
    (ht₂ : t₂ ≤ tMid) (hfuel : pushExecFuel m (max tA t₃) ≤ fuel) (aux : List Bool)
    (hb₁ : ∀ F, pushExecFuel m (max tA t₂) ≤ F → pushAdvantage π₁ π₂ A S₂ Z κ aux F ≤ e₁)
    (hb₂ : ∀ F, pushExecFuel m (max tMid t₃) ≤ F → pushAdvantage π₂ π₃ S₂ S₃ Z κ aux F ≤ e₂) :
    pushAdvantage π₁ π₃ A S₃ Z κ aux fuel ≤ e₁ + e₂ := by
  let F := max fuel (pushExecFuel m tMid)
  have hfA := (pushExecFuel_mono le_rfl (le_max_left tA t₃)).trans hfuel
  have hf₃ := (pushExecFuel_mono le_rfl (le_max_right tA t₃)).trans hfuel
  have h1 : pushExecFuel m (max tA t₂) ≤ F :=
    pushExecFuel_max_le (hfA.trans (le_max_left _ _))
      ((pushExecFuel_mono le_rfl ht₂).trans (le_max_right _ _))
  have h2 : pushExecFuel m (max tMid t₃) ≤ F :=
    pushExecFuel_max_le (le_max_right _ _) (hf₃.trans (le_max_left _ _))
  refine le_trans ?_ (add_le_add (hb₁ F h1) (hb₂ F h2))
  simp only [pushAdvantage, pushExec]
  rw [eval_exec_execSystem_eq_of_fuel (π₁ κ) (A κ) (Z κ) hZ hA hfA (hfA.trans (le_max_left _ _)),
    eval_exec_execSystem_eq_of_fuel (π₃ κ) (S₃ κ) (Z κ) hZ hS₃ hf₃ (hf₃.trans (le_max_left _ _))]
  exact Game.advantage_triangle _ _ _

/-- Weakening the error bound preserves `PushEmulatesWithin`. -/
theorem PushEmulatesWithin.mono {π : PushProtocol PIn POut NIn₁ NOut₁}
    {φ : PushProtocol PIn POut NIn₂ NOut₂} {g : Polynomial ℕ}
    {ε ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : PushEmulatesWithin π φ g ε) (hε : ∀ pA pZ κ, ε pA pZ κ ≤ ε' pA pZ κ) :
    PushEmulatesWithin π φ g ε' := by
  intro AIn AOut A pA hA
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AIn AOut A pA hA
  exact ⟨S, pS, hS, hSg, fun Z pZ hZ κ aux fuel hf =>
    (hadv Z pZ hZ κ aux fuel hf).trans (hε pA pZ κ)⟩

/-- Reflexivity of `PushEmulatesWithin` with identity simulator and zero error. -/
theorem PushEmulatesWithin.refl (π : PushProtocol PIn POut NIn NOut) :
    PushEmulatesWithin π π Polynomial.X (fun _ _ _ => 0) :=
  fun _ _ A pA hA => ⟨A, pA, hA, UC.SimPolyBound.refl pA, fun _ _ _ _ _ _ _ => by
    simp only [pushAdvantage, Game.advantage_self, le_rfl]⟩

/-- Transitivity of `PushEmulatesWithin`: stabilizes the outer executions at a common fuel large
enough for the intermediate simulator, without inflating the conclusion's fuel threshold or
requiring monotonicity of `ε₂₃`. -/
theorem PushEmulatesWithin.trans {π₁ : PushProtocol PIn POut NIn₁ NOut₁}
    {π₂ : PushProtocol PIn POut NIn₂ NOut₂} {π₃ : PushProtocol PIn POut NIn₃ NOut₃}
    {g₁₂ g₂₃ : Polynomial ℕ} {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : PushEmulatesWithin π₁ π₂ g₁₂ ε₁₂) (h₂₃ : PushEmulatesWithin π₂ π₃ g₂₃ ε₂₃) :
    PushEmulatesWithin π₁ π₃ (g₂₃.comp (Polynomial.X + g₁₂))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ) := by
  intro AIn AOut A pA hA
  obtain ⟨S₂, pS₂, hS₂, hS₂g, hadv₁₂⟩ := h₁₂ AIn AOut A pA hA
  let pMid : Polynomial ℕ := g₁₂.comp (Polynomial.X + pA)
  obtain ⟨S₃, pS₃, hS₃, hS₃g, hadv₂₃⟩ := h₂₃ AIn AOut S₂ pMid (hS₂.mono hS₂g.le_eval_comp)
  have hb : UC.SimPolyBound (g₂₃.comp (Polynomial.X + g₁₂)) pA pS₃ :=
    UC.SimPolyBound.trans (fun κ => by
      simp only [pMid, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl]) hS₃g
  exact ⟨S₃, pS₃, hS₃, hb, fun Z pZ hZ κ aux fuel hf =>
    pushAdvantage_triangle_of_fuel π₁ π₂ π₃ A S₂ S₃ Z (hZ κ).2 (hA κ).2 (hS₃ κ).2
      (hS₂g.le_eval_comp κ) hf aux (hadv₁₂ Z pZ hZ κ aux) (hadv₂₃ Z pZ hZ κ aux)⟩

/-- Concrete push emulation with negligible error for all polynomial budgets implies
`PushEmulates`. -/
theorem PushEmulatesWithin.pushEmulates {π : PushProtocol PIn POut NIn₁ NOut₁}
    {φ : PushProtocol PIn POut NIn₂ NOut₂} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : PushEmulatesWithin π φ g ε) (hε : ∀ pA pZ, Negligible (ε pA pZ)) :
    PushEmulates π φ := by
  intro AIn AOut A pA hA
  obtain ⟨S, pS, hS, _, hadv⟩ := h AIn AOut A pA hA
  exact ⟨S, pS, hS, fun pZ => ⟨ε pA pZ, hε pA pZ, fun Z hZ => hadv Z pZ hZ⟩⟩

/-- Reflexivity of `PushEmulates`. -/
theorem PushEmulates.refl (π : PushProtocol PIn POut NIn NOut) : PushEmulates π π :=
  (PushEmulatesWithin.refl π).pushEmulates fun _ _ => negligible_zero

/-- Transitivity of `PushEmulates` via fuel stabilization at the intermediate simulator's fuel. -/
theorem PushEmulates.trans {π₁ : PushProtocol PIn POut NIn₁ NOut₁}
    {π₂ : PushProtocol PIn POut NIn₂ NOut₂} {π₃ : PushProtocol PIn POut NIn₃ NOut₃}
    (h₁₂ : PushEmulates π₁ π₂) (h₂₃ : PushEmulates π₂ π₃) : PushEmulates π₁ π₃ := by
  intro AIn AOut A pA hA
  obtain ⟨S₂, pS₂, hS₂, hadv₁₂⟩ := h₁₂ AIn AOut A pA hA
  obtain ⟨S₃, pS₃, hS₃, hadv₂₃⟩ := h₂₃ AIn AOut S₂ pS₂ hS₂
  refine ⟨S₃, pS₃, hS₃, fun pZ => ?_⟩
  obtain ⟨ν₁₂, hν₁₂, h₁⟩ := hadv₁₂ pZ
  obtain ⟨ν₂₃, hν₂₃, h₂⟩ := hadv₂₃ pZ
  exact ⟨ν₁₂ + ν₂₃, hν₁₂.add hν₂₃, fun Z hZ κ aux fuel hf =>
    pushAdvantage_triangle_of_fuel π₁ π₂ π₃ A S₂ S₃ Z (hZ κ).2 (hA κ).2 (hS₃ κ).2
      le_rfl hf aux (h₁ Z hZ κ aux) (h₂ Z hZ κ aux)⟩

end Interface

/-! ### Section 2: Subsystem encapsulation, collapsing, and three-role contexts -/

section Encapsulation

/-- Wrap a single `PushComponent sig` as a one-node `SubSystem` indexed by `Unit`. -/
@[expose] def singletonSub {sig : PortSig} (C : PushComponent sig) :
    SubSystem sig (fun _ : Unit => sig) where
  comp _ := C
  entry p := .toNode () p
  wiring := { fromSub := fun _ p => .toEnv p }

/-- Every boundary entry of `singletonSub C` enters its unique node `()`. -/
theorem singletonSub_entersNode {sig : PortSig} (C : PushComponent sig) :
    (singletonSub C).EntersNode :=
  fun p => ⟨(), p, rfl, rfl⟩

/-- Collapse a finite `SubSystem` into a single `PushComponent bdrySig` running at most `k`
internal activations per boundary input via `SubSystem.runBurst`. Internal halts remain tracked in
`SubCompState.halted` and return `PushOutcome.yield` (never halting sibling internal nodes);
unexited bursts also return `.yield`. -/
@[expose] def SubSystem.collapse {Sub : Type} [DecidableEq Sub] [FinEnum Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig}
    (sub : SubSystem bdrySig subSig) (k : ℕ) : PushComponent bdrySig where
  State := SubCompState sub.comp
  init := sub.initState
  handle inp sc := do
    let r ← sub.runBurst k inp.1 inp.2 sc
    return (match r.exit with
      | some (.emit q m) => .emit q m
      | some .resume | none => .yield, r.state)

variable {PIn POut AIn AOut NIn NOut : Type}

/-- Package a protocol `P` and adversary `A` as a `SubSystem` facing `pushEnvSig`. -/
@[expose] def pairSub (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut)) :
    SubSystem (pushEnvSig PIn POut AIn AOut).dual (pushNodeSig PIn POut AIn AOut NIn NOut) where
  comp
    | .adv => A
    | .proto => P
  entry := (pushWiring PIn POut AIn AOut NIn NOut).fromEnv
  wiring := (pushWiring PIn POut AIn AOut NIn NOut).toSubWiring

/-- Closing `pairSub P A` with `Z` recovers `execSystem P A Z`. -/
theorem pairSub_close (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) :
    (pairSub P A).close Z = execSystem P A Z := by
  dsimp only [SubSystem.close, pairSub, execSystem, Wiring.toSubWiring]
  congr 1

/-- Three-role ambient context holding `Z` and `A` around a protocol-role hole. -/
@[expose] def protoHoleCtx (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) :
    AmbientContext (pushEnvSig PIn POut AIn AOut)
      (fun _ : Unit => pushAdvSig AIn AOut NIn NOut)
      (pushProtoSig PIn POut NIn NOut) where
  env := Z
  outComp _ := A
  fromEnv
    | .partyQuery => .toSub .partyQuery
    | .advQuery => .toOuter () .advQuery
  fromOuter _
    | .advReply => .toEnv .advReply
    | .netQuery => .toSub .netQuery
  fromSub
    | .partyReply => .toEnv .partyReply
    | .netReply => .toNode () .netReply

/-- Three-role ambient context holding `Z` and `P` around an adversary-role hole. -/
@[expose] def advHoleCtx (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) :
    AmbientContext (pushEnvSig PIn POut AIn AOut)
      (fun _ : Unit => pushProtoSig PIn POut NIn NOut)
      (pushAdvSig AIn AOut NIn NOut) where
  env := Z
  outComp _ := P
  fromEnv
    | .partyQuery => .toOuter () .partyQuery
    | .advQuery => .toSub .advQuery
  fromOuter _
    | .partyReply => .toEnv .partyReply
    | .netReply => .toSub .netReply
  fromSub
    | .advReply => .toEnv .advReply
    | .netQuery => .toNode () .netQuery

end Encapsulation

/-! ### Section 3: Black-box simulator composition and adversary absorption -/

section CompSimDefs

/-- Internal roles of the two-node composed adversary subsystem `compAdvSub S_D A`. -/
inductive CompAdvRole : Type where
  /-- Outer adversary `A` facing the environment. -/
  | outer
  /-- Inner simulator `S_D` facing the ideal protocol network. -/
  | inner
  deriving DecidableEq, Repr

/-- Explicit equivalence between `CompAdvRole` and `Fin 2`. -/
@[expose] def compAdvRoleEquivFin2 : CompAdvRole ≃ Fin 2 where
  toFun | .outer => 0 | .inner => 1
  invFun | ⟨0, _⟩ => .outer | ⟨1, _⟩ => .inner
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : FinEnum CompAdvRole where
  card := 2
  equiv := compAdvRoleEquivFin2
  decEq := inferInstance

/-- Node signature of `compAdvSub S_D A`. -/
abbrev compAdvNodeSig (AIn AOut NIn₁ NOut₁ NIn₂ NOut₂ : Type) : CompAdvRole → PortSig
  | .outer => pushAdvSig AIn AOut NIn₁ NOut₁
  | .inner => pushAdvSig NIn₁ NOut₁ NIn₂ NOut₂

variable {PIn POut AIn AOut NIn NOut NIn₁ NOut₁ NIn₂ NOut₂ : Type}

/-- Two-node subsystem placing adversary `A` (`.outer`) in series with simulator `S_D`
(`.inner`). -/
@[expose] def compAdvSub (S_D : PushComponent (pushAdvSig NIn₁ NOut₁ NIn₂ NOut₂))
    (A : PushComponent (pushAdvSig AIn AOut NIn₁ NOut₁)) :
    SubSystem (pushAdvSig AIn AOut NIn₂ NOut₂)
      (compAdvNodeSig AIn AOut NIn₁ NOut₁ NIn₂ NOut₂) where
  comp | .outer => A | .inner => S_D
  entry
    | .advQuery => .toNode .outer .advQuery
    | .netReply => .toNode .inner .netReply
  wiring :=
    { fromSub := fun
        | .outer, .advReply => .toEnv .advReply
        | .outer, .netQuery => .toNode .inner .advQuery
        | .inner, .advReply => .toNode .outer .netReply
        | .inner, .netQuery => .toEnv .netQuery }

/-- Black-box composed push simulator running adversary `A` on top of dummy-adversary simulator
`S_D`, collapsing each internal `(A, S_D)` burst with budget `2 * tA κ + 3`. -/
@[expose] def compPushSim (S_D : PushAdversary NIn₁ NOut₁ NIn₂ NOut₂)
    (A : PushAdversary AIn AOut NIn₁ NOut₁) (tA : ℕ → ℕ) :
    PushAdversary AIn AOut NIn₂ NOut₂ :=
  fun κ => (compAdvSub (S_D κ) (A κ)).collapse (2 * tA κ + 3)

/-- Simulator overhead polynomial `(2 * X + 3) * (X + pD)` for `compPushSim`. -/
@[expose] noncomputable def pushCompSimPoly (pD : Polynomial ℕ) : Polynomial ℕ :=
  (2 * Polynomial.X + 3) * (Polynomial.X + pD)

/-- Absorbed-environment budget polynomial `(2 * pZ + 2) * (pZ + pA)` for `absorbPushAdv`. -/
@[expose] noncomputable def pushAbsorbAdvPoly (pZ pA : Polynomial ℕ) : Polynomial ℕ :=
  (2 * pZ + 2) * (pZ + pA)

/-- Ambient context placing `Z` and `A` around a `pairSub` hole of interface
`(pushEnvSig PIn POut NIn NOut).dual`. -/
@[expose] def advAbsorbCtx (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) :
    AmbientContext (pushEnvSig PIn POut AIn AOut)
      (fun _ : Unit => pushAdvSig AIn AOut NIn NOut)
      (pushEnvSig PIn POut NIn NOut).dual where
  env := Z
  outComp _ := A
  fromEnv
    | .partyQuery => .toSub .partyQuery
    | .advQuery => .toOuter () .advQuery
  fromOuter _
    | .advReply => .toEnv .advReply
    | .netQuery => .toSub .advQuery
  fromSub
    | .partyReply => .toEnv .partyReply
    | .advReply => .toNode () .netReply

/-- Absorb adversary `A` into environment `Z` with outer burst budget `2 * m κ + 2`. -/
@[expose] def absorbPushAdv (A : PushAdversary AIn AOut NIn NOut)
    (Z : PushEnvironment PIn POut AIn AOut) (m : ℕ → ℕ) :
    PushEnvironment PIn POut NIn NOut :=
  fun κ => (advAbsorbCtx (A κ) (Z κ)).absorbEnv (2 * m κ + 2)

end CompSimDefs

/-! ### Section 4: Hybrid protocols, subroutine plugging, and pull-protocol embedding -/

section HybridDefs

/-- Local input ports of a push-semantics hybrid protocol. -/
inductive PushHybridIn : Type where
  /-- Outer party input from the environment. -/
  | partyQuery
  /-- Outer network input from the adversary. -/
  | netQuery
  /-- Subroutine party output arriving from the subroutine. -/
  | subReply
  deriving DecidableEq, Repr

/-- Local output ports of a push-semantics hybrid protocol. -/
inductive PushHybridOut : Type where
  /-- Outer party output to the environment. -/
  | partyReply
  /-- Outer network output to the adversary. -/
  | netReply
  /-- Subroutine party input sent to the subroutine. -/
  | subQuery
  deriving DecidableEq, Repr

/-- Port signature of a push-semantics hybrid protocol with outer party interface `(PIn, POut)`,
own network interface `(NIn, NOut)`, and subroutine party interface `(SubIn, SubOut)`. -/
abbrev pushHybridSig (PIn POut NIn NOut SubIn SubOut : Type) : PortSig where
  InPort := PushHybridIn
  inMsg | .partyQuery => PIn | .netQuery => NIn | .subReply => SubOut
  OutPort := PushHybridOut
  outMsg | .partyReply => POut | .netReply => NOut | .subQuery => SubIn

/-- Cascade port classification for a hybrid protocol: `.subReply` is a reply input and `.subQuery`
is a downward sub-call output. -/
@[expose] def pushHybridCascadeSpec (PIn POut NIn NOut SubIn SubOut : Type) :
    CascadeSpec (pushHybridSig PIn POut NIn NOut SubIn SubOut) where
  isReplyIn | .subReply => true | .partyQuery | .netQuery => false
  isCallOut | .subQuery => true | .partyReply | .netReply => false

/-- A security-parameter-indexed push-semantics hybrid protocol calling one subroutine on its
party interface `(SubIn, SubOut)`. -/
abbrev PushHybridProtocol (PIn POut NIn NOut SubIn SubOut : Type) : Type 1 :=
  ℕ → PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut)

/-- Local input ports of the stateless sum-network demux/mux router. -/
inductive PushNetRouterIn : Type where
  /-- Multiplexed network query from the adversary/environment side. -/
  | fromAdv
  /-- Outer-protocol network reply. -/
  | fromOuter
  /-- Subroutine-side network reply. -/
  | fromSub
  deriving DecidableEq, Repr

/-- Local output ports of the stateless sum-network demux/mux router. -/
inductive PushNetRouterOut : Type where
  /-- Multiplexed network reply to the adversary/environment side. -/
  | toAdv
  /-- Demultiplexed outer-protocol network query. -/
  | toOuter
  /-- Demultiplexed subroutine-side network query. -/
  | toSub
  deriving DecidableEq, Repr

/-- Port signature of the stateless sum-network router splitting `NIn ⊕ SNIn` and merging
`NOut ⊕ SNOut`. -/
abbrev pushNetRouterSig (NIn NOut SNIn SNOut : Type) : PortSig where
  InPort := PushNetRouterIn
  inMsg | .fromAdv => NIn ⊕ SNIn | .fromOuter => NOut | .fromSub => SNOut
  OutPort := PushNetRouterOut
  outMsg | .toAdv => NOut ⊕ SNOut | .toOuter => NIn | .toSub => SNIn

/-- Stateless sum-network router keeping `ρ` isolated from the subroutine's network messages and
keeping subroutine network traffic live even if `ρ` halts. -/
@[expose] def pushNetRouterComp (NIn NOut SNIn SNOut : Type) :
    PushComponent (pushNetRouterSig NIn NOut SNIn SNOut) :=
  PushComponent.stateless fun
    | ⟨.fromAdv, .inl nq⟩ => .emit .toOuter nq
    | ⟨.fromAdv, .inr snq⟩ => .emit .toSub snq
    | ⟨.fromOuter, nr⟩ => .emit .toAdv (.inl nr)
    | ⟨.fromSub, snr⟩ => .emit .toAdv (.inr snr)

/-- Local node index of the hybrid wrapper layer (`hybridSubCtx` and `hybridAbsorbCtx`). -/
inductive PushHybridNode : Type where
  /-- Stateless sum-network router. -/
  | router
  /-- The hybrid protocol component `ρ`. -/
  | hybrid
  deriving DecidableEq, Repr

/-- Explicit equivalence between `PushHybridNode` and `Fin 2`. -/
@[expose] def pushHybridNodeEquivFin2 : PushHybridNode ≃ Fin 2 where
  toFun | .router => 0 | .hybrid => 1
  invFun | ⟨0, _⟩ => .router | ⟨1, _⟩ => .hybrid
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : FinEnum PushHybridNode where
  card := 2
  equiv := pushHybridNodeEquivFin2
  decEq := inferInstance

/-- Node signature of the hybrid wrapper layer. -/
abbrev pushHybridNodeSig (PIn POut NIn NOut SubIn SubOut SNIn SNOut : Type) :
    PushHybridNode → PortSig
  | .router => pushNetRouterSig NIn NOut SNIn SNOut
  | .hybrid => pushHybridSig PIn POut NIn NOut SubIn SubOut

variable {PIn POut AIn AOut NIn NOut SubIn SubOut SNIn SNOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}

/-- Polynomial sampling-call and subroutine-cascade budget for a `PushHybridProtocol`. -/
@[expose] def PushHybridProtocol.PolyBounded
    (ρ : PushHybridProtocol PIn POut NIn NOut SubIn SubOut) (p : Polynomial ℕ) : Prop :=
  ∀ κ, (ρ κ).IsBounded (p.eval κ) ∧
    (ρ κ).CascadeBounded (pushHybridCascadeSpec PIn POut NIn NOut SubIn SubOut) (p.eval κ)

/-- Middle `SubContext` wrapping a hybrid protocol component `ρ` and `pushNetRouterComp` around a
subroutine protocol hole `pushProtoSig SubIn SubOut SNIn SNOut`. -/
@[expose] def hybridSubCtx (ρ : PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut))
    (SNIn SNOut : Type) :
    SubContext (pushProtoSig PIn POut (NIn ⊕ SNIn) (NOut ⊕ SNOut))
      (pushHybridNodeSig PIn POut NIn NOut SubIn SubOut SNIn SNOut)
      (pushProtoSig SubIn SubOut SNIn SNOut) where
  comp | .router => pushNetRouterComp NIn NOut SNIn SNOut | .hybrid => ρ
  entry
    | .partyQuery => .toOuter .hybrid .partyQuery
    | .netQuery => .toOuter .router .fromAdv
  fromNode
    | .router, .toAdv => .toEnv .netReply
    | .router, .toOuter => .toOuter .hybrid .netQuery
    | .router, .toSub => .toSub .netQuery
    | .hybrid, .partyReply => .toEnv .partyReply
    | .hybrid, .netReply => .toOuter .router .fromOuter
    | .hybrid, .subQuery => .toSub .partyQuery
  fromSub
    | .partyReply => .toNode .hybrid .subReply
    | .netReply => .toNode .router .fromSub

/-- Uncollapsed composed protocol `SubSystem` obtained by plugging `singletonSub σ` into
`hybridSubCtx ρ`. -/
@[expose] def composeProtoSub (ρ : PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut))
    (σ : PushComponent (pushProtoSig SubIn SubOut SNIn SNOut)) :
    SubSystem (pushProtoSig PIn POut (NIn ⊕ SNIn) (NOut ⊕ SNOut))
      (Sum.elim (pushHybridNodeSig PIn POut NIn NOut SubIn SubOut SNIn SNOut)
        (fun _ : Unit => pushProtoSig SubIn SubOut SNIn SNOut)) :=
  (hybridSubCtx ρ SNIn SNOut).plugSub (singletonSub σ)

/-- Uncollapsed `plugSystem` executing hybrid protocol `ρ` with plugged subroutine `σ`, adversary
`A`, and environment `Z` as separate live nodes. -/
@[expose] def hybridPlugSystem (ρ : PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut))
    (σ : PushComponent (pushProtoSig SubIn SubOut SNIn SNOut))
    (A : PushComponent (pushAdvSig AIn AOut (NIn ⊕ SNIn) (NOut ⊕ SNOut)))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) :
    TypedSystem (pushEnvSig PIn POut AIn AOut)
      (Sum.elim (fun _ : Unit => pushAdvSig AIn AOut (NIn ⊕ SNIn) (NOut ⊕ SNOut))
        (Sum.elim (pushHybridNodeSig PIn POut NIn NOut SubIn SubOut SNIn SNOut)
          (fun _ : Unit => pushProtoSig SubIn SubOut SNIn SNOut))) :=
  plugSystem (protoHoleCtx A Z) (composeProtoSub ρ σ)

/-- Subroutine replacement `ρ^σ` as a `PushProtocol`, collapsing each internal burst of
`composeProtoSub (ρ κ) (σ κ)` at budget `2 * tρ κ + 5` (exact with zero truncation whenever `ρ κ`
is `tρ κ`-cascade-bounded). -/
@[expose] def composePush (ρ : PushHybridProtocol PIn POut NIn NOut SubIn SubOut) (tρ : ℕ → ℕ)
    (σ : PushProtocol SubIn SubOut SNIn SNOut) :
    PushProtocol PIn POut (NIn ⊕ SNIn) (NOut ⊕ SNOut) :=
  fun κ => (composeProtoSub (ρ κ) (σ κ)).collapse (2 * tρ κ + 5)

/-- Private state of `hybridPushSimComp`: the wrapped subroutine simulator's state together with a
flag recording whether the subroutine simulator has halted, so outer-network forwarding stays live
even after the subroutine simulator halts. -/
structure HybridSimState (S : Type) : Type where
  /-- Private state of the wrapped subroutine simulator. -/
  sim : S
  /-- Whether the wrapped subroutine simulator has halted. -/
  halted : Bool

/-- Lift a subroutine simulator outcome into `hybridPushSimComp`'s sum-network outcome, converting
`.halt` into `.yield` with `halted := true`. -/
@[expose] def liftHybridSimOutcome {St : Type} :
    PushOutcome (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂) × St →
      PushOutcome (pushAdvSig (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁) (NIn ⊕ SNIn₂) (NOut ⊕ SNOut₂)) ×
        HybridSimState St
  | (.emit .advReply r, s') => (.emit .advReply (.inr r), ⟨s', false⟩)
  | (.emit .netQuery q, s') => (.emit .netQuery (.inr q), ⟨s', false⟩)
  | (.yield, s') => (.yield, ⟨s', false⟩)
  | (.halt, s') => (.yield, ⟨s', true⟩)

/-- Lift a subroutine simulator `S` to the composed network interface `NIn ⊕ SNIn` / `NOut ⊕ SNOut`
by forwarding outer-protocol (`.inl`) traffic verbatim and delegating subroutine (`.inr`) traffic
to `S` while `S` has not halted. -/
@[expose] def hybridPushSimComp (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂)) :
    PushComponent (pushAdvSig (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁) (NIn ⊕ SNIn₂) (NOut ⊕ SNOut₂)) where
  State := HybridSimState S.State
  init := (fun s => ⟨s, false⟩) <$> S.init
  handle inp st := match inp with
    | ⟨.advQuery, .inl nq⟩ => pure (.emit .netQuery (.inl nq), st)
    | ⟨.netReply, .inl nr⟩ => pure (.emit .advReply (.inl nr), st)
    | ⟨.advQuery, .inr snq⟩ =>
      if st.halted then pure (.yield, st)
      else liftHybridSimOutcome <$> S.handle ⟨.advQuery, snq⟩ st.sim
    | ⟨.netReply, .inr snr⟩ =>
      if st.halted then pure (.yield, st)
      else liftHybridSimOutcome <$> S.handle ⟨.netReply, snr⟩ st.sim

/-- Security-parameter-indexed `hybridPushSimComp`. -/
@[expose] def hybridPushSim (S : PushAdversary SNIn₁ SNOut₁ SNIn₂ SNOut₂) :
    PushAdversary (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁) (NIn ⊕ SNIn₂) (NOut ⊕ SNOut₂) :=
  fun κ => hybridPushSimComp (S κ)

/-- Ambient context placing `Z`, `pushNetRouterComp`, and `ρ` around a subroutine `pairSub` hole
of interface `(pushEnvSig SubIn SubOut SNIn SNOut).dual`. -/
@[expose] def hybridAbsorbCtx (ρ : PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut))
    (Z : EnvComponent (pushEnvSig PIn POut (NIn ⊕ SNIn) (NOut ⊕ SNOut))) :
    AmbientContext (pushEnvSig PIn POut (NIn ⊕ SNIn) (NOut ⊕ SNOut))
      (pushHybridNodeSig PIn POut NIn NOut SubIn SubOut SNIn SNOut)
      (pushEnvSig SubIn SubOut SNIn SNOut).dual where
  env := Z
  outComp | .router => pushNetRouterComp NIn NOut SNIn SNOut | .hybrid => ρ
  fromEnv
    | .partyQuery => .toOuter .hybrid .partyQuery
    | .advQuery => .toOuter .router .fromAdv
  fromOuter
    | .router, .toAdv => .toEnv .advReply
    | .router, .toOuter => .toOuter .hybrid .netQuery
    | .router, .toSub => .toSub .advQuery
    | .hybrid, .partyReply => .toEnv .partyReply
    | .hybrid, .netReply => .toOuter .router .fromOuter
    | .hybrid, .subQuery => .toSub .partyQuery
  fromSub
    | .partyReply => .toNode .hybrid .subReply
    | .advReply => .toNode .router .fromSub

/-- Absorb hybrid protocol `ρ` (and its stateless network router) into environment `Z` with outer
burst budget `4 * m κ + 3`. -/
@[expose] def absorbPushHybrid (ρ : PushHybridProtocol PIn POut NIn NOut SubIn SubOut)
    (Z : PushEnvironment PIn POut (NIn ⊕ SNIn) (NOut ⊕ SNOut)) (m : ℕ → ℕ) :
    PushEnvironment SubIn SubOut SNIn SNOut :=
  fun κ => (hybridAbsorbCtx (ρ κ) (Z κ)).absorbEnv (4 * m κ + 3)

/-- Absorbed-environment budget polynomial `(4 * pZ + 3) * (pZ + pρ)` for `absorbPushHybrid`. -/
@[expose] noncomputable def pushAbsorbHybridPoly (pZ pρ : Polynomial ℕ) : Polynomial ℕ :=
  (4 * pZ + 3) * (pZ + pρ)


/-- Embed a pull-model `UC.Protocol` at a fixed static corruption set `C` as a `PushProtocol` via
`ucProtoComp` (so `pushExec (ucPushProtocol π C)` on embedded `ucAdvComp` and `ucEnvComp` is
definitionally `exec (ucTypedPushSystem π A C Z κ)`). -/
@[expose] def ucPushProtocol {n : ℕ} {In Out NetQ NetR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (C : Finset (Fin n)) :
    PushProtocol (Fin n × In) (Option Out) (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) :=
  fun κ => ucProtoComp π κ C

/-- Total pull-environment call-budget polynomial `pZ * (pZ + 3)` when converting a `pZ`-bounded
native `PushEnvironment` into a pull-model `UC.Environment` (`1` init plus `pZ + 1` activations of
`pZ` sampling calls each, plus `pZ` external queries). -/
@[expose] noncomputable def pushPullEnvPoly (pZ : Polynomial ℕ) : Polynomial ℕ :=
  pZ * (pZ + 3)

end HybridDefs

end Cslib.Crypto.Protocols.UC.TypedPush
