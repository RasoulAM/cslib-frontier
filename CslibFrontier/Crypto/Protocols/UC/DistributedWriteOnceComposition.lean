/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DistributedWriteOnceComposition.Defs
public import CslibFrontier.Crypto.Protocols.UC.DistributedWriteOnceComposition.Isolation
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.Internal
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Adaptive UC composition for per-party write-once distributed hybrid protocols

Proves exact `ProbComp Bool` projection and `.erasing` equivalence laws commuting with
`composeAdaptive`, emulation-transfer bridges, and concrete (`AdaptiveEnvWithin`, both unconditional
and under `CorruptSync`), polynomial (`AdaptiveEmulatesDummyWithin`, `AdaptiveEmulatesWithin`), and
asymptotic (`AdaptiveEmulates`) single-session adaptive composition theorems for
`DistributedHybridProtocol.toWriteOnceAdaptiveHybrid` and `DistributedProtocol.toWriteOnceAdaptive`
in both `.erasing` and `.nonErasing` modes (re-exporting definitions, call budgets, and
monotonicity/isolation invariants from `DistributedWriteOnceComposition.Defs` and
`DistributedWriteOnceComposition.Isolation`).

All results are original library infrastructure motivated by [Canetti2020], Section 2.3 (Theorem 3)
and Section 7.1.1 (p. 28:71), as background context only.

## Scope

Statistical, call-bounded, fixed-`n`-party, single-subroutine, pull-only adaptive port model —
**not** the PPT interactive Turing machine model of [Canetti2020] Theorem 3, Theorem 22, or §7.1.1:

* Budgets count external oracle queries and private `ProbComp.unifFin` draws
  (`OracleComp.IsQueryBounded`, `Machine.IsBounded`, `AdaptiveEnvWithin`); local computation is
  unbounded and no strict-PPT runtime certificate is proved.
* `ρ.toWriteOnceAdaptiveHybrid mem` discharges `ViewStableOnCorrupt` unconditionally for both
  `mem = .erasing` and `mem = .nonErasing` (even when `ρ.onCorrupt` mutates `PartyState`).
  Arbitrary subroutines `π, φ` keep `ViewStableOnCorrupt`, discharged automatically by
  `DistributedProtocol.toWriteOnceAdaptive_viewStableOnCorrupt` for write-once distributed
  subroutines and by `.of_erasing` for `.erasing` functionalities.
* Under `CorruptSync`, concrete composition uses the init/step-separated
  `DistributedHybridProtocol.distAbsorbBound`, paying the `n`-party initialization cost once rather
  than once per environment query.
* Inline `private example` witnesses at the end of the file check: (1) positive non-vacuity of
  `IsBoundedAt`, `PolyBounded`, and `.adaptive` composition with random coins, subroutine queries,
  state-mutating `onCorrupt`, and strict improvement of `distAbsorbBound`; and (2) a sharp two-party
  separation (`PartyState = Unit`, unexposed one-bit `NetState` channel with `onNet = pure ()`,
  composed with a write-once `DistributedProtocol` subroutine, mirroring `otpReal`/`otpIdeal` in
  `AdaptiveStorageConcrete`) with `0`-error `.erasing` emulation vs. `≥ 1 / 2` advantage in `3`
  queries (refuting both `AdaptiveEmulatesWithin` below `1 / 2` and `AdaptiveEmulates`) under
  `.nonErasing` outer coin exposure. The two-party isolation and outer-vs-subroutine coin-separation
  witness lives inline in `DistributedWriteOnceComposition.Isolation`.

## Main results

* `Cslib.Crypto.Protocols.UC.adaptiveExec_compose_toWriteOnce_outer_project`,
  `Cslib.Crypto.Protocols.UC.adaptiveExec_compose_toWriteOnce_outer_erasing`,
  `Cslib.Crypto.Protocols.UC.adaptiveExec_compose_toWriteOnce_outer_erasing_eq`,
  `Cslib.Crypto.Protocols.UC.adaptiveExec_compose_toWriteOnce_sub_project`,
  `Cslib.Crypto.Protocols.UC.adaptiveExec_compose_toWriteOnce_sub_erasing`,
  `Cslib.Crypto.Protocols.UC.adaptiveExec_compose_toWriteOnce_sub_erasing_eq`,
  `Cslib.Crypto.Protocols.UC.adaptiveExec_compose_toWriteOnce_joint_project`,
  `Cslib.Crypto.Protocols.UC.adaptiveExec_compose_toWriteOnce_joint_erasing_eq`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.of_compose_toWriteOnceAdaptiveHybrid`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulates.of_compose_toWriteOnceAdaptiveHybrid`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.compose_toWriteOnceAdaptiveHybrid_erasing_iff`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulates.compose_toWriteOnceAdaptiveHybrid_erasing_iff`:
  exact projection laws commuting with `composeAdaptive`, `.erasing` equivalences, and emulation
  transfer.
* `Cslib.Crypto.Protocols.UC.compose_toWriteOnce_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.compose_toWriteOnce_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.compose_toWriteOnce_dummy_indistinguishableWithin_of_corruptSync`,
  `Cslib.Crypto.Protocols.UC.compose_toWriteOnce_indistinguishableWithin_of_corruptSync`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyWithin.compose_toWriteOnceAdaptiveHybrid`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.compose_toWriteOnceAdaptiveHybrid`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulates.compose_toWriteOnceAdaptiveHybrid`: concrete
  `AdaptiveEnvWithin` (unconditional and `CorruptSync`), polynomial, and asymptotic adaptive
  composition theorems for both `.erasing` and `.nonErasing` modes.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020
  (ePrint 2000/067 of Feb 11, 2020): Section 2.3 (Theorem 3) and Section 7.1.1 (p. 28:71),
  background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open Machine (closeEval closeEval_bind)
open AdaptiveCompositionInternal (composeInit composeRouterInit adaptiveRouter_composeAdaptive_init
  adaptiveExecMachine_composeAdaptive_link)
open scoped ENNReal NNReal

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut : Type}
  {NQ NR Viewσ NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ Viewρ AdvQ AdvR : Type}

/-! ### 1. Projection laws commuting with `composeAdaptive` and exact `.erasing` equivalence -/

private theorem mapAdaptiveNetR_bimap_comp {O R A₁ A₂ A₃ B₁ B₂ B₃ : Type}
    (f₂ : A₂ → A₃) (g₂ : B₂ → B₃) (f₁ : A₁ → A₂) (g₁ : B₁ → B₂) :
    (mapAdaptiveNetR (Out := O) (NetR := R) (AdaptiveHybridView.bimap f₂ g₂)) ∘
        mapAdaptiveNetR (AdaptiveHybridView.bimap f₁ g₁) =
      mapAdaptiveNetR (AdaptiveHybridView.bimap (f₂ ∘ f₁) (g₂ ∘ g₁)) := by
  have hcr : ∀ {X Y Z : Type} (u : Y → Z) (v : X → Y) (c : CorruptionReport X),
      mapCorruptionReport u (mapCorruptionReport v c) = mapCorruptionReport (u ∘ v) c := by
    rintro _ _ _ u v ⟨_, _ | _⟩ <;> simp [mapCorruptionReport, List.map_map]
  funext r
  match r with
  | .corrupt (some c) =>
    dsimp only [Function.comp_apply, mapAdaptiveNetR, Option.map_some]
    rw [hcr]
    exact congrArg (fun u => AdaptiveNetR.corrupt (some (mapCorruptionReport u c)))
      (funext fun ⟨o, s⟩ => congrArg₂ AdaptiveHybridView.mk (hcr f₂ f₁ o) (hcr g₂ g₁ s))
  | .party _ | .corrupt none | .net _ => rfl

private theorem map_init_initLogged {PartyState NetState : Type}
    (initP : Fin n → ProbComp PartyState) (initN : ProbComp NetState) :
    DistributedState.map InitLoggedState.state id <$> (do
        let parties ← OracleComp.pi (fun i => do
          let (ps, coins) ← recordInitCoins (initP i)
          return InitLoggedState.mk ps { initState := ps, initCoins := coins })
        let net ← initN
        return DistributedState.mk parties net) =
      (do
        let parties ← OracleComp.pi initP
        let net ← initN
        return DistributedState.mk parties net) := by
  have hpi : ∀ {m : ℕ} {α β : Type} (g : α → β) (ps : Fin m → ProbComp α),
      (fun (v : Fin m → α) i => g (v i)) <$> OracleComp.pi ps =
        OracleComp.pi (fun i => g <$> ps i) := by
    intro m α β g ps
    induction m with
    | zero =>
      simp only [OracleComp.pi_zero, map_pure]
      exact congrArg pure (funext fun i => i.elim0)
    | succ m ih =>
      rw [OracleComp.pi_succ, OracleComp.pi_succ, map_bind, bind_map_left]
      refine bind_congr fun a => ?_
      rw [Functor.map_map, ← ih (fun i => ps i.succ), Functor.map_map]
      exact congrArg (· <$> _) (funext fun v => funext (Fin.cases rfl fun _ => rfl))
  have hp : (fun (v : Fin n → InitLoggedState PartyState) i => (v i).state) <$>
      OracleComp.pi (fun i => do
        let (ps, coins) ← recordInitCoins (initP i)
        return InitLoggedState.mk ps { initState := ps, initCoins := coins }) =
      OracleComp.pi initP := by
    refine (hpi InitLoggedState.state _).trans (congrArg OracleComp.pi (funext fun i => ?_))
    rw [map_bind]
    simp only [map_pure]
    exact (map_eq_pure_bind Prod.fst _).symm.trans (fst_map_recordInitCoins (initP i))
  rw [map_bind, ← hp, bind_map_left]
  refine bind_congr fun _ => ?_
  rw [map_bind]
  exact bind_congr fun _ => rfl

private theorem map_corruptionReport_of_hom {S₁ S₂ V₁ V₂ : Type}
    (mem : PartyMemory) (f : V₁ → V₂) (p : S₁ → S₂) (v₁ : Fin n → S₁ → V₁) (v₂ : Fin n → S₂ → V₂)
    (hv : ∀ j s, f (v₁ j s) = v₂ j (p s))
    (r₁ : AdaptiveRouterState S₁ V₁ n) (r₂ : AdaptiveRouterState S₂ V₂ n)
    (hp : p r₁.inner = r₂.inner) (ht : ∀ j, (r₁.trace j).map f = r₂.trace j) (i : Fin n) :
    mapCorruptionReport f
        { current := v₁ i r₁.inner
          history := if mem = .nonErasing then some (r₁.trace i) else none } =
      { current := v₂ i r₂.inner
        history := if mem = .nonErasing then some (r₂.trace i) else none } := by
  dsimp only [mapCorruptionReport]
  rw [hv i r₁.inner, hp]
  split_ifs <;> simp [ht i]

private def mapRS {S₁ S₂ V₁ V₂ : Type} (p : S₁ → S₂) (h : V₁ → V₂)
    (r : AdaptiveRouterState S₁ V₁ n) : AdaptiveRouterState S₂ V₂ n :=
  ⟨p r.inner, r.corrupted, fun j => (r.trace j).map h⟩

private theorem mapRS_snap {S₁ S₂ V₁ V₂ : Type} (p : S₁ → S₂) (h : V₁ → V₂)
    (v₁ : Fin n → S₁ → V₁) (v₂ : Fin n → S₂ → V₂) (hv : ∀ j s, h (v₁ j s) = v₂ j (p s))
    (s : S₁) (C : Finset (Fin n)) (tr : Fin n → List V₁) :
    mapRS p h ⟨s, C, fun j => tr j ++ [v₁ j s]⟩ =
      ⟨p s, C, fun j => (tr j).map h ++ [v₂ j (p s)]⟩ := by
  simp [mapRS, hv]

private theorem mapRS_corrupt {S₁ S₂ V₁ V₂ : Type} (p : S₁ → S₂) (h : V₁ → V₂)
    (c₁ : Fin n → S₁ → S₁) (c₂ : Fin n → S₂ → S₂) (hc : ∀ i s, p (c₁ i s) = c₂ i (p s))
    (i : Fin n) {r₁ : AdaptiveRouterState S₁ V₁ n} {r₂ : AdaptiveRouterState S₂ V₂ n}
    (hr : mapRS p h r₁ = r₂) :
    mapRS p h (if i ∈ r₁.corrupted then r₁ else ⟨c₁ i r₁.inner, insert i r₁.corrupted, r₁.trace⟩) =
      (if i ∈ r₂.corrupted then r₂ else ⟨c₂ i r₂.inner, insert i r₂.corrupted, r₂.trace⟩) := by
  subst hr
  by_cases hi : i ∈ r₁.corrupted <;> simp [mapRS, hi, hc]

private theorem mapRS_init {S₁ S₂ V₁ V₂ : Type} (p : S₁ → S₂) (h : V₁ → V₂)
    (v₁ : Fin n → S₁ → V₁) (v₂ : Fin n → S₂ → V₂) (hv : ∀ j s, h (v₁ j s) = v₂ j (p s))
    (c₁ : Fin n → S₁ → S₁) (c₂ : Fin n → S₂ → S₂) (hc : ∀ i s, p (c₁ i s) = c₂ i (p s))
    (C : Finset (Fin n)) (s : S₁) :
    mapRS p h ⟨(List.finRange n).foldl (fun a i => if i ∈ C then c₁ i a else a) s, C,
        fun j => [v₁ j s]⟩ =
      ⟨(List.finRange n).foldl (fun a i => if i ∈ C then c₂ i a else a) (p s), C,
        fun j => [v₂ j (p s)]⟩ := by
  have hf : p ((List.finRange n).foldl (fun a i => if i ∈ C then c₁ i a else a) s) =
      (List.finRange n).foldl (fun a i => if i ∈ C then c₂ i a else a) (p s) :=
    (List.foldl_hom p fun _ i => by by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, hc]).symm
  simp [mapRS, hf, hv]

private theorem subPartyMachine_runFrom_mapRS {Vσ₁ Vσ₂ α β γ : Type}
    (σ₁ : AdaptiveProtocol n SubIn SubOut NQ NR Vσ₁)
    (σ₂ : AdaptiveProtocol n SubIn SubOut NQ NR Vσ₂) (g : Vσ₁ → Vσ₂) (κ : ℕ)
    (pσ : (σ₁.machine κ).State → (σ₂.machine κ).State)
    (hhσ : ∀ q s,
      Prod.map id pσ <$> ((σ₁.machine κ).handle q).run s = ((σ₂.machine κ).handle q).run (pσ s))
    (hvσ : ∀ j s, g (σ₁.view κ j s) = σ₂.view κ j (pσ s)) (u : α → β)
    {p₁ : ProbOracleComp (partySpec n SubIn SubOut) α}
    {p₂ : ProbOracleComp (partySpec n SubIn SubOut) β} (hp : u <$> p₁ = p₂)
    (s : AdaptiveRouterState (σ₁.machine κ).State Vσ₁ n)
    {k₁ : α × AdaptiveRouterState (σ₁.machine κ).State Vσ₁ n → ProbOracleComp OracleSpec.empty γ}
    {k₂ : β × AdaptiveRouterState (σ₂.machine κ).State Vσ₂ n → ProbOracleComp OracleSpec.empty γ}
    (hk : ∀ a t, k₁ (a, t) = k₂ (u a, mapRS pσ g t)) :
    (subPartyMachine σ₁ κ).runFrom p₁ s >>= k₁ =
      (subPartyMachine σ₂ κ).runFrom p₂ (mapRS pσ g s) >>= k₂ := by
  have hm := Machine.runFrom_map_state (subPartyMachine σ₂ κ) (subPartyMachine σ₁ κ) (mapRS pσ g)
    (fun ⟨j, x⟩ t => by
      dsimp only [subPartyMachine, StateT.run, mapRS]
      by_cases hj : j ∈ t.corrupted <;> simp only [hj, ↓reduceIte, map_pure]
      · rfl
      · rw [show (σ₂.machine κ).handle (.inl (j, x)) (pσ t.inner) = _ from
          (hhσ (.inl (j, x)) t.inner).symm, bind_map_left, map_bind]
        exact bind_congr fun ⟨out, u'⟩ => congrArg (fun w => pure (out, w))
          (mapRS_snap pσ g (σ₁.view κ) (σ₂.view κ) hvσ u' t.corrupted t.trace).symm) (u <$> p₁) s
  have h2 : (subPartyMachine σ₂ κ).runFrom p₂ (mapRS pσ g s) =
      Prod.map u (mapRS pσ g) <$> (subPartyMachine σ₁ κ).runFrom p₁ s :=
    (congrArg (fun p => (subPartyMachine σ₂ κ).runFrom p _) hp.symm).trans
      (hm.trans ((congrArg (Prod.map id (mapRS pσ g) <$> ·)
        (Machine.runFrom_map (subPartyMachine σ₁ κ) u p₁ s)).trans
        ((Functor.map_map _ _ _).trans (congrArg (· <$> _) (funext fun ⟨_, _⟩ => rfl)))))
  exact (bind_congr fun ⟨a, t⟩ => hk a t).trans
    ((bind_map_left (Prod.map u (mapRS pσ g)) _ k₂).symm.trans (congrArg (· >>= k₂) h2.symm))

private theorem adaptiveExec_compose_bimap {Vρ₁ Vρ₂ Vσ₁ Vσ₂ : Type} (mode : CorruptionMode)
    (ρ₁ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Vρ₁)
    (ρ₂ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Vρ₂)
    (σ₁ : AdaptiveProtocol n SubIn SubOut NQ NR Vσ₁)
    (σ₂ : AdaptiveProtocol n SubIn SubOut NQ NR Vσ₂)
    (f : Vρ₁ → Vρ₂) (g : Vσ₁ → Vσ₂) (κ : ℕ)
    (pρ : (ρ₁.machine κ).State → (ρ₂.machine κ).State)
    (pσ : (σ₁.machine κ).State → (σ₂.machine κ).State)
    (hpρ : pρ <$> (ρ₁.machine κ).init = (ρ₂.machine κ).init)
    (hpσ : pσ <$> (σ₁.machine κ).init = (σ₂.machine κ).init)
    (hhρ : ∀ q s,
      Prod.map id pρ <$> ((ρ₁.machine κ).handle q).run s = ((ρ₂.machine κ).handle q).run (pρ s))
    (hhσ : ∀ q s,
      Prod.map id pσ <$> ((σ₁.machine κ).handle q).run s = ((σ₂.machine κ).handle q).run (pσ s))
    (hvρ : ∀ j s, f (ρ₁.view κ j s) = ρ₂.view κ j (pρ s))
    (hvσ : ∀ j s, g (σ₁.view κ j s) = σ₂.view κ j (pσ s))
    (hmρ : ρ₁.memory = ρ₂.memory) (hmσ : σ₁.memory = σ₂.memory)
    (hcρ : ∀ i s, pρ (ρ₁.onCorrupt κ i s) = ρ₂.onCorrupt κ i (pρ s))
    (hcσ : ∀ i s, pσ (σ₁.onCorrupt κ i s) = σ₂.onCorrupt κ i (pσ s))
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView Vρ₂ Vσ₂) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (z : List Bool) :
    adaptiveExec mode (composeAdaptive ρ₁ σ₁)
        (mapNetRAdversary (mapAdaptiveNetR (AdaptiveHybridView.bimap f g)) A) Z κ z =
      adaptiveExec mode (composeAdaptive ρ₂ σ₂) A Z κ z := by
  let R (rs₁ : AdaptiveRouterState ((composeAdaptive ρ₁ σ₁).machine κ).State
        (AdaptiveHybridView Vρ₁ Vσ₁) n)
      (rs₂ : AdaptiveRouterState ((composeAdaptive ρ₂ σ₂).machine κ).State
        (AdaptiveHybridView Vρ₂ Vσ₂) n) :=
    rs₁.corrupted = rs₂.corrupted ∧ mapRS pρ f rs₁.inner.outer = rs₂.inner.outer ∧
      mapRS pσ g rs₁.inner.sub = rs₂.inner.sub
  have hsim : RouterSim (composeAdaptive ρ₁ σ₁) (composeAdaptive ρ₂ σ₂) κ
      (mapAdaptiveNetR (AdaptiveHybridView.bimap f g)) R :=
    ⟨fun h => h.1, fun q rs₁ rs₂ k₁ k₂ ⟨hc, hO, hS⟩ hcont => by
      rcases q with ⟨i, x⟩ | (nq | (⟨j, subX⟩ | nq)) <;>
        dsimp only [composeAdaptive] <;> rw [← hO, ← hS]
      · simp only [bind_assoc, pure_bind]
        exact subPartyMachine_runFrom_mapRS σ₁ σ₂ g κ pσ hhσ hvσ (Prod.map id pρ)
          (hhρ (.inl (i, x)) _) _ fun ⟨out, s'⟩ _ => hcont out _ _
            ⟨hc, mapRS_snap pρ f (ρ₁.view κ) (ρ₂.view κ) hvρ s' _ _, rfl⟩
      · simp only [bind_assoc, pure_bind]
        exact subPartyMachine_runFrom_mapRS σ₁ σ₂ g κ pσ hhσ hvσ (Prod.map id pρ)
          (hhρ (.inr nq) _) _ fun ⟨r, s'⟩ _ => hcont (.inl r) _ _
            ⟨hc, mapRS_snap pρ f (ρ₁.view κ) (ρ₂.view κ) hvρ s' _ _, rfl⟩
      · dsimp only [mapRS]
        by_cases hj : j ∈ rs₁.inner.sub.corrupted <;>
          simp only [hj, ↓reduceIte, bind_assoc, pure_bind]
        · rw [show ((σ₂.machine κ).handle (.inl (j, subX))).run (pσ rs₁.inner.sub.inner) = _ from
            (hhσ (.inl (j, subX)) _).symm, bind_map_left]
          exact bind_congr fun ⟨out, u'⟩ => hcont (.inr (.inl out)) _ _
            ⟨hc, rfl, mapRS_snap pσ g (σ₁.view κ) (σ₂.view κ) hvσ u' _ _⟩
        · exact hcont (.inr (.inl none)) _ _ ⟨hc, hO, hS⟩
      · simp only [mapRS, ← hhσ (.inr nq), bind_map_left, bind_assoc, pure_bind]
        exact bind_congr fun ⟨r, u'⟩ => hcont (.inr (.inr r)) _ _
          ⟨hc, rfl, mapRS_snap pσ g (σ₁.view κ) (σ₂.view κ) hvσ u' _ _⟩,
     fun _ => rfl, fun _ => rfl⟩
  have hcor : CorruptSim (composeAdaptive ρ₁ σ₁) (composeAdaptive ρ₂ σ₂) κ
      (mapAdaptiveNetR (AdaptiveHybridView.bimap f g)) R :=
    ⟨rfl, fun i {rs₁ rs₂} ⟨_, hO, hS⟩ => by
      dsimp only [mapAdaptiveNetR, Option.map_some, mapCorruptionReport, AdaptiveHybridView.bimap,
        AdaptiveProtocol.corruptionReport, AdaptiveHybridProtocol.corruptionReport, composeAdaptive]
      simp only [reduceCtorEq, ↓reduceIte, Option.map_none, hmρ, hmσ, ← hO, ← hS]
      exact congrArg (fun p => AdaptiveNetR.corrupt (some { current := p, history := none }))
        (congrArg₂ AdaptiveHybridView.mk
          (map_corruptionReport_of_hom ρ₂.memory f pρ (ρ₁.view κ) (ρ₂.view κ) hvρ _ _ rfl
            (fun _ => rfl) i)
          (map_corruptionReport_of_hom σ₂.memory g pσ (σ₁.view κ) (σ₂.view κ) hvσ _ _ rfl
            (fun _ => rfl) i)),
     fun i {_ _} ⟨hc, hO, hS⟩ => ⟨congrArg (insert i) hc,
       mapRS_corrupt pρ f (ρ₁.onCorrupt κ) (ρ₂.onCorrupt κ) hcρ i hO,
       mapRS_corrupt pσ g (σ₁.onCorrupt κ) (σ₂.onCorrupt κ) hcσ i hS⟩⟩
  simp only [adaptiveExec, Machine.run, adaptiveExecMachine_composeAdaptive_link]
  refine congrArg Machine.closeProgram ?_
  rw [← hpσ, ← hpρ, ProbOracleComp.sample_map, ProbOracleComp.sample_map, bind_map_left]
  refine bind_congr fun sσ => ?_
  rw [bind_map_left]
  exact bind_congr fun sρ => bind_congr fun sA =>
    runFrom_adaptiveExecMachine_mapNetR mode hsim hcor A (Z κ z) sA
      ⟨rfl, mapRS_init pρ f (ρ₁.view κ) (ρ₂.view κ) hvρ (ρ₁.onCorrupt κ) (ρ₂.onCorrupt κ) hcρ _ sρ,
       mapRS_init pσ g (σ₁.view κ) (σ₂.view κ) hvσ (σ₁.onCorrupt κ) (σ₂.onCorrupt κ) hcσ _ sσ⟩

private theorem prod_map_id_fmap {ι : Type} {spec : ι → Type} {α β : Type}
    (p : ProbOracleComp spec (α × β)) : Prod.map id id <$> p = p := by
  rw [show Prod.map (id : α → α) (id : β → β) = id from funext fun ⟨_, _⟩ => rfl, id_map]

section Projection

open DistributedWriteOnceView (current erase ofErasing)
open AdaptiveHybridView (bimap)

variable (mode : CorruptionMode)

/-- Projecting the outer `DistributedWriteOnceView` down to `ρ.PartyState` commutes with
`composeAdaptive` as an exact `ProbComp Bool` equality for every subroutine `σ` and `mem`. -/
theorem adaptiveExec_compose_toWriteOnce_outer_project
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut) (mem : PartyMemory)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ)
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView ρ.PartyState Viewσ) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ)
        (mapNetRAdversary (mapAdaptiveNetR (bimap current id)) A) Z κ z =
      adaptiveExec mode (composeAdaptive (ρ.toAdaptiveHybrid .erasing) σ) A Z κ z := by
  let proj := fun (s : DistWriteOnceState n In Out ρ.PartyState ρ.NetState) =>
    DistributedState.map InitLoggedState.state id s.inner
  refine adaptiveExec_compose_bimap mode (ρ.toWriteOnceAdaptiveHybrid mem)
    (ρ.toAdaptiveHybrid .erasing) σ σ DistributedWriteOnceView.current id κ proj id ?_ (id_map _)
    (fun q s => ?_) (fun _ _ => prod_map_id_fmap _) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl
    (fun i s => DistributedState.ext
      (Function.comp_update InitLoggedState.state s.inner.parties i _) rfl) (fun _ _ => rfl) A Z z
  · exact (Functor.map_map (fun s₀ => WriteOnceState.mk s₀ (fun _ => [])) proj
      (ρ.withInitRecord.toMachine κ).init).trans (map_init_initLogged (ρ.initParty κ) (ρ.initNet κ))
  · rcases q with ⟨i, x⟩ | nq <;>
      dsimp only [DistributedHybridProtocol.toWriteOnceAdaptiveHybrid,
        AdaptiveHybridProtocol.withWriteOnce, DistributedHybridProtocol.toAdaptiveHybrid,
        DistributedHybridProtocol.toMachine, DistributedHybridProtocol.withInitRecord,
        proj, DistributedState.map, id_eq, StateT.run, recordOracleCoins]
    · simp only [liftOwnParty_bind, liftOwnParty_pure, bind_assoc, pure_bind,
        recordOracleCoinsFrom_bind, recordOracleCoinsFrom_pure, map_bind, map_pure, Prod.map, id_eq]
      refine Eq.trans (bind_congr fun ⟨⟨out, st, ns⟩, _⟩ =>
        congrArg (fun ps => pure (out, DistributedState.mk ps ns))
          (Function.comp_update InitLoggedState.state s.inner.parties i
            { state := st, initRecord := (s.inner.parties i).initRecord }))
        ((bind_map_left Prod.fst _ _).symm.trans (congrArg (· >>= _)
          (fst_map_recordOracleCoins _)))
    · simp only [bind_assoc, pure_bind, map_bind, map_pure, Prod.map, id_eq]

/-- Dropping outer `initRecord` and `tape` from
`composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .nonErasing) σ` yields the exact `ProbComp Bool`
execution of `composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .erasing) σ`. -/
theorem adaptiveExec_compose_toWriteOnce_outer_erasing
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ)
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView (DistributedWriteOnceView In Out ρ.PartyState) Viewσ) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .nonErasing) σ)
        (mapNetRAdversary (mapAdaptiveNetR (bimap erase id)) A) Z κ z =
      adaptiveExec mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .erasing) σ) A Z κ z :=
  adaptiveExec_compose_bimap mode (ρ.toWriteOnceAdaptiveHybrid .nonErasing)
    (ρ.toWriteOnceAdaptiveHybrid .erasing) σ σ DistributedWriteOnceView.erase id κ id id
    (id_map _) (id_map _) (fun _ _ => prod_map_id_fmap _) (fun _ _ => prod_map_id_fmap _)
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) A Z z

/-- Exact `.erasing` equivalence for outer hybrid composition with unlogged
`composeAdaptive (ρ.toAdaptiveHybrid .erasing) σ`. -/
theorem adaptiveExec_compose_toWriteOnce_outer_erasing_eq
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ)
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView (DistributedWriteOnceView In Out ρ.PartyState) Viewσ) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .erasing) σ) A Z κ z =
      adaptiveExec mode (composeAdaptive (ρ.toAdaptiveHybrid .erasing) σ)
        (mapNetRAdversary (mapAdaptiveNetR (bimap ofErasing id)) A) Z κ z := by
  rw [← adaptiveExec_compose_toWriteOnce_outer_erasing mode ρ σ A Z κ z,
    ← adaptiveExec_compose_toWriteOnce_outer_project mode ρ .nonErasing σ _ Z κ z,
    mapNetRAdversary_comp, mapAdaptiveNetR_bimap_comp]
  rfl

/-- Projecting a write-once distributed subroutine `P.toWriteOnceAdaptive memσ` down to
`P.toAdaptive .erasing` commutes with `composeAdaptive` for every outer `AdaptiveHybridProtocol ρ`
(with no `ViewStableOnCorrupt` assumption on `ρ`). -/
theorem adaptiveExec_compose_toWriteOnce_sub_project
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (P : DistributedProtocol n SubIn SubOut NQ NR) (memσ : PartyMemory)
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView Viewρ P.PartyState) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (composeAdaptive ρ (P.toWriteOnceAdaptive memσ))
        (mapNetRAdversary (mapAdaptiveNetR (bimap id current)) A) Z κ z =
      adaptiveExec mode (composeAdaptive ρ (P.toAdaptive .erasing)) A Z κ z := by
  let proj := fun (s : DistWriteOnceState n SubIn SubOut P.PartyState P.NetState) =>
    DistributedState.map InitLoggedState.state id s.inner
  refine adaptiveExec_compose_bimap mode ρ ρ (P.toWriteOnceAdaptive memσ) (P.toAdaptive .erasing)
    id DistributedWriteOnceView.current κ id proj (id_map _) ?_
    (fun _ _ => prod_map_id_fmap _) (fun q s => ?_) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl
    (fun _ _ => rfl) (fun i s => DistributedState.ext
      (Function.comp_update InitLoggedState.state s.inner.parties i _) rfl) A Z z
  · exact (Functor.map_map (fun s₀ => WriteOnceState.mk s₀ (fun _ => [])) proj
      (P.withInitRecord.toMachine κ).init).trans (map_init_initLogged (P.initParty κ) (P.initNet κ))
  · rcases q with ⟨i, x⟩ | nq <;>
      dsimp only [DistributedProtocol.toWriteOnceAdaptive, AdaptiveProtocol.withWriteOnce,
        DistributedProtocol.toAdaptive, DistributedProtocol.toMachine,
        DistributedProtocol.withInitRecord, proj, DistributedState.map, id_eq, StateT.run]
    · simp only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind,
        recordCoins, recordCoinsFrom_bind, recordCoinsFrom_pure, map_bind, map_pure, Prod.map,
        id_eq]
      refine Eq.trans (bind_congr fun ⟨⟨out, st, ns⟩, _⟩ =>
        congrArg (fun ps => pure (out, DistributedState.mk ps ns))
          (Function.comp_update InitLoggedState.state s.inner.parties i
            { state := st, initRecord := (s.inner.parties i).initRecord }))
        ((bind_map_left Prod.fst _ _).symm.trans (congrArg (· >>= _) (fst_map_recordCoins _)))
    · simp only [bind_assoc, pure_bind, map_bind, map_pure, Prod.map, id_eq]

/-- Dropping subroutine `initRecord` and `tape` from
`composeAdaptive ρ (P.toWriteOnceAdaptive .nonErasing)` yields the exact `ProbComp Bool` execution
of `composeAdaptive ρ (P.toWriteOnceAdaptive .erasing)`. -/
theorem adaptiveExec_compose_toWriteOnce_sub_erasing
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (P : DistributedProtocol n SubIn SubOut NQ NR)
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView Viewρ (DistributedWriteOnceView SubIn SubOut P.PartyState)) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (composeAdaptive ρ (P.toWriteOnceAdaptive .nonErasing))
        (mapNetRAdversary (mapAdaptiveNetR (bimap id erase)) A) Z κ z =
      adaptiveExec mode (composeAdaptive ρ (P.toWriteOnceAdaptive .erasing)) A Z κ z :=
  adaptiveExec_compose_bimap mode ρ ρ (P.toWriteOnceAdaptive .nonErasing)
    (P.toWriteOnceAdaptive .erasing) id DistributedWriteOnceView.erase κ id id
    (id_map _) (id_map _) (fun _ _ => prod_map_id_fmap _) (fun _ _ => prod_map_id_fmap _)
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) A Z z

/-- Exact `.erasing` equivalence for a write-once distributed subroutine in `composeAdaptive`. -/
theorem adaptiveExec_compose_toWriteOnce_sub_erasing_eq
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (P : DistributedProtocol n SubIn SubOut NQ NR)
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView Viewρ (DistributedWriteOnceView SubIn SubOut P.PartyState)) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (composeAdaptive ρ (P.toWriteOnceAdaptive .erasing)) A Z κ z =
      adaptiveExec mode (composeAdaptive ρ (P.toAdaptive .erasing))
        (mapNetRAdversary (mapAdaptiveNetR (bimap id ofErasing)) A) Z κ z := by
  rw [← adaptiveExec_compose_toWriteOnce_sub_erasing mode ρ P A Z κ z,
    ← adaptiveExec_compose_toWriteOnce_sub_project mode ρ P .nonErasing _ Z κ z,
    mapNetRAdversary_comp, mapAdaptiveNetR_bimap_comp]
  rfl

/-- Joint projection law: projecting both outer and subroutine `DistributedWriteOnceView`s commutes
with `composeAdaptive`. -/
theorem adaptiveExec_compose_toWriteOnce_joint_project
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (P : DistributedProtocol n SubIn SubOut NQ NR) (memρ memσ : PartyMemory)
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView ρ.PartyState P.PartyState) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode
        (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ) (P.toWriteOnceAdaptive memσ))
        (mapNetRAdversary (mapAdaptiveNetR (bimap current current)) A) Z κ z =
      adaptiveExec mode (composeAdaptive (ρ.toAdaptiveHybrid .erasing) (P.toAdaptive .erasing))
        A Z κ z := by
  rw [← adaptiveExec_compose_toWriteOnce_sub_project mode (ρ.toAdaptiveHybrid .erasing) P memσ,
    ← adaptiveExec_compose_toWriteOnce_outer_project mode ρ memρ (P.toWriteOnceAdaptive memσ),
    mapNetRAdversary_comp, mapAdaptiveNetR_bimap_comp]
  rfl

/-- Joint exact `.erasing` equivalence between write-once and unlogged `composeAdaptive`. -/
theorem adaptiveExec_compose_toWriteOnce_joint_erasing_eq
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (P : DistributedProtocol n SubIn SubOut NQ NR)
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView (DistributedWriteOnceView In Out ρ.PartyState)
        (DistributedWriteOnceView SubIn SubOut P.PartyState)) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode
        (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .erasing) (P.toWriteOnceAdaptive .erasing))
        A Z κ z =
      adaptiveExec mode (composeAdaptive (ρ.toAdaptiveHybrid .erasing) (P.toAdaptive .erasing))
        (mapNetRAdversary (mapAdaptiveNetR (bimap ofErasing ofErasing)) A) Z κ z := by
  rw [adaptiveExec_compose_toWriteOnce_outer_erasing_eq,
    adaptiveExec_compose_toWriteOnce_sub_erasing_eq,
    mapNetRAdversary_comp, mapAdaptiveNetR_bimap_comp]
  rfl

end Projection

section EmulationTransfer

variable {mode : CorruptionMode} {ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut}
  {σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ} {Q : AdaptiveProtocol n In Out NQ₂ NR₂ View₂}
  {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}

/-- Concrete adaptive emulation of `composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .nonErasing) σ`
implies concrete adaptive emulation of `composeAdaptive (ρ.toAdaptiveHybrid .erasing) σ`. -/
theorem AdaptiveEmulatesWithin.of_compose_toWriteOnceAdaptiveHybrid
    (h : AdaptiveEmulatesWithin mode
      (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .nonErasing) σ) Q g ε) :
    AdaptiveEmulatesWithin mode (composeAdaptive (ρ.toAdaptiveHybrid .erasing) σ) Q g ε :=
  adaptiveEmulatesWithin_of_exec_mapNetR _
    (fun _ _ => adaptiveExec_compose_toWriteOnce_outer_project mode ρ .nonErasing σ) h

/-- Asymptotic adaptive emulation of `composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .nonErasing) σ`
implies asymptotic adaptive emulation of `composeAdaptive (ρ.toAdaptiveHybrid .erasing) σ`. -/
theorem AdaptiveEmulates.of_compose_toWriteOnceAdaptiveHybrid
    (h : AdaptiveEmulates mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .nonErasing) σ) Q) :
    AdaptiveEmulates mode (composeAdaptive (ρ.toAdaptiveHybrid .erasing) σ) Q :=
  adaptiveEmulates_of_exec_mapNetR _
    (fun _ _ => adaptiveExec_compose_toWriteOnce_outer_project mode ρ .nonErasing σ) h

/-- Concrete adaptive emulation of `composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .erasing) σ` is
equivalent to that of `composeAdaptive (ρ.toAdaptiveHybrid .erasing) σ` with identical bounds. -/
theorem AdaptiveEmulatesWithin.compose_toWriteOnceAdaptiveHybrid_erasing_iff :
    AdaptiveEmulatesWithin mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .erasing) σ) Q g ε ↔
      AdaptiveEmulatesWithin mode (composeAdaptive (ρ.toAdaptiveHybrid .erasing) σ) Q g ε :=
  ⟨adaptiveEmulatesWithin_of_exec_mapNetR _
      (fun _ _ => adaptiveExec_compose_toWriteOnce_outer_project mode ρ .erasing σ),
   adaptiveEmulatesWithin_of_exec_mapNetR _
      (fun _ _ A Z κ z =>
        (adaptiveExec_compose_toWriteOnce_outer_erasing_eq mode ρ σ A Z κ z).symm)⟩

/-- Asymptotic adaptive emulation of `composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .erasing) σ` is
equivalent to that of `composeAdaptive (ρ.toAdaptiveHybrid .erasing) σ`. -/
theorem AdaptiveEmulates.compose_toWriteOnceAdaptiveHybrid_erasing_iff :
    AdaptiveEmulates mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid .erasing) σ) Q ↔
      AdaptiveEmulates mode (composeAdaptive (ρ.toAdaptiveHybrid .erasing) σ) Q :=
  ⟨adaptiveEmulates_of_exec_mapNetR _
      (fun _ _ => adaptiveExec_compose_toWriteOnce_outer_project mode ρ .erasing σ),
   adaptiveEmulates_of_exec_mapNetR _
      (fun _ _ A Z κ z =>
        (adaptiveExec_compose_toWriteOnce_outer_erasing_eq mode ρ σ A Z κ z).symm)⟩

end EmulationTransfer

/-! ### 2. Concrete `AdaptiveEnvWithin`, polynomial, and asymptotic adaptive composition -/

section Composition

variable {mode : CorruptionMode} {C₀ : ℕ → Finset (Fin n)}
  {ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut}
  {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
  {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
  {S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
    (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}
  {bInitP : ℕ → Fin n → ℕ} {bInitN bIn bNet qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}

/-- Unconditional concrete `AdaptiveEnvWithin` dummy-adversary composition for
`ρ.toWriteOnceAdaptiveHybrid mem` in the call-bounded, fixed-`n`-party, pull-only port model (both
`.erasing` and `.nonErasing`, without `CorruptSync` or `ViewStableOnCorrupt` on `ρ`). -/
theorem compose_toWriteOnce_dummy_indistinguishableWithin (mem : PartyMemory)
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ∀ κ, ρ.IsBoundedAt κ (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (adaptiveWorld mode π (adaptiveDummyAdversary C₀ NQ₁ NR₁))
      (adaptiveWorld mode φ S_D) AdaptiveEnvWithin ε) :
    (∀ κ, ((adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (Viewρ := DistributedWriteOnceView In Out ρ.PartyState) mode C₀ S_D).machine κ).IsBounded
        (qD κ + 1)) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π)
          (adaptiveDummyAdversary C₀ _ _))
        (adaptiveWorld mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ)
          (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
            (Viewρ := DistributedWriteOnceView In Out ρ.PartyState) mode C₀ S_D))
        AdaptiveEnvWithin
        (fun κ qZ => ε κ (absorbAdaptiveCheckBound qZ
          (DistributedProtocol.distMachineBound (bInitP κ) (bInitN κ) (bIn κ) (bNet κ)))) :=
  composeAdaptive_dummy_indistinguishableWithin
    (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) hπ_view hφ_view
    (fun κ => DistributedHybridProtocol.toWriteOnceAdaptiveHybrid_isBounded mem (hρ κ)) hSD hReal

/-- Unconditional concrete `AdaptiveEnvWithin` composition for `ρ.toWriteOnceAdaptiveHybrid mem`
against an arbitrary adversary `A` (both `.erasing` and `.nonErasing`, without `CorruptSync` or
`ViewStableOnCorrupt` on `ρ`). -/
theorem compose_toWriteOnce_indistinguishableWithin (mem : PartyMemory)
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁) (NetR ⊕ RoutedNetR SubOut NR₁)
      (AdaptiveHybridView (DistributedWriteOnceView In Out ρ.PartyState) View₁) AdvQ AdvR)
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ∀ κ, ρ.IsBoundedAt κ (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode π (adaptiveDummyAdversary A.initial NQ₁ NR₁))
      (adaptiveWorld mode φ S_D) AdaptiveEnvWithin ε) :
    let S_out := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A
    (∀ κ, (S_out.machine κ).IsBounded (adaptiveCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π) A)
        (adaptiveWorld mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ) S_out)
        AdaptiveEnvWithin
        (fun κ qZ => ε κ (absorbAdaptiveCheckBound (adaptiveAbsorbBound qZ (qA κ))
          (DistributedProtocol.distMachineBound (bInitP κ) (bInitN κ) (bIn κ) (bNet κ)))) :=
  composeAdaptive_indistinguishableWithin A
    (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) hπ_view hφ_view
    (fun κ => DistributedHybridProtocol.toWriteOnceAdaptiveHybrid_isBounded mem (hρ κ))
    hSD hA hReal

/-- Concrete `AdaptiveEnvWithin` dummy-adversary composition for `ρ.toWriteOnceAdaptiveHybrid mem`
under `S_D.CorruptSync mode C₀ φ` (both `.erasing` and `.nonErasing`), eliminating `.status`-probe
overhead and paying `ρ`'s `n`-party init cost once via `distAbsorbBound`. -/
theorem compose_toWriteOnce_dummy_indistinguishableWithin_of_corruptSync (mem : PartyMemory)
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode C₀ φ)
    (hρ : ∀ κ, ρ.IsBoundedAt κ (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (adaptiveWorld mode π (adaptiveDummyAdversary C₀ NQ₁ NR₁))
      (adaptiveWorld mode φ S_D) AdaptiveEnvWithin ε) :
    (∀ κ, ((adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (Viewρ := DistributedWriteOnceView In Out ρ.PartyState) mode C₀ S_D).machine κ).IsBounded
        (qD κ + 1)) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π)
          (adaptiveDummyAdversary C₀ _ _))
        (adaptiveWorld mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ)
          (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
            (Viewρ := DistributedWriteOnceView In Out ρ.PartyState) mode C₀ S_D))
        AdaptiveEnvWithin
        (fun κ qZ => ε κ (DistributedHybridProtocol.distAbsorbBound qZ
          (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))) :=
  ⟨fun κ => adaptiveHybridSim_isBounded_at mode C₀ (hSD κ), fun κ qZ test hZ => by
    change adaptiveAdvantage mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π)
      (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ)
      (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) test.env κ test.aux ≤ _
    rw [adaptiveAdvantage_compose_of_corruptSync mode C₀ (ρ.toWriteOnceAdaptiveHybrid mem) π φ
      (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) hπ_view hφ_view S_D hSync]
    exact hReal κ _ ⟨absorbAdaptiveHybrid mode C₀ (ρ.toWriteOnceAdaptiveHybrid mem) test.env,
      test.aux⟩ (absorbAdaptiveHybrid_toWriteOnce_isQueryBounded_at mode C₀ mem (hρ κ) hZ)⟩

/-- Concrete `AdaptiveEnvWithin` composition for `ρ.toWriteOnceAdaptiveHybrid mem` against an
arbitrary adversary `A` under `S_D.CorruptSync mode A.initial φ` (both `.erasing` and
`.nonErasing`), using the init/step-separated `distAbsorbBound`. -/
theorem compose_toWriteOnce_indistinguishableWithin_of_corruptSync (mem : PartyMemory)
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁) (NetR ⊕ RoutedNetR SubOut NR₁)
      (AdaptiveHybridView (DistributedWriteOnceView In Out ρ.PartyState) View₁) AdvQ AdvR)
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode A.initial φ)
    (hρ : ∀ κ, ρ.IsBoundedAt κ (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode π (adaptiveDummyAdversary A.initial NQ₁ NR₁))
      (adaptiveWorld mode φ S_D) AdaptiveEnvWithin ε) :
    let S_out := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A
    (∀ κ, (S_out.machine κ).IsBounded (adaptiveCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π) A)
        (adaptiveWorld mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ) S_out)
        AdaptiveEnvWithin
        (fun κ qZ => ε κ (DistributedHybridProtocol.distAbsorbBound
          (adaptiveAbsorbBound qZ (qA κ)) (bInitP κ) (bInitN κ) (bIn κ) (bNet κ))) :=
  let ⟨hHD, hIndD⟩ := compose_toWriteOnce_dummy_indistinguishableWithin_of_corruptSync mem
    hπ_view hφ_view hSync hρ hSD hReal
  compAdaptiveSim_indistinguishableWithin A hHD hA hIndD

/-- Polynomial dummy-adversary adaptive composition for `ρ.toWriteOnceAdaptiveHybrid mem` in the
call-bounded, fixed-`n`-party, pull-only port model (both `.erasing` and `.nonErasing`). -/
theorem AdaptiveEmulatesDummyWithin.compose_toWriteOnceAdaptiveHybrid (mem : PartyMemory)
    {pInitP pInitN pIn pNet pD : Polynomial ℕ} {εD : Polynomial ℕ → ℕ → ℝ≥0}
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pInitP pInitN pIn pNet)
    (h : AdaptiveEmulatesDummyWithin mode π φ pD εD) :
    AdaptiveEmulatesDummyWithin mode
      (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π)
      (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ) (pD + 1)
      (fun pZ => εD (absorbAdaptiveCheckPoly pZ
        (Polynomial.C n * pInitP + pInitN + pIn + pNet))) :=
  h.compose (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) hπ_view hφ_view
    (DistributedHybridProtocol.toWriteOnceAdaptiveHybrid_polyBounded hρ mem)

/-- Polynomial concrete adaptive composition for `ρ.toWriteOnceAdaptiveHybrid mem` in the
call-bounded, fixed-`n`-party, pull-only port model (both `.erasing` and `.nonErasing`). -/
theorem AdaptiveEmulatesWithin.compose_toWriteOnceAdaptiveHybrid (mem : PartyMemory)
    {pInitP pInitN pIn pNet g : Polynomial ℕ} {εW : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pInitP pInitN pIn pNet)
    (h : AdaptiveEmulatesWithin mode π φ g εW) :
    AdaptiveEmulatesWithin mode
      (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π)
      (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ)
      (Polynomial.X * (g.comp (Polynomial.X + 1) + 1 + 1) + (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => εW 1 (absorbAdaptiveCheckPoly (absorbPoly pZ pA)
        (Polynomial.C n * pInitP + pInitN + pIn + pNet))) :=
  h.compose (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) hπ_view hφ_view
    (DistributedHybridProtocol.toWriteOnceAdaptiveHybrid_polyBounded hρ mem)

/-- Asymptotic adaptive composition for `ρ.toWriteOnceAdaptiveHybrid mem` in the call-bounded,
fixed-`n`-party, pull-only port model (both `.erasing` and `.nonErasing`, without `CorruptSync` or
`ViewStableOnCorrupt` on `ρ`). -/
theorem AdaptiveEmulates.compose_toWriteOnceAdaptiveHybrid (mem : PartyMemory)
    {pInitP pInitN pIn pNet : Polynomial ℕ}
    (hπ_view : π.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pInitP pInitN pIn pNet) (h : AdaptiveEmulates mode π φ) :
    AdaptiveEmulates mode
      (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π)
      (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ) :=
  h.compose (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) hπ_view hφ_view
    (DistributedHybridProtocol.toWriteOnceAdaptiveHybrid_polyBounded hρ mem)

end Composition

/-! ### 3. Inline non-vacuity and `.erasing` vs. `.nonErasing` separation witnesses -/

section Witnesses

open DistributedHybridProtocol (toAdaptiveHybrid toWriteOnceAdaptiveHybrid)
open DistributedProtocol (toAdaptive)
open DistributedWriteOnceView (ofErasing)
open Function (comp_def)

private def exHybrid : DistributedHybridProtocol 2 Bool Bool Unit Unit Bool Bool :=
  { PartyState := Bool, NetState := Unit, initNet := fun _ => pure (), onNet := fun _ _ => pure ()
    initParty := fun _ _ => (fun k => decide (k.val = 0)) <$> ProbComp.unifFin 1
    onCorrupt := fun _ _ ps => !ps
    onInput := fun _ _ x (ps, ns) => do
      let k ← ProbOracleComp.sample (ProbComp.unifFin 1)
      let r ← ProbOracleComp.query (spec := ownPartySpec Bool Bool) x
      return (r.map (xor (decide (k.val = 0))), (xor ps x, ns)) }

private def exSub : DistributedProtocol 2 Bool Bool Unit Unit :=
  { PartyState := Bool, NetState := Unit, initParty := fun _ _ => pure false
    initNet := fun _ => pure (), onNet := fun _ _ => pure (), onCorrupt := fun _ _ ps => !ps
    onInput := fun _ _ x (ps, ns) => do
      let k ← ProbComp.unifFin 1
      return (some (xor x (decide (k.val = 0))), (!ps, ns)) }

private theorem exHybrid_isBoundedAt (κ : ℕ) : exHybrid.IsBoundedAt κ (fun _ => 1) 0 2 0 where
  initParty _ := (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query 1)
  initNet := .pure _ 0
  onInput _ _ _ _ :=
    (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query 1)).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  onNet _ _ := .pure _ 0

/-- Positive non-vacuity witness: `exHybrid` inhabits `IsBoundedAt` and `PolyBounded` with random
`initParty`/`onInput` coins, own-party subroutine queries, and state-mutating `onCorrupt`, composes
in `.adaptive` mode for every `mem`, and `distAbsorbBound` strictly beats `adaptiveAbsorbBound`. -/
private example (mem : PartyMemory) :
    exHybrid.PolyBounded 1 0 2 0 ∧
      AdaptiveEmulates .adaptive
        (composeAdaptive (exHybrid.toWriteOnceAdaptiveHybrid mem)
          (exSub.toWriteOnceAdaptive .erasing))
        (composeAdaptive (exHybrid.toWriteOnceAdaptiveHybrid mem) (exSub.toAdaptive .erasing)) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld .adaptive (composeAdaptive (exHybrid.toWriteOnceAdaptiveHybrid mem)
            (exSub.toWriteOnceAdaptive .nonErasing)) (adaptiveDummyAdversary (fun _ => ∅) _ _))
        (adaptiveWorld .adaptive (composeAdaptive (exHybrid.toWriteOnceAdaptiveHybrid mem)
            (exSub.toWriteOnceAdaptive .nonErasing))
          (adaptiveHybridSim .adaptive (fun _ => ∅) (adaptiveDummyAdversary (fun _ => ∅) _ _)))
        AdaptiveEnvWithin (fun _ _ => 0) ∧
      DistributedHybridProtocol.distAbsorbBound (n := 2) 3 (fun _ => 2) 0 1 0 <
        adaptiveAbsorbBound 3
          (DistributedProtocol.distMachineBound (n := 2) (fun _ => 2) 0 1 0) := by
  have hpoly : exHybrid.PolyBounded 1 0 2 0 :=
    ⟨fun κ i => by simpa using (exHybrid_isBoundedAt κ).initParty i,
     fun κ => by simpa using (exHybrid_isBoundedAt κ).initNet,
     fun κ i x ps ns => by simpa using (exHybrid_isBoundedAt κ).onInput i x ps ns,
     fun κ q ns => by simpa using (exHybrid_isBoundedAt κ).onNet q ns⟩
  have hsub := AdaptiveEmulates.toWriteOnceAdaptive_erasing_iff.mpr
    (AdaptiveEmulates.refl .adaptive (exSub.toAdaptive .erasing))
  have hsync := (compose_toWriteOnce_dummy_indistinguishableWithin_of_corruptSync
    (mode := .adaptive) (C₀ := fun _ => ∅) mem
    (exSub.toWriteOnceAdaptive_viewStableOnCorrupt .nonErasing)
    (exSub.toWriteOnceAdaptive_viewStableOnCorrupt .nonErasing)
    (corruptSync_adaptiveDummyAdversary .adaptive (fun _ => ∅) _)
    exHybrid_isBoundedAt (fun κ => adaptiveDummyAdversary_polyBounded _ _ _ κ)
    (ε := fun _ _ => 0) (fun _ _ _ _ => by simp)).2
  exact ⟨hpoly, hsub.compose_toWriteOnceAdaptiveHybrid mem
    (exSub.toWriteOnceAdaptive_viewStableOnCorrupt .erasing) (.of_erasing rfl) hpoly, hsync,
    by decide⟩

/-! #### Shared `.erasing` vs. `.nonErasing` separation fixture -/
namespace DistWriteOnceSepInternal

/-- Trivial two-party `Unit`-state distributed subroutine returning `none` on every input. -/
abbrev unitSub : DistributedProtocol 2 Unit Unit Unit Unit :=
  { PartyState := Unit, NetState := Unit, initParty := fun _ _ => pure ()
    initNet := fun _ => pure (), onInput := fun _ _ _ s => pure (none, s)
    onNet := fun _ _ s => pure ((), s) }

/-- Real two-party hybrid sampling a uniform bit on party `1`'s activation into `NetState`. -/
abbrev sepReal : DistributedHybridProtocol 2 Unit Bool Unit Unit Unit Unit :=
  { PartyState := Unit, NetState := Option Bool, initParty := fun _ _ => pure ()
    initNet := fun _ => pure none, onNet := fun _ _ s => pure ((), s)
    onInput := fun _ i _ (_, ns) => match i.val, ns with
      | 1, none => do
          let k ← ProbOracleComp.sample (ProbComp.unifFin 1)
          pure (some true, ((), some (decide (k.val = 0))))
      | 0, some b => pure (some b, ((), none))
      | _, _ => pure (none, ((), ns)) }

/-- Ideal two-party hybrid deferring the uniform bit sample until party `0`'s activation. -/
abbrev sepIdeal : DistributedHybridProtocol 2 Unit Bool Unit Unit Unit Unit :=
  { PartyState := Unit, NetState := Bool, initParty := fun _ _ => pure ()
    initNet := fun _ => pure false, onNet := fun _ _ s => pure ((), s)
    onInput := fun _ i _ (_, ns) => match i.val, ns with
      | 1, false => pure (some true, ((), true))
      | 0, true => do
          let k ← ProbOracleComp.sample (ProbComp.unifFin 1)
          pure (some (decide (k.val = 0)), ((), false))
      | _, _ => pure (none, ((), ns)) }

private noncomputable def sepNetDist : Bool → PMF (Option Bool)
  | false => PMF.pure none
  | true => (ProbComp.unifFin 1).eval.map fun k => some (decide (k.val = 0))

/-- Unrouted network query type of the composed separation fixture. -/
abbrev SepQ := Unit ⊕ RoutedNetQ 2 Unit Unit
/-- Unrouted network reply type of the composed separation fixture. -/
abbrev SepR := Unit ⊕ RoutedNetR Unit Unit
/-- Composed write-once view type of the separation fixture. -/
abbrev SepView := AdaptiveHybridView (DistributedWriteOnceView Unit Bool Unit)
  (DistributedWriteOnceView Unit Unit Unit)
private noncomputable def sepRealBase :
    AdaptiveProtocol 2 Unit Bool SepQ SepR (AdaptiveHybridView Unit Unit) :=
  composeAdaptive (sepReal.toAdaptiveHybrid .erasing) (unitSub.toAdaptive .erasing)
private noncomputable def sepIdealBase :
    AdaptiveProtocol 2 Unit Bool SepQ SepR (AdaptiveHybridView Unit Unit) :=
  composeAdaptive (sepIdeal.toAdaptiveHybrid .erasing) (unitSub.toAdaptive .erasing)
private abbrev SepIdealRS (κ : ℕ) :=
  AdaptiveRouterState (sepIdealBase.machine κ).State (AdaptiveHybridView Unit Unit) 2

private noncomputable def sepSetN (κ : ℕ) (rs : SepIdealRS κ) (ns : Option Bool) :
    AdaptiveRouterState (sepRealBase.machine κ).State (AdaptiveHybridView Unit Unit) 2 :=
  ⟨⟨⟨⟨rs.inner.outer.inner.parties, ns⟩, rs.inner.outer.corrupted, rs.inner.outer.trace⟩,
    rs.inner.sub⟩, rs.corrupted, rs.trace⟩

private theorem sep_erasing_party_step (κ : ℕ) (i : Fin 2) {γ : Type} (wrap : Option Bool → γ)
    (rs : SepIdealRS κ) :
    (sepNetDist rs.inner.outer.inner.net).bind (fun ns =>
      closeEval (((sepRealBase.machine κ).handle (.inl (i, ()))).run (sepSetN κ rs ns).inner >>=
        fun p => pure (wrap p.1, sepRealBase.recordSnapshot κ p.2 rs.corrupted rs.trace))) =
    (closeEval (((sepIdealBase.machine κ).handle (.inl (i, ()))).run rs.inner >>=
      fun p => pure (wrap p.1, sepIdealBase.recordSnapshot κ p.2 rs.corrupted rs.trace))).bind
      fun y => ((sepNetDist y.2.inner.outer.inner.net).map (sepSetN κ y.2)).map
        fun rs₁ => (y.1, rs₁) := by
  rcases rs with ⟨⟨⟨⟨ps, b⟩, cO, tO⟩, sub⟩, c, tr⟩
  fin_cases i <;> cases b <;>
    uc_norm [sepRealBase, sepIdealBase, sepSetN, sepNetDist, composeAdaptive,
      DistributedHybridProtocol.toAdaptiveHybrid, DistributedHybridProtocol.toMachine,
      sepReal, sepIdeal, StateT.run, liftOwnParty_pure, liftOwnParty_bind, liftOwnParty_sample,
      AdaptiveProtocol.recordSnapshot, AdaptiveHybridProtocol.recordSnapshot,
      AdaptiveHybridProtocol.corruptionReport]

private theorem sep_fold_id {α : Type} (C : Finset (Fin 2)) (x : α) :
    (List.finRange 2).foldl (fun (s : DistributedState 2 Unit α) i =>
      if i ∈ C then ⟨Function.update s.parties i (s.parties i), s.net⟩ else s)
      ⟨fun _ => (), x⟩ = ⟨fun _ => (), x⟩ := by simp [List.finRange_succ]

private theorem sep_erasing_init (mode : CorruptionMode) (κ : ℕ) (C : Finset (Fin 2)) :
    (adaptiveRouter mode sepRealBase κ C).init.eval =
      (adaptiveRouter mode sepIdealBase κ C).init.eval.bind fun rs =>
        (sepNetDist rs.inner.outer.inner.net).map (sepSetN κ rs) := by
  have hI₁ := adaptiveRouter_composeAdaptive_init (ρ := sepReal.toAdaptiveHybrid .erasing)
    (σ := unitSub.toAdaptive .erasing) (κ := κ) mode C
  have hI₂ := adaptiveRouter_composeAdaptive_init (ρ := sepIdeal.toAdaptiveHybrid .erasing)
    (σ := unitSub.toAdaptive .erasing) (κ := κ) mode C
  simp only [sepReal, sepIdeal, unitSub, toAdaptiveHybrid, toAdaptive,
    DistributedHybridProtocol.toMachine, DistributedProtocol.toMachine, OracleComp.pi_pure,
    pure_bind] at hI₁ hI₂
  let K (rs : SepIdealRS κ) := (sepNetDist rs.inner.outer.inner.net).map (sepSetN κ rs)
  let r₂ : SepIdealRS κ := composeRouterInit (sepIdeal.toAdaptiveHybrid .erasing)
    (unitSub.toAdaptive .erasing) κ C ⟨fun _ => (), false⟩ ⟨fun _ => (), ()⟩
  let mkR (d : DistributedState 2 Unit (Option Bool)) :
      AdaptiveRouterState (sepRealBase.machine κ).State (AdaptiveHybridView Unit Unit) 2 :=
    ⟨⟨⟨d, C, fun _ => [()]⟩, r₂.inner.sub⟩, C, r₂.trace⟩
  have hK : K r₂ = PMF.pure (sepSetN κ r₂ none) :=
    (congrArg (fun x => (sepNetDist x).map (sepSetN κ r₂))
      (congrArg DistributedState.net (sep_fold_id C false))).trans (PMF.pure_map _ _)
  exact ((congrArg ProbComp.eval hI₁).trans (ProbComp.eval_pure _)).trans
    ((congrArg (fun d => PMF.pure (mkR d)) (sep_fold_id C none)).trans (hK.symm.trans
      ((congrArg (fun m : PMF (SepIdealRS κ) => m.bind K)
        ((congrArg ProbComp.eval hI₂).trans (ProbComp.eval_pure _))).trans
        (PMF.pure_bind _ _)).symm))

/-- Exact `.erasing` output-distribution equality for `sepReal` and `sepIdeal` with `unitSub`. -/
theorem eval_erasing_eq (mode : CorruptionMode)
    (A : AdaptiveAdversary 2 Unit Bool SepQ SepR SepView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode (composeAdaptive (sepReal.toWriteOnceAdaptiveHybrid .erasing)
        (unitSub.toWriteOnceAdaptive .erasing)) A Z κ z).eval =
      (adaptiveExec mode (composeAdaptive (sepIdeal.toWriteOnceAdaptiveHybrid .erasing)
        (unitSub.toWriteOnceAdaptive .erasing)) A Z κ z).eval := by
  let A' : AdaptiveAdversary 2 Unit Bool SepQ SepR (AdaptiveHybridView Unit Unit) AdvQ AdvR :=
    mapNetRAdversary (mapAdaptiveNetR (AdaptiveHybridView.bimap ofErasing ofErasing)) A
  have heq : (adaptiveExec mode sepRealBase A' Z κ z).eval =
      (adaptiveExec mode sepIdealBase A' Z κ z).eval := by
    rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_eq_adaptiveExec_dummy (P := sepIdealBase),
      adaptiveExec_dummyAdversary, adaptiveExec_dummyAdversary]
    refine Machine.eval_run_eq_of_kernel (adaptiveRouter mode sepRealBase κ (A'.initial κ))
      (adaptiveRouter mode sepIdealBase κ (A'.initial κ)) (fun _ => True)
      (fun rs => (sepNetDist rs.inner.outer.inner.net).map (sepSetN κ rs)) ?_
      (fun _ _ _ _ _ => trivial) (sep_erasing_init mode κ (A'.initial κ)) (fun _ _ => trivial) _
    · rintro q ⟨⟨⟨⟨ps, b⟩, cO, tO⟩, sub⟩, c, tr⟩ _
      rcases q with (⟨i, ⟨⟩⟩ | _) | (⟨i, ⟨⟩⟩ | i | (⟨⟩ | (⟨j, ⟨⟩⟩ | ⟨⟩)))
      · by_cases hi : i ∈ c
        · uc_norm [adaptiveRouter, StateT.run, sepSetN, hi, ↓reduceIte]
        · simp only [adaptiveRouter, StateT.run, sepSetN, hi, ↓reduceIte, PMF.bind_map, comp_def]
          exact sep_erasing_party_step κ i id ⟨⟨⟨⟨ps, b⟩, cO, tO⟩, sub⟩, c, tr⟩
      · uc_norm [adaptiveRouter, StateT.run, sepSetN]
      · by_cases hi : i ∈ c
        · simp only [adaptiveRouter, StateT.run, sepSetN, hi, ↓reduceIte, PMF.bind_map, comp_def]
          exact sep_erasing_party_step κ i AdaptiveNetR.party ⟨⟨⟨⟨ps, b⟩, cO, tO⟩, sub⟩, c, tr⟩
        · uc_norm [adaptiveRouter, StateT.run, sepSetN, hi, ↓reduceIte]
      · cases mode <;> by_cases hi : i ∈ c <;> by_cases hiO : i ∈ cO <;>
          uc_norm [adaptiveRouter, StateT.run, sepRealBase, sepIdealBase, composeAdaptive, sepSetN,
            AdaptiveProtocol.corruptionReport, AdaptiveHybridProtocol.corruptionReport,
            toAdaptiveHybrid, sepReal, sepIdeal, hi, hiO, ↓reduceIte]
      · uc_norm [adaptiveRouter, StateT.run, sepRealBase, sepIdealBase, composeAdaptive, sepSetN,
          toAdaptiveHybrid, DistributedHybridProtocol.toMachine, sepReal, sepIdeal,
          AdaptiveProtocol.recordSnapshot, AdaptiveHybridProtocol.recordSnapshot,
          AdaptiveHybridProtocol.corruptionReport]
      · by_cases hj : j ∈ sub.corrupted <;>
          uc_norm [adaptiveRouter, StateT.run, sepRealBase, sepIdealBase, composeAdaptive, sepSetN,
            toAdaptive, DistributedProtocol.toMachine, unitSub, toAdaptiveHybrid, sepReal, sepIdeal,
            AdaptiveProtocol.recordSnapshot, AdaptiveHybridProtocol.corruptionReport, hj,
            ↓reduceIte]
      · uc_norm [adaptiveRouter, StateT.run, sepRealBase, sepIdealBase, composeAdaptive, sepSetN,
          toAdaptive, DistributedProtocol.toMachine, unitSub, toAdaptiveHybrid, sepReal, sepIdeal,
          AdaptiveProtocol.recordSnapshot, AdaptiveHybridProtocol.corruptionReport]
  have h1 := adaptiveExec_compose_toWriteOnce_joint_erasing_eq mode sepReal unitSub A Z κ z
  have h2 := adaptiveExec_compose_toWriteOnce_joint_erasing_eq mode sepIdeal unitSub A Z κ z
  exact (congrArg ProbComp.eval h1).trans (heq.trans (congrArg ProbComp.eval h2.symm))

/-- Routed adaptive network query type of the separation fixture. -/
abbrev SepNetQ := AdaptiveNetQ 2 Unit SepQ
/-- Routed adaptive network reply type of the separation fixture. -/
abbrev SepNetR := AdaptiveNetR Bool SepR SepView

/-- Three-query environment comparing party `1`'s first logged coin to party `0`'s output bit. -/
@[expose] def sepEnv : AdaptiveEnvironment 2 Unit Bool SepNetQ SepNetR := fun _ _ =>
  let q := @ProbOracleComp.query _ (adaptiveExecSpec 2 Unit Bool SepNetQ SepNetR)
  q (.inl (.party 1 ())) >>= fun _ => q (.inr (.corrupt 1)) >>= fun r₁ =>
    q (.inl (.party 0 ())) >>= fun out₀ => pure <| match (out₀ : Option Bool), (r₁ : SepNetR) with
      | some c, .corrupt (some rep) =>
          firstLoggedCoin rep.current.outer.current.tape == some (if c then 0 else 1)
      | _, _ => false

private theorem sepEnv_polyBounded : sepEnv.PolyBounded 3 := fun κ _ => by
  rw [show (3 : Polynomial ℕ).eval κ = 3 by simp]
  exact (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

/-- Real `.nonErasing` composed separation protocol. -/
noncomputable abbrev sepRealWO : AdaptiveProtocol 2 Unit Bool SepQ SepR SepView :=
  composeAdaptive (sepReal.toWriteOnceAdaptiveHybrid .nonErasing)
    (unitSub.toWriteOnceAdaptive .nonErasing)
/-- Ideal `.nonErasing` composed separation protocol. -/
noncomputable abbrev sepIdealWO : AdaptiveProtocol 2 Unit Bool SepQ SepR SepView :=
  composeAdaptive (sepIdeal.toWriteOnceAdaptiveHybrid .nonErasing)
    (unitSub.toWriteOnceAdaptive .nonErasing)

/-- `sepEnv` accepts with probability `1` on `sepRealWO` against the dummy adversary at `∅`. -/
theorem sep_real_succ_eq_one (κ : ℕ) (z : List Bool) :
    Game.succProbability (adaptiveExec .adaptive sepRealWO
      (adaptiveDummyAdversary (fun _ => ∅) _ _) sepEnv κ z).eval = 1 := by
  rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  obtain ⟨rs₀, hrs₀, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
  obtain ⟨hc₀, hcO₀, _, ht₀, _, _, _, _⟩ :=
    mem_support_adaptiveRouter_compose_toWriteOnce_init sepReal .adaptive .nonErasing _ κ ∅ hrs₀
  have hnet₀ : rs₀.inner.outer.inner.inner.net = none := by
    have hi := Eq.mp (congrArg (fun p => rs₀ ∈ p.eval.support)
      (adaptiveRouter_composeAdaptive_init (ρ := sepReal.toWriteOnceAdaptiveHybrid .nonErasing)
        (σ := unitSub.toWriteOnceAdaptive .nonErasing) (κ := κ) .adaptive ∅)) hrs₀
    simp only [ProbComp.eval_bind] at hi
    obtain ⟨_, _, hi⟩ := (PMF.mem_support_bind_iff _ _ _).mp hi
    obtain ⟨sρ, hsρ, hi⟩ := (PMF.mem_support_bind_iff _ _ _).mp hi
    obtain ⟨_, hnet, _⟩ := (sepReal.mem_support_toWriteOnce_init_iff .nonErasing κ sρ).mp hsρ
    have hrsEq := (PMF.mem_support_pure_iff _ _).mp hi
    refine (congrArg (fun r => r.inner.outer.inner.inner.net) hrsEq).trans ?_
    simp only [composeRouterInit, composeInit, AdaptiveHybridProtocol.applyInitialCorruptions,
      Finset.notMem_empty, ↓reduceIte]
    simp only [sepReal, ProbComp.eval_pure] at hnet
    exact (PMF.mem_support_pure_iff _ _).mp hnet
  dsimp only [sepEnv] at hb
  uc_norm [sepRealWO, adaptiveRouter, composeAdaptive, toWriteOnceAdaptiveHybrid, toAdaptiveHybrid,
    AdaptiveHybridProtocol.withWriteOnce, DistributedHybridProtocol.toMachine,
    DistributedHybridProtocol.withInitRecord, sepReal, StateT.run, hc₀, hcO₀, ht₀, hnet₀,
    Finset.mem_insert, Finset.notMem_empty, or_false, Fin.zero_ne_one, Fin.val_zero, Fin.val_one,
    ↓reduceIte, liftOwnParty_bind, liftOwnParty_sample, liftOwnParty_pure, recordOracleCoins,
    recordOracleCoinsFrom_bind, recordOracleCoinsFrom_sample_unifFin, recordOracleCoinsFrom_pure,
    AdaptiveProtocol.recordSnapshot, AdaptiveHybridProtocol.recordSnapshot,
    AdaptiveProtocol.corruptionReport, AdaptiveHybridProtocol.corruptionReport] at hb
  obtain ⟨k, _, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
  have hbeq := (PMF.mem_support_pure_iff _ _).mp hb
  rw [hbeq]
  fin_cases k <;> rfl

/-- `sepEnv` accepts with probability at most `1 / 2` on `sepIdealWO` for every simulator `S`. -/
theorem sep_ideal_succ_le_half (κ : ℕ) (z : List Bool)
    (S : AdaptiveAdversary 2 Unit Bool SepQ SepR SepView SepNetQ SepNetR) :
    Game.succProbability (adaptiveExec .adaptive sepIdealWO S sepEnv κ z).eval ≤ 1 / 2 := by
  have hbind : ∀ {α : Type} (p : PMF α) (f : α → PMF Bool),
      (∀ x, f x true ≤ (2 : ℝ≥0∞)⁻¹) → (p.bind f) true ≤ (2 : ℝ≥0∞)⁻¹ := fun p f hf => by
    rw [PMF.bind_apply]
    exact (tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (hf x) zero_le).trans
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ by norm_num]
  dsimp only [adaptiveExec, sepEnv]
  rw [Machine.eval_run_eq_bind_closeEval]
  refine hbind _ _ fun st₀ => ?_
  rw [Machine.runFrom_bind, Machine.runFrom_query, closeEval_bind, PMF.map_bind]
  refine hbind _ _ fun ⟨_, st₁⟩ => ?_
  rw [Machine.runFrom_bind, Machine.runFrom_query, closeEval_bind, PMF.map_bind]
  refine hbind _ _ fun ⟨r₁, st₂⟩ => ?_
  dsimp only
  rw [Machine.runFrom_bind, Machine.runFrom_query, closeEval_bind, PMF.map_bind]
  rcases st₂ with ⟨sS, rs⟩
  have hrew : ∀ {α : Type} {p₁ p₂ : ProbOracleComp OracleSpec.empty α} {f : α → PMF Bool},
      p₁ = p₂ → ((closeEval p₂).bind f) true ≤ 2⁻¹ → ((closeEval p₁).bind f) true ≤ 2⁻¹ :=
    fun h => h ▸ id
  refine hrew (adaptiveExecMachine_handle_inl_party .adaptive sepIdealWO S κ 0 () sS rs) ?_
  by_cases h0 : (0 : Fin 2) ∈ rs.corrupted
  · uc_norm [h0, ↓reduceIte]
    simp
  · cases hnet : rs.inner.outer.inner.inner.net
    · uc_norm [sepIdealWO, h0, hnet, Fin.val_zero, ↓reduceIte, composeAdaptive,
        toWriteOnceAdaptiveHybrid, AdaptiveHybridProtocol.withWriteOnce,
        DistributedHybridProtocol.toMachine, DistributedHybridProtocol.withInitRecord, sepIdeal,
        StateT.run, liftOwnParty_pure, recordOracleCoins, recordOracleCoinsFrom_pure]
      simp
    · uc_norm [sepIdealWO, h0, hnet, Fin.val_zero, ↓reduceIte, composeAdaptive,
        toWriteOnceAdaptiveHybrid, AdaptiveHybridProtocol.withWriteOnce,
        DistributedHybridProtocol.toMachine, DistributedHybridProtocol.withInitRecord, sepIdeal,
        StateT.run, liftOwnParty_bind, liftOwnParty_sample, liftOwnParty_pure, recordOracleCoins,
        recordOracleCoinsFrom_bind, recordOracleCoinsFrom_sample_unifFin,
        recordOracleCoinsFrom_pure]
      rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
      simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
      rcases r₁ with _ | (_ | rep) | _ <;>
        simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, zero_le]
      rcases firstLoggedCoin rep.current.outer.current.tape with _ | (_ | (_ | _)) <;> norm_num

/-- `sepEnv` achieves advantage at least `1 / 2` between `sepRealWO` and `sepIdealWO`. -/
theorem sep_advantage_ge_half (κ : ℕ) (z : List Bool)
    (S : AdaptiveAdversary 2 Unit Bool SepQ SepR SepView SepNetQ SepNetR) :
    (1 / 2 : ℝ≥0) ≤ adaptiveAdvantage .adaptive sepRealWO sepIdealWO
      (adaptiveDummyAdversary (fun _ => ∅) _ _) S sepEnv κ z := by
  have h2 : (Game.succProbability (adaptiveExec .adaptive sepIdealWO S sepEnv κ z).eval : ℝ) ≤
      1 / 2 := by simpa using NNReal.coe_le_coe.mpr (sep_ideal_succ_le_half κ z S)
  rw [adaptiveAdvantage, ← NNReal.coe_le_coe, Game.coe_advantage, sep_real_succ_eq_one,
    NNReal.coe_one, abs_of_nonneg (by linarith)]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  linarith

/-- Positive `.erasing` side: `sepReal` and `sepIdeal` achieve `0`-error emulation. -/
private example (mode : CorruptionMode) : AdaptiveEmulatesWithin mode
    (composeAdaptive (sepReal.toWriteOnceAdaptiveHybrid .erasing)
      (unitSub.toWriteOnceAdaptive .erasing))
    (composeAdaptive (sepIdeal.toWriteOnceAdaptiveHybrid .erasing)
      (unitSub.toWriteOnceAdaptive .erasing)) Polynomial.X (fun _ _ _ => 0) :=
  fun _ _ A pA hA => ⟨A, pA, hA, fun _ => by simp, fun Z _ _ κ z =>
    (congrArg (fun p => Game.advantage p _) (eval_erasing_eq mode A Z κ z)).trans_le (by simp)⟩

/-- Negative concrete side: `sepEnv` refutes `AdaptiveEmulatesWithin` below `1 / 2`. -/
private example (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hε : ε 1 3 κ < 1 / 2) :
    Game.succProbability (adaptiveExec .adaptive sepRealWO
        (adaptiveDummyAdversary (fun _ => ∅) _ _) sepEnv κ []).eval = 1 ∧
      (∀ S, Game.succProbability (adaptiveExec .adaptive sepIdealWO S sepEnv κ []).eval ≤ 1 / 2) ∧
      ¬ AdaptiveEmulatesWithin .adaptive sepRealWO sepIdealWO g ε := by
  refine ⟨sep_real_succ_eq_one κ [], sep_ideal_succ_le_half κ [], fun h => ?_⟩
  obtain ⟨S, _, _, _, hadv⟩ := h _ _ _ 1 (adaptiveDummyAdversary_polyBounded (fun _ => ∅) _ _)
  exact (sep_advantage_ge_half κ [] S).not_gt ((hadv sepEnv 3 sepEnv_polyBounded κ []).trans_lt hε)

/-- Negative asymptotic side: `.nonErasing` coin exposure refutes `AdaptiveEmulates`. -/
private example : ¬ AdaptiveEmulates .adaptive sepRealWO sepIdealWO := fun h => by
  obtain ⟨S, _, _, hadv⟩ := h _ _ _ 1 (adaptiveDummyAdversary_polyBounded (fun _ => ∅) _ _)
  obtain ⟨ν, hν, hbound⟩ := hadv 3
  obtain ⟨k, hk⟩ := ((hν 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))).exists
  simp only [pow_zero, one_mul] at hk
  exact (sep_advantage_ge_half k [] S).not_gt ((hbound sepEnv sepEnv_polyBounded k []).trans_lt hk)

end DistWriteOnceSepInternal

end Witnesses

end Cslib.Crypto.Protocols.UC
