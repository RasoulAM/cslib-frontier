/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete

/-!
# Exact Fuel-Timeout Sharpness for Typed-Push String OT

Original library infrastructure (independent formulation; no cited quantitative theorem, zero
computational hardness assumptions) instantiating the protocol-independent `bZ`-query probe
`repeatPushProbeEnv` of `CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean` at
`stringOTProtocol` against `fotFixedLen` (with both `stringOTSim` and computable `stringOTSimWord`)
in `ucTypedPushSystem`, for every `bZ : ℕ`.

* **Real run slower than the ideal run:** on a routed party query `.inl p`, the real run
  (`dummyAdversary`) takes `4` steps per query while both simulators answer without a network query
  and take `2`. The exact completion thresholds are `ucPullBridgeFuel bZ 1 = 4 * bZ + 1` and
  `ucPullBridgeFuel bZ 0 = 2 * bZ + 1`, so the advantage is `1` for every
  `fuelR < ucPullBridgeFuel bZ 1` and `fuelI ≥ ucPullBridgeFuel bZ 0` (including equal fuel `4 * bZ`
  for all `bZ ≥ 1`).
* **Ideal-side `ucPullBridgeFuel bZ 1` lower bound when `0 ∉ C ∨ 1 ∉ C`:** on
  `.inr (.sub 0 (.inr .query))`, both simulators make one `queryIdealStatus` hop per query. The
  exact completion threshold is `ucPullBridgeFuel bZ 1` (matching `stringOTSimExtQueries 0 {1} = 1`
  when `C = {1}` and `len k = 0`), and the advantage is `1` against any real run with
  `fuelR ≥ ucPullBridgeFuel bZ 1` whenever `fuelI < ucPullBridgeFuel bZ 1`.

The real-side threshold `ucPullBridgeFuel bZ 1` is `eval_run_repeatPushProbeEnv_dummy`, which holds
for every protocol and every query.

## Main results

* `stringOT_typedPush_real_fuel_sharpness`: exact `ucPullBridgeFuel bZ 0` ideal threshold on every
  `.inl p` probe, and advantage `1` below the real threshold `ucPullBridgeFuel bZ 1`, for all `C`
  and `bZ`.
* `stringOT_typedPush_ideal_fuel_sharpness`: exact `ucPullBridgeFuel bZ 1` ideal threshold on the
  `sub 0 .query` probe, and advantage `1` below it, for all `C` with `0 ∉ C ∨ 1 ∉ C` and all `bZ`.

## Scope and model boundary

Applies strictly to embedded pull-model wrappers in `ucTypedPushSystem` (not native `PushComponent`
or `EnvComponent` participants, and not ITM UC [Canetti2020]). For `C ∈ {∅, {0}}` and
`(C = {1}, len k > 0)`, the `2`/`3`/`4`-query simulator branches require prior state setup and fire
at most once per run, so from the initial state `ucPullBridgeFuel bZ 1` is proved sharp on the
`sub 0 .query` probe while the higher `stringOTSimExtQueries` thresholds remain sufficient upper
bounds rather than tight from `{}`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOT
open Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

private theorem advantage_eq_one_of_timeout {e₁ e₂ : PortSig}
    {n₁ n₂ : PushRole → PortSig} {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂}
    {z : List Bool} {f₁ f₂ : ℕ} (h₁ : (run S₁ z f₁).eval = PMF.pure none)
    (h₂ : (run S₂ z f₂).eval = PMF.pure (some true)) :
    Game.advantage (exec S₁ z f₁).eval (exec S₂ z f₂).eval = 1 :=
  advantage_typedPushGame_of_eval_run_eq_pure h₁ h₂

private theorem eval_run_ideal_subQuery (len : ℕ → ℕ) (C : Finset (Fin 2))
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) (bZ κ : ℕ) (z : List Bool)
    (hS : ∀ sA, ∃ f : OTStatus → _ × (S κ C).State,
      ((S κ C).handle (.inr (.sub 0 (.inr .query)))).run sA =
        queryIdealStatus >>= fun st => pure (f st)) :
    let SI := ucTypedPushSystem (fotFixedLen len).toProtocol S C
      (repeatPushProbeEnv (.inr (.sub 0 (.inr .query))) bZ) κ
    (∀ f, f < ucPullBridgeFuel bZ 1 → (run SI z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (run SI z f).eval = PMF.pure (some true)) := by
  refine eval_run_repeatPushProbeEnv_of_forward _ S C _ κ z bZ (fun _ _ => True)
    (fun _ _ _ _ => trivial) fun sA _ _ => ?_
  obtain ⟨f, hf⟩ := hS sA
  refine ⟨.inr .query, fun r => (match r with
    | .inr (.status st) => pure st
    | _ => pure ⟨false, false, false, false⟩) >>= fun st => pure (f st), ?_, ?_⟩
  · rw [hf]
    simp only [queryIdealStatus, bind_assoc]
    rfl
  · rintro ⟨_ | (_ | _), _⟩ _ <;> exact ⟨_, _, rfl, trivial⟩

/-- Exact `bZ`-query fuel-timeout sharpness on a routed party query: for every `p`, `len`, `C`,
`bZ`, `κ`, and `z`, both `stringOTSim` and `stringOTSimWord` answer `repeatPushProbeEnv (.inl p) bZ`
without network hops, timing out below `ucPullBridgeFuel bZ 0` and returning `some true` from there
on, whereas the real run needs `ucPullBridgeFuel bZ 1` steps. Hence every
`fuelR < ucPullBridgeFuel bZ 1` and `fuelI ≥ ucPullBridgeFuel bZ 0` (including equal fuel `4 * bZ`
for all `bZ ≥ 1`) gives maximal advantage `1`, even when `0 ∈ C ∨ 1 ∉ C`. -/
theorem stringOT_typedPush_real_fuel_sharpness (len : ℕ → ℕ) (C : Finset (Fin 2))
    (p : Fin 2 × OTInput (List Bool)) (bZ κ : ℕ) (z : List Bool) :
    let Z := repeatPushProbeEnv (.inl p) bZ
    let SR := ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ
    let SI := ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) C Z κ
    let SIw := ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ
    (∀ f, f < ucPullBridgeFuel bZ 0 →
        (run SI z f).eval = PMF.pure none ∧ (run SIw z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f →
        (run SI z f).eval = PMF.pure (some true) ∧ (run SIw z f).eval = PMF.pure (some true)) ∧
      ∀ fuelR fuelI, fuelR < ucPullBridgeFuel bZ 1 → ucPullBridgeFuel bZ 0 ≤ fuelI →
        Game.advantage (exec SR z fuelR).eval (exec SI z fuelI).eval = 1 ∧
          Game.advantage (exec SR z fuelR).eval (exec SIw z fuelI).eval = 1 := by
  intro Z SR SI SIw
  have hR := (eval_run_repeatPushProbeEnv_dummy (stringOTProtocol len) C (.inl p) κ z bZ).1
  have hI := eval_run_repeatPushProbeEnv_of_reply (fotFixedLen len).toProtocol (stringOTSim len) C
    (.inl p) κ z bZ fun _ => ⟨_, _, rfl⟩
  have hIw := eval_run_repeatPushProbeEnv_of_reply (fotFixedLen len).toProtocol
    (stringOTSimWord len) C (.inl p) κ z bZ fun _ => ⟨_, _, rfl⟩
  exact ⟨fun f hf => ⟨hI.1 f hf, hIw.1 f hf⟩, fun f hf => ⟨hI.2 f hf, hIw.2 f hf⟩,
    fun fR fI hfR hfI => ⟨advantage_eq_one_of_timeout (hR fR hfR) (hI.2 fI hfI),
      advantage_eq_one_of_timeout (hR fR hfR) (hIw.2 fI hfI)⟩⟩

/-- Exact `bZ`-query ideal-side `ucPullBridgeFuel bZ 1` lower bound whenever at least one party is
honest (`0 ∉ C ∨ 1 ∉ C`): on `repeatPushProbeEnv (.inr (.sub 0 (.inr .query))) bZ`, both
`stringOTSim` and `stringOTSimWord` issue one `queryIdealStatus` hop per query, timing out with
probability `1` below `ucPullBridgeFuel bZ 1` and returning `some true` from there on (matching
`stringOTSimExtQueries 0 {1} = 1` when `C = {1}` and `len κ = 0`), yielding advantage `1` against
any real run with `fuelR ≥ ucPullBridgeFuel bZ 1`. -/
theorem stringOT_typedPush_ideal_fuel_sharpness (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∉ C) (bZ κ : ℕ) (z : List Bool) :
    let Z := repeatPushProbeEnv (.inr (.sub 0 (.inr .query))) bZ
    let SR := ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ
    let SI := ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) C Z κ
    let SIw := ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ
    (∀ f, f < ucPullBridgeFuel bZ 1 →
        (run SI z f).eval = PMF.pure none ∧ (run SIw z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f →
        (run SI z f).eval = PMF.pure (some true) ∧ (run SIw z f).eval = PMF.pure (some true)) ∧
      ∀ fuelR fuelI, ucPullBridgeFuel bZ 1 ≤ fuelR → fuelI < ucPullBridgeFuel bZ 1 →
        Game.advantage (exec SR z fuelR).eval (exec SI z fuelI).eval = 1 ∧
          Game.advantage (exec SR z fuelR).eval (exec SIw z fuelI).eval = 1 := by
  intro Z SR SI SIw
  have hcond : (decide (0 < stringOTCount len κ) &&
      (decide ((0 : Fin 2) ∉ C) || decide ((1 : Fin 2) ∉ C))) = true := by
    simp [stringOTCount_pos len κ, hC]
  have hR := (eval_run_repeatPushProbeEnv_dummy (stringOTProtocol len) C
    (.inr (.sub 0 (.inr .query))) κ z bZ).2
  have hI := eval_run_ideal_subQuery len C (stringOTSim len) bZ κ z fun _ => ⟨_, by
    simp only [stringOTSim, StateT.run, hcond, ↓reduceIte]
    rfl⟩
  have hIw := eval_run_ideal_subQuery len C (stringOTSimWord len) bZ κ z fun _ => ⟨_, by
    simp only [stringOTSimWord, simHandleWord, StateT.run, hcond, ↓reduceIte]
    rfl⟩
  exact ⟨fun f hf => ⟨hI.1 f hf, hIw.1 f hf⟩, fun f hf => ⟨hI.2 f hf, hIw.2 f hf⟩,
    fun fR fI hfR hfI =>
      ⟨(Game.advantage_comm _ _).trans (advantage_eq_one_of_timeout (hI.1 fI hfI) (hR fR hfR)),
        (Game.advantage_comm _ _).trans (advantage_eq_one_of_timeout (hIw.1 fI hfI) (hR fR hfR))⟩⟩

end Cslib.Crypto.Protocols.UC.TypedPush

end
