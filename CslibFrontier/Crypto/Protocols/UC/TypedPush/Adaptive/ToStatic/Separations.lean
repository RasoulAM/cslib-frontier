/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.ToStatic
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.StaticBridge
import CslibFrontier.Crypto.Protocols.UC.TypedPush.ComponentSim
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Static-vs-Adaptive Separations and Exact `9`-Step Threshold in `UC.TypedPush`

Companion to `CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/ToStatic.lean`, lifting the
`2`-party `Unit`-view `.erasing` `= 1` separation (`UC.adaptLeakReal` vs. `UC.adaptLeakIdeal`)
into both `adaptiveTypedPushSystem` and `ucTypedPushSystem`, and the `1`-party `Bool`-view
`.erasing` `1 / 2` separation (`UC.staticVsAdaptReal` vs. `UC.staticVsAdaptIdeal`) into
`adaptiveTypedPushSystem`.

## Model and scope

All results are original library infrastructure (no cited theorem) in the statistical,
unbounded-local-computation, call-bounded, fixed-`n`-party, single-token push runtime and the
snapshot adaptive-corruption model of `UC.Adaptive` (wrapper-only embedded pull components, not
Canetti's PPT ITM UC model of [Canetti2020] and not native-push realizations). The `2`-party
`Unit`-view `.erasing` `= 1` separation witness relies on shared protocol state updated by
`onCorrupt` when party `0` is corrupted and read by honest party `1`; isolated per-party local
states are not covered by that witness.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_static_adaptLeak_eq`,
  `eval_run_ucTypedPushSystem_adaptLeak_eq`: unconditional all-fuel `0`-error static `Option Bool`
  equality (including timeout mass at `none`), reusing `StaticBridge` on the plain-UC side.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_adaptLeak_real`: exact
  `9`-step real execution threshold (timeout `none` below `9`, `some true` from `9` onward).
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_adaptiveTypedPushSystem_adaptLeak_ideal`:
  constant `false` output against every unbounded simulator `S` and every ideal fuel `fuel₂`.
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPush_adaptLeak_advantage_eq_one`,
  `ucTypedPush_static_and_not_adaptive_adaptLeak`: `= 1` adaptive separation against every
  unbounded simulator `S` and every ideal fuel `fuel₂` at `9 ≤ fuel₁`, paired with all-fuel
  `0`-error static `ucTypedPushGame` indistinguishability.
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPush_sepAdapt_advantage_eq_half`: exact
  `1 / 2` separation on `UC.staticVsAdaptReal` vs. `UC.staticVsAdaptIdeal` with separated fuels.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4.4 and 7.1–7.2:
  background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open Cslib.Crypto.Game.PRHL
open scoped NNReal

section Separations

private def adaptLeakStaticSim {AdvQ AdvR : Type}
    (A : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Unit Bool AdvQ AdvR) (κ : ℕ) :
    ComponentSim (adaptiveTypedPushSystem .static UC.adaptLeakReal A Z κ)
      (adaptiveTypedPushSystem .static UC.adaptLeakIdeal A Z κ) :=
  let htok : ∀ x, TokenRel (eSig₁ := adaptiveEnvSig 2 Unit Bool AdvQ AdvR)
      (nSig₁ := adaptiveNodeSig 2 Unit Bool Unit Unit Unit AdvQ AdvR)
      Eq (fun _ => Eq) x x := fun | .env _ => .env rfl | .node _ _ => .node rfl
  { RelDelivery := Eq
    RelInput := fun _ => Eq
    RelEnv := Eq
    RelNode
      | .adv => Eq
      | .proto => fun r₁ r₂ => r₁.corrupted = r₂.corrupted ∧ r₁.inner.2 = false
    start_rel := fun _ => rfl
    resume_rel := rfl
    env_init := rhl_pure rfl
    node_init
      | .adv => rhl_refl _ fun _ _ => rfl
      | .proto => by
        simp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp, adaptiveClosedProtoComp,
          UC.adaptiveRouter, UC.adaptLeakReal, UC.adaptLeakIdeal,
          UC.AdaptiveProtocol.applyInitialCorruptions, List.finRange_succ, List.finRange_zero,
          List.foldl_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        exact rhl_pure ⟨rfl, by simp⟩
    env_handle := fun hd hs => by
      subst hd; subst hs
      exact rhl_refl _ fun ⟨o, _⟩ _ => ⟨by cases o <;> [exact htok _; exact rfl], rfl⟩
    node_handle := by
      rintro (_ | _) ⟨p, m⟩ _ s₁ s₂ hx hs
      · subst hx; subst hs
        exact rhl_refl _ fun ⟨o, _⟩ _ =>
          ⟨by cases o <;> [exact htok _; exact trivial; exact trivial], rfl⟩
      · subst hx; obtain ⟨hC, hl⟩ := hs; rcases s₁ with ⟨⟨act0, leaked⟩, C₁, tr₁⟩
        dsimp only at hC hl; subst hC; subst hl
        cases p with
        | partyQuery => cases m with
          | party i _ =>
            dsimp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
              adaptiveClosedProtoComp, UC.adaptiveRouter, UC.adaptLeakReal, UC.adaptLeakIdeal,
              UC.AdaptiveProtocol.recordSnapshot, StateT.run]
            by_cases hi : i ∈ s₂.corrupted <;> fin_cases i <;>
              simp only [hi, ite_true, ite_false] <;> exact rhl_pure ⟨htok _, rfl, rfl⟩
          | status => exact rhl_pure ⟨htok _, rfl, rfl⟩
        | netQuery => cases m with
          | party i _ =>
            dsimp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
              adaptiveClosedProtoComp, UC.adaptiveRouter, UC.adaptLeakReal, UC.adaptLeakIdeal,
              UC.AdaptiveProtocol.recordSnapshot, StateT.run]
            by_cases hi : i ∈ s₂.corrupted <;> fin_cases i <;>
              simp only [hi, ite_true, ite_false] <;> exact rhl_pure ⟨htok _, rfl, rfl⟩
          | corrupt i =>
            dsimp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
              adaptiveClosedProtoComp, UC.adaptiveRouter, UC.adaptLeakReal, UC.adaptLeakIdeal,
              UC.AdaptiveProtocol.corruptionReport, StateT.run]
            by_cases hi : i ∈ s₂.corrupted <;> simp only [hi, ite_true, ite_false] <;>
              exact rhl_pure ⟨htok _, rfl, rfl⟩
          | net _ => exact rhl_pure ⟨htok _, rfl, rfl⟩ }

/-- Unconditional all-fuel `0`-error static `Option Bool` equality between `UC.adaptLeakReal` and
`UC.adaptLeakIdeal` in `adaptiveTypedPushSystem .static` (including timeout mass at `none`). -/
theorem eval_run_adaptiveTypedPushSystem_static_adaptLeak_eq {AdvQ AdvR : Type}
    (A : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem .static UC.adaptLeakReal A Z κ) z fuel).eval =
      (run (adaptiveTypedPushSystem .static UC.adaptLeakIdeal A Z κ) z fuel).eval :=
  eval_run_eq_of_componentSim (adaptLeakStaticSim A Z κ) z fuel

/-- Unconditional all-fuel `0`-error static `Option Bool` equality between
`UC.adaptLeakReal.toStatic` and `UC.adaptLeakIdeal.toStatic` in `ucTypedPushSystem` (reusing
`StaticBridge.eval_run_adaptiveTypedPushSystem_ofStatic`). -/
theorem eval_run_ucTypedPushSystem_adaptLeak_eq {AdvQ AdvR : Type}
    (A : UC.ExecAdversary 2 Unit Bool Unit Unit AdvQ AdvR) (C : Finset (Fin 2))
    (Z : UC.Environment 2 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (ucTypedPushSystem UC.adaptLeakReal.toStatic A C Z κ) z fuel).eval =
      (run (ucTypedPushSystem UC.adaptLeakIdeal.toStatic A C Z κ) z fuel).eval := by
  rw [← eval_run_adaptiveTypedPushSystem_ofStatic .static UC.adaptLeakReal A (fun _ => C) Z κ z
        fuel,
    ← eval_run_adaptiveTypedPushSystem_ofStatic .static UC.adaptLeakIdeal A (fun _ => C) Z κ z
        fuel]
  exact eval_run_adaptiveTypedPushSystem_static_adaptLeak_eq _ _ κ z fuel

/-! ### Exact `9`-step real execution of `UC.adaptLeakReal` -/

private abbrev adaptLeakD :=
  UC.adaptiveDummyAdversary (n := 2) (In := Unit) (Out := Bool) (View := Unit)
    (fun _ => ∅) Unit Unit

private abbrev adaptLeakSysR (κ : ℕ) :=
  adaptiveTypedPushSystem .adaptive UC.adaptLeakReal adaptLeakD UC.adaptLeakEnv κ

private abbrev adaptLeakCont1 :
    Unit → ProbOracleComp (UC.adaptiveExecSpec 2 Unit Bool
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit)) Bool := fun _ =>
  ProbOracleComp.query (spec := UC.adaptiveExecSpec 2 Unit Bool _ _) (.inr (.corrupt 0)) >>=
    fun _ => ProbOracleComp.query (spec := UC.adaptiveExecSpec 2 Unit Bool _ _)
      (.inl (.party 1 ())) >>= fun (out : Option Bool) => pure (out == some true)

private abbrev adaptLeakCont2 :
    UC.AdaptiveNetR Bool Unit Unit → ProbOracleComp (UC.adaptiveExecSpec 2 Unit Bool
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit)) Bool := fun _ =>
  ProbOracleComp.query (spec := UC.adaptiveExecSpec 2 Unit Bool _ _) (.inl (.party 1 ())) >>=
    fun (out : Option Bool) => pure (out == some true)

private abbrev adaptLeakCont3 :
    Option Bool → ProbOracleComp (UC.adaptiveExecSpec 2 Unit Bool
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit)) Bool := fun out =>
  pure (out == some true)

open SchedulerState in
/-- **Exact `9`-step threshold on `UC.adaptLeakReal`:** against `UC.adaptLeakEnv` and the dummy
adversary starting from `∅`, `adaptiveTypedPushSystem .adaptive` times out with probability `1`
for every `fuel < 9` and outputs `some true` with probability `1` for every `9 ≤ fuel` (sharper than
`ucPullBridgeFuel 3 1 = 13`). -/
theorem eval_run_adaptiveTypedPushSystem_adaptLeak_real (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem .adaptive UC.adaptLeakReal
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.adaptLeakEnv κ) z fuel).eval =
      PMF.pure (if 9 ≤ fuel then some true else none) := by
  let S := adaptLeakSysR κ
  let ts₈ := ((((((((initial z).stepEnv S.wiring (.emit .partyQuery (.party 0 ()))
    ).stepNode S.wiring .proto (.emit .partyReply (.party none))).stepEnv S.wiring (.emit .advQuery
      (.corrupt 0))).stepNode S.wiring .adv (.emit .netQuery (.corrupt 0))).stepNode S.wiring .proto
        (.emit .netReply (.corrupt (some ⟨(), none⟩)))).stepNode S.wiring .adv (.emit .advReply
          (.corrupt (some ⟨(), none⟩)))).stepEnv S.wiring (.emit .partyQuery (.party 1 ()))
            ).stepNode S.wiring .proto (.emit .partyReply (.party (some true)))
  let st₀ : SystemState S := ⟨none, fun i => PushRole.casesOn i (AdaptiveAdvState.idle PUnit.unit)
    ⟨(false, false), ∅, fun _ => [()]⟩⟩
  let st₈ : SystemState S := ⟨some ⟨.inl (.party 1 ()), adaptLeakCont3⟩, fun i => PushRole.casesOn i
    (AdaptiveAdvState.idle PUnit.unit) ⟨(true, true), {0}, fun _ => [(), (), ()]⟩⟩
  have h8 (f : ℕ) : runFrom S (f + 8) (initial z) st₀ = runFrom S f ts₈ st₈ := by
    rw [runFrom_succ_env_of_pure S (f + 7) rfl rfl rfl,
      runFrom_succ_node_of_pure S (f + 6) (i := .proto)
        (s' := ⟨(true, false), ∅, fun _ => [(), ()]⟩) rfl rfl
        (by simp [initial, typed_push_simps]) rfl,
      runFrom_succ_env_of_pure S (f + 5) (by simp [initial, typed_push_simps]) rfl rfl,
      runFrom_succ_node_of_pure S (f + 4) (i := .adv) (input := ⟨.advQuery, .corrupt 0⟩)
        (out := .emit .netQuery (.corrupt 0)) (s' := .waiting fun r => pure (r, ()))
        (by simp [initial, typed_push_simps]) rfl (by simp [initial, typed_push_simps])
        (by simp [typed_push_simps]
            rfl),
      runFrom_succ_node_of_pure S (f + 3) (i := .proto) (input := ⟨.netQuery, .corrupt 0⟩)
        (out := .emit .netReply (.corrupt (some ⟨(), none⟩)))
        (s' := ⟨(true, true), {0}, fun _ => [(), ()]⟩)
        (by simp [initial, typed_push_simps]) rfl (by simp [initial, typed_push_simps])
        (by simp [Function.update, SystemState.updateNode, S, adaptLeakSysR, UC.adaptLeakReal]
            rfl),
      runFrom_succ_node_of_pure S (f + 2) (i := .adv)
        (input := ⟨.netReply, .corrupt (some ⟨(), none⟩)⟩)
        (out := .emit .advReply (.corrupt (some ⟨(), none⟩))) (s' := .idle PUnit.unit)
        (by simp [initial, typed_push_simps]) rfl (by simp [initial, typed_push_simps])
        (by simp [typed_push_simps]
            rfl),
      runFrom_succ_env_of_pure S (f + 1) (by simp [initial, typed_push_simps]) rfl rfl,
      runFrom_succ_node_of_pure S f (i := .proto) (input := ⟨.partyQuery, .party 1 ()⟩)
        (out := .emit .partyReply (.party (some true)))
        (s' := ⟨(true, true), {0}, fun _ => [(), (), ()]⟩)
        (by simp [initial, typed_push_simps]) rfl (by simp [initial, typed_push_simps])
        (by simp only [S, adaptLeakSysR, UC.adaptLeakReal]
            rfl)]
    refine congrArg (runFrom S f ts₈) (congrArg (SystemState.mk _) (funext fun i => ?_))
    cases i with
    | adv => simp [Function.update, SystemState.updateNode]
             rfl
    | proto => exact Function.update_self _ _ _
  have hinit : (initSystem S).eval = PMF.pure st₀ := (eval_init_adaptiveTypedPushSystem ..).trans
    (by simp [S, adaptLeakSysR, adaptLeakD, UC.adaptiveDummyAdversary, Machine.id,
      UC.adaptiveRouter, UC.adaptLeakReal, UC.AdaptiveProtocol.applyInitialCorruptions,
      ProbComp.eval_pure, st₀])
  by_cases hf : 9 ≤ fuel
  · obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hf
    rw [ite_eq_left hf, eval_run, hinit, PMF.pure_bind, ← ProbComp.eval_map, show f' + 9 =
        (f' + 1) + 8 by omega, h8 (f' + 1), runFrom_succ_env_of_pure S f' (by simp [ts₈, initial,
        typed_push_simps]) rfl rfl, runFrom_of_output_isSome S f' (by simp [ts₈, typed_push_simps])]
    simp [ts₈, typed_push_simps, ProbComp.eval_pure]
  · rw [ite_eq_right hf]
    refine eval_run_eq_pure_none_of_le S z (fuel₂ := 8) (by omega) ?_
    rw [eval_run, hinit, PMF.pure_bind, ← ProbComp.eval_map, h8 0, runFrom_zero]
    simp [ts₈, initial, typed_push_simps, ProbComp.eval_pure]

/-! ### Unbounded-simulator, arbitrary-fuel `= 1` and `1 / 2` separations -/

private def adaptLeakIdealTokOk
    (tok : ActiveToken
      (adaptiveEnvSig 2 Unit Bool (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
      (adaptiveNodeSig 2 Unit Bool Unit Unit Unit
        (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))) : Prop :=
  match tok with
  | .env (.deliver ⟨.partyReply, .party o⟩) => o ≠ some true
  | _ => True

private abbrev adaptLeakIdealContOk
    (e : Option (AdaptiveEnvCont 2 Unit Bool (UC.AdaptiveNetQ 2 Unit Unit)
      (UC.AdaptiveNetR Bool Unit Unit))) : Prop :=
  e = none ∨
    e = some ⟨.inl (.party 0 ()), fun _ => adaptLeakCont1 ()⟩ ∨
    e = some ⟨.inr (.corrupt 0), adaptLeakCont2⟩ ∨
    e = some ⟨.inl (.party 1 ()), adaptLeakCont3⟩

private theorem adaptLeakIdeal_env_pres
    (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (ts : SchedulerState _ _)
    (st : SystemState (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S UC.adaptLeakEnv κ))
    (d) (o) (e') (ho : ts.output = none) (ht : ts.token = .env d)
    (htok : adaptLeakIdealTokOk ts.token) (hcont : adaptLeakIdealContOk st.env)
    (he : (o, e') ∈ ((adaptiveEnvComp UC.adaptLeakEnv κ).handle d st.env).eval.support) :
    (ts.stepEnv (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ).wiring o).output ≠ some true ∧
      adaptLeakIdealTokOk (ts.stepEnv (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
        UC.adaptLeakEnv κ).wiring o).token ∧ adaptLeakIdealContOk e' := by
  have htokD : ∀ o', adaptLeakIdealTokOk (.env (.deliver ⟨.partyReply, .party o'⟩)) →
      o' ≠ some true := fun _ h => h
  have pure_eq : ∀ {α β : Type} {a a' : α} {b b' : β},
      (a, b) ∈ (pure (a', b') : ProbComp (α × β)).eval.support → a = a' ∧ b = b' := fun h =>
    Prod.mk.inj ((ProbComp.eval_pure _ ▸ PMF.mem_support_pure_iff _ _).mp h)
  cases d with
  | start z =>
    rcases pure_eq he with ⟨rfl, rfl⟩
    exact ⟨by simp [typed_push_simps, ho], trivial, Or.inr (Or.inl rfl)⟩
  | resume =>
    rcases pure_eq he with ⟨rfl, rfl⟩
    exact ⟨by simp [typed_push_simps], htok, hcont⟩
  | deliver msg =>
    rcases msg with ⟨p, val⟩
    rcases hcont with hst | hst | hst | hst <;> rw [hst] at he
    all_goals
      cases p <;> [cases val; skip]
      all_goals
        rcases pure_eq he with ⟨rfl, rfl⟩
        exact ⟨by solve | simp [typed_push_simps] | simp [typed_push_simps, ho] |
            simp [typed_push_simps, htokD _ (ht ▸ htok)],
          by solve | exact trivial | exact htok,
          by solve | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
            exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))⟩

private theorem adaptLeakIdeal_node_pres
    (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (ts : SchedulerState _ _) (i : PushRole) (inp) (o) (s')
    (s : ((adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S UC.adaptLeakEnv κ).comp i).State)
    (ho : ts.output ≠ some true)
    (hs : (o, s') ∈ (((adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ).comp i).handle inp s).eval.support) :
    (ts.stepNode (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ).wiring i o).output ≠ some true ∧
      adaptLeakIdealTokOk (ts.stepNode (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
        UC.adaptLeakEnv κ).wiring i o).token := by
  rw [show (ts.stepNode _ i o).output = ts.output by cases o <;> rfl]
  refine ⟨ho, ?_⟩
  cases i with
  | adv => cases o with | yield | halt => trivial | emit p _ => cases p <;> trivial
  | proto =>
    rcases inp with ⟨_ | _, m⟩
    · cases m with
      | status =>
        supp_cases hs [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
          adaptiveClosedProtoComp, UC.adaptiveRouter]
        trivial
      | party j _ =>
        dsimp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp, adaptiveClosedProtoComp,
          UC.adaptiveRouter, UC.adaptLeakIdeal, UC.AdaptiveProtocol.recordSnapshot, StateT.run,
          Machine.closeProgram] at hs
        split_ifs at hs <;>
          simp only [OracleComp.interpret_pure, pure_bind] at hs <;>
          supp_cases hs <;>
          simp [adaptLeakIdealTokOk, AdaptivePartyR.ofSpec, ActiveToken.ofDest,
            adaptiveTypedPushSystem, execSystem, pushWiring]
    · supp_cases hs [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
        adaptiveClosedProtoComp]
      trivial

private theorem adaptLeakIdeal_step_pres
    (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (ts ts' : SchedulerState _ _)
    (st st' : SystemState (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S UC.adaptLeakEnv κ))
    (hInv : ts.output ≠ some true ∧ adaptLeakIdealTokOk ts.token ∧ adaptLeakIdealContOk st.env)
    (hm : (ts', st') ∈ (step (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ) ts st).eval.support) :
    ts'.output ≠ some true ∧ adaptLeakIdealTokOk ts'.token ∧ adaptLeakIdealContOk st'.env := by
  obtain ⟨ho, htok, hcont⟩ := hInv
  rcases hOut : ts.output with _ | v
  · rcases hT : ts.token with d | ⟨i, inp⟩
    · supp_cases hm [step, hOut, hT] with ⟨⟨o, e'⟩, he, rfl, rfl⟩
      exact adaptLeakIdeal_env_pres S κ ts st d o e' hOut hT htok hcont he
    · by_cases hH : i ∈ ts.halted
      · supp_cases hm [step, hOut, hT, ite_eq_left hH]
        exact ⟨by simp, trivial, hcont⟩
      · supp_cases hm [step, hOut, hT, ite_eq_right hH] with ⟨⟨o, s'⟩, hs, rfl, rfl⟩
        have hnp := adaptLeakIdeal_node_pres S κ ts i inp o s' _ ho hs
        exact ⟨hnp.1, hnp.2, hcont⟩
  · supp_cases hm [step, hOut]
    exact ⟨ho, htok, hcont⟩

/-- Against **every** (even unbounded, randomized) simulator `S` and **every** scheduler fuel
`fuel₂ : ℕ` (including `fuel₂ < ucPullBridgeFuel`), `UC.adaptLeakIdeal` with `UC.adaptLeakEnv`
outputs `false` with probability `1`. -/
theorem eval_exec_adaptiveTypedPushSystem_adaptLeak_ideal
    (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (z : List Bool) (fuel₂ : ℕ) :
    (exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S UC.adaptLeakEnv κ) z fuel₂).eval =
      PMF.pure false := by
  have hiter : ∀ (f : ℕ) ts st,
      (ts.output ≠ some true ∧ adaptLeakIdealTokOk ts.token ∧ adaptLeakIdealContOk st.env) →
      ∀ x ∈ (runFrom (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
        UC.adaptLeakEnv κ) f ts st).eval.support, x.1.output ≠ some true := fun f => by
    induction f with
    | zero =>
      intro ts st h x hx
      supp_cases hx [runFrom_zero]
      exact h.1
    | succ f ih =>
      intro ts st h x hx
      rw [runFrom_succ] at hx
      supp_cases hx with ⟨⟨ts₁, st₁⟩, h₁, h₂⟩
      exact ih ts₁ st₁ (adaptLeakIdeal_step_pres S κ ts ts₁ st st₁ h h₁) x h₂
  rw [eval_exec, Cslib.Probability.PMF.map_eq_pure_iff]
  rintro (_ | _ | _) hr
  · rfl
  · rfl
  · rw [eval_run, eval_init_adaptiveTypedPushSystem] at hr
    supp_cases hr with ⟨_, ⟨sA, _, sP, _, rfl⟩, x, hrun, hEq⟩
    exact absurd hEq (hiter fuel₂ _ _ ⟨by simp [SchedulerState.initial],
      by simp [SchedulerState.initial, adaptLeakIdealTokOk], by simp [adaptLeakIdealContOk]⟩
      x hrun)

/-- **Exact `= 1` adaptive separation in `UC.TypedPush`:** for **every** (even unbounded,
randomized) simulator `S`, every `κ`, every `z`, every `9 ≤ fuel₁`, and **every** ideal fuel
`fuel₂ : ℕ`, `UC.adaptLeakEnv` distinguishes `UC.adaptLeakReal` (with dummy adversary from `∅`) from
`(UC.adaptLeakIdeal, S)` with exact advantage `1`. -/
theorem adaptiveTypedPush_adaptLeak_advantage_eq_one
    (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (z : List Bool) {fuel₁ : ℕ} (hf₁ : 9 ≤ fuel₁) (fuel₂ : ℕ) :
    Game.advantage
      (exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakReal
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.adaptLeakEnv κ) z fuel₁).eval
      (exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
        UC.adaptLeakEnv κ) z fuel₂).eval = 1 := by
  have hreal : (exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakReal
      (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.adaptLeakEnv κ) z fuel₁).eval =
      PMF.pure true := by
    rw [eval_exec, eval_run_adaptiveTypedPushSystem_adaptLeak_real, ite_eq_left hf₁, PMF.pure_map]
    rfl
  rw [hreal, eval_exec_adaptiveTypedPushSystem_adaptLeak_ideal, Game.advantage_pure_true_left,
    Game.failProbability_eq, Game.succProbability_pure_false, tsub_zero]

/-- **Strict static-vs-adaptive separation in `UC.TypedPush`:** `UC.adaptLeakReal.toStatic` and
`UC.adaptLeakIdeal.toStatic` are `0`-error indistinguishable in `ucTypedPushGame` at **every**
scheduler fuel `fuel : ℕ → List Bool → ℕ` (for every static adversary `A`, corruption set
`test.corrupted`, and `Within`), yet in `adaptiveTypedPushGame .adaptive` no simulator `S` (even
unbounded) at any ideal fuel `fuel₂` can achieve error `< 1` at real fuel `9 ≤ fuel₁ κ z`. -/
theorem ucTypedPush_static_and_not_adaptive_adaptLeak :
    (∀ {AdvQ AdvR : Type} {Resource : Type*}
        (A : UC.ExecAdversary 2 Unit Bool Unit Unit AdvQ AdvR)
        (fuel : ℕ → List Bool → ℕ)
        (Within : ℕ → Resource → UC.UCTest 2 Unit Bool AdvQ AdvR → Prop),
      Game.IndistinguishableWithin
        (ucTypedPushGame UC.adaptLeakReal.toStatic A fuel)
        (ucTypedPushGame UC.adaptLeakIdeal.toStatic A fuel)
        Within (fun _ _ => 0)) ∧
    (∀ (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
          (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
        (fuel₁ fuel₂ : ℕ → List Bool → ℕ)
        (κ : ℕ) (z : List Bool) {ε : ℝ≥0},
      9 ≤ fuel₁ κ z → ε < 1 →
      ¬ (Game.advantage
          (adaptiveTypedPushGame .adaptive UC.adaptLeakReal
            (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) fuel₁ ⟨UC.adaptLeakEnv, z⟩ κ)
          (adaptiveTypedPushGame .adaptive UC.adaptLeakIdeal S fuel₂ ⟨UC.adaptLeakEnv, z⟩ κ) ≤
        ε)) :=
  ⟨fun A fuel _ _ _ test _ => by
      dsimp only [ucTypedPushGame, typedPushGame]
      rw [eval_exec, eval_exec, eval_run_ucTypedPushSystem_adaptLeak_eq A test.corrupted test.env _
        test.aux _, Game.advantage_self],
    fun S _ _ κ z _ hf₁ hε hle => by
      rw [adaptiveTypedPushGame, adaptiveTypedPushGame, typedPushGame, typedPushGame,
        adaptiveTypedPush_adaptLeak_advantage_eq_one S κ z hf₁ _] at hle
      exact not_le_of_gt hε hle⟩

/-- **Exact `1 / 2` adaptive separation on `UC.staticVsAdaptReal` vs. `UC.staticVsAdaptIdeal`:**
at real fuel `ucPullBridgeFuel 3 1 ≤ fuel₁` and ideal fuel `ucPullBridgeFuel 3 tS ≤ fuel₂` for any
simulator `S` with external query bound `tS`, `UC.sepAdaptEnv` achieves advantage exactly `1 / 2`.
-/
theorem adaptiveTypedPush_sepAdapt_advantage_eq_half
    (S : UC.AdaptiveAdversary 1 Unit Unit Unit Unit Bool
      (UC.AdaptiveNetQ 1 Unit Unit) (UC.AdaptiveNetR Unit Unit Bool))
    (κ : ℕ) (z : List Bool) {tS fuel₁ fuel₂ : ℕ}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) tS)
    (hf₁ : ucPullBridgeFuel 3 1 ≤ fuel₁) (hf₂ : ucPullBridgeFuel 3 tS ≤ fuel₂) :
    Game.advantage
      (exec (adaptiveTypedPushSystem .adaptive UC.staticVsAdaptReal
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.sepAdaptEnv κ) z fuel₁).eval
      (exec (adaptiveTypedPushSystem .adaptive UC.staticVsAdaptIdeal S UC.sepAdaptEnv κ) z
        fuel₂).eval = 1 / 2 := by
  have hZ : ProbOracleComp.IsQueryBounded (UC.sepAdaptEnv κ z) 3 := by
    simpa only [Polynomial.eval_C] using
      (UC.sepAdaptEnv_polyBounded κ z).of_le fun q => by cases q <;> simp
  have hD : ∀ q s, ProbOracleComp.IsQueryBounded
      ((((UC.adaptiveDummyAdversary (n := 1) (In := Unit) (Out := Unit) (View := Bool)
        (fun _ => ∅) Unit Unit).machine κ).handle q).run s) 1 :=
    fun _ _ => (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
  rw [eval_exec_adaptiveTypedPushSystem .adaptive UC.staticVsAdaptReal _ _ κ z hZ hD hf₁,
    eval_exec_adaptiveTypedPushSystem .adaptive UC.staticVsAdaptIdeal S _ κ z hZ hS hf₂]
  exact UC.adaptiveAdvantage_sepAdapt_eq_half S κ z

end Separations

/-! ### Closed non-vacuous witnesses -/

private example :
    let D := UC.adaptiveDummyAdversary (n := 2) (In := Unit) (Out := Bool) (View := Unit)
      (fun _ => ∅) Unit Unit
    (run (adaptiveTypedPushSystem .adaptive UC.adaptLeakReal D UC.adaptLeakEnv 0) [] 8).eval =
      PMF.pure none ∧
    Game.advantage
      (adaptiveTypedPushGame .adaptive UC.adaptLeakReal D (fun _ _ => 9) ⟨UC.adaptLeakEnv, []⟩ 0)
      (adaptiveTypedPushGame .adaptive UC.adaptLeakIdeal D (fun _ _ => 0) ⟨UC.adaptLeakEnv, []⟩ 0)
      = 1 :=
  ⟨by rw [eval_run_adaptiveTypedPushSystem_adaptLeak_real]; norm_num,
    adaptiveTypedPush_adaptLeak_advantage_eq_one _ 0 [] le_rfl 0⟩

private example :
    ∃ S_st : UC.ExecAdversary 2 Unit Bool Unit Unit
        (UC.RoutedNetQ 2 Unit Unit) (UC.RoutedNetR Bool Unit),
      (∀ κ C', (S_st κ C').IsBounded (Polynomial.X.eval (κ + 1))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame UC.adaptLeakReal.toStatic
          (fun _ _ => Machine.id _) (fun _ _ => ucPullBridgeFuel 3 1))
        (ucTypedPushGame UC.adaptLeakIdeal.toStatic S_st (fun κ _ => ucPullBridgeFuel 3 (κ + 1)))
        (fun κ (_ : Unit) test => UC.ucWithinCalls κ 3 test) (fun _ _ => 0) := by
  have hst : UC.AdaptiveEmulatesWithin .static UC.adaptLeakReal UC.adaptLeakIdeal
      Polynomial.X (fun _ _ _ => 0) := fun _ _ A pA hA =>
    ⟨A, pA, hA, fun κ => by simp only [Polynomial.eval_X]; omega, fun Z _ _ κ z => by
      rw [UC.adaptiveAdvantage, UC.adaptiveExec_static_adaptLeak_eq]
      exact (Game.advantage_self _).le⟩
  exact adaptiveEmulatesWithin_to_ucTypedPush_of_unitErasing rfl hst (fun _ _ => Machine.id _)
    (fun _ => 1) (fun _ _ => ⟨.pure _ 1, fun _ _ => (OracleComp.isCostBounded_map_iff ..).mpr
      (.query _)⟩) (fun _ _ => 3) (fun _ _ _ hw => hw) (fun _ _ _ _ => le_rfl)
    (fun κ _ _ _ => by simp only [Polynomial.eval_X]; exact le_rfl)

end Cslib.Crypto.Protocols.UC.TypedPush
