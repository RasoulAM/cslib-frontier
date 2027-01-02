/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.DynExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.TypedPush.Budgets
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.TypedPush.Sharpness
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.WordExecCut
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.ExecCutShared
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Tactic.RealizePPT

/-!
# Typed-Push (`UC.TypedPush`) Lift of UC Fixed-Length String OT

Original library infrastructure (independent formulation; no cited quantitative theorem, zero
computational hardness assumptions) lifting the unconditional two-party, static-corruption
bit-OT-to-string-OT constructions in `CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/`
(`stringOTProtocol`, `stringOTWordProtocol`, and `dynStringOTWordProtocol`, with simulators
`stringOTSim`, `stringOTSimWord`, `dynHybridSimWord`, and `dynStringOTWordSim`) into the statically
typed three-role pull-to-push bridge `ucTypedPushSystem` (`TypedPush.PullBridge`,
`TypedPush.PullBridgeConcrete`, `TypedPush.Concrete`).

This top-level module re-exports `StringOT.TypedPush.Budgets` (constant `2`-call sampling budgets,
exact `stringOTSimExtQueries`, and word-state and simulator `run` equivalences) and
`StringOT.TypedPush.Sharpness` (exact `bZ`-query fuel-timeout sharpness on `repeatPushProbeEnv`),
and adds the concrete, composed, asymptotic,
`Profile.execCut`, closed strict-PPT (`IsPPT`), honest-run completion, and impossibility lifts,
plus closed inline non-vacuity and boundary witnesses.

## Main definitions

The only public definition, `stringOTSimExtQueries`, lives in `StringOT.TypedPush.Budgets` and is
re-exported here.

## Main results

* `stringOT_typedPush_callBounded`, `stringOTWord_typedPush_dummy_execCut`,
  `stringOTWord_typedPush_admissible_execCut`, `dynStringOTWord_typedPush_admissible_execCut`,
  `dynStringOTWord_multiSession_typedPush_admissible_execCut`,
  `isPPT_real_exec_stringOTWord_typedPush_execCut`,
  `isPPT_ideal_exec_stringOTSimWord_typedPush_execCut`,
  `isPPT_ideal_exec_stringOTWord_typedPush_execCut`: asymptotic call-bounded, `Profile.execCut`, and
  closed uniform strict-PPT (`IsPPT`) output-law lifts with separate real and ideal fuels.
* `eval_exec_stringOT_dummy_typedPush_eq_of_not_corruptReceiver`,
  `eval_exec_stringOT_typedPush_eq_of_not_corruptReceiver`,
  `stringOT_exact_dummy_typedPush_indistinguishableWithin`,
  `stringOT_exact_typedPush_indistinguishableWithin`,
  `stringOT_dummy_typedPush_indistinguishableWithin`, `stringOT_typedPush_indistinguishableWithin`,
  `stringOT_exact_compose_typedPush_indistinguishableWithin`,
  `stringOT_compose_typedPush_indistinguishableWithin`,
  `stringOT_exact_composeDyn_dummy_typedPush_indistinguishableWithin`,
  `stringOT_composeDyn_dummy_typedPush_indistinguishableWithin`,
  `stringOT_composeDyn_typedPush_indistinguishableWithin`,
  `eval_exec_dynStringOTWord_multiSession_dummy_typedPush_eq_of_not_corruptReceiver`,
  `dynStringOTWord_multiSession_dummy_typedPush_indistinguishableWithin`: exact zero-error
  (`0 ∈ C ∨ 1 ∉ C`) and concrete statistical (`(2 : ℝ≥0)⁻¹ ^ (k + 1)`) single-session, `UC.compose`,
  `composeDyn`, and `dynStringOTWordProtocol` lifts.
* `eval_run_stringOTHonestEnv_typedPush`,
  `not_stringOT_corruptReceiver_typedPush_indistinguishableWithin_of_lt`,
  `not_stringOT_typedPush_indistinguishableWithin_of_fuel_lt`: honest-run completion, universal
  corrupted-receiver `(1 / 3) * (3 / 4) ^ (3 * k + 9)` lower bound on two explicit tests, and
  fuel-deficit refutation of non-trivial `ucTypedPushGame` bounds.

## Scope and model boundary

Wrapper-only: every theorem quantifies strictly over embedded pull-model wrappers (`ucProtoComp`,
`ucAdvComp`, `ucEnvComp`) in `ucTypedPushSystem`, not arbitrary native `PushComponent` adversaries
or `EnvComponent` environments, and claims no equivalence with polynomial-time ITM UC
[Canetti2020]. Inherits the fixed two-party (`Fin 2`), static-corruption (`C : Finset (Fin 2)`),
dynamic-SID ideal `fot Bool`-hybrid model of `StringOT.Protocol`, including the inline authenticated
`0 -> 1` ciphertext channel (`readCipher` / `deliverCipher` on `StringOTNetQ`, not factored over
`fauth`) and the `Unit` outer network port of `dynStringOTForward`. `stringOTSim` is
`noncomputable` (statistical, unbounded-local-computation model); `stringOTSimWord` is computable
and uniform strict PPT when `len` is unary polynomial-time computable. Single-session and
`UC.compose` concrete lifts need only external-query bounds; `composeDyn` and `dynStringOTWord`
statistical lifts inherit `ucWithinCalls` / `Machine.IsBounded` for `ucAbsorbBound` while scaling
`dynHybridSim` fuel by `max (stringOTSimExtQueries (len k) C) 1`. Because `dynStringOTWordSim` is
non-exposed in `StringOT.DynWordRealize`, its `multiSession` lifts use the published `35`-call bound
(`dynStringOTWordSim_polyBounded`). `Profile.execCut` lifts retain `AdversaryRequestCostBounded` and
polynomial-time unary `WordInterface.requestCost` bounds on general adversaries and environments
(the single-session dummy lift covers every strict-PPT environment), and `Computational.Close`
quantifies over uniform strict-PPT auxiliary-input samplers. The `IsPPT` theorems transfer closed
output laws via `eval_exec_ucTypedPushSystem`, not a Turing machine executing the push scheduler
directly. For `stringOTHonestEnv`, `ucPullBridgeFuel (N + 5) 1` and `ucPullBridgeFuel (N + 5) 2`
are sufficient rather than minimal (its three direct party queries take `2` steps each, not `4`).

## References

* [G. Brassard, C. Crepeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987].
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2, 4, and 6.1.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], Section 3.
* [C. Crepeau, *Equivalence Between Two Flavours of Oblivious Transfers*][Crepeau1988].
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC.StringOT
open scoped NNReal

private theorem sim_extQB (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTSim len κ C).IsExtQueryBounded (stringOTSimExtQueries (len κ) C) :=
  (stringOTSim_isExtQueryBounded_iff len κ C _).mpr le_rfl

private theorem simWord_extQB (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTSimWord len κ C).IsExtQueryBounded (stringOTSimExtQueries (len κ) C) :=
  (stringOTSimWord_isExtQueryBounded_iff len κ C _).mpr le_rfl

private theorem dynSim_extQB (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (dynStringOTWordSim SID len κ C).IsExtQueryBounded 35 :=
  (by simpa only [Polynomial.eval_ofNat] using
    dynStringOTWordSim_polyBounded SID len κ C : Machine.IsBounded _ 35).isExtQueryBounded

/-! ### 1. Exact zero-error, concrete statistical, and composition lifts -/

/-- Exact `PMF Bool` equality for `stringOTProtocol len` (`dummyAdversary`) vs. `fotFixedLen len`
(`stringOTSim len`) in `ucTypedPushSystem` whenever `0 ∈ C ∨ 1 ∉ C` (`∅`, `{0}`, `{0, 1}`). -/
theorem eval_exec_stringOT_dummy_typedPush_eq_of_not_corruptReceiver (len : ℕ → ℕ)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) {bZ fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuelR : ucPullBridgeFuel bZ 1 ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (stringOTSimExtQueries (len κ) C) ≤ fuelI) :
    (exec (ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ) z fuelR).eval =
      (exec (ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) C Z κ)
        z fuelI).eval := by
  rw [eval_exec_ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z hZ
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z hZ
      (sim_extQB len κ C) hfuelI,
    eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len hC]

/-- Exact `PMF Bool` equality for `stringOTProtocol len` vs. `fotFixedLen len` against any
`tA`-external-query-bounded adversary `A` whenever `0 ∈ C ∨ 1 ∉ C`, with separate real and ideal
`ucPullBridgeFuel` thresholds. -/
theorem eval_exec_stringOT_typedPush_eq_of_not_corruptReceiver {AdvQ AdvR : Type} (len : ℕ → ℕ)
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * stringOTSimExtQueries (len κ) C) ≤ fuelI) :
    (exec (ucTypedPushSystem (stringOTProtocol len) A C Z κ) z fuelR).eval =
      (exec (ucTypedPushSystem (fotFixedLen len).toProtocol (compSim (stringOTSim len) A) C Z κ)
        z fuelI).eval := by
  rw [eval_exec_ucTypedPushSystem (stringOTProtocol len) A C Z κ z hZ hA hfuelR,
    eval_exec_ucTypedPushSystem (fotFixedLen len).toProtocol (compSim (stringOTSim len) A) C Z κ z
      hZ (hA.comp (sim_extQB len κ C)) hfuelI,
    exec_eq_exec_dummy, exec_compSim,
    eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len hC]

/-- Exact `0`-error dummy `ucTypedPushGame` lift whenever `Within` enforces `0 ∈ C ∨ 1 ∉ C`,
requiring only external-query bounds on the environment. -/
theorem stringOT_exact_dummy_typedPush_indistinguishableWithin {Resource : Type*} (len : ℕ → ℕ)
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hC : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted)
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (stringOTSimExtQueries (len κ) test.corrupted) ≤
        fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (stringOTProtocol len) (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fotFixedLen len).toProtocol (stringOTSim len) fuelI)
      Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin (stringOT_exact_dummy_indistinguishableWithin len hC)
    (fun κ r t hw => ⟨bZ κ r, 1, hZ κ r t hw, Machine.isExtQueryBounded_id _, hfuelR κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, _, hZ κ r t hw, sim_extQB len κ _, hfuelI κ r t hw⟩)

/-- Exact `0`-error general-adversary `ucTypedPushGame` lift whenever `Within` enforces
`0 ∈ C ∨ 1 ∉ C`, requiring only external-query bounds on `A` and `Z`. -/
theorem stringOT_exact_typedPush_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (len : ℕ → ℕ)
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR)
    {tA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hC : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted)
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ * stringOTSimExtQueries (len κ) test.corrupted) ≤
        fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (stringOTProtocol len) A fuelR)
      (ucTypedPushGame (fotFixedLen len).toProtocol (compSim (stringOTSim len) A) fuelI)
      Within (fun _ _ => 0) := fun κ r test hw => by
  simp only [ucTypedPushGame, typedPushGame,
    eval_exec_stringOT_typedPush_eq_of_not_corruptReceiver len A (hC κ r test hw) test.env κ
      test.aux (hZ κ r test hw) (hA κ test.corrupted) (hfuelR κ r test hw) (hfuelI κ r test hw),
    Game.advantage_self, le_rfl]

/-- Unconditional concrete dummy `ucTypedPushGame` realization within `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` across
all static corruption sets `C : Finset (Fin 2)`, using only external-query bounds on `Z`. -/
theorem stringOT_dummy_typedPush_indistinguishableWithin {Resource : Type*} (len : ℕ → ℕ)
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (stringOTSimExtQueries (len κ) test.corrupted) ≤
        fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (stringOTProtocol len) (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fotFixedLen len).toProtocol (stringOTSim len) fuelI)
      Within (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ucTypedPushGame_indistinguishableWithin (stringOT_dummy_indistinguishableWithin len)
    (fun κ r t hw => ⟨bZ κ r, 1, hZ κ r t hw, Machine.isExtQueryBounded_id _, hfuelR κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, _, hZ κ r t hw, sim_extQB len κ _, hfuelI κ r t hw⟩)

/-- Unconditional concrete general-adversary `ucTypedPushGame` realization within
`(2 : ℝ≥0)⁻¹ ^ (κ + 1)` across all static corruption sets `C : Finset (Fin 2)`, using only
external-query bounds on `A` and `Z` and separate `ucPullBridgeFuel` schedules. -/
theorem stringOT_typedPush_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (len : ℕ → ℕ)
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR)
    {tA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ * stringOTSimExtQueries (len κ) test.corrupted) ≤
        fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (stringOTProtocol len) A fuelR)
      (ucTypedPushGame (fotFixedLen len).toProtocol (compSim (stringOTSim len) A) fuelI)
      Within (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ucTypedPushGame_indistinguishableWithin
    (compSim_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A
      (fun _ _ _ _ => trivial)
      (stringOT_dummy_indistinguishableWithin len (Within := fun _ _ _ => True)))
    (fun κ r t hw => ⟨bZ κ r, tA κ, hZ κ r t hw, hA κ _, hfuelR κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, _, hZ κ r t hw, (hA κ _).comp (sim_extQB len κ _), hfuelI κ r t hw⟩)

/-- Exact `0`-error single-session `UC.compose` lift into `ucTypedPushGame` whenever `Within`
enforces `0 ∈ C ∨ 1 ∉ C`, using only external-query bounds on `A` and `Z` and ideal fuel
`ucPullBridgeFuel (bZ κ r) (tA κ * max (stringOTSimExtQueries (len κ) C) 1)`. -/
theorem stringOT_exact_compose_typedPush_indistinguishableWithin
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*} (len : ℕ → ℕ)
    (ρ : HybridProtocol 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    (A : ExecAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) AdvQ AdvR)
    {tA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource → UCTest 2 In Out AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hC : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted)
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ * max (stringOTSimExtQueries (len κ) test.corrupted) 1) ≤
        fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (UC.compose ρ (stringOTProtocol len)) A fuelR)
      (ucTypedPushGame (UC.compose ρ (fotFixedLen len).toProtocol)
        (compSim (hybridSim (stringOTSim len)) A) fuelI)
      Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    (compose_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A hC
      (stringOT_exact_dummy_indistinguishableWithin len (fun _ _ _ h => h)))
    (fun κ r t hw => ⟨bZ κ r, tA κ, hZ κ r t hw, hA κ _, hfuelR κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, _, hZ κ r t hw,
      (hA κ _).comp (hybridSim_isExtQueryBounded (sim_extQB len κ _)), hfuelI κ r t hw⟩)

/-- Unconditional single-session `UC.compose` lift into `ucTypedPushGame` within
`(2 : ℝ≥0)⁻¹ ^ (κ + 1)`, using only external-query bounds on `A` and `Z` and ideal fuel
`ucPullBridgeFuel (bZ κ r) (tA κ * max (stringOTSimExtQueries (len κ) C) 1)`. -/
theorem stringOT_compose_typedPush_indistinguishableWithin
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*} (len : ℕ → ℕ)
    (ρ : HybridProtocol 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    (A : ExecAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) AdvQ AdvR)
    {tA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource → UCTest 2 In Out AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ * max (stringOTSimExtQueries (len κ) test.corrupted) 1) ≤
        fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (UC.compose ρ (stringOTProtocol len)) A fuelR)
      (ucTypedPushGame (UC.compose ρ (fotFixedLen len).toProtocol)
        (compSim (hybridSim (stringOTSim len)) A) fuelI)
      Within (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ucTypedPushGame_indistinguishableWithin
    (compose_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A
      (fun _ _ _ _ => trivial)
      (stringOT_dummy_indistinguishableWithin len (Within := fun _ _ _ => True)))
    (fun κ r t hw => ⟨bZ κ r, tA κ, hZ κ r t hw, hA κ _, hfuelR κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, _, hZ κ r t hw,
      (hA κ _).comp (hybridSim_isExtQueryBounded (sim_extQB len κ _)), hfuelI κ r t hw⟩)

/-- Exact `0`-error dynamic multi-session (`composeDyn`) dummy lift into `ucTypedPushGame` whenever
`Within` enforces `StaticDynRouterWithin ρ` and `0 ∈ C ∨ 1 ∉ C`, with ideal fuel
`ucPullBridgeFuel (bZ κ b) (max (stringOTSimExtQueries (len κ) C) 1)`. -/
theorem stringOT_exact_composeDyn_dummy_typedPush_indistinguishableWithin
    {SID In Out NetQ NetR : Type} [DecidableEq SID] (len : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    {Within : ℕ → ℕ → UCTest 2 In Out
      (RoutedNetQ 2 In (DynNetQ SID NetQ (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) → Prop}
    {bZ : ℕ → ℕ → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hWithin : ∀ κ b test, Within κ b test →
      StaticDynRouterWithin ρ κ b test ∧
        ((0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted))
    (hZ : ∀ κ b test, Within κ b test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ b))
    (hfuelR : ∀ κ b test, Within κ b test → ucPullBridgeFuel (bZ κ b) 1 ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ b test, Within κ b test →
      ucPullBridgeFuel (bZ κ b) (max (stringOTSimExtQueries (len κ) test.corrupted) 1) ≤
        fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (composeDyn ρ (stringOTProtocol len)) (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (composeDyn ρ (fotFixedLen len).toProtocol)
        (dynHybridSim (stringOTSim len)) fuelI)
      Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    (stringOT_exact_composeDyn_dummy_indistinguishableWithin len ρ hWithin)
    (fun κ b t hw => ⟨bZ κ b, 1, hZ κ b t hw, Machine.isExtQueryBounded_id _, hfuelR κ b t hw⟩)
    (fun κ b t hw => ⟨bZ κ b, _, hZ κ b t hw,
      dynHybridSim_isExtQueryBounded (sim_extQB len κ _), hfuelI κ b t hw⟩)

/-- Concrete dummy `composeDyn` lift into `ucTypedPushGame` under `ucWithinCalls` (inherited for the
session-count factor `ucAbsorbBound (bZ κ r) (qρ κ) + 1`), with ideal fuel
`ucPullBridgeFuel (bZ κ r) (max (stringOTSimExtQueries (len κ) C) 1)`. -/
theorem stringOT_composeDyn_dummy_typedPush_indistinguishableWithin
    {SID In Out NetQ NetR : Type} [DecidableEq SID] {Resource : Type*} (len : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    {qρ : ℕ → ℕ} (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    {Within : ℕ → Resource → UCTest 2 In Out
      (RoutedNetQ 2 In (DynNetQ SID NetQ (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ r) test)
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (max (stringOTSimExtQueries (len κ) test.corrupted) 1) ≤
        fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (composeDyn ρ (stringOTProtocol len)) (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (composeDyn ρ (fotFixedLen len).toProtocol)
        (dynHybridSim (stringOTSim len)) fuelI)
      Within (fun κ r => ((ucAbsorbBound (bZ κ r) (qρ κ) + 1 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ucTypedPushGame_indistinguishableWithin
    ((stringOT_composeDyn_indistinguishableWithin_dummy len ρ hρ).of_within bZ hZ)
    (fun κ r t hw => ⟨bZ κ r, 1, machineWithinCalls_imp_queries (D := fun k => t.env k t.aux)
      (hZ κ r t hw), Machine.isExtQueryBounded_id _, hfuelR κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, _, machineWithinCalls_imp_queries (D := fun k => t.env k t.aux)
      (hZ κ r t hw), dynHybridSim_isExtQueryBounded (sim_extQB len κ _), hfuelI κ r t hw⟩)

/-- Concrete general-adversary `composeDyn` lift into `ucTypedPushGame` under `ucWithinCalls` and
`Machine.IsBounded` (inherited for `ucAbsorbBound`), with ideal fuel
`ucPullBridgeFuel (bZ κ r) (qA κ * max (stringOTSimExtQueries (len κ) C) 1)`. -/
theorem stringOT_composeDyn_typedPush_indistinguishableWithin
    {SID In Out NetQ NetR AdvQ AdvR : Type} [DecidableEq SID] {Resource : Type*} (len : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    (A : ExecAdversary 2 In Out
      (DynNetQ SID NetQ (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ))
      (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) AdvQ AdvR)
    {qρ qA : ℕ → ℕ} (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Within : ℕ → Resource → UCTest 2 In Out AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ r) test)
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (qA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (qA κ * max (stringOTSimExtQueries (len κ) test.corrupted) 1) ≤
        fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (composeDyn ρ (stringOTProtocol len)) A fuelR)
      (ucTypedPushGame (composeDyn ρ (fotFixedLen len).toProtocol)
        (compSim (dynHybridSim (stringOTSim len)) A) fuelI)
      Within (fun κ r =>
        ((ucAbsorbBound (ucAbsorbBound (bZ κ r) (qA κ)) (qρ κ) + 1 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ucTypedPushGame_indistinguishableWithin
    ((stringOT_composeDyn_indistinguishableWithin len ρ A hρ hA).of_within bZ hZ)
    (fun κ r t hw => ⟨bZ κ r, qA κ, machineWithinCalls_imp_queries (D := fun k => t.env k t.aux)
      (hZ κ r t hw), (hA κ _).isExtQueryBounded, hfuelR κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, _, machineWithinCalls_imp_queries (D := fun k => t.env k t.aux)
      (hZ κ r t hw), (hA κ _).isExtQueryBounded.comp
        (dynHybridSim_isExtQueryBounded (sim_extQB len κ _)), hfuelI κ r t hw⟩)

/-- Exact `PMF Bool` equality for `dynStringOTWordProtocol SID len` (`dummyAdversary`) vs.
`((fotFixedLen len).multiSession SID).toProtocol` (`dynStringOTWordSim SID len`) whenever
`0 ∈ C ∨ 1 ∉ C`, using the published `35`-call bound on non-exposed `dynStringOTWordSim`. -/
theorem eval_exec_dynStringOTWord_multiSession_dummy_typedPush_eq_of_not_corruptReceiver
    {SID : Type} [DecidableEq SID] (len : ℕ → ℕ)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR))
    (κ : ℕ) (z : List Bool) {bZ fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuelR : ucPullBridgeFuel bZ 1 ≤ fuelR) (hfuelI : ucPullBridgeFuel bZ 35 ≤ fuelI) :
    (exec (ucTypedPushSystem (dynStringOTWordProtocol SID len) (dummyAdversary 2 _ _) C Z κ)
        z fuelR).eval =
      (exec (ucTypedPushSystem ((fotFixedLen len).multiSession SID).toProtocol
        (dynStringOTWordSim SID len) C Z κ) z fuelI).eval := by
  rw [eval_exec_ucTypedPushSystem (dynStringOTWordProtocol SID len) (dummyAdversary 2 _ _)
      C Z κ z hZ (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_ucTypedPushSystem ((fotFixedLen len).multiSession SID).toProtocol
      (dynStringOTWordSim SID len) C Z κ z hZ (dynSim_extQB SID len κ C) hfuelI,
    eval_exec_dynStringOTWord_multiSession_dummy_eq_of_not_corruptReceiver len hC]

/-- Concrete dummy `ucTypedPushGame` lift for `dynStringOTWordProtocol SID len` targeting
`((fotFixedLen len).multiSession SID).toProtocol` via `dynStringOTWordSim SID len` (ideal fuel
`ucPullBridgeFuel (bZ κ r) 35` from `dynStringOTWordSim_polyBounded`). -/
theorem dynStringOTWord_multiSession_dummy_typedPush_indistinguishableWithin
    {SID : Type} [DecidableEq SID] {Resource : Type*} (len : ℕ → ℕ)
    {Within : ℕ → Resource → UCTest 2 (SubSessionInput SID (OTInput (List Bool)))
      (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ r) test)
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 35 ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (dynStringOTWordProtocol SID len) (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame ((fotFixedLen len).multiSession SID).toProtocol
        (dynStringOTWordSim SID len) fuelI)
      Within (fun κ r => ((ucAbsorbBound (bZ κ r) 1 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r t hw => advantage_dynStringOTWord_multiSession_dummy_le len t.corrupted t.env κ
      (bZ κ r) t.aux (hZ κ r t hw))
    (fun κ r t hw => ⟨bZ κ r, 1, machineWithinCalls_imp_queries (D := fun k => t.env k t.aux)
      (hZ κ r t hw), Machine.isExtQueryBounded_id _, hfuelR κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, 35, machineWithinCalls_imp_queries (D := fun k => t.env k t.aux)
      (hZ κ r t hw), dynSim_extQB SID len κ _, hfuelI κ r t hw⟩)

/-! ### 2. Asymptotic call-bounded, `Profile.execCut`, and closed strict-PPT lifts -/

/-- Asymptotic and concrete call-bounded statistical lift of `stringOTProtocol len` into
`ucTypedPushSystem` with explicit simulator `compSim (stringOTSim len) A` of call budget
`pA * 9 + 8`, negligible error `(2 : ℝ≥0)⁻¹ ^ (κ + 1)`, and separate real/ideal fuels
(sharper than `typedPush_of_emulatesWithin`'s `max pA (pA * 9 + 8)`). -/
theorem stringOT_typedPush_callBounded {AdvQ AdvR : Type} (len : ℕ → ℕ)
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    (compSim (stringOTSim len) A).PolyBounded (pA * 9 + 8) ∧
      Negligible (fun κ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      ∀ (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
          AdvQ AdvR) {pZ : Polynomial ℕ}, Z.PolyBounded pZ →
        ∀ (κ : ℕ) (z : List Bool) {fuelR fuelI : ℕ},
          ucPullBridgeFuel (pZ.eval κ) (pA.eval κ) ≤ fuelR →
          ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * stringOTSimExtQueries (len κ) C) ≤ fuelI →
          Game.advantage
            (exec (ucTypedPushSystem (stringOTProtocol len) A C Z κ) z fuelR).eval
            (exec (ucTypedPushSystem (fotFixedLen len).toProtocol
              (compSim (stringOTSim len) A) C Z κ) z fuelI).eval ≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  refine ⟨?_, ?_, fun C Z pZ hZ κ z fuelR fuelI hfR hfI => ?_⟩
  · simpa only [show (8 + 1 : Polynomial ℕ) = 9 by norm_num] using
      compSim_polyBounded (stringOTSim_polyBounded len) hA
  · simpa only [one_div, inv_pow] using negligible_inv_two_pow_of_le Nat.le_succ
  · exact stringOT_typedPush_indistinguishableWithin len A
      (fun k C' => (hA k C').isExtQueryBounded)
      (Within := fun k (_ : Unit) t => k = κ ∧ t = ⟨C, Z, z⟩)
      (bZ := fun k _ => pZ.eval k) (fuelR := fun _ _ => fuelR) (fuelI := fun _ _ => fuelI)
      (fun _ _ _ ⟨_, ht⟩ => ht ▸ machineWithinCalls_imp_queries (D := fun k => Z k z) (hZ _ z))
      (fun _ _ _ ⟨hk, _⟩ => hk ▸ hfR)
      (fun _ _ _ ⟨hk, ht⟩ => by
        subst hk
        subst ht
        exact hfI)
      κ () ⟨C, Z, z⟩ ⟨rfl, rfl⟩

/-- Execution-capped dummy-adversary lift of `stringOTWordProtocol_execCut_dummy_witness` into
`ucTypedPushSystem` with separate real/ideal fuels, covering every strict-PPT environment `Z` (no
`HasPolyRequestCost` premise) and preserving `stringOTWordExecCutTarget` eligibility and admission.
-/
theorem stringOTWord_typedPush_dummy_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) (C : Finset (Fin 2))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (hZ : Z.IsPPT fotFixedLenPartyPort stringOTRoutedNetPort)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (stringOTSimExtQueries (len κ) C) ≤ fuelI κ z) :
    let outer := stringOTRoutedNetPort
    (stringOTWordExecCutTarget len outer).Eligible outer (stringOTSimWord len) ∧
      (stringOTWordExecCutTarget len outer).Tests fotFixedLenPartyPort outer
        (stringOTSimWord len) C Z ∧
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (stringOTWordProtocol len)
          (dummyAdversary 2 _ _) C Z κ) z (fuelR κ z))
        (fun κ z => exec (ucTypedPushSystem (fotFixedLen len).toProtocol
          (stringOTSimWord len) C Z κ) z (fuelI κ z)) :=
  let w := stringOTWordProtocol_execCut_dummy_witness hlen
  ⟨w.eligible, w.carry C Z ⟨hZ, trivial⟩,
    typedPush_of_close_two_fuel (w.close C Z ⟨hZ, trivial⟩) hZq
      (fun _ => Machine.isExtQueryBounded_id _) (fun κ => simWord_extQB len κ C) hfuelR hfuelI⟩

/-- Execution-capped general-adversary lift of `stringOTWordProtocol_execCut_admissible_witness`
into `ucTypedPushSystem` with separate real/ideal fuels (retains `stringOTWordExecCutSource`:
`AdversaryRequestCostBounded` on `A` and `HasPolyRequestCost` on `Z`). -/
theorem stringOTWord_typedPush_admissible_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : (stringOTWordExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R)
    (hZ : (stringOTWordExecCutSource control).Tests fotFixedLenPartyPort control A C Z)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfuelI : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * stringOTSimExtQueries (len κ) C) ≤ fuelI κ z) :
    (stringOTWordExecCutTarget len control).Eligible control (compSim (stringOTSimWord len) A) ∧
      (stringOTWordExecCutTarget len control).Tests fotFixedLenPartyPort control
        (compSim (stringOTSimWord len) A) C Z ∧
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (stringOTWordProtocol len) A C Z κ) z (fuelR κ z))
        (fun κ z => exec (ucTypedPushSystem (fotFixedLen len).toProtocol
          (compSim (stringOTSimWord len) A) C Z κ) z (fuelI κ z)) :=
  let w := stringOTWordProtocol_execCut_admissible_witness hlen control hA
  ⟨w.eligible, w.carry C Z hZ,
    typedPush_of_close_two_fuel (w.close C Z hZ) hZq hAq
      (fun κ => (hAq κ).comp (simWord_extQB len κ C)) hfuelR hfuelI⟩

/-- Closed uniform strict-PPT output law for fueled real `stringOTWordProtocol len` runs in
`ucTypedPushSystem` (transferred via `eval_exec_ucTypedPushSystem`, not a TM executing the push
scheduler directly; requires only `A.IsPPT` and real-side fuel). -/
theorem isPPT_real_exec_stringOTWord_typedPush_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : (stringOTWordExecCutSource control).Tests fotFixedLenPartyPort control A C Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (stringOTWordProtocol len) A C Z κ) z (fuel κ z) :=
  (isPPT_real_exec_stringOTWordProtocol_execCut hlen control hA C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem (stringOTWordProtocol len) A C Z κ z (hZq κ z) (hAq κ)
      (hfuel κ z)).symm

/-- Closed uniform strict-PPT output law for fueled ideal `fotFixedLen len` runs with
`stringOTSimWord len` against every strict-PPT `Z` (transferred via `eval_exec_ucTypedPushSystem`).
-/
theorem isPPT_ideal_exec_stringOTSimWord_typedPush_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)}
    (hZ : Z.IsPPT fotFixedLenPartyPort stringOTRoutedNetPort)
    {bZ fuel : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (stringOTSimExtQueries (len κ) C) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ)
        z (fuel κ z) :=
  (isPPT_ideal_exec_stringOTWord_dummy_execCut hlen C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ z
      (hZq κ z) (simWord_extQB len κ C) (hfuel κ z)).symm

/-- Closed uniform strict-PPT output law for fueled ideal `fotFixedLen len` runs with
`compSim (stringOTSimWord len) A` (transferred via `eval_exec_ucTypedPushSystem`; requires only
`A.IsPPT`, without `AdversaryRequestCostBounded`). -/
theorem isPPT_ideal_exec_stringOTWord_typedPush_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : (stringOTWordExecCutSource control).Tests fotFixedLenPartyPort control A C Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * stringOTSimExtQueries (len κ) C) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (fotFixedLen len).toProtocol
        (compSim (stringOTSimWord len) A) C Z κ) z (fuel κ z) :=
  (isPPT_ideal_exec_stringOTWord_execCut hlen control hA C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem (fotFixedLen len).toProtocol (compSim (stringOTSimWord len) A)
      C Z κ z (hZq κ z) ((hAq κ).comp (simWord_extQB len κ C)) (hfuel κ z)).symm

/-- Execution-capped dynamic multi-session lift of `dynStringOTWord_execCut_admissible_witness`
(word-state ideal endpoint) into `ucTypedPushSystem` with ideal fuel
`ucPullBridgeFuel (bZ κ z) (tA κ * max (stringOTSimExtQueries (len κ) C) 1)`. -/
theorem dynStringOTWord_typedPush_admissible_execCut {SID AdvQ AdvR : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : (dynStringOTExecCutSource dSID control).Eligible control A) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR)
    (hZ : (dynStringOTExecCutSource dSID control).Tests (dynStringOTPartyPort dSID) control A C Z)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfuelI : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * max (stringOTSimExtQueries (len κ) C) 1) ≤ fuelI κ z) :
    let S := compSim (dynHybridSimWord (stringOTSimWord len)) A
    (dynStringOTExecCutTarget dSID len control).Eligible control S ∧
      (dynStringOTExecCutTarget dSID len control).Tests (dynStringOTPartyPort dSID) control S C Z ∧
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (dynStringOTWordProtocol SID len) A C Z κ)
          z (fuelR κ z))
        (fun κ z => exec (ucTypedPushSystem
          (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol) S C Z κ)
          z (fuelI κ z)) :=
  let w := dynStringOTWord_execCut_admissible_witness dSID hlen control hA
  ⟨w.eligible, w.carry C Z hZ,
    typedPush_of_close_two_fuel (w.close C Z hZ) hZq hAq
      (fun κ => (hAq κ).comp (dynHybridSimWord_isExtQueryBounded (simWord_extQB len κ C)))
      hfuelR hfuelI⟩

/-- Execution-capped dynamic multi-session lift of
`dynStringOTWord_multiSession_execCut_admissible_witness` (`IdealFunctionality.multiSession`
endpoint) into `ucTypedPushSystem`, with ideal fuel `ucPullBridgeFuel (bZ κ z) (tA κ * 35)` (from
`dynStringOTWordSim`'s published `35`-call bound). -/
theorem dynStringOTWord_multiSession_typedPush_admissible_execCut {SID AdvQ AdvR : Type}
    [DecidableEq SID] {encSID : SID ↪ List Bool} (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : (dynStringOTExecCutSource dSID control).Eligible control A) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR)
    (hZ : (dynStringOTExecCutSource dSID control).Tests (dynStringOTPartyPort dSID) control A C Z)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 35) ≤ fuelI κ z) :
    let S := compSim (dynStringOTWordSim SID len) A
    (dynStringOTMultiExecCutTarget dSID len control).Eligible control S ∧
      (dynStringOTMultiExecCutTarget dSID len control).Tests
        (dynStringOTPartyPort dSID) control S C Z ∧
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (dynStringOTWordProtocol SID len) A C Z κ)
          z (fuelR κ z))
        (fun κ z => exec (ucTypedPushSystem ((fotFixedLen len).multiSession SID).toProtocol S C Z κ)
          z (fuelI κ z)) :=
  let w := dynStringOTWord_multiSession_execCut_admissible_witness dSID hlen control hA
  ⟨w.eligible, w.carry C Z hZ,
    typedPush_of_close_two_fuel (w.close C Z hZ) hZq hAq
      (fun κ => (hAq κ).comp (dynSim_extQB SID len κ C)) hfuelR hfuelI⟩

/-! ### 3. Honest-run completion, `C = {1}` impossibility, and fuel-deficit refutation -/

/-- Honest-run completion and correctness in `ucTypedPushSystem`: at `C = ∅` and exact-width
`len κ`-bit messages, `stringOTHonestEnv` (`stringOTCount len κ + 5` queries) finishes with
`some true` (timeout probability `0`, `exec = PMF.pure true`) on real `stringOTProtocol len` (and
`stringOTWordProtocol len` via `eval_run_stringOTWord_typedPush_eq`) at sufficient fuel
`ucPullBridgeFuel (stringOTCount len κ + 5) 1`, and on ideal `fotFixedLen len` with either
`stringOTSim len` or `stringOTSimWord len` at sufficient fuel
`ucPullBridgeFuel (stringOTCount len κ + 5) 2`. -/
theorem eval_run_stringOTHonestEnv_typedPush (len : ℕ → ℕ) (msgs : OTMessages (List Bool))
    (b : Bool) (κ : ℕ) (z : List Bool) (hm₀ : msgs.m₀.length = len κ)
    (hm₁ : msgs.m₁.length = len κ) {fuelR fuelI : ℕ}
    (hfuelR : ucPullBridgeFuel (stringOTCount len κ + 5) 1 ≤ fuelR)
    (hfuelI : ucPullBridgeFuel (stringOTCount len κ + 5) 2 ≤ fuelI) :
    (run (ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) ∅
        (stringOTHonestEnv len msgs b) κ) z fuelR).eval = PMF.pure (some true) ∧
      (run (ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) ∅
        (stringOTHonestEnv len msgs b) κ) z fuelI).eval = PMF.pure (some true) ∧
      (run (ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSimWord len) ∅
        (stringOTHonestEnv len msgs b) κ) z fuelI).eval = PMF.pure (some true) := by
  have hZ : ProbOracleComp.IsQueryBounded (stringOTHonestEnv len msgs b κ z)
      (stringOTCount len κ + 5) :=
    machineWithinCalls_imp_queries (D := fun k => stringOTHonestEnv len msgs b k z)
      (ucWithinCalls_stringOTHonestTest len msgs b z κ)
  have hS : (stringOTSim len κ ∅).IsExtQueryBounded 2 := by
    simpa [stringOTSimExtQueries] using sim_extQB len κ ∅
  have hreal := eval_exec_stringOTHonestEnv len msgs b κ z hm₀ hm₁
  have hI : (run (ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) ∅
      (stringOTHonestEnv len msgs b) κ) z fuelI).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) ∅ _ κ z hZ hS
        hfuelI,
      ← eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len (Or.inr (Finset.notMem_empty 1)),
      hreal, PMF.pure_map]
  refine ⟨?_, hI, ?_⟩
  · rw [eval_run_ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) ∅ _ κ z hZ
        (Machine.isExtQueryBounded_id _) hfuelR,
      hreal, PMF.pure_map]
  · have hfI' : ucPullBridgeFuel (stringOTCount len κ + 5)
        (stringOTSimExtQueries (len κ) ∅) ≤ fuelI := by simpa [stringOTSimExtQueries] using hfuelI
    exact (eval_run_stringOTSimWord_typedPush_eq len ∅ _ κ z hZ hfI' hfI').trans hI

/-- Universal corrupted-receiver (`C = {1}`) lower bound in `ucTypedPushGame`: at
`len = fun _ => 1`, no `tS`-external-query-bounded simulator `S` achieves distinguishing error
strictly below `(1 / 3) * (3 / 4) ^ (3 * κ + 9)` on any `Within` admitting the two explicit tests
`stringOTDisjointCheckTest κ z` and `stringOTDisjointExtractTest κ z` (`4` and `9 * κ + 37` calls)
at one resource `r` and one auxiliary input `z`, once both fuels cover `9 * κ + 37` queries at `z`.
In particular, error `0` is impossible. -/
theorem not_stringOT_corruptReceiver_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0} {κ tS : ℕ} {r : Resource}
    {z : List Bool} (hS : (S κ {1}).IsExtQueryBounded tS)
    (hCheck : Within κ r (stringOTDisjointCheckTest κ z))
    (hExtract : Within κ r (stringOTDisjointExtractTest κ z))
    (hfuelR : ucPullBridgeFuel (9 * κ + 37) 1 ≤ fuelR κ z)
    (hfuelI : ucPullBridgeFuel (9 * κ + 37) tS ≤ fuelI κ z)
    (hlt : (ε κ r : ℝ) < (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (stringOTProtocol (fun _ => 1)) (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fotFixedLen (fun _ => 1)).toProtocol S fuelI) Within ε := by
  intro hInd
  have hle {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) _ _}
      (hw : Within κ r ⟨{1}, Z, z⟩) (hZ : ucWithinCalls κ (9 * κ + 37) ⟨{1}, Z, z⟩) :
      (UC.advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
        (dummyAdversary 2 _ _) S {1} Z κ z : ℝ) ≤ ε κ r := by
    have hq : ProbOracleComp.IsQueryBounded (Z κ z) (9 * κ + 37) :=
      machineWithinCalls_imp_queries (D := fun k => Z k z) hZ
    have h := hInd κ r _ hw
    rw [ucTypedPushGame_eq_ucGame (test := ⟨{1}, Z, z⟩) _ (dummyAdversary 2 _ _) fuelR hq
        (Machine.isExtQueryBounded_id _) hfuelR,
      ucTypedPushGame_eq_ucGame (test := ⟨{1}, Z, z⟩) _ S fuelI hq hS hfuelI] at h
    exact NNReal.coe_le_coe.mpr h
  exact not_le_of_gt hlt ((exists_corruptReceiver_disjoint_advantage_ge S κ z).trans (max_le
    (hle hCheck ((ucWithinCalls_stringOTDisjointCheckTest κ z).mono (by omega)))
    (hle hExtract (ucWithinCalls_stringOTDisjointExtractTest κ z))))

/-- Dropping `fuelR κ z` below `ucPullBridgeFuel bZ 1` while `fuelI κ z ≥ ucPullBridgeFuel bZ 0`
refutes every non-trivial (`ε κ r < 1`) `ucTypedPushGame` bound admitting the `bZ`-query probe on
one routed party query `p` (for both `stringOTSim` and `stringOTSimWord`). -/
theorem not_stringOT_typedPush_indistinguishableWithin_of_fuel_lt {Resource : Type*} (len : ℕ → ℕ)
    {C : Finset (Fin 2)}
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0} {κ bZ : ℕ} {r : Resource}
    {p : Fin 2 × OTInput (List Bool)} {z : List Bool}
    (hW : Within κ r ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩)
    (hfR : fuelR κ z < ucPullBridgeFuel bZ 1) (hfI : ucPullBridgeFuel bZ 0 ≤ fuelI κ z)
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (stringOTProtocol len) (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fotFixedLen len).toProtocol (stringOTSim len) fuelI) Within ε ∧
      ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (stringOTProtocol len) (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fotFixedLen len).toProtocol (stringOTSimWord len) fuelI) Within ε := by
  obtain ⟨_, _, hsep⟩ := stringOT_typedPush_real_fuel_sharpness len C p bZ κ z
  obtain ⟨h1, h2⟩ := hsep (fuelR κ z) (fuelI κ z) hfR hfI
  refine ⟨fun h => hε.not_ge ?_, fun h => hε.not_ge ?_⟩
  · have hh := h κ r _ hW
    dsimp only [ucTypedPushGame, typedPushGame] at hh
    exact h1.symm.le.trans hh
  · have hh := h κ r _ hW
    dsimp only [ucTypedPushGame, typedPushGame] at hh
    exact h2.symm.le.trans hh

/-! ### 4. Inline closed non-vacuity and boundary witnesses -/

-- Honest-run completeness, word-state equivalence, and concrete sampling budget at `len = 2`,
-- `κ = 0` (`N = 19`, `bZ = 24`, `fuelR = 97`, `fuelI = 145`).
private example (b : Bool) :
    let len : ℕ → ℕ := fun _ => 2
    let msgs : OTMessages (List Bool) := ⟨[true, false], [false, true]⟩
    let Z := stringOTHonestEnv len msgs b
    let D := dummyAdversary 2 (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
    (run (ucTypedPushSystem (stringOTProtocol len) D ∅ Z 0) [] 97).eval = PMF.pure (some true) ∧
      (run (ucTypedPushSystem (stringOTWordProtocol len) D ∅ Z 0) [] 97).eval =
        PMF.pure (some true) ∧
      (run (ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSimWord len) ∅ Z 0) []
        145).eval = PMF.pure (some true) ∧
      (run (ucTypedPushSystem (stringOTProtocol len) D ∅ Z 0) [] 97).IsQueryBounded 2331 := by
  intro len msgs Z D
  obtain ⟨hR, _, hIw⟩ := eval_run_stringOTHonestEnv_typedPush len msgs b 0 [] rfl rfl
    (fuelR := 97) (fuelI := 145) (by decide) (by decide)
  have hZ : OracleComp.IsQueryBounded (Z 0 []) 24 :=
    ucWithinCalls_stringOTHonestTest len msgs b [] 0
  exact ⟨hR, (eval_run_stringOTWord_typedPush_eq len D ∅ Z 0 [] 97).trans hR, hIw,
    by simpa using isQueryBounded_run_ucTypedPushSystem (stringOTProtocol_isBounded len 0 ∅)
        (A := D) (Machine.isBounded_id _) hZ 97⟩

-- All four corruption sets (plus `len = 0`) and concrete `C = {1}` bound `1/4 < 1` at `κ = 1`.
private example :
    let len : ℕ → ℕ := fun _ => 1
    let Z1 := repeatPushProbeEnv (.inr (.sub 0 (.inr .query))) 1
    stringOTSimExtQueries 1 {0, 1} = 0 ∧ stringOTSimExtQueries 1 ∅ = 2 ∧
      stringOTSimExtQueries 1 {0} = 3 ∧ stringOTSimExtQueries 0 {1} = 1 ∧
      stringOTSimExtQueries 1 {1} = 4 ∧
      Game.advantage
        (exec (ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) {1} Z1 1) [] 5).eval
        (exec (ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) {1} Z1 1)
          [] 11).eval ≤ 1 / 4 := by
  intro len Z1
  refine ⟨by simp [stringOTSimExtQueries], by simp [stringOTSimExtQueries],
    by simp [stringOTSimExtQueries], by simp [stringOTSimExtQueries],
    by simp [stringOTSimExtQueries], ?_⟩
  have hgen (k0 fR fI : ℕ) (hfR : ucPullBridgeFuel 1 1 ≤ fR)
      (hfI : ucPullBridgeFuel 1 4 ≤ fI) :
      Game.advantage
        (exec (ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) {1} Z1 k0)
          [] fR).eval
        (exec (ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) {1} Z1 k0)
          [] fI).eval ≤ (2 : ℝ≥0)⁻¹ ^ (k0 + 1) := by
    have hInd := stringOT_dummy_typedPush_indistinguishableWithin len
      (Within := fun _ (_ : Unit) t => t.corrupted = {1} ∧ t.env = Z1)
      (bZ := fun _ _ => 1) (fuelR := fun _ _ => fR) (fuelI := fun _ _ => fI)
      (fun k _ t ⟨_, he⟩ => by
        rw [he]
        exact machineWithinCalls_imp_queries (D := fun j => Z1 j t.aux)
          (repeatPushProbeEnv_isQueryBounded _ 1 k t.aux))
      (fun _ _ _ _ => hfR)
      (fun _ _ _ ⟨hc, _⟩ => by
        rw [hc]
        simpa [stringOTSimExtQueries, len] using hfI)
    have hq1 := hInd k0 () ⟨{1}, Z1, []⟩ ⟨rfl, rfl⟩
    dsimp only [ucTypedPushGame, typedPushGame] at hq1
    exact hq1
  have h14 : (2 : ℝ≥0)⁻¹ ^ (1 + 1) ≤ 1 / 4 := by norm_num
  exact le_trans (hgen 1 5 11 (by norm_num [ucPullBridgeFuel]) (by norm_num [ucPullBridgeFuel]))
    h14

-- `0`-error refutation at `C = {1}, κ = 0` (`37` calls), and equal-fuel `bZ = 2` sharpness (`8`).
private example :
    let len : ℕ → ℕ := fun _ => 1
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (stringOTProtocol len) (dummyAdversary 2 _ _) (fun _ _ => 149))
        (ucTypedPushGame (fotFixedLen len).toProtocol (stringOTSim len) (fun _ _ => 371))
        (fun k q t => t.corrupted = {1} ∧ ucWithinCalls k q t) (fun _ _ => 0) ∧
      Game.advantage
        (exec (ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) ∅
          (repeatPushProbeEnv (.inl (0, .query)) 2) 0) [] 8).eval
        (exec (ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) ∅
          (repeatPushProbeEnv (.inl (0, .query)) 2) 0) [] 8).eval = 1 := by
  intro len
  refine ⟨?_, ?_⟩
  · exact not_stringOT_corruptReceiver_typedPush_indistinguishableWithin_of_lt (stringOTSim len)
      (κ := 0) (tS := 4) (r := 37) (z := [])
      (by simpa [stringOTSimExtQueries, len] using sim_extQB len 0 {1})
      ⟨rfl, (ucWithinCalls_stringOTDisjointCheckTest 0 []).mono (by omega)⟩
      ⟨rfl, ucWithinCalls_stringOTDisjointExtractTest 0 []⟩
      (by norm_num [ucPullBridgeFuel]) (by norm_num [ucPullBridgeFuel]) (by norm_num)
  · have hgen2 (b0 k0 fR fI : ℕ) (hfR : fR < ucPullBridgeFuel b0 1)
        (hfI : ucPullBridgeFuel b0 0 ≤ fI) :
        Game.advantage
          (exec (ucTypedPushSystem (stringOTProtocol len) (dummyAdversary 2 _ _) ∅
            (repeatPushProbeEnv (.inl (0, .query)) b0) k0) [] fR).eval
          (exec (ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) ∅
            (repeatPushProbeEnv (.inl (0, .query)) b0) k0) [] fI).eval = 1 := by
      obtain ⟨_, _, hsep⟩ :=
        stringOT_typedPush_real_fuel_sharpness len ∅ (0, .query) b0 k0 []
      exact (hsep fR fI hfR hfI).1
    exact hgen2 2 0 8 8 (by norm_num [ucPullBridgeFuel]) (by norm_num [ucPullBridgeFuel])

-- Scaling strict-PPT `WordExecCut`, `DynExecCut`, and `IsPPT` non-vacuity at `len κ = κ` and
-- `SID = ℕ` on `dummyAdversary` and an auxiliary-input-reading environment across every `C`.
private example (C : Finset (Fin 2)) :
    let len : ℕ → ℕ := fun κ => κ
    let Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) := fun _ z => pure (z.headD false)
    let Zd : Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
        (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (DynStringOTCompNetQ ℕ))
        (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR) := fun _ z => pure (z.headD false)
    IsPPT encBool (fun κ z => exec (ucTypedPushSystem (stringOTWordProtocol len)
        (dummyAdversary 2 _ _) C Z κ) z 1) ∧
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (stringOTWordProtocol len)
          (dummyAdversary 2 _ _) C Z κ) z 1)
        (fun κ z => exec (ucTypedPushSystem (fotFixedLen len).toProtocol
          (stringOTSimWord len) C Z κ) z 1) ∧
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (dynStringOTWordProtocol ℕ len)
          (dummyAdversary 2 _ _) C Zd κ) z 1)
        (fun κ z => exec (ucTypedPushSystem
          (composeDynWord (dynStringOTForward ℕ) (fotFixedLen len).toProtocol)
          (compSim (dynHybridSimWord (stringOTSimWord len)) (dummyAdversary 2 _ _)) C Zd κ)
          z 1) := by
  intro len Z Zd
  have hlen : ComputableInPolyTime len encUnary encUnary := ComputableInPolyTime.id'
  have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by realize_ppt
  have hZ : Z.IsPPT fotFixedLenPartyPort stringOTRoutedNetPort :=
    hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hZd : Zd.IsPPT (dynStringOTPartyPort Decoder.nat) (dynStringOTRoutedNetPort Decoder.nat) :=
    hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hcost : HasPolyRequestCost fotFixedLenPartyPort stringOTRoutedNetPort Z :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  have hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) 0 := fun _ _ => .pure _ 0
  have hZdq : ∀ κ z, ProbOracleComp.IsQueryBounded (Zd κ z) 0 := fun _ _ => .pure _ 0
  have hf0 : ∀ t, ucPullBridgeFuel 0 t ≤ 1 := fun t => by simp [ucPullBridgeFuel]
  obtain ⟨_, _, hcl⟩ := stringOTWord_typedPush_dummy_execCut hlen C Z hZ hZq
    (fun _ _ => hf0 1) (fun _ _ => hf0 _)
  obtain ⟨_, _, hcld⟩ := dynStringOTWord_typedPush_admissible_execCut Decoder.nat hlen
    (dynStringOTRoutedNetPort Decoder.nat) (dynStringOTExecCutSource_eligible_dummy Decoder.nat)
    C Zd ⟨hZd, fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩ hZdq
    (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => hf0 1) (fun _ _ => hf0 _)
  exact ⟨isPPT_real_exec_stringOTWord_typedPush_execCut hlen stringOTRoutedNetPort
      (Adversary.isPPT_dummyAdversary 2 _) C ⟨hZ, hcost⟩ hZq
      (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => hf0 1), hcl, hcld⟩

-- Interactive strict-PPT witness: `κ + 1` adversary queries at `len κ = κ`, for every `C`.
private example (C : Finset (Fin 2)) :
    let len : ℕ → ℕ := fun κ => κ
    let q : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ := .inr (.outer .deliverCipher)
    let Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) := fun κ _ =>
      OracleComp.iterate (κ + 1) (fun _ => (fun _ => ([] : List Bool)) <$> queryAdv q) [true] >>=
        fun _ => pure true
    Z.IsPPT fotFixedLenPartyPort stringOTRoutedNetPort ∧
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (stringOTWordProtocol len)
          (dummyAdversary 2 _ _) C Z κ) z (ucPullBridgeFuel (κ + 1) 1))
        (fun κ z => exec (ucTypedPushSystem (fotFixedLen len).toProtocol
          (stringOTSimWord len) C Z κ) z
          (ucPullBridgeFuel (κ + 1) (stringOTSimExtQueries (len κ) C))) := by
  intro len q Z
  have hZ : Z.IsPPT fotFixedLenPartyPort stringOTRoutedNetPort :=
    isPPT_echoEnv fotFixedLenPartyPort stringOTRoutedNetPort (fun _ => q) (fun _ => [])
      (fun _ => stringOTRoutedNetPort.query q) (fun _ => []) (.const _) (.const _)
      (fun _ => Nat.zero_le _) (fun _ => rfl) (fun _ => rfl)
  have hZq κ z : ProbOracleComp.IsQueryBounded (Z κ z) (κ + 1) :=
    ((OracleComp.IsCostBounded.iterate (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)) (κ + 1) [true]).bind fun _ => .pure true 0).mono
        (by omega)
  exact ⟨hZ, (stringOTWord_typedPush_dummy_execCut ComputableInPolyTime.id' C Z hZ hZq
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)).2.2⟩

end Cslib.Crypto.Protocols.UC.TypedPush

end
