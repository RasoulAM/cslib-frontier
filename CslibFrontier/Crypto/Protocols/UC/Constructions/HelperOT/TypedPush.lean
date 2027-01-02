/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT.Concrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# Push-Semantics (`UC.TypedPush`) Lift for Three-Party Helper-Assisted OT

Lifts the three-party helper-assisted 1-out-of-2 oblivious transfer protocol `helperOTProtocol M`
and its ideal functionality `HelperOT.fot M`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/Concrete.lean`, and
`CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/ExecCut.lean`) into the statically typed
three-role pull-to-push bridge `UC.TypedPush.ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridgeConcrete.lean`, and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`). All declarations are original library
results with no cited quantitative theorem and zero computational hardness assumptions.

## Model and scope

* **Embedded pull-bridge only (not ITM UC):** Covers embedded pull-model wrappers (`ucProtoComp`,
  `ucAdvComp`, `ucEnvComp`) in `ucTypedPushSystem` over `PushRole`, not native `PushComponent` or
  `EnvComponent`; honest-party blocking uses `UC.corruptRouter`'s runtime `i ∈ C` check. No
  equivalence with ITM UC [Canetti2020] is claimed.
* **Inherited protocol model:** Fixed three-party (`Fin 3`: sender `0`, receiver `1`, inert helper
  `2`), single-session, static corruption `C : Finset (Fin 3)`, finite additive commutative group
  `M`, private authenticated `2 → 0` and `2 → 1`, public authenticated `1 → 0` and `0 → 1`,
  adversary-scheduled delivery, and explicit abort.
* **External-query fuel vs. total calls:** `ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) + 1` counts
  external queries only. With `helperOTSimExtQueries C` (`1` if `0 ∈ C ∧ 1 ∈ C`, `3` if
  `0 ∉ C ∧ 1 ∈ C`, else `2`, below total-call bound `4`), `compSim (helperOTSim M) A` uses
  `tA * helperOTSimExtQueries C` and `hybridSim (helperOTSim M)` uses `helperOTSimExtQueries C`
  (no `+ 1` since `1 ≤ helperOTSimExtQueries C`). Reachable-run sampling budgets and zero-timeout
  completion reuse `TypedPush.isQueryBounded_run_ucTypedPushSystem` (with
  `helperOTProtocol_polyBounded`, `helperOTSim_polyBounded`, `fot_polyBounded`) and
  `TypedPush.eval_run_ucTypedPushSystem_none_eq_zero` directly without wrapper aliases.
* **Honest-helper vs. `C = {2}` boundary:** Zero-error realization and single-session `UC.compose`
  hold for `(2 : Fin 3) ∉ C`, dyadic-free and with no call bound on `ρ`. At `C = {2}`,
  `corruptHelperEnv M b` (`5` calls: `2` party, `3` network) gives advantage sum `≥ 1` (refuting
  error `< 1 / 2`) for every simulator `S` (no query bound on `S`) and every ideal fuel `fuelI : ℕ`
  once `17 ≤ fuelR` (`2 * 2 + 3 * 4 + 1 = 17`, below `ucPullBridgeFuel 5 1 = 21`).
* **Fixed-dyadic strict-PPT layer (`#5285`):** `Profile.execCut` and closed `IsPPT encBool` lifts
  fix `(M, encM, decM)` with `∃ k, Fintype.card M = 2 ^ k` (sharp by
  `not_helperOTProtocol_isPPT_of_not_dyadic`, `not_helperOTSim_isPPT_of_not_dyadic`) and take
  explicit query and fuel schedules (strict-PPT eligibility supplies none). `IsPPT` certifies
  output-law samplability via `TypedPush.eval_exec_ucTypedPushSystem`, not a TM running the push
  scheduler directly.
* **Completion and sharpness scope:** At `C = ∅`, `helperOTHonestEnv msgs b` (`3` party, `4` net
  queries) outputs `some true` at exact real threshold `23` (below `ucPullBridgeFuel 7 1 = 29`)
  and ideal `fuelI ≥ 31` (`3 * 2 + 4 * 6 + 1`, below `ucPullBridgeFuel 7 2 = 43`), proved via
  `TypedPush.eval_run_ucTypedPushSystem_of_cost` and
  `TypedPush.eval_run_ucTypedPushSystem_dummy_eq_none`. Complementing the generic single-query
  (`bZ = 1`) `TypedPush.pushProbeEnv` (`4` vs. `5` against pull-model `ucGame`), instantiating
  `TypedPush.repeatPushProbeEnv` covers all `bZ` and both fueled `ucTypedPushSystem` runs: on
  `.inr .deliverH2S`, the real threshold is `ucPullBridgeFuel bZ 1 = 4 * bZ + 1` and the ideal
  threshold is `ucPullBridgeFuel bZ 0 = 2 * bZ + 1` (advantage `1` at every equal fuel
  `2 * bZ + 1 ≤ fuel ≤ 4 * bZ`); on `.inr .abort`, the ideal threshold is `4 * bZ + 1`, matching
  `ucPullBridgeFuel bZ (helperOTSimExtQueries C)` when `0 ∈ C ∧ 1 ∈ C` (otherwise
  `helperOTSimExtQueries C` is tight per activation while multi-query `ucPullBridgeFuel` is
  sufficient rather than claimed exact from initialization).

## Main definitions

* `helperOTHonestEnv`: 7-query honest-execution environment checking receiver `1` outputs
  `some (.delivered (msgs.select b))`.

## Main results

* `isExtQueryBounded_compSim_helperOTSim`, `isExtQueryBounded_hybridSim_helperOTSim`: tight
  external-query budgets for `compSim (helperOTSim M) A` and `hybridSim (helperOTSim M)` (reusing
  `UC.hybridSim_isExtQueryBounded`); pair with `TypedPush.isQueryBounded_run_ucTypedPushSystem` and
  `TypedPush.eval_run_ucTypedPushSystem_none_eq_zero` directly for sampling budgets and completion.
* `eval_exec_helperOT_dummy_typedPush_eq`, `eval_exec_helperOT_compSim_typedPush_eq`,
  `helperOT_dummy_typedPush_indistinguishableWithin_of_honest`,
  `helperOT_compSim_typedPush_indistinguishableWithin_of_honest`,
  `compose_dummy_typedPush_indistinguishableWithin_of_honest`,
  `compose_typedPush_indistinguishableWithin_of_honest`,
  `helperOT_typedPush_callBounded_of_helperHonest`: dyadic-free honest-helper zero-error lifts.
* `helperOT_execCut_typedPush_of_helperHonest`, `isPPT_real_exec_helperOT_typedPush_execCut`,
  `isPPT_ideal_exec_helperOT_typedPush_execCut`, `isPPT_ideal_exec_helperOTSim_typedPush`:
  fixed-dyadic `Profile.execCut` transfer and all-corruption closed strict-PPT output laws.
* `helperOT_typedPush_corruptHelper_advantage_sum`,
  `not_helperOT_typedPush_indistinguishableWithin_corruptHelper`: dyadic-free `C = {2}` separation
  for every simulator `S` and every ideal fuel `fuelI` once `17 ≤ fuelR`.
* `helperOTHonestEnv_isQueryBounded`, `helperOT_typedPush_honest_run_complete`: honest-run
  correctness and completion at exact real threshold `23` and ideal `31`.
* `helperOT_typedPush_real_fuel_sharpness`, `helperOT_typedPush_ideal_abort_fuel_sharpness`,
  `not_helperOT_typedPush_indistinguishableWithin_of_fuel_lt`: exact all-`bZ` fuel sharpness on
  `TypedPush.repeatPushProbeEnv`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.1.2 (single-token
  activation) and Section 4 (static-corruption UC execution; background only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.HelperOT

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open TypedPush (ucTypedPushSystem ucTypedPushGame ucPullBridgeFuel run repeatPushProbeEnv
  runFrom runFrom_zero runFrom_of_output_isSome runFrom_succ_env runFrom_succ_node
  runFrom_succ_node_of_mem_halted runFrom_succ_node_of_pure runFrom_env_ucSysState
  runFrom_proto_ucSysState ucSysState execSystem ucEnvComp ucEnvAction ucProtoComp PushOutcome
  PushProtoOut PushRole)
open scoped NNReal

/-! ### 1. External-query budgets -/

private theorem helperOTSim_extQB (M : Type) [AddCommGroup M] [Fintype M] (κ : ℕ)
    (C : Finset (Fin 3)) : (helperOTSim M κ C).IsExtQueryBounded (helperOTSimExtQueries C) :=
  (helperOTSim_handle_extCostBounded_iff M κ C _).mpr le_rfl

private theorem extQB_of_total {ι α : Type} {spec : ι → Type} {prog : ProbOracleComp spec α}
    {b : ℕ} (h : OracleComp.IsQueryBounded prog b) : ProbOracleComp.IsQueryBounded prog b :=
  h.of_le fun q => by cases q <;> simp

section Budgets

variable (M : Type) [AddCommGroup M] [Fintype M]

/-- If `A κ C` makes at most `tA` external queries per activation, `compSim (helperOTSim M) A κ C`
makes at most `tA * helperOTSimExtQueries C` (strictly below `ucCompSimBound 4 tA`, and strictly
below `tA * 4` whenever `1 ≤ tA`). -/
theorem isExtQueryBounded_compSim_helperOTSim {AdvQ AdvR : Type}
    {A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) AdvQ AdvR}
    {κ tA : ℕ} {C : Finset (Fin 3)} (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim (helperOTSim M) A κ C).IsExtQueryBounded (tA * helperOTSimExtQueries C) :=
  hA.comp (helperOTSim_extQB M κ C)

/-- `hybridSim (helperOTSim M)` makes at most `helperOTSimExtQueries C` external queries per
activation, with zero `+ 1` overhead because `1 ≤ helperOTSimExtQueries C`. -/
theorem isExtQueryBounded_hybridSim_helperOTSim {In Out NetQ NetR : Type}
    (κ : ℕ) (C : Finset (Fin 3)) :
    (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (helperOTSim M) κ C).IsExtQueryBounded (helperOTSimExtQueries C) := by
  have h1 : 1 ≤ helperOTSimExtQueries C := by
    dsimp only [helperOTSimExtQueries]
    split_ifs <;> omega
  have h := hybridSim_isExtQueryBounded (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    (helperOTSim_extQB M κ C)
  exact fun q s => (h q s).mono (max_le le_rfl h1)

end Budgets

/-! ### 2. Honest-helper (`(2 : Fin 3) ∉ C`) realization and `UC.compose` lifts -/

section HonestHelper

variable (M : Type) [AddCommGroup M] [Fintype M]

/-- Exact zero-error `PMF Bool` equality between `helperOTProtocol M` (with `dummyAdversary`) and
`(fot M).toProtocol` (with `helperOTSim M`) in `ucTypedPushSystem` whenever `(2 : Fin 3) ∉ C`
(dyadic-free; embedded pull wrappers only; not ITM UC [Canetti2020]). -/
theorem eval_exec_helperOT_dummy_typedPush_eq {C : Finset (Fin 3)} (h2 : (2 : Fin 3) ∉ C)
    (Z : Environment 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)) (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (κ : ℕ) (z : List Bool) {bZ fuelR fuelI : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuelR : ucPullBridgeFuel bZ 1 ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (helperOTSimExtQueries C) ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (helperOTProtocol M) (dummyAdversary 3 _ _) C Z κ)
        z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem (fot M).toProtocol (helperOTSim M) C Z κ)
        z fuelI).eval := by
  rw [TypedPush.eval_exec_ucTypedPushSystem (helperOTProtocol M) (dummyAdversary 3 _ _) C Z κ z
        hZ (Machine.isExtQueryBounded_id _) hfuelR,
      TypedPush.eval_exec_ucTypedPushSystem (fot M).toProtocol (helperOTSim M) C Z κ z
        hZ (helperOTSim_extQB M κ C) hfuelI, eval_exec_helperOT_dummy_eq M C h2 Z κ z]

/-- Exact zero-error `PMF Bool` equality between `helperOTProtocol M` (with `A`) and
`(fot M).toProtocol` (with `compSim (helperOTSim M) A`) in `ucTypedPushSystem` whenever
`(2 : Fin 3) ∉ C` (dyadic-free; embedded pull wrappers only; not ITM UC [Canetti2020]). -/
theorem eval_exec_helperOT_compSim_typedPush_eq {AdvQ AdvR : Type}
    (A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) AdvQ AdvR)
    {C : Finset (Fin 3)} (h2 : (2 : Fin 3) ∉ C)
    (Z : Environment 3 (OTInput M) (OTOutput M) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * helperOTSimExtQueries C) ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (helperOTProtocol M) A C Z κ) z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem (fot M).toProtocol (compSim (helperOTSim M) A) C Z κ)
        z fuelI).eval := by
  rw [TypedPush.eval_exec_ucTypedPushSystem (helperOTProtocol M) A C Z κ z hZ hA hfuelR,
      TypedPush.eval_exec_ucTypedPushSystem (fot M).toProtocol (compSim (helperOTSim M) A) C Z κ z
        hZ (isExtQueryBounded_compSim_helperOTSim M hA) hfuelI,
      exec_eq_exec_dummy (helperOTProtocol M) A, exec_compSim,
      eval_exec_helperOT_dummy_eq M C h2 (absorbAdversary C A Z) κ z]

/-- Zero-error honest-helper `Game.IndistinguishableWithin` realization against `dummyAdversary` in
`ucTypedPushGame`, quantifying `bZ` per admitted test (dyadic-free; embedded pull wrappers only). -/
theorem helperOT_dummy_typedPush_indistinguishableWithin_of_honest {Resource : Type*}
    {Within : ℕ → Resource → UCTest 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hHonest : ∀ κ r test, Within κ r test → (2 : Fin 3) ∉ test.corrupted)
    (hBudget : ∀ κ r test, Within κ r test →
      ∃ bZ, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        ucPullBridgeFuel bZ 1 ≤ fuelR κ test.aux ∧
        ucPullBridgeFuel bZ (helperOTSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (helperOTProtocol M) (dummyAdversary 3 _ _) fuelR)
      (ucTypedPushGame (fot M).toProtocol (helperOTSim M) fuelI) Within (fun _ _ => 0) := by
  intro κ r test hw
  obtain ⟨bZ, hZ, hfR, hfI⟩ := hBudget κ r test hw
  have heq := eval_exec_helperOT_dummy_typedPush_eq M (hHonest κ r test hw) test.env κ test.aux
    hZ hfR hfI
  simp only [ucTypedPushGame, TypedPush.typedPushGame, heq, Game.advantage_self, le_rfl]

/-- Zero-error honest-helper `Game.IndistinguishableWithin` realization against an arbitrary `A` via
`compSim (helperOTSim M) A` in `ucTypedPushGame`, quantifying `(bZ, tA)` per admitted test
(external-query bounds only; dyadic-free; embedded pull wrappers only). -/
theorem helperOT_compSim_typedPush_indistinguishableWithin_of_honest {AdvQ AdvR : Type}
    {Resource : Type*}
    (A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) AdvQ AdvR)
    {Within : ℕ → Resource → UCTest 3 (OTInput M) (OTOutput M) AdvQ AdvR → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hHonest : ∀ κ r test, Within κ r test → (2 : Fin 3) ∉ test.corrupted)
    (hBudget : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuelR κ test.aux ∧
        ucPullBridgeFuel bZ (tA * helperOTSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (helperOTProtocol M) A fuelR)
      (ucTypedPushGame (fot M).toProtocol (compSim (helperOTSim M) A) fuelI)
      Within (fun _ _ => 0) := by
  intro κ r test hw
  obtain ⟨bZ, tA, hZ, hA, hfR, hfI⟩ := hBudget κ r test hw
  have heq := eval_exec_helperOT_compSim_typedPush_eq M A (hHonest κ r test hw) test.env κ test.aux
    hZ hA hfR hfI
  simp only [ucTypedPushGame, TypedPush.typedPushGame, heq, Game.advantage_self, le_rfl]

/-- Zero-error honest-helper single-session `UC.compose` transfer against `dummyAdversary` in
`ucTypedPushGame` with `hybridSim (helperOTSim M)` and no call bound on `ρ` (dyadic-free; embedded
pull wrappers only). -/
theorem compose_dummy_typedPush_indistinguishableWithin_of_honest
    {In Out NetQ NetR : Type} {Resource : Type*}
    (ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M))
    {Within : ℕ → Resource → UCTest 3 In Out
      (RoutedNetQ 3 In (NetQ ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput M) (HelperOTNetR M))) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hHonest : ∀ κ r test, Within κ r test → (2 : Fin 3) ∉ test.corrupted)
    (hBudget : ∀ κ r test, Within κ r test →
      ∃ bZ, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        ucPullBridgeFuel bZ 1 ≤ fuelR κ test.aux ∧
        ucPullBridgeFuel bZ (helperOTSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (compose ρ (helperOTProtocol M)) (dummyAdversary 3 _ _) fuelR)
      (ucTypedPushGame (compose ρ (fot M).toProtocol)
        (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (helperOTSim M)) fuelI)
      Within (fun _ _ => 0) :=
  TypedPush.ucTypedPushGame_indistinguishableWithin
    (helperOT_compose_dummy_indistinguishableWithin_of_honest M ρ hHonest)
    (fun κ r test hw => let ⟨bZ, hZ, hfR, _⟩ := hBudget κ r test hw
      ⟨bZ, 1, hZ, Machine.isExtQueryBounded_id _, hfR⟩)
    (fun κ r test hw => let ⟨bZ, hZ, _, hfI⟩ := hBudget κ r test hw
      ⟨bZ, _, hZ, isExtQueryBounded_hybridSim_helperOTSim M κ test.corrupted, hfI⟩)

/-- Zero-error honest-helper single-session `UC.compose` transfer against an arbitrary outer `A` in
`ucTypedPushGame` with `compSim (hybridSim (helperOTSim M)) A` and no call bound on `ρ`
(dyadic-free; embedded pull wrappers only). -/
theorem compose_typedPush_indistinguishableWithin_of_honest
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M))
    (A : ExecAdversary 3 In Out (NetQ ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (NetR ⊕ RoutedNetR (OTOutput M) (HelperOTNetR M)) AdvQ AdvR)
    {Within : ℕ → Resource → UCTest 3 In Out AdvQ AdvR → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hHonest : ∀ κ r test, Within κ r test → (2 : Fin 3) ∉ test.corrupted)
    (hBudget : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuelR κ test.aux ∧
        ucPullBridgeFuel bZ (tA * helperOTSimExtQueries test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (compose ρ (helperOTProtocol M)) A fuelR)
      (ucTypedPushGame (compose ρ (fot M).toProtocol)
        (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
          (helperOTSim M)) A) fuelI)
      Within (fun _ _ => 0) :=
  TypedPush.ucTypedPushGame_indistinguishableWithin
    (helperOT_compose_indistinguishableWithin_of_honest M ρ hHonest A)
    (fun κ r test hw => let ⟨bZ, tA, hZ, hA, hfR, _⟩ := hBudget κ r test hw
      ⟨bZ, tA, hZ, hA, hfR⟩)
    (fun κ r test hw => let ⟨bZ, tA, hZ, hA, _, hfI⟩ := hBudget κ r test hw
      ⟨bZ, tA * helperOTSimExtQueries test.corrupted, hZ,
        hA.comp (isExtQueryBounded_hybridSim_helperOTSim M κ test.corrupted), hfI⟩)

/-- Polynomial-call-bounded honest-helper lift into `ucTypedPushSystem` with explicit simulator
`compSim (helperOTSim M) A` of budget `pA * 5 + 4` and exact advantage `0` under separate real and
ideal fuels (using per-activation-exact `helperOTSimExtQueries C`; dyadic-free; embedded pull
wrappers only; not ITM UC [Canetti2020]). -/
theorem helperOT_typedPush_callBounded_of_helperHonest {AdvQ AdvR : Type}
    (A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    (compSim (helperOTSim M) A).PolyBounded (pA * 5 + 4) ∧
      SimPolyBound (Polynomial.X * 5 + 4) pA (pA * 5 + 4) ∧
      ∀ (C : Finset (Fin 3)), (2 : Fin 3) ∉ C →
        ∀ (Z : Environment 3 (OTInput M) (OTOutput M) AdvQ AdvR) {pZ : Polynomial ℕ},
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuelR fuelI : ℕ},
            ucPullBridgeFuel (pZ.eval κ) (pA.eval κ) ≤ fuelR →
            ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * helperOTSimExtQueries C) ≤ fuelI →
            Game.advantage
              (TypedPush.exec (ucTypedPushSystem (helperOTProtocol M) A C Z κ) z fuelR).eval
              (TypedPush.exec (ucTypedPushSystem (fot M).toProtocol
                (compSim (helperOTSim M) A) C Z κ) z fuelI).eval = 0 := by
  have h5 : (4 : Polynomial ℕ) + 1 = 5 := by exact_mod_cast (rfl : 4 + 1 = 5)
  refine ⟨by simpa only [h5] using compSim_polyBounded (helperOTSim_polyBounded M) hA,
    by simpa only [compSimPoly, h5] using simPolyBound_compSim (4 : Polynomial ℕ) pA,
    fun C h2 Z _ hZ κ z _ _ hfR hfI => ?_⟩
  rw [eval_exec_helperOT_compSim_typedPush_eq M A h2 Z κ z
    (extQB_of_total (hZ κ z)) (hA κ C).isExtQueryBounded hfR hfI, Game.advantage_self]

end HonestHelper

/-! ### 3. Fixed-dyadic `Profile.execCut` and closed strict-PPT output-law lifts -/

section ExecCutAndPPT

variable {M : Type} [AddCommGroup M] [Fintype M] {encM : M ↪ List Bool}
  (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k)
include hdyad

/-- Fixed-dyadic `Profile.execCut` lift into `ucTypedPushSystem` (`#5285`; not uniform in
`Fintype.card M`; embedded pull wrappers only; not ITM UC [Canetti2020]): preserves
`helperOTExecCutTarget` eligibility and test admission (including ideal-side `ExecCap`) and gives
`Computational.Close` under explicit external-query and separate fuel schedules. -/
theorem helperOT_execCut_typedPush_of_helperHonest {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) Q R}
    (hA : (helperOTExecCutSource decM ctl).Eligible ctl A) :
    (helperOTExecCutTarget decM ctl).Eligible ctl (compSim (helperOTSim M) A) ∧
      ∀ (C : Finset (Fin 3)) (Z : Environment 3 (OTInput M) (OTOutput M) Q R),
        (helperOTExecCutSource decM ctl).Tests (helperOTPartyPort decM) ctl A C Z →
        (helperOTExecCutTarget decM ctl).Tests (helperOTPartyPort decM) ctl
          (compSim (helperOTSim M) A) C Z ∧
          ∀ {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * helperOTSimExtQueries C) ≤ fuelI κ z) →
            Computational.Close
              (fun κ z => TypedPush.exec (ucTypedPushSystem (helperOTProtocol M) A C Z κ)
                z (fuelR κ z))
              (fun κ z => TypedPush.exec (ucTypedPushSystem (fot M).toProtocol
                (compSim (helperOTSim M) A) C Z κ) z (fuelI κ z)) := by
  have hw := helperOT_execCut_witness_of_helperHonest decM hdyad ctl hA
  refine ⟨hw.eligible, fun C Z hZ => ⟨hw.carry C Z hZ, fun hZb hAb hfR hfI => ?_⟩⟩
  rcases hZ with ⟨_, ⟨_, h2⟩, _⟩
  exact Computational.Close.of_eval_eq fun κ z =>
    eval_exec_helperOT_compSim_typedPush_eq M A h2 Z κ z (hZb κ z) (hAb κ) (hfR κ z) (hfI κ z)

section GeneralPPT

variable {Q R : Type} (ctl : WordPort Q R)
  {A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) Q R}
  (hA : A.IsPPT (helperOTRealNetPort decM) ctl) (C : Finset (Fin 3))
  {Z : Environment 3 (OTInput M) (OTOutput M) Q R}
  (hZ : Z.IsPPT (helperOTPartyPort decM) ctl)
  (hcap : Computational.AdversaryCap (helperOTPartyPort decM) (helperOTRealNetPort decM) ctl A C Z)
  {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
  (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
  (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
include hA hZ hcap hZb hAb

/-- Closed uniform strict-PPT output law for the fueled real run across all `C : Finset (Fin 3)`
(including `2 ∈ C`), needing only real-side fuel (fixed dyadic `M`, `#5285`; via
`eval_exec_ucTypedPushSystem`, not a TM executing the push scheduler directly). -/
theorem isPPT_real_exec_helperOT_typedPush_execCut
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      TypedPush.exec (ucTypedPushSystem (helperOTProtocol M) A C Z κ) z (fuel κ z) :=
  TypedPush.isPPT_typedPush_of_eq (isPPT_real_exec_helperOT_execCut decM hdyad ctl hA C hZ hcap)
    hZb hAb hfuel

/-- Closed uniform strict-PPT output law for the fueled ideal `compSim` run across all
`C : Finset (Fin 3)` (including `2 ∈ C`; fixed dyadic `M`, `#5285`; via
`eval_exec_ucTypedPushSystem`, not a TM executing the push scheduler directly). -/
theorem isPPT_ideal_exec_helperOT_typedPush_execCut
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * helperOTSimExtQueries C) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      TypedPush.exec (ucTypedPushSystem (fot M).toProtocol (compSim (helperOTSim M) A) C Z κ)
        z (fuel κ z) :=
  TypedPush.isPPT_typedPush_of_eq (isPPT_ideal_exec_helperOT_execCut decM hdyad ctl hA C hZ hcap)
    hZb (fun κ => isExtQueryBounded_compSim_helperOTSim M (hAb κ)) hfuel

end GeneralPPT

/-- Closed uniform strict-PPT output law for the fueled ideal `helperOTSim M` run across all
`C : Finset (Fin 3)` (including `2 ∈ C`, no `AdversaryCap`; fixed dyadic `M`, `#5285`; via
`eval_exec_ucTypedPushSystem`, not a TM executing the push scheduler directly). -/
theorem isPPT_ideal_exec_helperOTSim_typedPush (C : Finset (Fin 3))
    {Z : Environment 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)) (RoutedNetR (OTOutput M) (HelperOTNetR M))}
    (hZ : Z.IsPPT (helperOTPartyPort decM) (helperOTRealNetPort decM))
    {bZ fuel : ℕ → List Bool → ℕ} (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (helperOTSimExtQueries C) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      TypedPush.exec (ucTypedPushSystem (fot M).toProtocol (helperOTSim M) C Z κ) z (fuel κ z) :=
  TypedPush.isPPT_typedPush_of_eq (isPPT_ideal_exec_helperOT_dummy decM hdyad C hZ)
    hZb (fun κ => helperOTSim_extQB M κ C) hfuel

end ExecCutAndPPT

/-! ### 4. Corrupted-helper (`C = {2}`) quantitative `1 / 2` separation -/

private abbrev HOTQ (M : Type) := RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)
private abbrev HOTR (M : Type) := RoutedNetR (OTOutput M) (HelperOTNetR M)
private abbrev HOTAdv (M : Type) :=
  ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply (HOTQ M) (HOTR M)
private abbrev HOTSched (M : Type) :=
  TypedPush.UCSched 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply (HOTQ M) (HOTR M)
private noncomputable abbrev HOTSys (M : Type) [AddCommGroup M] (S : HOTAdv M) (κ : ℕ) (b : Bool) :=
  ucTypedPushSystem (fot M).toProtocol S {2} (corruptHelperEnv M b) κ
private noncomputable abbrev HOTSt (M : Type) [AddCommGroup M] (S : HOTAdv M) (κ : ℕ) (b : Bool) :=
  TypedPush.SystemState (HOTSys M S κ b)

private def NetEnv {M : Type}
    (sE : Option (TypedPush.UCEnvCont 3 (OTInput M) (OTOutput M) (HOTQ M) (HOTR M))) : Prop :=
  sE = none ∨ ∃ (qA : HOTQ M) (k : HOTR M → ProbOracleComp (netSpec (HOTQ M) (HOTR M)) Bool),
    sE = some ⟨.inr qA, fun r => liftNet (k r)⟩

private def SafeTok {M : Type} :
    TypedPush.ActiveToken (TypedPush.ucEnvSig 3 (OTInput M) (OTOutput M) (HOTQ M) (HOTR M))
      (TypedPush.ucNodeSig 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
        (HOTQ M) (HOTR M)) → Prop
  | .env (.start _) | .node .proto ⟨.partyQuery, _⟩ => False
  | _ => True

private theorem ucProtoComp_fot_corruptHelper_net {M : Type} (κ : ℕ)
    (rq : RoutedNetQ 3 (OTInput M) OTBackdoor) (m : Option (OTMessages M)) (d a : Bool) :
    ∃ r m' d' a', ∀ b : Bool,
      (TypedPush.ucProtoComp (fot M).toProtocol κ {2}).handle ⟨.netQuery, rq⟩
        ⟨m, some b, d, a⟩ = pure (.emit .netReply r, ⟨m', some b, d', a'⟩) := by
  rcases rq with ⟨i, _⟩ | (_ | _ | _) <;> rcases m with _ | msgs <;> cases d <;> cases a
  all_goals try fin_cases i
  all_goals exact ⟨_, _, _, _, fun _ => by
    uc_norm [TypedPush.ucProtoComp, corruptRouter, routeNet, fot, IdealFunctionality.toProtocol,
      fotInput, UC.fot, OTState.status, StateT.run, Functor.map, StateT.map, Finset.mem_singleton,
      Fin.reduceEq, Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.true_and,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl⟩

private theorem runFrom_ideal_corruptHelper_eq {M : Type} [AddCommGroup M] (S : HOTAdv M)
    (κ m : ℕ) (ts₁ ts₂ : HOTSched M) (st₁ : HOTSt M S κ false) (st₂ : HOTSt M S κ true)
    (ho : ts₁.output = ts₂.output) (ht : ts₁.token = ts₂.token) (hh : ts₁.halted = ts₂.halted)
    (hsafe : SafeTok ts₁.token) (he : st₁.env = st₂.env) (ha : st₁.node .adv = st₂.node .adv)
    (hE : NetEnv st₁.env) (hP : ∃ msgs d a, st₁.node .proto = ⟨msgs, some false, d, a⟩ ∧
      st₂.node .proto = ⟨msgs, some true, d, a⟩) :
    (fun x => x.fst.output) <$> runFrom _ m ts₁ st₁ =
      (fun x => x.fst.output) <$> runFrom _ m ts₂ st₂ := by
  let rec hadvNet : ∀ (p : ProbOracleComp (netSpec (HOTQ M) (HOTR M)) Bool),
      advance (liftNet (n := 3) (In := OTInput M) (Out := OTOutput M) p) =
        (fun | .done a => .done a | .wait q c => .wait (.inr q) fun r => liftNet (c r)) <$>
          advance p
    | .pure _ => rfl
    | .liftBind (.inl _) c =>
      (bind_congr fun a => hadvNet (c a)).trans (map_bind (m := ProbComp) _ _ _).symm
    | .liftBind (.inr _) _ => rfl
  induction m generalizing ts₁ ts₂ st₁ st₂ with
  | zero => simp [runFrom_zero, ho]
  | succ m ih =>
    cases h1 : ts₁.output with
    | some _ => simp [runFrom_of_output_isSome, h1, ho.symm.trans h1]
    | none =>
      have h2 := ho.symm.trans h1
      cases ht1 : ts₁.token with
      | env d =>
        rw [runFrom_succ_env _ m h1 ht1, runFrom_succ_env _ m h2 (ht.symm.trans ht1), map_bind,
          map_bind, ← he]
        rcases d with _ | ⟨_ | _, msg⟩ | _
        on_goal 1 => exact (ht1 ▸ hsafe).elim
        all_goals rcases hE with h0 | ⟨qA, k, h0⟩
        all_goals rw [h0]
        on_goal 4 =>
          simp only [HOTSys, ucTypedPushSystem, execSystem, ucEnvComp, hadvNet, bind_map_left]
          exact bind_congr fun
            | .done _ => by simp [ucEnvAction, runFrom_of_output_isSome]
            | .wait q c => ih _ _ _ _ ho rfl hh trivial rfl ha (.inr ⟨q, c, rfl⟩) hP
        all_goals simp [HOTSys, ucTypedPushSystem, execSystem, ucEnvComp, runFrom_of_output_isSome]
      | node i inp =>
        have ht2 := ht.symm.trans ht1
        by_cases hmem : i ∈ ts₁.halted
        · rw [runFrom_succ_node_of_mem_halted _ m h1 ht1 hmem,
            runFrom_succ_node_of_mem_halted _ m h2 ht2 (hh ▸ hmem)]
          exact ih _ _ _ _ ho rfl hh trivial he ha hE hP
        · cases i with
          | adv =>
            rw [runFrom_succ_node _ m h1 ht1 hmem, runFrom_succ_node _ m h2 ht2 (hh ▸ hmem),
              map_bind, map_bind]
            refine (congrArg (· >>= _) (congrArg _ ha)).trans (bind_congr fun ⟨out, _⟩ => ?_)
            dsimp only [Prod.fst, Prod.snd]
            cases out
            on_goal 1 => rename_i port _
            on_goal 1 => cases port
            all_goals refine ih _ _ _ _ ?_ ?_ ?_ ?_ he ?_ hE ?_ <;>
              first | exact ho | rfl | trivial | simp [hh]
          | proto =>
            rcases inp with ⟨_ | _, msg⟩
            · exact (ht1 ▸ hsafe).elim
            · obtain ⟨msgs, d, a, hs1, hs2⟩ := hP
              obtain ⟨r, m', d', a', hp⟩ := ucProtoComp_fot_corruptHelper_net κ msg msgs d a
              rw [runFrom_succ_node_of_pure _ m h1 ht1 hmem (hs1 ▸ hp false),
                runFrom_succ_node_of_pure _ m h2 ht2 (hh ▸ hmem) (hs2 ▸ hp true)]
              refine ih _ _ _ _ ?_ ?_ ?_ ?_ he ?_ hE ⟨m', d', a', ?_, ?_⟩ <;>
                first | exact ho | rfl | exact hh | trivial

private theorem eval_exec_real_corruptHelperEnv_typedPush (M : Type) [AddCommGroup M] [Fintype M]
    (b : Bool) (κ : ℕ) (z : List Bool) {fuelR : ℕ} (hfuelR : 17 ≤ fuelR) :
    (TypedPush.exec (ucTypedPushSystem (helperOTProtocol M) (dummyAdversary 3 _ _) {2}
      (corruptHelperEnv M b) κ) z fuelR).eval = PMF.pure b := by
  have hcost : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (1 + 1))))
      (corruptHelperEnv M b κ z) 16 := by
    dsimp only [corruptHelperEnv, corruptHelperTail, queryParty, queryNet, liftNet,
      ProbOracleComp.query]
    exact .liftBind _ _ 14 fun _ => .liftBind _ _ 12 fun _ => .liftBind _ _ 8 fun _ =>
      .liftBind _ _ 4 fun _ => .liftBind _ _ 0 fun r => by
        rcases r with _ | (_ | _ | _ | ⟨_ | _⟩ | _) <;> exact .pure _ 0
  rw [TypedPush.eval_exec, TypedPush.eval_run_ucTypedPushSystem_of_cost (helperOTProtocol M)
    (dummyAdversary 3 _ _) {2} (corruptHelperEnv M b) κ z hcost
    (Machine.isExtQueryBounded_id _) hfuelR, PMF.map_comp,
    show (exec (helperOTProtocol M) (dummyAdversary 3 _ _) {2} (corruptHelperEnv M b) κ z).eval =
        PMF.pure b by
      rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
      uc_norm [corruptHelperEnv, corruptHelperTail, queryParty, queryNet, liftNet, corruptRouter,
        routeNet, helperOTProtocol, helperOTPartyStep, helperOTNetStep,
        HelperOTState.effectiveToken, StateT.run, Finset.mem_singleton, Fin.reduceEq,
        Option.isNone_none, decide_true, decide_false, ↓reduceIte, Bool.true_and, Bool.false_or,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.xor_false], PMF.pure_map]
  rfl

section CorruptHelper

variable (M : Type) [AddCommGroup M] [Fintype M]
  (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
    (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)) (RoutedNetR (OTOutput M) (HelperOTNetR M)))

/-- Corrupted-helper (`C = {2}`) separation in `ucTypedPushSystem` (dyadic-free): on
`corruptHelperEnv M false` and `corruptHelperEnv M true`, every simulator `S` (with no query bound)
at every ideal fuel `fuelI : ℕ` incurs advantage sum at least `1` once `17 ≤ fuelR`. -/
theorem helperOT_typedPush_corruptHelper_advantage_sum (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (fuelI : ℕ) (hfuelR : 17 ≤ fuelR) :
    (1 : ℝ≥0) ≤
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (helperOTProtocol M) (dummyAdversary 3 _ _)
          {2} (corruptHelperEnv M false) κ) z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fot M).toProtocol S
          {2} (corruptHelperEnv M false) κ) z fuelI).eval +
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (helperOTProtocol M) (dummyAdversary 3 _ _)
          {2} (corruptHelperEnv M true) κ) z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fot M).toProtocol S
          {2} (corruptHelperEnv M true) κ) z fuelI).eval := by
  have hrun : (run (HOTSys M S κ false) z fuelI).eval = (run (HOTSys M S κ true) z fuelI).eval := by
    let sP0 : ((fot M).toProtocol κ {2}).State := ({} : OTState M)
    let sP1 : ((fot M).toProtocol κ {2}).State := ({ senderMsgs := some ⟨0, 0⟩ } : OTState M)
    let sP2 (b : Bool) : ((fot M).toProtocol κ {2}).State := ⟨some ⟨0, 0⟩, some b, false, false⟩
    simp only [HOTSys, TypedPush.eval_run, TypedPush.eval_init_ucTypedPushSystem,
      show ((fot M).toProtocol κ {2}).init.eval = PMF.pure sP0 from ProbComp.eval_pure _, pmf_norm]
    refine congrArg ((S κ {2}).init.eval.bind) (funext fun sS => ?_)
    rw [← ProbComp.eval_map, ← ProbComp.eval_map]
    refine congrArg ProbComp.eval ?_
    have hP (i : Fin 3) (hi : i ∉ ({2} : Finset (Fin 3))) (x : OTInput M)
        {s s' : ((fot M).toProtocol κ {2}).State} (h : fotInput i x s = (none, s')) :
        (ucProtoComp (fot M).toProtocol κ {2}).handle ⟨.partyQuery, (i, x)⟩ s =
          pure (PushOutcome.emit PushProtoOut.partyReply none, s') := by
      uc_norm [ucProtoComp, corruptRouter, hi, fot, IdealFunctionality.toProtocol, StateT.run,
        ↓reduceIte, h]
    let hn := Finset.notMem_empty (α := PushRole) .proto
    have hE (b) := @runFrom_env_ucSysState _ _ _ _ _ _ _ (fot M).toProtocol S {2}
      (corruptHelperEnv M b) κ
    have hQ (b) := @runFrom_proto_ucSysState _ _ _ _ _ _ _ (fot M).toProtocol S {2}
      (corruptHelperEnv M b) κ
    change (fun x => x.fst.output) <$> runFrom _ fuelI _ (ucSysState _ _ _ _ _ none (.idle sS) sP0)
      = (fun x => x.fst.output) <$> runFrom _ fuelI _ (ucSysState _ _ _ _ _ none (.idle sS) sP0)
    rcases fuelI with _ | _ | _ | _ | _ | m
    all_goals repeat first
      | rw [hE false rfl rfl rfl, hE true rfl rfl rfl]
      | rw [hQ false rfl rfl hn (hP 0 (by decide) (.send ⟨0, 0⟩) (s := sP0) (s' := sP1) rfl),
          hQ true rfl rfl hn (hP 0 (by decide) (.send ⟨0, 0⟩) (s := sP0) (s' := sP1) rfl)]
      | rw [hQ false rfl rfl hn (hP 1 (by decide) (.choose false) (s := sP1) (s' := sP2 false) rfl),
          hQ true rfl rfl hn (hP 1 (by decide) (.choose true) (s := sP1) (s' := sP2 true) rfl)]
    all_goals try rfl
    refine runFrom_ideal_corruptHelper_eq S κ m _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | rfl | trivial | exact .inr ⟨_, _, rfl⟩ | exact ⟨some ⟨0, 0⟩, false, false, rfl, rfl⟩
  rw [eval_exec_real_corruptHelperEnv_typedPush M false κ z hfuelR,
    eval_exec_real_corruptHelperEnv_typedPush M true κ z hfuelR,
    show (TypedPush.exec (HOTSys M S κ false) z fuelI).eval =
      (TypedPush.exec (HOTSys M S κ true) z fuelI).eval by simp only [TypedPush.eval_exec, hrun]]
  have h01 : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
    rw [Game.advantage_comm, Game.advantage_pure_false]
    simp [Game.succProbability, PMF.pure_apply]
  rw [← h01]
  game_trans [(TypedPush.exec (HOTSys M S κ true) z fuelI).eval] using [le_rfl, le_rfl]

/-- Refutation of `Game.IndistinguishableWithin` in `ucTypedPushGame` below error `1 / 2` for every
simulator `S` and every ideal fuel schedule `fuelI` whenever `Within` admits both `5`-call `C = {2}`
tests `⟨{2}, corruptHelperEnv M b, aux⟩` at `(κ, r)` and `17 ≤ fuelR κ aux` (dyadic-free). -/
theorem not_helperOT_typedPush_indistinguishableWithin_corruptHelper {Resource : Type*}
    {Within : ℕ → Resource → UCTest 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {fuelR : ℕ → List Bool → ℕ} (fuelI : ℕ → List Bool → ℕ)
    (κ : ℕ) (r : Resource) (aux : List Bool)
    (hWithin : ∀ b : Bool, Within κ r ⟨{2}, corruptHelperEnv M b, aux⟩)
    (hfuelR : 17 ≤ fuelR κ aux) (hε : ε κ r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (helperOTProtocol M) (dummyAdversary 3 _ _) fuelR)
        (ucTypedPushGame (fot M).toProtocol S fuelI) Within ε := by
  intro hInd
  have h0 := hInd κ r ⟨{2}, corruptHelperEnv M false, aux⟩ (hWithin false)
  have h1 := hInd κ r ⟨{2}, corruptHelperEnv M true, aux⟩ (hWithin true)
  dsimp only [ucTypedPushGame, TypedPush.typedPushGame] at h0 h1
  have hsum := add_lt_add hε hε
  rw [add_halves (1 : ℝ≥0)] at hsum
  exact not_le_of_gt hsum
    ((helperOT_typedPush_corruptHelper_advantage_sum M S κ aux (fuelI κ aux) hfuelR).trans
      (add_le_add h0 h1))

end CorruptHelper

/-! ### 5. Honest-run completion and correctness (`C = ∅`, exact real threshold `23`) -/

/-- Seven-query honest-execution environment: submits `msgs` for sender `0` and `b` for receiver
`1`, schedules `deliverH2S`, `deliverH2R`, `deliverR2S`, and `deliverS2R`, polls receiver `1`, and
outputs `true` iff receiver `1` returns `some (.delivered (msgs.select b))`. -/
@[expose] def helperOTHonestEnv {M : Type} [DecidableEq M] (msgs : OTMessages M) (b : Bool) :
    Environment 3 (OTInput M) (OTOutput M) (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)) := fun _ _ => do
  let _ ← ProbOracleComp.query (.inl (0, .send msgs))
  let _ ← ProbOracleComp.query (.inl (1, .choose b))
  let _ ← ProbOracleComp.query (.inr (.inr .deliverH2S))
  let _ ← ProbOracleComp.query (.inr (.inr .deliverH2R))
  let _ ← ProbOracleComp.query (.inr (.inr .deliverR2S))
  let _ ← ProbOracleComp.query (.inr (.inr .deliverS2R))
  let out ← ProbOracleComp.query (.inl (1, .query))
  return decide (out = some (.delivered (msgs.select b)))

/-- `helperOTHonestEnv msgs b` makes at most `7` total calls (`3` party, `4` network, `0` coins). -/
theorem helperOTHonestEnv_isQueryBounded {M : Type} [DecidableEq M]
    (msgs : OTMessages M) (b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (helperOTHonestEnv msgs b κ z) 7 := by
  let spec := execSpec 3 (OTInput M) (OTOutput M) (HOTQ M) (HOTR M)
  have step : ∀ {q : (Fin 3 × OTInput M) ⊕ HOTQ M} {k : spec q → ProbOracleComp spec Bool} {n : ℕ},
      (∀ r, OracleComp.IsQueryBounded (k r) n) →
      OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (n + 1) :=
    fun hk => ((OracleComp.IsCostBounded.query _).bind hk).mono (by omega)
  exact step fun _ => step fun _ => step fun _ => step fun _ =>
    step fun _ => step fun _ => step fun _ => .pure _ 0

private theorem eval_exec_helperOTHonestEnv {M : Type} [AddCommGroup M] [Fintype M]
    [DecidableEq M] (msgs : OTMessages M) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol M) (dummyAdversary 3 _ _) ∅
      (helperOTHonestEnv msgs b) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  refine (PMF.bind_congr_on_support _ _ _ fun sP hsP => ?_).trans (PMF.bind_const _ _)
  simp only [corruptRouter, helperOTProtocol, Finset.notMem_empty, ↓reduceIte] at hsP
  supp_cases hsP with ⟨r0, r1, tau, rfl⟩
  uc_norm [helperOTHonestEnv, corruptRouter, routeNet, helperOTProtocol,
    Finset.notMem_empty, ↓reduceIte, StateT.run]
  cases b <;> cases tau <;>
    simp [helperOTPartyStep, helperOTNetStep, OTMessages.select,
      HelperOTState.effectivePair, HelperOTState.effectiveToken, HelperOTState.receiverOut]

/-- **Honest-run completion and exact real threshold (`C = ∅`):** on `helperOTHonestEnv msgs b`
(`3` party, `4` network queries), the real run times out below `23` and outputs `some true`
(delivering `msgs.select b`) for `23 ≤ fuel` (below `ucPullBridgeFuel 7 1 = 29` since party queries
bypass `.adv`), while the ideal run outputs `some true` for `31 ≤ fuelI`
(`3 * 2 + 4 * 2 * (2 + 1) + 1 = 31`, below `ucPullBridgeFuel 7 2 = 43`). -/
theorem helperOT_typedPush_honest_run_complete {M : Type} [AddCommGroup M] [Fintype M]
    [DecidableEq M] (msgs : OTMessages M) (b : Bool) (κ : ℕ) (z : List Bool) :
    let SR := ucTypedPushSystem (helperOTProtocol M) (dummyAdversary 3 _ _) ∅
      (helperOTHonestEnv msgs b) κ
    let SI := ucTypedPushSystem (fot M).toProtocol (helperOTSim M) ∅ (helperOTHonestEnv msgs b) κ
    (∀ fuel < 23, (run SR z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 23 ≤ fuel → (run SR z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuelI, 31 ≤ fuelI → (run SI z fuelI).eval = PMF.pure (some true)) := by
  intro SR SI
  have hcost (tA : ℕ) : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (tA + 1))))
      (helperOTHonestEnv msgs b κ z) (6 + 4 * (2 * (tA + 1))) := by
    dsimp only [helperOTHonestEnv]
    refine (ProbOracleComp.isCostBounded_query_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind fun _ =>
            ProbOracleComp.isCostBounded_query_bind fun _ =>
              ProbOracleComp.isCostBounded_query_bind fun _ =>
                ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0).mono ?_
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    omega
  have hpull := eval_exec_helperOTHonestEnv msgs b κ z
  refine ⟨fun fuel hf => TypedPush.eval_run_ucTypedPushSystem_dummy_eq_none (helperOTProtocol M)
      ∅ _ κ z (k := 22) (fun _ _ _ _ _ _ _ => rfl) (by omega),
    fun fuel hf => ?_, fun fuelI hfI => ?_⟩
  · rw [TypedPush.eval_run_ucTypedPushSystem_of_cost (helperOTProtocol M) (dummyAdversary 3 _ _)
      ∅ _ κ z (hcost 1) (Machine.isExtQueryBounded_id _) hf, hpull, PMF.pure_map]
  · have hS : (helperOTSim M κ ∅).IsExtQueryBounded 2 := by
      simpa [helperOTSimExtQueries] using helperOTSim_extQB M κ ∅
    rw [TypedPush.eval_run_ucTypedPushSystem_of_cost (fot M).toProtocol (helperOTSim M)
      ∅ _ κ z (hcost 2) hS hfI,
      ← eval_exec_helperOT_dummy_eq M ∅ (Finset.notMem_empty 2), hpull, PMF.pure_map]

/-! ### 6. Exact all-`bZ` fuel-timeout sharpness and under-fueled refutations -/

/-- **Exact all-`bZ` real-side fuel sharpness and equal-fuel truncation separation:** for every
`C : Finset (Fin 3)` (including all four honest-helper sets) and every `bZ : ℕ`, on
`repeatPushProbeEnv (.inr .deliverH2S) bZ`, the real run with `dummyAdversary` has exact
completion threshold `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`, the ideal run with `helperOTSim M` has
exact threshold `ucPullBridgeFuel bZ 0 = 2 * bZ + 1`, and `Game.advantage` is `1` whenever
`fuelR < ucPullBridgeFuel bZ 1` and `2 * bZ + 1 ≤ fuelI` (including every equal fuel
`2 * bZ + 1 ≤ fuel ≤ 4 * bZ` for `bZ ≥ 1`). -/
theorem helperOT_typedPush_real_fuel_sharpness (M : Type) [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (bZ κ : ℕ) (z : List Bool) :
    let SR := ucTypedPushSystem (helperOTProtocol M) (dummyAdversary 3 _ _) C
      (repeatPushProbeEnv (.inr .deliverH2S) bZ) κ
    let SI := ucTypedPushSystem (fot M).toProtocol (helperOTSim M) C
      (repeatPushProbeEnv (.inr .deliverH2S) bZ) κ
    (∀ f < ucPullBridgeFuel bZ 1, (run SR z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (run SR z f).eval = PMF.pure (some true)) ∧
      (∀ f < 2 * bZ + 1, (run SI z f).eval = PMF.pure none) ∧
      (∀ f, 2 * bZ + 1 ≤ f → (run SI z f).eval = PMF.pure (some true)) ∧
      (∀ fuelR fuelI, fuelR < ucPullBridgeFuel bZ 1 → 2 * bZ + 1 ≤ fuelI →
        Game.advantage (TypedPush.exec SR z fuelR).eval (TypedPush.exec SI z fuelI).eval = 1) := by
  intro SR SI
  obtain ⟨hRlt, hRge⟩ := TypedPush.eval_run_repeatPushProbeEnv_dummy
    (helperOTProtocol M) C (.inr .deliverH2S) κ z bZ
  have hf0 : ucPullBridgeFuel bZ 0 = 2 * bZ + 1 := by rw [ucPullBridgeFuel, Nat.mul_one]
  obtain ⟨hIlt, hIge⟩ := TypedPush.eval_run_repeatPushProbeEnv_of_reply
    (fot M).toProtocol (helperOTSim M) C (.inr .deliverH2S) κ z bZ
    (helperOTSim_handle_deliverH2S_exists_pure M κ C)
  exact ⟨hRlt, hRge, by rwa [← hf0], by rwa [← hf0], fun fR fI hfR hfI =>
    (TypedPush.advantage_typedPushGame_of_eval_run_eq_pure
      (hRlt fR hfR) (hIge fI (hf0 ▸ hfI))).trans rfl⟩

/-- **Exact all-`bZ` ideal-side `.abort` fuel sharpness:** for every `C : Finset (Fin 3)` and
`bZ : ℕ`, on `repeatPushProbeEnv (.inr .abort) bZ`, the ideal run with `helperOTSim M` has exact
completion threshold `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`, giving advantage `1` whenever
`fuelI < ucPullBridgeFuel bZ 1 ≤ fuelR`. When `0 ∈ C` and `1 ∈ C` (e.g. `C = {0, 1}`), this equals
`ucPullBridgeFuel bZ (helperOTSimExtQueries C)`, making the ideal threshold single-step sharp. -/
theorem helperOT_typedPush_ideal_abort_fuel_sharpness (M : Type) [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (bZ κ : ℕ) (z : List Bool) :
    let SR := ucTypedPushSystem (helperOTProtocol M) (dummyAdversary 3 _ _) C
      (repeatPushProbeEnv (.inr .abort) bZ) κ
    let SI := ucTypedPushSystem (fot M).toProtocol (helperOTSim M) C
      (repeatPushProbeEnv (.inr .abort) bZ) κ
    (∀ f < ucPullBridgeFuel bZ 1, (run SI z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (run SI z f).eval = PMF.pure (some true)) ∧
      (∀ fuelR fuelI, ucPullBridgeFuel bZ 1 ≤ fuelR → fuelI < ucPullBridgeFuel bZ 1 →
        Game.advantage (TypedPush.exec SR z fuelR).eval (TypedPush.exec SI z fuelI).eval = 1) ∧
      ((0 : Fin 3) ∈ C → (1 : Fin 3) ∈ C →
        ucPullBridgeFuel bZ (helperOTSimExtQueries C) = ucPullBridgeFuel bZ 1) := by
  intro SR SI
  obtain ⟨_, hRge⟩ := TypedPush.eval_run_repeatPushProbeEnv_dummy
    (helperOTProtocol M) C (.inr .abort) κ z bZ
  obtain ⟨P, hPinit, hPstep⟩ := helperOTSim_exists_abort_inv M κ C
  obtain ⟨hIlt, hIge⟩ := TypedPush.eval_run_repeatPushProbeEnv_of_forward
    (fot M).toProtocol (helperOTSim M) C (.inr .abort) κ z bZ (fun sA _ => P sA)
    (fun sA hsA _ _ => hPinit sA hsA) fun sA sP hPs => by
      obtain ⟨sA', hPs', hA⟩ := hPstep sA hPs
      exact ⟨.inr .abort, fun _ => pure (.inr .ack, sA'), hA, fun _ _ => ⟨_, sA', rfl, hPs'⟩⟩
  refine ⟨hIlt, hIge, fun fR fI hfR hfI => ?_,
    fun h0 h1 => by simp only [helperOTSimExtQueries, h0, h1, ↓reduceIte]⟩
  rw [Game.advantage_comm]
  exact (TypedPush.advantage_typedPushGame_of_eval_run_eq_pure
    (hIlt fI hfI) (hRge fR hfR)).trans rfl

/-- Refutation of `Game.IndistinguishableWithin` in `ucTypedPushGame` at every error `ε κ r < 1`
when either the real schedule falls below `ucPullBridgeFuel bZ 1` (with `2 * bZ + 1 ≤ fuelI`) or
the ideal schedule falls below `ucPullBridgeFuel bZ 1` (with `ucPullBridgeFuel bZ 1 ≤ fuelR`) on an
admitted `repeatPushProbeEnv` test (including honest-helper-restricted `Within`). -/
theorem not_helperOT_typedPush_indistinguishableWithin_of_fuel_lt (M : Type)
    [AddCommGroup M] [Fintype M] {Resource : Type*}
    {Within : ℕ → Resource → UCTest 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {fuelR fuelI : ℕ → List Bool → ℕ}
    (C : Finset (Fin 3)) (bZ κ : ℕ) (r : Resource) (z : List Bool)
    (hcase : (Within κ r ⟨C, repeatPushProbeEnv (.inr .deliverH2S) bZ, z⟩ ∧
        fuelR κ z < ucPullBridgeFuel bZ 1 ∧ 2 * bZ + 1 ≤ fuelI κ z) ∨
      (Within κ r ⟨C, repeatPushProbeEnv (.inr .abort) bZ, z⟩ ∧
        ucPullBridgeFuel bZ 1 ≤ fuelR κ z ∧ fuelI κ z < ucPullBridgeFuel bZ 1))
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (helperOTProtocol M) (dummyAdversary 3 _ _) fuelR)
        (ucTypedPushGame (fot M).toProtocol (helperOTSim M) fuelI) Within ε := by
  intro hInd
  rcases hcase with ⟨hw, hfR, hfI⟩ | ⟨hw, hfR, hfI⟩
  · have ⟨_, _, _, _, hadv⟩ := helperOT_typedPush_real_fuel_sharpness M C bZ κ z
    have hb := hInd κ r ⟨C, repeatPushProbeEnv (.inr .deliverH2S) bZ, z⟩ hw
    dsimp only [ucTypedPushGame, TypedPush.typedPushGame] at hb
    rw [hadv _ _ hfR hfI] at hb
    exact not_le_of_gt hε hb
  · have ⟨_, _, hadv, _⟩ := helperOT_typedPush_ideal_abort_fuel_sharpness M C bZ κ z
    have hb := hInd κ r ⟨C, repeatPushProbeEnv (.inr .abort) bZ, z⟩ hw
    dsimp only [ucTypedPushGame, TypedPush.typedPushGame] at hb
    rw [hadv _ _ hfR hfI] at hb
    exact not_le_of_gt hε hb

/-! ### 7. Closed inline non-vacuity and boundary witnesses -/

-- Non-dyadic `ZMod 3`: tight `helperOTSimExtQueries` on all four honest-helper sets, honest run
-- (`22`/`23` real, `31` ideal), and zero-error `Game.IndistinguishableWithin` at `(5, 9)`.
private example :
    let D := dummyAdversary 3 (HOTQ (ZMod 3)) (HOTR (ZMod 3))
    let SR := ucTypedPushSystem (helperOTProtocol (ZMod 3)) D ∅ (helperOTHonestEnv ⟨1, 2⟩ true) 0
    let SI := ucTypedPushSystem (fot (ZMod 3)).toProtocol (helperOTSim (ZMod 3)) ∅
      (helperOTHonestEnv ⟨1, 2⟩ true) 0
    (helperOTSim (ZMod 3) 0 {0, 1}).IsExtQueryBounded 1 ∧
      ¬ (helperOTSim (ZMod 3) 0 {0, 1}).IsExtQueryBounded 0 ∧
      ¬ (helperOTSim (ZMod 3) 0 ∅).IsExtQueryBounded 1 ∧
      ¬ (helperOTSim (ZMod 3) 0 {0}).IsExtQueryBounded 1 ∧
      ¬ (helperOTSim (ZMod 3) 0 {1}).IsExtQueryBounded 2 ∧
      (run SR [] 22).eval = PMF.pure none ∧ (run SR [] 23).eval = PMF.pure (some true) ∧
      (run SI [] 31).eval = PMF.pure (some true) ∧
      Game.IndistinguishableWithin (ucTypedPushGame (helperOTProtocol (ZMod 3)) D fun _ _ => 5)
        (ucTypedPushGame (fot (ZMod 3)).toProtocol (helperOTSim (ZMod 3)) fun _ _ => 9)
        (fun κ (_ : Unit) test => (2 : Fin 3) ∉ test.corrupted ∧
          ProbOracleComp.IsQueryBounded (test.env κ test.aux) 1) (fun _ _ => 0) := by
  obtain ⟨hlt, hge, hI⟩ := helperOT_typedPush_honest_run_complete (M := ZMod 3) ⟨1, 2⟩ true 0 []
  refine ⟨(helperOTSim_handle_extCostBounded_iff (ZMod 3) 0 {0, 1} 1).mpr (by decide),
    fun h => absurd ((helperOTSim_handle_extCostBounded_iff (ZMod 3) 0 {0, 1} 0).mp h) (by decide),
    fun h => absurd ((helperOTSim_handle_extCostBounded_iff (ZMod 3) 0 ∅ 1).mp h) (by decide),
    fun h => absurd ((helperOTSim_handle_extCostBounded_iff (ZMod 3) 0 {0} 1).mp h) (by decide),
    fun h => absurd ((helperOTSim_handle_extCostBounded_iff (ZMod 3) 0 {1} 2).mp h) (by decide),
    hlt 22 (by omega), hge 23 le_rfl, hI 31 le_rfl,
    helperOT_dummy_typedPush_indistinguishableWithin_of_honest (ZMod 3)
      (fun _ _ _ h => h.left) fun _ _ test h => ⟨1, h.right, by decide, by
        dsimp only [ucPullBridgeFuel, helperOTSimExtQueries]
        split_ifs <;> omega⟩⟩

-- Dyadic `ZMod 2` 5-query `Profile.execCut` and closed `IsPPT` witness at `C = {0}`, `(21, 31)`.
private example :
    let e : ZMod 2 ≃ Bool :=
      ⟨fun x => decide (x = 1), fun b => if b then 1 else 0, by decide, by decide⟩
    let dec := Decoder.bool.mapEquiv e
    let D := dummyAdversary 3 (HOTQ (ZMod 2)) (HOTR (ZMod 2))
    let Z := corruptHelperEnv (ZMod 2) true
    let R κ z := TypedPush.exec (ucTypedPushSystem (helperOTProtocol (ZMod 2)) D {0} Z κ) z 21
    let I κ z := TypedPush.exec (ucTypedPushSystem (fot (ZMod 2)).toProtocol
      (compSim (helperOTSim (ZMod 2)) D) {0} Z κ) z 31
    (helperOTExecCutTarget dec (helperOTRealNetPort dec)).Tests (helperOTPartyPort dec)
        (helperOTRealNetPort dec) (compSim (helperOTSim (ZMod 2)) D) {0} Z ∧
      Computational.Close R I ∧ IsPPT encBool R ∧ IsPPT encBool I := by
  intro e dec D Z R I
  have hdyad : ∃ k, Fintype.card (ZMod 2) = 2 ^ k := ⟨1, by decide⟩
  have hElig := helperOTExecCutSource_eligible_dummy dec
  have hT := helperOTExecCutSource_tests_dummy dec (C := {0}) (by decide)
    (corruptHelperEnv_isPPT dec true)
  have hZb κ z := extQB_of_total (corruptHelperEnv_isQueryBounded (ZMod 2) true κ z)
  have hAb (κ : ℕ) : (D κ {0}).IsExtQueryBounded 1 := Machine.isExtQueryBounded_id _
  obtain ⟨hT', hClose⟩ := (helperOT_execCut_typedPush_of_helperHonest dec hdyad
    (helperOTRealNetPort dec) hElig).right {0} Z hT
  rcases hT with ⟨hZppt, _, hcap⟩
  exact ⟨hT', hClose hZb hAb (fun _ _ => by decide) (fun _ _ => by decide),
    isPPT_real_exec_helperOT_typedPush_execCut dec hdyad (helperOTRealNetPort dec) hElig.left {0}
      hZppt hcap hZb hAb (fun _ _ => by decide),
    isPPT_ideal_exec_helperOT_typedPush_execCut dec hdyad (helperOTRealNetPort dec) hElig.left {0}
      hZppt hcap hZb hAb (fun _ _ => by decide)⟩

-- Negative `ZMod 2` contrasts: `C = {2}` refutes `1 / 4` at `(17, 0)` (no simulator query bound);
-- honest-helper `ucWithinCalls` refutes `1 / 2` at `4`, `8`, and `(5, 4)` (`C = {0, 1}`).
private example :
    let D := dummyAdversary 3 (HOTQ (ZMod 2)) (HOTR (ZMod 2))
    let W κ q (test : UCTest 3 (OTInput (ZMod 2)) (OTOutput (ZMod 2)) _ _) :=
      (2 : Fin 3) ∉ test.corrupted ∧ ucWithinCalls κ q test
    let GR f := ucTypedPushGame (helperOTProtocol (ZMod 2)) D fun _ _ => f
    let GI f := ucTypedPushGame (fot (ZMod 2)).toProtocol (helperOTSim (ZMod 2)) fun _ _ => f
    ¬ Game.IndistinguishableWithin (GR 17) (GI 0) ucWithinCalls (fun _ _ => 1 / 4) ∧
      ¬ Game.IndistinguishableWithin (GR 4) (GI 4) W (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin (GR 8) (GI 8) W (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin (GR 5) (GI 4) W (fun _ _ => 1 / 2) :=
  ⟨not_helperOT_typedPush_indistinguishableWithin_corruptHelper (ZMod 2) (helperOTSim (ZMod 2))
      (fun _ _ => 0) 0 5 [] (fun b => corruptHelperEnv_isQueryBounded (ZMod 2) b 0 [])
      (by decide) (by norm_num),
    not_helperOT_typedPush_indistinguishableWithin_of_fuel_lt (ZMod 2) ∅ 1 0 1 []
      (.inl ⟨⟨by decide, TypedPush.repeatPushProbeEnv_isQueryBounded _ 1 0 []⟩,
        by decide, by decide⟩)
      (by norm_num),
    not_helperOT_typedPush_indistinguishableWithin_of_fuel_lt (ZMod 2) ∅ 2 0 2 []
      (.inl ⟨⟨by decide, TypedPush.repeatPushProbeEnv_isQueryBounded _ 2 0 []⟩,
        by decide, by decide⟩)
      (by norm_num),
    not_helperOT_typedPush_indistinguishableWithin_of_fuel_lt (ZMod 2) {0, 1} 1 0 1 []
      (.inr ⟨⟨by decide, TypedPush.repeatPushProbeEnv_isQueryBounded _ 1 0 []⟩,
        by decide, by decide⟩)
      (by norm_num)⟩

end Cslib.Crypto.Protocols.UC.HelperOT

end
