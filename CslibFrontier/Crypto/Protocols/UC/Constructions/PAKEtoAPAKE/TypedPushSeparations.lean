/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Concrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.TypedPush
import CslibFrontier.Probability.PMF.Support

/-!
# Typed-Push (`UC.TypedPush`) Separations and Fuel Sharpness for `PAKE-to-aPAKE`

Original library results (no cited theorem is claimed; no computational hardness assumption) lifting
the local stolen-verifier separation and offline-budget sharpness of salted-hash `PAKE-to-aPAKE`
into `ucTypedPushSystem`, together with exact scheduler-fuel thresholds complementing
`CslibFrontier/Crypto/Protocols/UC/Constructions/PAKEtoAPAKE/TypedPush.lean`. Shared global-RO
(`gRO` and authenticated `goroSetup`) impossibility lifts in `ucGTypedPushSystem` live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/PAKEtoAPAKE/TypedPushGlobal.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.pakeToApakeSaltProbeEnv`: three-query from-idle probe
  (`storePwdFile`, `serverSession`, `readServerSalt`) separating the real `9`-step threshold from
  the ideal `11`-step threshold of `pakeToApakeSim` whenever server `0` is honest.

## Main results

* **Exact honest-completion timeout and stolen-verifier separation:**
  `pakeToApakeLocal_typedPush_honest_complete_eq_none` (`fuel ≤ 46` timeout matching `47`),
  `stolenVerifierImpersonateEnv_isExtQueryBounded`, `eval_run_pakeToApake_typedPush_stolenVerifier`
  (`24` vs. `25` for `allowEnvCompromise = true`, `0 ∉ C`),
  `advantage_pakeToApakeLocal_typedPush_stolenVerifier_sim_eq_one`,
  `eval_exec_fapake_typedPush_stolenVerifier_le_of_isBounded`,
  `advantage_pakeToApakeLocal_typedPush_stolenVerifier_ge_of_isBounded`,
  `not_indistinguishableWithin_pakeToApakeLocal_fapake_typedPush`,
  `eval_exec_fapake_typedPush_stolenVerifierGuessSim`.
* **Fuel-timeout sharpness:** `pakeToApake_typedPush_real_fuel_sharpness`,
  `pakeToApake_typedPush_ideal_oneQuery_fuel_sharpness`,
  `pakeToApakeSaltProbeEnv_isQueryBounded`, `pakeToApake_typedPush_saltProbe_fuel_sharpness`,
  `pakeToApakeSim_typedPush_activation_fuel_sharpness`,
  `not_pakeToApake_typedPush_indistinguishableWithin_of_fuel_lt`.

## Scope and model boundary

* **Embedded pull-bridge wrappers only:** quantifies strictly over `ucTypedPushSystem`, not native
  `PushComponent`/`EnvComponent` participants; statistical, unbounded-local-computation, fixed
  two-party, static-corruption model. No equivalence to ITM UC [Canetti2020] is claimed.
* **Arbitrary ideal fuel vs. zero-timeout persistence:** since `TypedPush.exec` maps `none` to
  `false`, stolen-verifier ideal upper bounds and advantage lower bounds hold for **every**
  `fuel₂ : ℕ`; zero-timeout clauses certify persistence once `8 * qS + 17 ≤ fuel₂` (`41` for
  `pakeToApakeSim`).
* **Fuel-sharpness boundary:** `ucPullBridgeFuel 1 3 = 9` is exact for one `deliverServerConfirm`
  activation in `runFrom` (`8` vs. `9`). From idle `selectFapake`, one query triggers at most `1`
  ideal query (`4` vs. `5`), and `pakeToApakeSaltProbeEnv` triggers a `2`-query `readServerSalt`
  (`9` real vs. `11` ideal); thus `ucPullBridgeFuel bZ 3` is sufficient, not tight at every `bZ`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC model context only.
* [S. Jarecki, H. Krawczyk, J. Xu, *OPAQUE: An Asymmetric PAKE Protocol Secure Against
  Pre-Computation Attacks*][JareckiKrawczykXu2018]: aPAKE background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC.PAKE Cslib.Crypto.Protocols.UC.APAKE
open Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
open scoped NNReal ENNReal

private abbrev LocalRQ : Type := RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ
private abbrev LocalRR : Type := RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR

private abbrev localProto (allow : Bool) (saltLen outLen keyLen kcLen : ℕ → ℕ) :=
  composeHetFamily (pakeToApakeLocalHybrid allow saltLen keyLen)
    (pakeToApakeSubProtocols outLen keyLen kcLen)

private theorem cost_query_bind {ι α : Type} {spec : ι → Type} {cost : ℕ ⊕ ι → ℕ}
    {q : ι} {k : spec q → ProbOracleComp spec α} {m : ℕ}
    (hk : ∀ r, OracleComp.IsCostBounded cost (k r) m) :
    OracleComp.IsCostBounded cost (ProbOracleComp.query q >>= k) (cost (.inr q) + m) :=
  (OracleComp.IsCostBounded.query (cost := cost) (.inr q)).bind hk

/-! ### 1. Exact honest-completion timeout and stolen-verifier separation -/

/-- **Exact honest-completion timeout lower bound (`fuel ≤ 46`):** matching
`pakeToApakeLocal_typedPush_honest_complete` (`47 ≤ fuel`), `pakeToApakeHonestCompleteEnv` times out
with probability `1` at `C = ∅` for every `fuel ≤ 46` and both compromise modes. -/
theorem pakeToApakeLocal_typedPush_honest_complete_eq_none (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (uid : APAKEUserId) (sid : PAKESessionId)
    (pw : List Bool) (κ : ℕ) (z : List Bool) {fuel : ℕ} (hfuel : fuel ≤ 46) :
    (run (ucTypedPushSystem
      (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen))
      (dummyAdversary 2 _ _) ∅ (pakeToApakeHonestCompleteEnv uid sid pw) κ) z fuel).eval =
      PMF.pure none := by
  refine eval_run_ucTypedPushSystem_dummy_eq_none_of_true _ ∅ _ κ z ?_
    (pakeToApakeLocal_typedPush_honest_complete allowEnvCompromise saltLen outLen keyLen kcLen
      uid sid pw κ z le_rfl) hfuel
  unfold pakeToApakeHonestCompleteEnv
  refine .query_party fun _ => .query_adv fun _ => .query_party fun _ => .query_adv fun _ => ?_
  split
  · refine .query_party fun _ => .query_adv fun _ => .query_adv fun _ => .query_adv fun _ =>
      .query_adv fun _ => .query_adv fun _ => ?_
    split
    · exact .query_adv fun _ => .query_adv fun _ => .query_party fun _ => .query_party fun _ =>
        .pure_zero _
    · exact .pure_of_not rfl
  · exact .pure_of_not rfl

private theorem stolenVerifier_cost (keyLen : ℕ → ℕ) (cP cA κ : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => cP) (fun _ => cA)))
      (stolenVerifierImpersonateEnv keyLen κ z) (4 * cP + 4 * cA) := by
  have h : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => cP) (fun _ => cA)))
      (stolenVerifierImpersonateEnv keyLen κ z)
      (0 + (cP + (cP + (cA + (cP + (cA + (cA + (cA + (cP + 0))))))))) := by
    unfold stolenVerifierImpersonateEnv
    refine (ProbOracleComp.isCostBounded_sample _ _).bind fun _ =>
      cost_query_bind fun _ => cost_query_bind fun _ => cost_query_bind fun _ =>
        cost_query_bind fun _ => ?_
    split
    · exact cost_query_bind fun _ => cost_query_bind fun _ => cost_query_bind fun _ =>
        cost_query_bind fun _ => .pure _ 0
    · exact .pure _ _
  exact h.mono (by omega)

/-- `stolenVerifierImpersonateEnv` makes at most `8` external queries (`4` party and `4` adversary
queries, plus `1` uncharged password sample; `9` total calls). -/
theorem stolenVerifierImpersonateEnv_isExtQueryBounded (keyLen : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (stolenVerifierImpersonateEnv keyLen κ z) 8 :=
  (stolenVerifier_cost keyLen 1 1 κ z).of_le fun | .inl _ | .inr (.inl _) | .inr (.inr _) => le_rfl

section StolenVerifier

variable (saltLen outLen keyLen kcLen : ℕ → ℕ)

/-- Exact typed-push real-world characterization of `stolenVerifierImpersonateEnv` across both
compromise modes and all `C` at `25 ≤ fuel` (tightening `ucPullBridgeFuel 8 1 = 33`), plus exact
timeout for every `fuel ≤ 24` whenever `allowEnvCompromise = true` and `0 ∉ C`. -/
theorem eval_run_pakeToApake_typedPush_stolenVerifier (allowEnvCompromise : Bool)
    (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let SR := ucTypedPushSystem
      (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen))
      (dummyAdversary 2 _ _) C (stolenVerifierImpersonateEnv keyLen) κ
    (∀ fuel, 25 ≤ fuel →
      (run SR z fuel).eval = PMF.pure (some (allowEnvCompromise && decide ((0 : Fin 2) ∉ C)))) ∧
    (allowEnvCompromise = true → (0 : Fin 2) ∉ C →
      ∀ fuel ≤ 24, (run SR z fuel).eval = PMF.pure none) := by
  intro SR
  have hdone : ∀ fuel, 25 ≤ fuel →
      (run SR z fuel).eval = PMF.pure (some (allowEnvCompromise && decide ((0 : Fin 2) ∉ C))) :=
    fun fuel hf => by
      rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 2 _ _) C _ κ z
          (stolenVerifier_cost keyLen 2 4 κ z) (Machine.isExtQueryBounded_id _) hf,
        eval_exec_pakeToApake_stolenVerifier, PMF.pure_map]
  refine ⟨hdone, fun ha h0 fuel hf => ?_⟩
  have h25 := hdone 25 le_rfl
  rw [ha, decide_eq_true h0, Bool.and_self] at h25
  refine eval_run_ucTypedPushSystem_dummy_eq_none_of_true
    (localProto allowEnvCompromise saltLen outLen keyLen kcLen)
    C (stolenVerifierImpersonateEnv keyLen) κ z (k := 24) ?_ h25 hf
  have hsamp {k : List Bool → ProbOracleComp PAKEtoAPAKELocalExecSpec Bool}
      (hk : ∀ pw, HasMinDummyStepsFor id (k pw) 24) :
      HasMinDummyStepsFor id (ProbOracleComp.sample (BitString.uniformBits κ) >>= k) 24 :=
    fun a => hk (BitString.lowBits κ a.val)
  unfold stolenVerifierImpersonateEnv
  refine hsamp fun _ => .query_party fun _ => .query_party fun _ => .query_adv fun _ =>
    .query_party fun _ => ?_
  split
  · exact .query_adv fun _ => .query_adv fun _ => .query_adv fun _ => .query_party fun _ =>
      .pure_zero _
  · exact .pure_of_not rfl

/-- Against `pakeToApakeSim`, `stolenVerifierImpersonateEnv` attains exact advantage `1` on every
honest-server corruption set `0 ∉ C` (`∅` and `{1}`), every `κ`, every `25 ≤ fuel₁`, and **every**
`fuel₂ : ℕ`, with zero ideal timeout once `41 ≤ fuel₂` (`4 * 2 + 4 * 8 + 1`). -/
theorem advantage_pakeToApakeLocal_typedPush_stolenVerifier_sim_eq_one {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) {fuel₁ : ℕ} (hfuel₁ : 25 ≤ fuel₁) (fuel₂ : ℕ) :
    let SR := ucTypedPushSystem (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) C (stolenVerifierImpersonateEnv keyLen) κ
    let SI := ucTypedPushSystem (fapakeUniform keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C (stolenVerifierImpersonateEnv keyLen) κ
    Game.advantage (exec SR z fuel₁).eval (exec SI z fuel₂).eval = 1 ∧
      (41 ≤ fuel₂ → (run SI z fuel₂).eval none = 0) := by
  intro SR SI
  have hR : (run SR z fuel₁).eval = PMF.pure (some true) := by
    simpa [SR, pakeToApakeLocalProtocol, h0] using
      (eval_run_pakeToApake_typedPush_stolenVerifier saltLen outLen keyLen kcLen true C κ z).1
        fuel₁ hfuel₁
  have hIrun : ∀ f, 41 ≤ f → (run SI z f).eval =
      (UC.exec (fapakeUniform keyLen).toProtocol (pakeToApakeSim saltLen outLen keyLen kcLen) C
        (stolenVerifierImpersonateEnv keyLen) κ z).eval.map some := fun f hf =>
    eval_run_ucTypedPushSystem_of_cost _ (pakeToApakeSim saltLen outLen keyLen kcLen) C _ κ z
      (stolenVerifier_cost keyLen 2 8 κ z)
      (pakeToApakeSim_isExtQueryBounded_three _ _ _ _ κ C) hf
  have hpull := advantage_pakeToApakeLocal_stolenVerifier_sim_eq_one
    saltLen outLen keyLen kcLen h0 κ z
  have hpullR : (UC.exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) C (stolenVerifierImpersonateEnv keyLen) κ z).eval = PMF.pure true := by
    simpa [pakeToApakeLocalProtocol, h0] using
      eval_exec_pakeToApake_stolenVerifier saltLen outLen keyLen kcLen true C κ z
  rw [UC.advantage, hpullR, Game.advantage_pure_true_left] at hpull
  have hsucc0 : Game.succProbability (UC.exec (fapakeUniform keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C
      (stolenVerifierImpersonateEnv keyLen) κ z).eval ≤ 0 := by
    have hadd := Game.succProbability_add_failProbability (UC.exec (fapakeUniform keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C (stolenVerifierImpersonateEnv keyLen) κ z).eval
    rw [hpull] at hadd
    exact (add_right_cancel (hadd.trans (zero_add 1).symm)).le
  have hI0 := (succProbability_exec_le_of_run_eq SI z (hIrun 41 le_rfl) fuel₂).trans hsucc0
  refine ⟨le_antisymm (Game.advantage_le_one _ _) ?_, fun hf => ?_⟩
  · simpa only [tsub_zero] using one_sub_le_advantage_exec_of_run_eq hR hI0
  · rw [hIrun fuel₂ hf, PMF.map_apply]
    simp

variable (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
  (APAKEBackQ (List Bool)) APAKEBackR
  (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
  (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))

/-- Pointwise ideal-world stolen-verifier upper bound on `C = {1}` for any simulator bounded by `qS`
at `(κ, {1})` and **every** `fuel₂ : ℕ`, with zero timeout once `8 * qS + 17 ≤ fuel₂`. -/
theorem eval_exec_fapake_typedPush_stolenVerifier_le_of_isBounded {κ qS : ℕ}
    (hS : (S κ {1}).IsBounded qS) (z : List Bool) (fuel₂ : ℕ) :
    let SI := ucTypedPushSystem (fapakeUniform keyLen).toProtocol S {1}
      (stolenVerifierImpersonateEnv keyLen) κ
    Game.succProbability (exec SI z fuel₂).eval ≤ pakeToApakeStolenVerifierIdealBound qS κ ∧
      (8 * qS + 17 ≤ fuel₂ → (run SI z fuel₂).eval none = 0) := by
  intro SI
  have hIrun : ∀ f, 8 * qS + 17 ≤ f → (run SI z f).eval =
      (UC.exec (fapakeUniform keyLen).toProtocol S {1}
        (stolenVerifierImpersonateEnv keyLen) κ z).eval.map some := fun f hf =>
    eval_run_ucTypedPushSystem_of_cost _ S {1} _ κ z
      (stolenVerifier_cost keyLen 2 (2 * (qS + 1)) κ z) hS.isExtQueryBounded (by omega)
  refine ⟨(succProbability_exec_le_of_run_eq SI z (hIrun _ le_rfl) fuel₂).trans
      (eval_exec_fapake_stolenVerifier_le_of_isBounded keyLen S hS z), fun hf => ?_⟩
  rw [hIrun fuel₂ hf, PMF.map_apply]
  simp

/-- Pointwise typed-push stolen-verifier advantage lower bound on `C = {1}` for every `25 ≤ fuel₁`
and **every** `fuel₂ : ℕ`. -/
theorem advantage_pakeToApakeLocal_typedPush_stolenVerifier_ge_of_isBounded {κ qS fuel₁ : ℕ}
    (hS : (S κ {1}).IsBounded qS) (z : List Bool) (hfuel₁ : 25 ≤ fuel₁) (fuel₂ : ℕ) :
    1 - pakeToApakeStolenVerifierIdealBound qS κ ≤
      Game.advantage
        (exec (ucTypedPushSystem (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
          (dummyAdversary 2 _ _) {1} (stolenVerifierImpersonateEnv keyLen) κ) z fuel₁).eval
        (exec (ucTypedPushSystem (fapakeUniform keyLen).toProtocol S {1}
          (stolenVerifierImpersonateEnv keyLen) κ) z fuel₂).eval :=
  one_sub_le_advantage_exec_of_run_eq
    (by
      simpa [pakeToApakeLocalProtocol] using
        (eval_run_pakeToApake_typedPush_stolenVerifier saltLen outLen keyLen kcLen true {1} κ z).1
          fuel₁ hfuel₁)
    (eval_exec_fapake_typedPush_stolenVerifier_le_of_isBounded keyLen S hS z fuel₂).1

/-- Concrete `ucTypedPushGame` refutation for `pakeToApakeLocalProtocol` against unmodified
`fapakeUniform` on any test class `Within` admitting `⟨{1}, stolenVerifierImpersonateEnv keyLen, z⟩`
(covering `ucWithinCalls` for `qZ ≥ 9` and external-query classes for `bZ ≥ 8`), for
`25 ≤ fuel₁ κ z` and arbitrary `fuel₂`. -/
theorem not_indistinguishableWithin_pakeToApakeLocal_fapake_typedPush {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0} {κ qS : ℕ} {r : Resource}
    {z : List Bool} (hS : (S κ {1}).IsBounded qS)
    (hW : Within κ r ⟨{1}, stolenVerifierImpersonateEnv keyLen, z⟩)
    (hfuel₁ : 25 ≤ fuel₁ κ z) (hε : ε κ r < 1 - pakeToApakeStolenVerifierIdealBound qS κ) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
          (dummyAdversary 2 _ _) fuel₁)
        (ucTypedPushGame (fapakeUniform keyLen).toProtocol S fuel₂) Within ε := fun hInd =>
  not_le_of_gt (hε.trans_le
    (advantage_pakeToApakeLocal_typedPush_stolenVerifier_ge_of_isBounded
      saltLen outLen keyLen kcLen S hS z hfuel₁ (fuel₂ κ z)))
    (hInd κ r ⟨{1}, stolenVerifierImpersonateEnv keyLen, z⟩ hW)

/-- **Offline query-budget sharpness in `ucTypedPushSystem`:** for every `qS : ℕ` and
`8 * max qS 1 + 17 ≤ fuel₂`, `stolenVerifierGuessSim keyLen κ qS` completes with zero timeout and
passes `stolenVerifierImpersonateEnv` on `C = {1}` with exact probability
`min qS (2 ^ κ) / 2 ^ κ`. -/
theorem eval_exec_fapake_typedPush_stolenVerifierGuessSim (κ qS : ℕ) (z : List Bool) {fuel₂ : ℕ}
    (hfuel₂ : 8 * max qS 1 + 17 ≤ fuel₂) :
    let SI := ucTypedPushSystem (fapakeUniform keyLen).toProtocol
      (stolenVerifierGuessSim keyLen κ qS) {1} (stolenVerifierImpersonateEnv keyLen) κ
    (run SI z fuel₂).eval none = 0 ∧
      Game.succProbability (exec SI z fuel₂).eval =
        ((min qS (2 ^ κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  intro SI
  have hS : (stolenVerifierGuessSim keyLen κ qS κ {1}).IsExtQueryBounded (max qS 1) := by
    rcases Nat.eq_zero_or_pos qS with rfl | hpos
    · intro q found
      dsimp only [stolenVerifierGuessSim, StateT.run]
      split
      · simp only [Nat.zero_min, List.range_zero, List.map_nil]
        exact .pure _ 1
      · cases found
        · exact .pure _ 1
        · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
      · cases found
        · exact .pure _ 1
        · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
      · exact .pure _ 1
    · rw [max_eq_left hpos]
      exact (stolenVerifierGuessSim_isBounded keyLen κ hpos κ {1}).isExtQueryBounded
  have hrun := eval_run_ucTypedPushSystem_of_cost (fapakeUniform keyLen).toProtocol
    (stolenVerifierGuessSim keyLen κ qS) {1} (stolenVerifierImpersonateEnv keyLen) κ z
    (stolenVerifier_cost keyLen 2 (2 * (max qS 1 + 1)) κ z) hS (fuel := fuel₂) (by omega)
  refine ⟨?_, ?_⟩
  · rw [hrun, PMF.map_apply]
    simp
  · rw [eval_exec, hrun, PMF.map_comp,
      show (fun r : Option Bool => r.getD false) ∘ some = id from rfl, PMF.map_id]
    exact eval_exec_fapake_stolenVerifierGuessSim keyLen κ qS z

end StolenVerifier

/-! ### 2. Exact fuel-timeout sharpness and closed non-vacuity witnesses -/

private theorem eval_run_ideal_init (allow : Bool) (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2)) (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) LocalRQ LocalRR)
    (κ : ℕ) (z : List Bool) (f : ℕ) :
    let SI := ucTypedPushSystem (selectFapake allow keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C Z κ
    (run SI z f).eval =
      (runFrom SI f (SchedulerState.initial z)
        ⟨none, fun i => PushRole.casesOn i
          (UCAdvState.idle (idealLocalInit κ C).1) (idealLocalInit κ C).2⟩).eval.map
        (fun x => x.1.output) := by
  dsimp only
  rw [eval_run, eval_init_ucTypedPushSystem]
  simp only [pakeToApakeSim, selectFapake, IdealFunctionality.toProtocol, idealLocalInit,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]

private theorem eval_runFrom_node_two_unif {eSig : PortSig} {nSig : PushRole → PortSig}
    (S : TypedSystem eSig nSig) (f m₁ m₂ : ℕ) {ts : SchedulerState eSig nSig}
    {st : SystemState S} {i : PushRole} {inp : PortInput (nSig i)}
    {g : Fin (2 ^ m₁ - 1 + 1) → Fin (2 ^ m₂ - 1 + 1) → PushOutcome (nSig i) × (S.comp i).State}
    {out : Option Bool} (ho : ts.output = none) (ht : ts.token = .node i inp)
    (hh : i ∉ ts.halted)
    (hhdl : (S.comp i).handle inp (st.node i) =
      ProbComp.unifFin (2 ^ m₁ - 1) >>= fun a =>
        ProbComp.unifFin (2 ^ m₂ - 1) >>= fun b => pure (g a b))
    (hcont : ∀ a b, (runFrom S f (ts.stepNode S.wiring i (g a b).1)
      (st.updateNode i (g a b).2)).eval.map (fun x => x.1.output) = PMF.pure out) :
    (runFrom S (f + 1) ts st).eval.map (fun x => x.1.output) = PMF.pure out := by
  rw [runFrom_succ_node S f ho ht hh, hhdl]
  simp only [bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind, hcont, PMF.bind_const]

private theorem eval_runFrom_env_true_tail {eSig : PortSig} {nSig : PushRole → PortSig}
    (S : TypedSystem eSig nSig) (f : ℕ) {ts : SchedulerState eSig nSig}
    {d : EnvDelivery eSig} {st : SystemState S} {e' : S.env.State}
    (ho : ts.output = none) (ht : ts.token = .env d)
    (hhdl : S.env.handle d st.env = pure (.decide true, e')) :
    (runFrom S f ts st).eval.map (fun x => x.1.output) =
      PMF.pure (if f = 0 then none else some true) := by
  rcases f with _ | f
  · rw [runFrom_zero, ProbComp.eval_pure, PMF.pure_map, ho]
    rfl
  · rw [runFrom_succ_env_of_pure S f ho ht hhdl, runFrom_of_output_isSome S f (by simp),
      ProbComp.eval_pure, PMF.pure_map]
    simp

private theorem freeM_pure_bind {α β : Type} (a : α)
    (g : α → ProbOracleComp APAKEIdealNetSpec β) :
    PFunctor.FreeM.bind (pure a) g = g a := rfl

private theorem eval_runFrom_adv_wait {eSig : PortSig} {nSig : PushRole → PortSig}
    (S : TypedSystem eSig nSig) (f : ℕ) {ts : SchedulerState eSig nSig} {st : SystemState S}
    {sA sA' : (S.comp .adv).State} {sP : (S.comp .proto).State} {inp : PortInput (nSig .adv)}
    {out : PushOutcome (nSig .adv)} {res : PMF (Option Bool)} (ho : ts.output = none)
    (ht : ts.token = .node .adv inp) (hh : PushRole.adv ∉ ts.halted)
    (hhdl : (S.comp .adv).handle inp sA = pure (out, sA'))
    (hcont : (runFrom S f (ts.stepNode S.wiring .adv out)
      (((st.updateNode .adv sA).updateNode .proto sP).updateNode .adv sA')).eval.map
      (fun x => x.1.output) = res) :
    (runFrom S (f + 1) ts ((st.updateNode .adv sA).updateNode .proto sP)).eval.map
      (fun x => x.1.output) = res := by
  rwa [runFrom_succ_node_of_pure S f ho ht hh hhdl]

private theorem ideal_proto_readFile (allow : Bool) (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2)) (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) LocalRQ LocalRR)
    (κ : ℕ) (sF : APAKEState (List Bool))
    (hf : sF.files = [(⟨[]⟩, { password := [], compromised := false })]) :
    ((ucTypedPushSystem (selectFapake allow keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C Z κ).comp .proto).handle
      ⟨.netQuery, .inr (.readFile ⟨[]⟩)⟩ sF =
      pure (.emit .netReply (.inr (.fileStatus (some false))), sF) :=
  congrArg (fun o : Option APAKEFileRecord => (pure (PushOutcome.emit
    (sig := ucProtoSig 2 APAKEInput (APAKEOutput (List Bool)) (APAKEBackQ (List Bool)) APAKEBackR)
    PushProtoOut.netReply (Sum.inr (APAKEBackR.fileStatus (o.map APAKEFileRecord.compromised))),
    sF) : ProbComp _)) (show sF.getFile ⟨[]⟩ = some ⟨[], false⟩ by simp [APAKEState.getFile, hf])

/-- **Exact real-side one-query fuel sharpness (`ucPullBridgeFuel 1 1 = 5`).** On
`pushProbeEnv (.inl (0, .poll ⟨[]⟩))`, the real dummy run times out for `fuel₁ < 5` and completes at
`5`, while `pakeToApakeSim` answers `.inl _` purely and decides `true` by
`ucPullBridgeFuel 1 0 = 3`, giving push-vs-push advantage `1` (including equal fuels `3` and `4`).
-/
theorem pakeToApake_typedPush_real_fuel_sharpness (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool)
    {fuel₁ fuel₂ : ℕ} (hfuel₁ : fuel₁ < ucPullBridgeFuel 1 1)
    (hfuel₂ : ucPullBridgeFuel 1 0 ≤ fuel₂) :
    let q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ := .inl (0, .poll ⟨[]⟩)
    let SR := ucTypedPushSystem (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen
      keyLen) (pakeToApakeSubProtocols outLen keyLen kcLen)) (dummyAdversary 2 _ _) C
      (pushProbeEnv q) κ
    let SI := ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C (pushProbeEnv q) κ
    (run SR z fuel₁).eval = PMF.pure none ∧
      (run SR z (ucPullBridgeFuel 1 1)).eval = PMF.pure (some true) ∧
      (run SI z fuel₂).eval = PMF.pure (some true) ∧
      Game.advantage (exec SR z fuel₁).eval (exec SI z fuel₂).eval = 1 := by
  intro q SR SI
  have hR := eval_run_eq_pure_none_of_le SR z (Nat.le_of_lt_succ hfuel₁)
    (eval_run_typedPush_pushProbeEnv_four _ C q κ z)
  have hR5 := eval_run_typedPush_pushProbeEnv_five
    (localProto allowEnvCompromise saltLen outLen keyLen kcLen) C q κ z le_rfl
  have hI3 : (run SI z 3).eval = PMF.pure (some true) := by
    rw [eval_run_ideal_init, runFrom_succ_env_of_pure SI 2 rfl rfl rfl,
      runFrom_succ_node_of_pure SI 1 (i := .adv) rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_env_of_pure SI 0 rfl rfl rfl, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  have hI := (eval_run_eq_of_none_eq_zero SI z (fuel₀ := 3) (by simp [hI3]) hfuel₂).trans hI3
  refine ⟨hR, hR5, hI, ?_⟩
  rw [eval_exec, hR, eval_exec, hI, PMF.pure_map, PMF.pure_map]
  exact Game.advantage_pure_of_ne (by decide)

/-- **Exact ideal-side one-query from-idle fuel sharpness (`4` vs. `5`).** On
`pushProbeEnv (.inr (.sub 0 (.inr .listSessions)))`, `pakeToApakeSim` issues one `.listSessions`
query for every `C`, timing out for `fuel₂ < 5`, completing at `5`, and giving push-vs-push
advantage `1` whenever `5 ≤ fuel₁`. -/
theorem pakeToApake_typedPush_ideal_oneQuery_fuel_sharpness (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool)
    {fuel₁ fuel₂ : ℕ} (hfuel₁ : ucPullBridgeFuel 1 1 ≤ fuel₁)
    (hfuel₂ : fuel₂ < ucPullBridgeFuel 1 1) :
    let q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ := .inr (.sub 0 (.inr .listSessions))
    let SR := ucTypedPushSystem (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen
      keyLen) (pakeToApakeSubProtocols outLen keyLen kcLen)) (dummyAdversary 2 _ _) C
      (pushProbeEnv q) κ
    let SI := ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C (pushProbeEnv q) κ
    (run SI z fuel₂).eval = PMF.pure none ∧
      (run SI z (ucPullBridgeFuel 1 1)).eval = PMF.pure (some true) ∧
      Game.advantage (exec SR z fuel₁).eval (exec SI z fuel₂).eval = 1 := by
  intro q SR SI
  have hstep (f : ℕ) : (run SI z (f + 4)).eval =
      PMF.pure (if f = 0 then none else some true) := by
    rw [eval_run_ideal_init, runFrom_succ_env_of_pure SI (f + 3) rfl rfl rfl,
      runFrom_succ_node_of_pure SI (f + 2) (i := .adv) rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node_of_pure SI (f + 1) (i := .proto) rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node_of_pure SI f (i := .adv) rfl rfl (Finset.notMem_empty _) rfl]
    exact eval_runFrom_env_true_tail SI f rfl rfl rfl
  have hI := eval_run_eq_pure_none_of_le SI z (Nat.le_of_lt_succ hfuel₂) (by simpa using hstep 0)
  have hR := eval_run_typedPush_pushProbeEnv_five
    (localProto allowEnvCompromise saltLen outLen keyLen kcLen) C q κ z hfuel₁
  refine ⟨hI, by simpa [ucPullBridgeFuel] using hstep 1, ?_⟩
  rw [eval_exec, hR, eval_exec, hI, PMF.pure_map, PMF.pure_map]
  exact Game.advantage_pure_of_ne (by decide)

/-- Three-query from-idle probe environment registering `(⟨[]⟩, [])` on server `0`, opening server
session `⟨[]⟩`, querying `readServerSalt ⟨[]⟩`, and deciding `true`. -/
@[expose] def pakeToApakeSaltProbeEnv :
    Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :=
  fun _ _ => do
    let _ ← queryParty 0 (.storePwdFile ⟨[]⟩ [])
    let _ ← queryParty 0 (.serverSession ⟨[]⟩ ⟨[]⟩)
    let _ ← queryAdv (.inr (.outer (.readServerSalt ⟨[]⟩)))
    return true

/-- `pakeToApakeSaltProbeEnv` makes at most `3` total calls. -/
theorem pakeToApakeSaltProbeEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (pakeToApakeSaltProbeEnv κ z) 3 :=
  cost_query_bind fun _ => cost_query_bind fun _ => cost_query_bind fun _ => .pure _ 0

private theorem eval_run_saltProbe_real_hi (allow : Bool) (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) (f : ℕ) (hf : 9 ≤ f) :
    (run (ucTypedPushSystem (localProto allow saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) C pakeToApakeSaltProbeEnv κ) z f).eval = PMF.pure (some true) := by
  have hcost : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 4)))
      (pakeToApakeSaltProbeEnv κ z) 8 :=
    cost_query_bind fun _ => cost_query_bind fun _ => cost_query_bind fun _ => .pure _ 0
  rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 2 _ _) C _ κ z hcost
      (Machine.isExtQueryBounded_id _) hf,
    UC.exec, Machine.eval_run_eq_bind_closeEval, PMF.map_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  simp only [pakeToApakeSaltProbeEnv, queryParty, queryAdv, Machine.runFrom_bind,
    Machine.runFrom_pure, Machine.closeEval_bind, Machine.closeEval_pure, PMF.map_bind,
    PMF.pure_map, PMF.bind_const]

/-- **Exact from-idle two-query-activation fuel separation (`9` real vs. `11` ideal):** for every
honest-server `C` (`0 ∉ C`) and both compromise modes, `pakeToApakeSaltProbeEnv` completes in the
real dummy run iff `9 ≤ fuel₁`, and in the ideal `pakeToApakeSim` run iff `11 ≤ fuel₂` (because
`simEnsureServer` issues both `listSessions` and `readFile`), giving push-vs-push advantage `1` at
equal fuels `9` and `10`. -/
theorem pakeToApake_typedPush_saltProbe_fuel_sharpness (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (κ : ℕ) (z : List Bool) :
    let SR := ucTypedPushSystem (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen
      keyLen) (pakeToApakeSubProtocols outLen keyLen kcLen)) (dummyAdversary 2 _ _) C
      pakeToApakeSaltProbeEnv κ
    let SI := ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C pakeToApakeSaltProbeEnv κ
    (∀ f ≤ 8, (run SR z f).eval = PMF.pure none) ∧
      (∀ f, 9 ≤ f → (run SR z f).eval = PMF.pure (some true)) ∧
      (∀ f ≤ 10, (run SI z f).eval = PMF.pure none) ∧
      (∀ f, 11 ≤ f → (run SI z f).eval = PMF.pure (some true)) ∧
      (∀ {f₁ f₂}, 9 ≤ f₁ → f₂ ≤ 10 →
        Game.advantage (exec SR z f₁).eval (exec SI z f₂).eval = 1) := by
  intro SR SI
  have hRhi := eval_run_saltProbe_real_hi allowEnvCompromise saltLen outLen keyLen kcLen C κ z
  have hIstep (f : ℕ) : (run SI z (f + 10)).eval =
      PMF.pure (if f = 0 then none else some true) := by
    let cc := decide ((1 : Fin 2) ∈ C)
    let sA0 : PAKEtoAPAKESimState := { secParam := κ, serverCorrupt := false, clientCorrupt := cc }
    let sF0 : APAKEState (List Bool) :=
      { secParam := κ, serverCorrupt := false, clientCorrupt := cc }
    let sF1 : APAKEState (List Bool) := { sF0 with files := [(⟨[]⟩, ⟨[], false⟩)] }
    let sF2 : APAKEState (List Bool) :=
      { sF1 with sessions := [({ party := 0, sid := ⟨[]⟩ }, { uid := ⟨[]⟩, password := none })] }
    have hp (x : APAKEInput) (s s' : APAKEState (List Bool))
        (hx : (if allowEnvCompromise then fapakeOnInput 0 x s else fapakeStaticOnInput 0 x s) =
          (none, s')) :
        (SI.comp .proto).handle ⟨.partyQuery, (0, x)⟩ s = pure (.emit .partyReply none, s') := by
      dsimp only [SI, ucTypedPushSystem, execSystem, ucProtoComp]
      rw [corruptRouter_handle_inl_of_notMem _ _ h0]
      change Machine.closeProgram (ProbOracleComp.sample (pure _)) >>= _ = _
      rw [hx]
      rfl
    have hinit : idealLocalInit κ C = (sA0, sF0) := by simp [idealLocalInit, sA0, sF0, cc, h0]
    have hlu : sF2.sessionViews.lookup { party := 0, sid := ⟨[]⟩ } =
        some { uid := ⟨[]⟩, status := .fresh, completed := false } := by
      simp [sF2, APAKEState.sessionViews, APAKESessionRecord.toView]
    have hss : fapakeOnInput 0 (.serverSession ⟨[]⟩ ⟨[]⟩) sF1 = (none, sF2) := by
      have hf1 : sF1.getFile ⟨[]⟩ = some ⟨[], false⟩ := by simp [sF1, APAKEState.getFile]
      dsimp only [fapakeOnInput, APAKEState.isCorrupt]
      rw [hf1]
      rfl
    rw [eval_run_ideal_init, hinit, runFrom_succ_env_of_pure SI (f + 9) rfl rfl rfl,
      runFrom_succ_node_of_pure SI (f + 8) (i := .proto) rfl rfl (Finset.notMem_empty _)
        (hp _ sF0 sF1 (by cases allowEnvCompromise <;> rfl)),
      runFrom_succ_env_of_pure SI (f + 7) rfl rfl rfl,
      runFrom_succ_node_of_pure SI (f + 6) (i := .proto) rfl rfl (Finset.notMem_empty _)
        (hp _ sF1 sF2 (by cases allowEnvCompromise <;> exact hss)),
      runFrom_succ_env_of_pure SI (f + 5) rfl rfl rfl,
      runFrom_succ_node_of_pure SI (f + 4) (i := .adv) rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node_of_pure SI (f + 3) (i := .proto)
        (out := .emit .netReply (.inr (.sessionList sF2.sessionViews))) (s' := sF2)
        rfl rfl (Finset.notMem_empty _) rfl]
    refine eval_runFrom_adv_wait SI (f + 2)
      (inp := ⟨.netReply, .inr (.sessionList sF2.sessionViews)⟩)
      rfl rfl (Finset.notMem_empty _) (by
        dsimp only [SI, ucTypedPushSystem, execSystem, ucAdvComp]
        simp only [freeM_pure_bind, hlu]
        rfl) ?_
    rw [runFrom_succ_node_of_pure SI (f + 1) (i := .proto)
      (input := ⟨.netQuery, .inr (.readFile ⟨[]⟩)⟩) rfl rfl (Finset.notMem_empty _)
      (ideal_proto_readFile _ _ _ _ _ C _ κ sF2 rfl)]
    exact eval_runFrom_node_two_unif SI f (saltLen κ) (outLen κ) (i := .adv) rfl rfl
      (Finset.notMem_empty _) rfl fun _ _ => eval_runFrom_env_true_tail SI f rfl rfl rfl
  have hIlo (f) (hf : f ≤ 10) := eval_run_eq_pure_none_of_le SI z hf (by simpa using hIstep 0)
  have hI11 : (run SI z 11).eval = PMF.pure (some true) := by simpa using hIstep 1
  have hIhi (f) (hf : 11 ≤ f) :=
    (eval_run_eq_of_none_eq_zero SI z (by simp [hI11]) hf).trans hI11
  refine ⟨fun _ hf => eval_run_ucTypedPushSystem_dummy_eq_none _ C _ κ z (k := 8)
      (fun _ _ _ => rfl) hf,
    hRhi, hIlo, hIhi, fun hf1 hf2 => ?_⟩
  rw [eval_exec, hRhi _ hf1, eval_exec, hIlo _ hf2, PMF.pure_map, PMF.pure_map]
  exact Game.advantage_pure_of_ne (by decide)

/-- **Exact single-activation sharpness of `ucPullBridgeFuel 1 3 = 9` in `runFrom`:** from a
`C = ∅` configuration where `pakeToApakeSim` holds a fresh client session with an in-domain bundle
and `selectFapake` holds an uncached honest server session (with its stored password file),
`pushProbeEnv (.inr (.outer (.deliverServerConfirm ⟨[]⟩ [])))` triggers all `3` ideal queries
(`listSessions`, `readFile`, `abort`), remaining undecided (`none`) at `8` steps and deciding
`some true` at `9 = ucPullBridgeFuel 1 3` steps. -/
theorem pakeToApakeSim_typedPush_activation_fuel_sharpness (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    let q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.outer (.deliverServerConfirm ⟨[]⟩ []))
    let SI := ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) ∅ (pushProbeEnv q) κ
    let b : PAKEKeyBundle :=
      { key := List.replicate (keyLen κ) false,
        kcS := List.replicate (kcLen κ) false, kcC := List.replicate (kcLen κ) false }
    let cr : SimClientRec :=
      { uid := ⟨[]⟩, salt := [], pakeStatus := .fresh, pakeBundle := some b }
    let sA : PAKEtoAPAKESimState :=
      { secParam := κ, serverCorrupt := false, clientCorrupt := false,
        clientSessions := [(⟨[]⟩, cr)] }
    let sF : APAKEState (List Bool) :=
      { secParam := κ, serverCorrupt := false, clientCorrupt := false,
        files := [(⟨[]⟩, { password := [], compromised := false })],
        sessions := [({ party := 0, sid := ⟨[]⟩ }, { uid := ⟨[]⟩, password := none }),
          ({ party := 1, sid := ⟨[]⟩ }, { uid := ⟨[]⟩, password := some [] })] }
    let st : SystemState SI := ⟨none, fun i => PushRole.casesOn i (UCAdvState.idle sA) sF⟩
    (runFrom SI 8 (SchedulerState.initial z) st).eval.map (fun x => x.1.output) = PMF.pure none ∧
      (runFrom SI (ucPullBridgeFuel 1 3) (SchedulerState.initial z) st).eval.map
        (fun x => x.1.output) = PMF.pure (some true) := by
  intro q SI b cr sA sF st
  have hstep (f : ℕ) :
      (runFrom SI (f + 8) (SchedulerState.initial z) st).eval.map (fun x => x.1.output) =
        PMF.pure (if f = 0 then none else some true) := by
    have hcl : sA.getClient ⟨[]⟩ = some cr := by simp [sA, PAKEtoAPAKESimState.getClient]
    have hlu : sF.sessionViews.lookup { party := 0, sid := ⟨[]⟩ } =
        some { uid := ⟨[]⟩, status := .fresh, completed := false } := by
      simp [sF, APAKEState.sessionViews, APAKESessionRecord.toView]
    rw [runFrom_succ_env_of_pure SI (f + 7) rfl rfl rfl,
      runFrom_succ_node_of_pure SI (f + 6) (i := .adv) (input := ⟨.advQuery, q⟩)
        rfl rfl (Finset.notMem_empty _) (by
          dsimp only [SI, ucTypedPushSystem, execSystem, ucAdvComp, pakeToApakeSim,
            simHandleOuterNet, q, st, StateT.run]
          rw [hcl]
          rfl),
      runFrom_succ_node_of_pure SI (f + 5) (i := .proto)
        (out := .emit .netReply (.inr (.sessionList sF.sessionViews))) (s' := sF)
        rfl rfl (Finset.notMem_empty _) rfl]
    refine eval_runFrom_adv_wait SI (f + 4)
      (inp := ⟨.netReply, .inr (.sessionList sF.sessionViews)⟩)
      rfl rfl (Finset.notMem_empty _) (by
        dsimp only [SI, ucTypedPushSystem, execSystem, ucAdvComp]
        simp only [freeM_pure_bind, hlu]
        rfl) ?_
    rw [runFrom_succ_node_of_pure SI (f + 3) (i := .proto)
      (input := ⟨.netQuery, .inr (.readFile ⟨[]⟩)⟩) rfl rfl (Finset.notMem_empty _)
      (ideal_proto_readFile _ _ _ _ _ ∅ _ κ sF rfl)]
    refine eval_runFrom_node_two_unif SI (f + 2) (saltLen κ) (outLen κ) (i := .adv) rfl rfl
      (Finset.notMem_empty _) rfl fun _ _ => ?_
    rw [runFrom_succ_node_of_pure SI (f + 1) (i := .proto) rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node_of_pure SI f (i := .adv) rfl rfl (Finset.notMem_empty _) rfl]
    exact eval_runFrom_env_true_tail SI f rfl rfl rfl
  exact ⟨by simpa using hstep 0, by simpa [ucPullBridgeFuel] using hstep 1⟩

/-- Under-fueling either side on `pushProbeEnv` (`qZ = 1`, including equal fuels `3` and `4`) or
under-fueling the ideal side on `pakeToApakeSaltProbeEnv` (`qZ = 3`, including equal fuels `9` and
`10`) refutes every `ucWithinCalls` bound `ε κ qZ < 1`. -/
theorem not_pakeToApake_typedPush_indistinguishableWithin_of_fuel_lt (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    {ε : ℕ → ℕ → ℝ≥0} {κ : ℕ} {z : List Bool}
    (hfuel :
      (fuel₁ κ z < ucPullBridgeFuel 1 1 ∧ ucPullBridgeFuel 1 0 ≤ fuel₂ κ z ∧ ε κ 1 < 1) ∨
      (ucPullBridgeFuel 1 1 ≤ fuel₁ κ z ∧ fuel₂ κ z < ucPullBridgeFuel 1 1 ∧ ε κ 1 < 1) ∨
      (9 ≤ fuel₁ κ z ∧ fuel₂ κ z ≤ 10 ∧ ε κ 3 < 1)) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen)) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (selectFapake allowEnvCompromise keyLen).toProtocol
        (pakeToApakeSim saltLen outLen keyLen kcLen) fuel₂) ucWithinCalls ε := by
  intro hInd
  have hprobe (q : LocalRQ) :
      ucWithinCalls κ 1 (⟨∅, pushProbeEnv q, z⟩ :
        UCTest 2 APAKEInput (APAKEOutput (List Bool)) LocalRQ LocalRR) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
  rcases hfuel with ⟨hf1, hf2, hε⟩ | ⟨hf1, hf2, hε⟩ | ⟨hf1, hf2, hε⟩
  · obtain ⟨-, -, -, hsep⟩ := pakeToApake_typedPush_real_fuel_sharpness allowEnvCompromise
      saltLen outLen keyLen kcLen ∅ κ z hf1 hf2
    exact hε.not_ge (by
      simpa only [ucTypedPushGame, typedPushGame, hsep] using
        hInd κ 1 ⟨∅, pushProbeEnv (.inl (0, .poll ⟨[]⟩)), z⟩ (hprobe _))
  · obtain ⟨-, -, hsep⟩ := pakeToApake_typedPush_ideal_oneQuery_fuel_sharpness allowEnvCompromise
      saltLen outLen keyLen kcLen ∅ κ z hf1 hf2
    exact hε.not_ge (by
      simpa only [ucTypedPushGame, typedPushGame, hsep] using
        hInd κ 1 ⟨∅, pushProbeEnv (.inr (.sub 0 (.inr .listSessions))), z⟩ (hprobe _))
  · obtain ⟨-, -, -, -, hsep⟩ := pakeToApake_typedPush_saltProbe_fuel_sharpness allowEnvCompromise
      saltLen outLen keyLen kcLen (Finset.notMem_empty 0) κ z
    exact hε.not_ge (by
      simpa only [ucTypedPushGame, typedPushGame, hsep hf1 hf2] using
        hInd κ 3 ⟨∅, pakeToApakeSaltProbeEnv, z⟩ (pakeToApakeSaltProbeEnv_isQueryBounded κ z))

-- Closed honest-timeout, stolen-verifier, offline-budget, and equal-fuel timeout witnesses.
private example (fuel₂ : ℕ → List Bool → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR LocalRQ LocalRR) (hS : (S 10 {1}).IsBounded 7) :
    let D := dummyAdversary 2 LocalRQ LocalRR
    (run (ucTypedPushSystem (pakeToApakeStaticProtocol id id id id) D ∅
        (pakeToApakeHonestCompleteEnv ⟨[]⟩ ⟨[]⟩ []) 20) [] 46).eval = PMF.pure none ∧
      ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (pakeToApakeLocalProtocol id id id id) D fun _ _ => 25)
        (ucTypedPushGame (fapakeUniform id).toProtocol S fuel₂)
        ucWithinCalls (fun _ _ => 1 / 2) ∧
      Game.succProbability (exec (ucTypedPushSystem (fapakeUniform id).toProtocol
        (stolenVerifierGuessSim id 4 3) {1} (stolenVerifierImpersonateEnv id) 4) [] 41).eval =
        3 / 16 ∧
      Game.succProbability (exec (ucTypedPushSystem (fapakeUniform id).toProtocol
        (stolenVerifierGuessSim id 2 4) {1} (stolenVerifierImpersonateEnv id) 2) [] 49).eval = 1 ∧
      ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (pakeToApakeStaticProtocol id id id id) D fun _ _ => 4)
        (ucTypedPushGame (fapakeStaticUniform id).toProtocol (pakeToApakeSim id id id id)
          fun _ _ => 4) ucWithinCalls (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (pakeToApakeStaticProtocol id id id id) D fun _ _ => 10)
        (ucTypedPushGame (fapakeStaticUniform id).toProtocol (pakeToApakeSim id id id id)
          fun _ _ => 10) ucWithinCalls (fun _ _ => 1 / 2) := by
  obtain ⟨-, hguess⟩ := eval_exec_fapake_typedPush_stolenVerifierGuessSim id 4 3 [] (fuel₂ := 41)
    (by decide)
  obtain ⟨-, hfull⟩ := eval_exec_fapake_typedPush_stolenVerifierGuessSim id 2 4 [] (fuel₂ := 49)
    (by decide)
  refine ⟨pakeToApakeLocal_typedPush_honest_complete_eq_none false id id id id
      ⟨[]⟩ ⟨[]⟩ [] 20 [] le_rfl,
    not_indistinguishableWithin_pakeToApakeLocal_fapake_typedPush id id id id S hS
      (r := 9) (z := [])
      (by simpa only [ucWithinCalls, Polynomial.eval_ofNat] using
        stolenVerifierImpersonateEnv_polyBounded id 10 []) le_rfl
      (lt_tsub_iff_right.mpr (by norm_num [pakeToApakeStolenVerifierIdealBound])),
    by simpa [show (2 : ℝ≥0) ^ 4 = 16 by norm_num] using hguess,
    by simpa [show (2 : ℝ≥0) ^ 2 = 4 by norm_num] using hfull,
    not_pakeToApake_typedPush_indistinguishableWithin_of_fuel_lt false id id id id
      (κ := 4) (z := []) (.inl ⟨by decide, by decide, by norm_num⟩),
    not_pakeToApake_typedPush_indistinguishableWithin_of_fuel_lt false id id id id
      (κ := 4) (z := []) (.inr (.inr ⟨by decide, by decide, by norm_num⟩))⟩

end Cslib.Crypto.Protocols.UC.TypedPush
