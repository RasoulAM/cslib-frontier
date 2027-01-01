/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Defs
import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Real

/-!
# Polymorphic Plain-Model Multi-Party UC Impossibility Engine

This module provides the `(In Out : Type)`-polymorphic quantitative advantage identities, concrete
single-`k` refutations (`EmulatesDummyWithin`, `RealizesWithin`), and sharp asymptotic
impossibilities (`Realizes`, requiring only non-negligible completeness and eventual call/scenario
bounds via `SessionStepBounded`) for plain-model `n`-party unauthenticated-network protocols
(`PlainNetProtocol`) against any ideal functionality `F : IdealFunctionality n In Out BackQ BackR`.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.advantage_forgeEnv_eq_acceptProb_of_ideal_false`,
  `advantage_mitmEnv_eq_mul_of_ideal_false`: exact advantage identities whenever the ideal
  execution evaluates to `PMF.pure false`.
* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.not_emulatesDummyWithin_forgeEnv`,
  `not_realizesWithin_forgeEnv`, `not_realizes_forgeEnv`, `not_emulatesDummyWithin_mitmEnv`,
  `not_realizesWithin_mitmEnv`, `not_realizes_mitmEnv`: sharp `forgeEnv` and `mitmEnv` UC
  impossibility theorems.
-/

namespace Cslib.Crypto.Protocols.UC.MultiPartyPlain

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal ENNReal

/-! ### Quantitative advantage identities -/

/-- Exact single-session advantage at `C = empty` equals `P.acceptProb` whenever the ideal
execution of `forgeEnv` evaluates to `PMF.pure false`. -/
public theorem advantage_forgeEnv_eq_acceptProb_of_ideal_false
    {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (sc : ℕ → PlainNetScenario n In Out)
    (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (κ : ℕ) (z : List Bool)
    (hIdeal : (exec F.toProtocol Sim ∅ (forgeEnv P sc) κ z).eval = PMF.pure false) :
    advantage P.toProtocol F.toProtocol (dummyAdversary n _ _) Sim ∅ (forgeEnv P sc) κ z =
      P.acceptProb κ (sc κ) := by
  rw [advantage, eval_exec_real_forgeEnv, hIdeal, Game.advantage_pure_false,
    PlainNetProtocol.acceptProb]

/-- Exact two-session MITM advantage at `C = empty` equals
`P.acceptProb (scA k) * P.acceptProb (scB k)` whenever `owner != target` and the ideal execution of
`mitmEnv` evaluates to `PMF.pure false`. -/
public theorem advantage_mitmEnv_eq_mul_of_ideal_false
    {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    {owner target : Fin n} (hne : owner ≠ target) (scA scB : ℕ → PlainNetScenario n In Out)
    (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (κ : ℕ) (z : List Bool)
    (hIdeal : (exec F.toProtocol Sim ∅ (mitmEnv P owner target scA scB) κ z).eval =
      PMF.pure false) :
    advantage P.toProtocol F.toProtocol (dummyAdversary n _ _) Sim ∅
        (mitmEnv P owner target scA scB) κ z =
      P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ) := by
  rw [advantage, hIdeal, Game.advantage_pure_false, succProbability_exec_real_mitmEnv P hne]

/-! ### Generic single-`k` and asymptotic impossibility engines -/

/-- Concrete single-`k` refutation of `EmulatesDummyWithin` from a single distinguishing environment
`Z` whose call budget at `k` fits in `q.eval k` and whose advantage equals `val > err q k` against
every simulator `Sim`. -/
private theorem not_emulatesDummyWithin_of_env_at {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (Z : Environment n In Out
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (pD q : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) (val : ℝ≥0)
    (hZ : ∀ z, OracleComp.IsQueryBounded (Z κ z) (q.eval κ))
    (hadvEq : ∀ (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg))),
      advantage P.toProtocol F.toProtocol (dummyAdversary n _ _) Sim ∅ Z κ [] = val)
    (hgap : err q κ < val) :
    ¬ EmulatesDummyWithin P.toProtocol F.toProtocol pD err := by
  rintro ⟨Sim, _, hadv⟩
  let Z' : Environment n In Out
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)) :=
    fun κ' z => if κ' = κ then Z κ' z else pure false
  have hZ' : Z'.PolyBounded q := fun κ' z' => by
    by_cases hκ : κ' = κ
    · subst hκ
      simpa only [Z', ↓reduceIte] using hZ z'
    · simp only [Z', hκ, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  have hle := hadv ∅ Z' q hZ' κ []
  dsimp only [Z'] at hle
  simp only [advantage, exec, ↓reduceIte] at hle
  change advantage P.toProtocol F.toProtocol (dummyAdversary n _ _) Sim ∅ Z κ [] ≤ err q κ at hle
  rw [hadvEq Sim] at hle
  exact not_lt_of_ge hle hgap

/-- Sharp asymptotic refutation of `Realizes` from an eventually `q`-bounded environment `Z` whose
advantage eventually equals a non-negligible function `f` against every simulator `Sim`. -/
private theorem not_realizes_of_eventually_env {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (Z : Environment n In Out
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (q : Polynomial ℕ) (f : ℕ → ℝ≥0)
    (hq : ∀ᶠ κ in Filter.atTop, ∀ z, OracleComp.IsQueryBounded (Z κ z) (q.eval κ))
    (hadvEq : ∀ (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg))),
      ∀ᶠ κ in Filter.atTop,
        advantage P.toProtocol F.toProtocol (dummyAdversary n _ _) Sim ∅ Z κ [] = f κ)
    (hf : ¬ Negligible f) : ¬ Realizes P.toProtocol F := by
  intro hreal
  obtain ⟨Sim, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨κ₀, hκ₀⟩ := Filter.eventually_atTop.mp hq
  let Z' : Environment n In Out
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)) :=
    fun κ z => if κ₀ ≤ κ then Z κ z else pure false
  have hZ' : Z'.PolyBounded q := fun κ z => by
    by_cases h : κ₀ ≤ κ
    · simpa only [Z', h, ↓reduceIte] using hκ₀ κ h z
    · simp only [Z', h, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  obtain ⟨ν, hν, hadv⟩ := hsim q
  refine hf (negligible_of_eventually_le hν ?_)
  filter_upwards [Filter.eventually_ge_atTop κ₀, hadvEq Sim] with κ hge heq
  have hle := hadv ∅ Z' hZ' κ []
  dsimp only [Z'] at hle
  simp only [advantage, exec, hge, ↓reduceIte] at hle
  exact heq ▸ hle

/-! ### Sharp `forgeEnv` and `mitmEnv` impossibility wrappers -/

/-- Concrete single-`k` refutation of `EmulatesDummyWithin` via `forgeEnv`. -/
public theorem not_emulatesDummyWithin_forgeEnv {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (sc : PlainNetScenario n In Out) (pD q : Polynomial ℕ)
    (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tInit tStep : ℕ}
    (hInit : ∀ i, i ≠ sc.target → (P.init κ i).IsQueryBounded tInit)
    (hStep : SessionStepBounded P κ sc.target sc tStep)
    (hq : (n - 1) * tInit + sc.queryBound * (tStep + 1) ≤ q.eval κ)
    (hIdeal : ∀ (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg))),
      (exec F.toProtocol Sim ∅ (forgeEnv P fun _ => sc) κ []).eval = PMF.pure false)
    (hgap : err q κ < P.acceptProb κ sc) :
    ¬ EmulatesDummyWithin P.toProtocol F.toProtocol pD err :=
  not_emulatesDummyWithin_of_env_at F P (forgeEnv P fun _ => sc) pD q err κ (P.acceptProb κ sc)
    (fun z => (isQueryBounded_forgeEnv P (fun _ => sc) κ z hInit hStep).mono hq)
    (fun Sim => advantage_forgeEnv_eq_acceptProb_of_ideal_false F P (fun _ => sc) Sim κ []
      (hIdeal Sim)) hgap

/-- Concrete single-`k` refutation of `RealizesWithin` via `forgeEnv`. -/
public theorem not_realizesWithin_forgeEnv {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (sc : PlainNetScenario n In Out) (g q : Polynomial ℕ)
    (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tInit tStep : ℕ}
    (hInit : ∀ i, i ≠ sc.target → (P.init κ i).IsQueryBounded tInit)
    (hStep : SessionStepBounded P κ sc.target sc tStep)
    (hq : (n - 1) * tInit + sc.queryBound * (tStep + 1) ≤ q.eval κ)
    (hIdeal : ∀ (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg))),
      (exec F.toProtocol Sim ∅ (forgeEnv P fun _ => sc) κ []).eval = PMF.pure false)
    (hgap : err 1 q κ < P.acceptProb κ sc) :
    ¬ RealizesWithin P.toProtocol F g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_forgeEnv F P sc pD q (err 1) κ hInit hStep hq hIdeal hgap hd

/-- Sharp asymptotic refutation of `Realizes` via `forgeEnv`. -/
public theorem not_realizes_forgeEnv {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    (sc : ℕ → PlainNetScenario n In Out) (pInit pStep pB : Polynomial ℕ)
    (hInit : ∀ᶠ κ in Filter.atTop,
      ∀ i, i ≠ (sc κ).target → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hStep : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ (sc κ).target (sc κ) (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop, (sc κ).queryBound ≤ pB.eval κ)
    (hIdeal : ∀ (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg))),
      ∀ᶠ κ in Filter.atTop, (exec F.toProtocol Sim ∅ (forgeEnv P sc) κ []).eval = PMF.pure false)
    (hacc : ¬ Negligible fun κ => P.acceptProb κ (sc κ)) :
    ¬ Realizes P.toProtocol F :=
  not_realizes_of_eventually_env F P (forgeEnv P sc)
    (Polynomial.C (n - 1) * pInit + pB * (pStep + 1)) (fun κ => P.acceptProb κ (sc κ))
    (by
      filter_upwards [hInit, hStep, hpB] with κ hi hs hb z
      exact (isQueryBounded_forgeEnv P sc κ z hi hs).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _)
    (fun Sim => (hIdeal Sim).mono fun κ hid =>
      advantage_forgeEnv_eq_acceptProb_of_ideal_false F P sc Sim κ [] hid) hacc

/-- Concrete single-`k` refutation of `EmulatesDummyWithin` via two-session `mitmEnv`. -/
public theorem not_emulatesDummyWithin_mitmEnv {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    {owner target : Fin n} (hne : owner ≠ target) (scA scB : PlainNetScenario n In Out)
    (pD q : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tInit tStep : ℕ}
    (hInitA : ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded tInit)
    (hInitB : ∀ i, i ≠ target → (P.init κ i).IsQueryBounded tInit)
    (hStepA : SessionStepBounded P κ owner scA tStep)
    (hStepB : SessionStepBounded P κ target scB tStep)
    (hq : 2 * ((n - 1) * tInit) + (scA.queryBound + scB.queryBound) * (tStep + 1) ≤ q.eval κ)
    (hIdeal : ∀ (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg))),
      (exec F.toProtocol Sim ∅ (mitmEnv P owner target (fun _ => scA) (fun _ => scB)) κ []).eval =
        PMF.pure false)
    (hgap : err q κ < P.acceptProb κ scA * P.acceptProb κ scB) :
    ¬ EmulatesDummyWithin P.toProtocol F.toProtocol pD err :=
  not_emulatesDummyWithin_of_env_at F P (mitmEnv P owner target (fun _ => scA) (fun _ => scB))
    pD q err κ (P.acceptProb κ scA * P.acceptProb κ scB)
    (fun z => (isQueryBounded_mitmEnv P owner target (fun _ => scA) (fun _ => scB) κ z
      hInitA hInitB hStepA hStepB).mono hq)
    (fun Sim => advantage_mitmEnv_eq_mul_of_ideal_false F P hne (fun _ => scA) (fun _ => scB)
      Sim κ [] (hIdeal Sim)) hgap

/-- Concrete single-`k` refutation of `RealizesWithin` via two-session `mitmEnv`. -/
public theorem not_realizesWithin_mitmEnv {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    {owner target : Fin n} (hne : owner ≠ target) (scA scB : PlainNetScenario n In Out)
    (g q : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    {tInit tStep : ℕ}
    (hInitA : ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded tInit)
    (hInitB : ∀ i, i ≠ target → (P.init κ i).IsQueryBounded tInit)
    (hStepA : SessionStepBounded P κ owner scA tStep)
    (hStepB : SessionStepBounded P κ target scB tStep)
    (hq : 2 * ((n - 1) * tInit) + (scA.queryBound + scB.queryBound) * (tStep + 1) ≤ q.eval κ)
    (hIdeal : ∀ (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg))),
      (exec F.toProtocol Sim ∅ (mitmEnv P owner target (fun _ => scA) (fun _ => scB)) κ []).eval =
        PMF.pure false)
    (hgap : err 1 q κ < P.acceptProb κ scA * P.acceptProb κ scB) :
    ¬ RealizesWithin P.toProtocol F g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_mitmEnv F P hne scA scB pD q (err 1) κ
      hInitA hInitB hStepA hStepB hq hIdeal hgap hd

/-- Sharp asymptotic refutation of `Realizes` via two-session `mitmEnv`. -/
public theorem not_realizes_mitmEnv {n : ℕ} {In Out BackQ BackR S Msg : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (P : PlainNetProtocol n In Out S Msg)
    {owner target : Fin n} (hne : owner ≠ target) (scA scB : ℕ → PlainNetScenario n In Out)
    (pInit pStep pB : Polynomial ℕ)
    (hInitA : ∀ᶠ κ in Filter.atTop, ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hInitB : ∀ᶠ κ in Filter.atTop, ∀ i, i ≠ target → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hStepA : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ owner (scA κ) (pStep.eval κ))
    (hStepB : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ target (scB κ) (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop, (scA κ).queryBound + (scB κ).queryBound ≤ pB.eval κ)
    (hIdeal : ∀ (Sim : ExecAdversary n In Out BackQ BackR
      (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg))),
      ∀ᶠ κ in Filter.atTop,
        (exec F.toProtocol Sim ∅ (mitmEnv P owner target scA scB) κ []).eval = PMF.pure false)
    (hacc : ¬ Negligible fun κ => P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ)) :
    ¬ Realizes P.toProtocol F :=
  not_realizes_of_eventually_env F P (mitmEnv P owner target scA scB)
    (2 * (Polynomial.C (n - 1) * pInit) + pB * (pStep + 1))
    (fun κ => P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ))
    (by
      filter_upwards [hInitA, hInitB, hStepA, hStepB, hpB] with κ hiA hiB hsA hsB hpb z
      exact (isQueryBounded_mitmEnv P owner target scA scB κ z hiA hiB hsA hsB).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_C, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hpb) _)
    (fun Sim => (hIdeal Sim).mono fun κ hid =>
      advantage_mitmEnv_eq_mul_of_ideal_false F P hne scA scB Sim κ [] hid) hacc

end Cslib.Crypto.Protocols.UC.MultiPartyPlain
