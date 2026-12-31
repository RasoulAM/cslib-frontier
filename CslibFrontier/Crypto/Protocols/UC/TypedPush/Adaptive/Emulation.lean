/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.NativeBridge
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Dummy
import CslibFrontier.Tactic.UniformRelabel

/-!
# Adaptive UC Emulation and Native Push Emulation Coincide

For routed adaptive protocols, call-bounded pull emulation `UC.AdaptiveEmulates` and native push
emulation `PushEmulates` are the same notion, once the push side is stated for every initial
corruption schedule. The lift to the push runtime therefore covers all native push adversaries and
environments, not just embedded pull ones, and native push security can be brought back to the pull
model, where the adaptive composition theorem lives.

The exact agreement of executions comes from
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/NativeBridge.lean`. A pull simulator may start
from a corruption set other than that of the adversary, which a push protocol cannot express. No
hypothesis excludes this: `.status` reveals such a mismatch with advantage `1`, so the error bound
is already at least `1` there.

## Model and scope

All results are original library infrastructure (no cited theorem) in the statistical,
unbounded-local-computation, call-bounded, single-token push runtime and the snapshot
adaptive-corruption model of `UC.Adaptive`. Budgets count
calls, reply rounds, and emissions, never Turing-machine or Word-RAM time. This is not the PPT ITM
model of [Canetti2020].

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveEmulates_iff_pushEmulates`: adaptive pull emulation
  is native push emulation for every initial corruption schedule.
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveEmulates_iff_pushEmulatesDummy`: the
  dummy-adversary form.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushEmulatesWithin_of_adaptiveEmulatesWithin`,
  `pushEmulates_of_adaptiveEmulates`: concrete and asymptotic lifts to the push runtime.
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveAdvantage_pushToPullAdv`,
  `adaptiveEmulatesDummyWithin_of_pushEmulatesDummyWithin`: exact advantage transfer and concrete
  transfer back to the pull model, with unchanged error.
* `Cslib.Crypto.Protocols.UC.TypedPush.exists_pushAdvantage_eq_one_of_initial_ne`: different initial
  corruption sets are distinguished with advantage exactly `1`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §4.3 (dummy adversary) and §7.1
  (adaptive corruption), as background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped NNReal

variable {n : ℕ} {In Out NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ AIn AOut AdvQ AdvR : Type}

/-! ### Observing the initial corruption set -/

section Status

variable {NetQ NetR View : Type}

private def statusEnv (κ₀ : ℕ) (D : Finset (Fin n)) : UC.AdaptiveEnvironment n In Out AdvQ AdvR :=
  fun κ _ => if κ = κ₀ then
      ProbOracleComp.query (spec := UC.adaptiveExecSpec n In Out AdvQ AdvR) (.inl .status) >>=
        fun E : Finset (Fin n) => pure (decide (E = D))
    else pure false

private theorem eval_adaptiveExec_statusEnv (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (B : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (κ : ℕ) (D : Finset (Fin n))
    (z : List Bool) :
    (UC.adaptiveExec mode P B (statusEnv κ D) κ z).eval = PMF.pure (decide (B.initial κ = D)) := by
  refine (congrArg UC.Machine.closeEval (UC.sample_adaptiveExecMachine_init mode P B κ _)).trans ?_
  rw [UC.Machine.closeEval_bind]
  drop_uniform with s₀
  rw [UC.Machine.closeEval_bind]
  drop_uniform with sA
  rw [statusEnv, ite_eq_left rfl]
  exact congrArg (fun q => UC.Machine.closeEval (Prod.fst <$> q))
    (UC.Machine.runFrom_query_bind_of_pure _
      (UC.adaptiveExecMachine_handle_inl_status mode P B κ sA _) _)

private theorem statusEnv_polyBounded {κ₀ : ℕ} (D : Finset (Fin n)) {p : Polynomial ℕ}
    (hp : p.eval κ₀ ≠ 0) :
    (statusEnv (In := In) (Out := Out) (AdvQ := AdvQ) (AdvR := AdvR) κ₀ D).PolyBounded p := by
  intro κ z
  rw [statusEnv]
  split_ifs with h
  · subst h
    exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
  · exact .pure _ _

private theorem advantage_pure_decide {D E : Finset (Fin n)} (h : E ≠ D) :
    Game.advantage (PMF.pure (decide (D = D))) (PMF.pure (decide (E = D))) = 1 := by
  rw [decide_eq_true rfl, decide_eq_false h, Game.advantage_pure_true_left]
  simp [Game.failProbability]

end Status

/-! ### From pull emulation to native push emulation -/

/-- Shared step of the pull-to-push transfers. If the pull environments within the converted budget
distinguish the pull view of `A` from `S` with advantage at most `e κ`, then a native environment
distinguishes `A` from the native run of `S` with advantage at most `e κ`. The initial corruption
set of `S` need not match `C₀`: `.status` reveals a mismatch with advantage `1`. -/
private theorem pushAdvantage_pullToPushAdv_le {mode : UC.CorruptionMode}
    {P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂} {C₀ : ℕ → Finset (Fin n)}
    {A : PushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ₁) (UC.AdaptiveNetR Out NetR₁ View₁)}
    {S : UC.AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AIn (Option AOut)}
    {pA pS pZ : Polynomial ℕ} (hA : A.PolyBounded pA) (hS : S.PolyBounded pS) {e : ℕ → ℝ≥0}
    (hadv : ∀ Z : UC.AdaptiveEnvironment n In Out AIn (Option AOut),
      Z.PolyBounded (pushPullEnvPoly pZ) → ∀ κ z,
        UC.adaptiveAdvantage mode P Q (pushToPullAdv A C₀ pA.eval id) S Z κ z ≤ e κ)
    {Z : PushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut}
    (hZ : Z.PolyBounded pZ) (κ : ℕ) (aux : List Bool) {fuel : ℕ}
    (hf : pushExecFuel (pZ.eval κ) (max (pA.eval κ) (pS.eval κ)) ≤ fuel) :
    pushAdvantage (adaptivePushProtocol mode P C₀) (adaptivePushProtocol mode Q C₀) A
      (pullToPushAdv S pS.eval) Z κ aux fuel ≤ e κ := by
  have hZ' := pushToPullEnv_polyBounded hZ (R := Option AOut) id
  rw [pushAdvantage, eval_pushExec_eq_adaptiveExec mode P κ id id A Z C₀ pZ.eval pA.eval aux
      (hZ κ).2 (hA κ).2 (fun _ _ => rfl) ((pushExecFuel_mono le_rfl (le_max_left _ _)).trans hf),
    eval_pushExec_eq_adaptiveExec mode Q κ id id _ Z C₀ pZ.eval pS.eval aux (hZ κ).2
      (pullToPushAdv_polyBounded hS κ).2 (fun _ _ => rfl)
      ((pushExecFuel_mono le_rfl (le_max_right _ _)).trans hf)]
  by_cases hs : C₀ κ = S.initial κ
  · rw [eval_adaptiveExec_pushToPullAdv_pullToPushAdv mode Q S (hS κ) hs]
    exact hadv _ hZ' κ aux
  by_cases h0 : (pushPullEnvPoly pZ).eval κ = 0
  · have hb : ProbOracleComp.IsQueryBounded (pushToPullEnv Z pZ.eval id κ aux) 0 :=
      (h0 ▸ hZ' κ aux).of_le fun u => by cases u <;> simp
    exact (congrArg (Game.advantage _) (UC.Machine.eval_run_eq_of_isQueryBounded_zero
      (UC.adaptiveExecMachine mode Q (pushToPullAdv (pullToPushAdv S pS.eval) C₀ pS.eval id) κ)
      (UC.adaptiveExecMachine mode P (pushToPullAdv A C₀ pA.eval id) κ) hb)).trans_le
        ((Game.advantage_self _).trans_le zero_le)
  · refine (Game.advantage_le_one _ _).trans (le_trans ?_
      (hadv (statusEnv κ (C₀ κ)) (statusEnv_polyBounded _ h0) κ aux))
    rw [UC.adaptiveAdvantage, eval_adaptiveExec_statusEnv, eval_adaptiveExec_statusEnv]
    exact (advantage_pure_decide (Ne.symm hs)).ge

/-- **Concrete lift of adaptive UC emulation to native push emulation.** The simulator and the
distinguisher quantify over all native push adversaries and environments, including ones that yield
or halt, for every initial corruption schedule `C₀`. -/
theorem pushEmulatesWithin_of_adaptiveEmulatesWithin {mode : UC.CorruptionMode}
    {P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : UC.AdaptiveEmulatesWithin mode P Q g ε)
    (C₀ : ℕ → Finset (Fin n)) :
    PushEmulatesWithin (adaptivePushProtocol mode P C₀) (adaptivePushProtocol mode Q C₀)
      (g.comp (Polynomial.X + pushPullAdvPoly Polynomial.X))
      (fun pA pZ => ε (pushPullAdvPoly pA) (pushPullEnvPoly pZ)) := by
  intro AIn AOut A pA hA
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h _ _ _ _ (pushToPullAdv_polyBounded hA C₀ (R := Option AOut) id)
  refine ⟨pullToPushAdv S pS.eval, pS, pullToPushAdv_polyBounded hS, fun κ => ?_,
    fun Z pZ hZ κ aux fuel hf => pushAdvantage_pullToPushAdv_le hA hS
      (fun Z' hZ' => hadv Z' _ hZ') hZ κ aux hf⟩
  rw [Polynomial.eval_comp]
  refine (hSg κ).trans (g.eval_mono ?_)
  simp only [pushPullAdvPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  nlinarith

/-- **Asymptotic lift of adaptive UC emulation to native push emulation** for every initial
corruption schedule `C₀`. -/
theorem pushEmulates_of_adaptiveEmulates {mode : UC.CorruptionMode}
    {P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂} (h : UC.AdaptiveEmulates mode P Q)
    (C₀ : ℕ → Finset (Fin n)) :
    PushEmulates (adaptivePushProtocol mode P C₀) (adaptivePushProtocol mode Q C₀) := by
  intro AIn AOut A pA hA
  obtain ⟨S, pS, hS, hadv⟩ := h _ _ _ _ (pushToPullAdv_polyBounded hA C₀ (R := Option AOut) id)
  refine ⟨pullToPushAdv S pS.eval, pS, pullToPushAdv_polyBounded hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hb⟩ := hadv (pushPullEnvPoly pZ)
  exact ⟨ν, hν, fun Z hZ κ aux fuel hf => pushAdvantage_pullToPushAdv_le hA hS hb hZ κ aux hf⟩

/-! ### From native push emulation back to pull emulation -/

/-- **Exact advantage transfer for dummy simulators.** For a native push simulator `S` and a pull
environment `Z`, the pull view of `S` has exactly the advantage of `S` against the native run of
`Z`, at every sufficient fuel. -/
theorem adaptiveAdvantage_pushToPullAdv (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂) (C₀ : ℕ → Finset (Fin n))
    {S : PushAdversary (UC.AdaptiveNetQ n In NetQ₁) (UC.AdaptiveNetR Out NetR₁ View₁)
      (UC.AdaptiveNetQ n In NetQ₂) (UC.AdaptiveNetR Out NetR₂ View₂)} {pS pZ : Polynomial ℕ}
    (hS : S.PolyBounded pS)
    {Z : UC.AdaptiveEnvironment n In Out (UC.AdaptiveNetQ n In NetQ₁)
      (UC.AdaptiveNetR Out NetR₁ View₁)}
    (hZ : Z.PolyBounded pZ) (dflt : UC.AdaptiveNetR Out NetR₁ View₁) (κ : ℕ) (z : List Bool)
    {fuel : ℕ} (hf : pushExecFuel (pZ.eval κ) (pS.eval κ) ≤ fuel) :
    UC.adaptiveAdvantage mode P Q (UC.adaptiveDummyAdversary C₀ NetQ₁ NetR₁)
        (pushToPullAdv S C₀ pS.eval (·.getD dflt)) Z κ z =
      pushAdvantage (adaptivePushProtocol mode P C₀) (adaptivePushProtocol mode Q C₀)
        (pushDummyAdversary _ _) S (pullToPushEnv Z dflt pZ.eval) κ z fuel := by
  have hE := (pullToPushEnv_polyBounded hZ dflt κ).2
  have hD : (pushDummyAdversary (UC.AdaptiveNetQ n In NetQ₁) (UC.AdaptiveNetR Out NetR₁ View₁)
      κ).CascadeBounded (pushAdvCascadeSpec ..) (pS.eval κ) :=
    (pushDummyAdversary_polyBounded _ _ κ).2.mono (by simp)
  rw [pushAdvantage, eval_pushExec_eq_adaptiveExec mode P κ (·.getD dflt) some _ _ C₀ pZ.eval
      pS.eval z hE hD (pullToPushEnv_handle_getD Z dflt pZ.eval κ) hf,
    eval_pushExec_eq_adaptiveExec mode Q κ (·.getD dflt) some S _ C₀ pZ.eval pS.eval z hE (hS κ).2
      (pullToPushEnv_handle_getD Z dflt pZ.eval κ) hf,
    pushToPullEnv_pullToPushEnv dflt hZ, eval_adaptiveExec_pushToPullAdv_dummy]
  rfl

/-- **The initial corruption set cannot be simulated away.** If the two initial corruption schedules
differ at `κ`, one environment with a single emission has advantage exactly `1` against every native
push simulator, for all protocols `P` and `Q` in both corruption modes. This is why the emulation
statements compare both protocols at one schedule `C₀`. -/
theorem exists_pushAdvantage_eq_one_of_initial_ne (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂) {C₀ C₁ : ℕ → Finset (Fin n)} {κ : ℕ}
    (hne : C₁ κ ≠ C₀ κ) :
    ∃ Z : PushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out)
        (UC.AdaptiveNetQ n In NetQ₁) (UC.AdaptiveNetR Out NetR₁ View₁),
      Z.PolyBounded 1 ∧
        ∀ (S : PushAdversary _ _ (UC.AdaptiveNetQ n In NetQ₂) (UC.AdaptiveNetR Out NetR₂ View₂))
          (pS : Polynomial ℕ), S.PolyBounded pS → ∀ aux fuel,
            pushExecFuel 1 (pS.eval κ) ≤ fuel →
              pushAdvantage (adaptivePushProtocol mode P C₀) (adaptivePushProtocol mode Q C₁)
                (pushDummyAdversary _ _) S Z κ aux fuel = 1 := by
  have hb := statusEnv_polyBounded (In := In) (Out := Out) (AdvQ := UC.AdaptiveNetQ n In NetQ₁)
    (AdvR := UC.AdaptiveNetR Out NetR₁ View₁) (κ₀ := κ) (C₀ κ) (p := 1) (by simp)
  have hZ := pullToPushEnv_polyBounded hb (.party none)
  refine ⟨_, hZ, fun S pS hS aux fuel hf => ?_⟩
  have hf' : pushExecFuel ((1 : Polynomial ℕ).eval κ) (pS.eval κ) ≤ fuel := by simpa using hf
  have hD : (pushDummyAdversary (UC.AdaptiveNetQ n In NetQ₁) (UC.AdaptiveNetR Out NetR₁ View₁)
      κ).CascadeBounded (pushAdvCascadeSpec ..) (pS.eval κ) :=
    (pushDummyAdversary_polyBounded _ _ κ).2.mono (by simp)
  rw [pushAdvantage, eval_pushExec_eq_adaptiveExec mode P κ (·.getD (.party none)) some _ _ C₀
      (Polynomial.eval · 1) pS.eval aux (hZ κ).2 hD (pullToPushEnv_handle_getD _ _ _ κ) hf',
    eval_pushExec_eq_adaptiveExec mode Q κ (·.getD (.party none)) some S _ C₁
      (Polynomial.eval · 1) pS.eval aux (hZ κ).2 (hS κ).2 (pullToPushEnv_handle_getD _ _ _ κ) hf',
    pushToPullEnv_pullToPushEnv _ hb, eval_adaptiveExec_statusEnv, eval_adaptiveExec_statusEnv]
  exact advantage_pure_decide hne

/-- **Concrete transfer of native push dummy emulation to adaptive UC.** The error is unchanged, and
the simulator budget grows only by the conversion `pushPullAdvPoly`. -/
theorem adaptiveEmulatesDummyWithin_of_pushEmulatesDummyWithin {mode : UC.CorruptionMode}
    {P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂} {pD : Polynomial ℕ}
    {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : ∀ C₀, PushEmulatesDummyWithin (adaptivePushProtocol mode P C₀)
      (adaptivePushProtocol mode Q C₀) pD ε) :
    UC.AdaptiveEmulatesDummyWithin mode P Q (pushPullAdvPoly pD) ε := by
  intro C₀
  obtain ⟨S, hS, hadv⟩ := h C₀
  refine ⟨pushToPullAdv S C₀ pD.eval (·.getD (.party none)), pushToPullAdv_polyBounded hS C₀ _,
    fun Z pZ hZ κ z => ?_⟩
  rw [adaptiveAdvantage_pushToPullAdv mode P Q C₀ hS hZ _ κ z le_rfl]
  exact hadv _ pZ (pullToPushEnv_polyBounded hZ _) κ z _ le_rfl

/-- **Dummy-adversary theorem for adaptive UC in the push runtime.** Pull adaptive emulation holds
exactly when, for every initial corruption schedule, a native push simulator handles the native
dummy adversary against all native push environments. -/
theorem adaptiveEmulates_iff_pushEmulatesDummy (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂) :
    UC.AdaptiveEmulates mode P Q ↔ ∀ C₀, PushEmulatesDummy (adaptivePushProtocol mode P C₀)
      (adaptivePushProtocol mode Q C₀) := by
  refine ⟨fun h C₀ => (pushEmulates_iff_pushEmulatesDummy _ _).mp
    (pushEmulates_of_adaptiveEmulates h C₀), fun h =>
      (UC.adaptiveEmulates_iff_adaptiveEmulatesDummy mode P Q).mpr fun C₀ => ?_⟩
  obtain ⟨S, pD, hS, hadv⟩ := h C₀
  refine ⟨pushToPullAdv S C₀ pD.eval (·.getD (.party none)), pushPullAdvPoly pD,
    pushToPullAdv_polyBounded hS C₀ _, fun pZ => ?_⟩
  obtain ⟨ν, hν, hb⟩ := hadv pZ
  refine ⟨ν, hν, fun Z hZ κ z => ?_⟩
  rw [adaptiveAdvantage_pushToPullAdv mode P Q C₀ hS hZ _ κ z le_rfl]
  exact hb _ (pullToPushEnv_polyBounded hZ _) κ z _ le_rfl

/-- **Adaptive UC emulation is native push emulation.** Pull adaptive emulation of `Q` by `P` holds
exactly when `P` push-emulates `Q` for every initial corruption schedule, over all native push
adversaries, simulators, and environments. -/
theorem adaptiveEmulates_iff_pushEmulates (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂) :
    UC.AdaptiveEmulates mode P Q ↔ ∀ C₀, PushEmulates (adaptivePushProtocol mode P C₀)
      (adaptivePushProtocol mode Q C₀) :=
  (adaptiveEmulates_iff_pushEmulatesDummy mode P Q).trans
    (forall_congr' fun _ => (pushEmulates_iff_pushEmulatesDummy _ _).symm)

end Cslib.Crypto.Protocols.UC.TypedPush
