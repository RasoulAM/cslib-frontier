/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordConcrete
import CslibFrontier.Probability.PMF.Support

/-!
# Statically Typed Push-Bridge Lift of Multi-Session Word-State Dolev-Strong Broadcast

Lifts the multi-session, multi-sender, bounded-payload word-state Dolev-Strong broadcast
realizations from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiWordConcrete.lean`
and `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiExecCut.lean` across
the statically typed three-role pull-to-push bridge (`UC.TypedPush`). The signature-instantiated
`OfEUFCMA` modules are intentionally left out of scope here.

## Main definitions and results

* Exact `0`-error simulations in `ucTypedPushSystem`:
  `eval_exec_ucTypedPushSystem_multiDSWordProtocol_eq_ideal` (dummy adversary, threshold `t`,
  separate real/ideal fuels `ucPullBridgeFuel bZ 1` / `ucPullBridgeFuel bZ 2`),
  `eval_exec_ucTypedPushSystem_multiDSWordProtocol_eq_ideal_adv` (general adversary with
  per-activation external-query bound `tA`, separate fuels `ucPullBridgeFuel bZ tA` /
  `ucPullBridgeFuel bZ (tA * 2)`), and
  `eval_exec_ucTypedPushSystem_multiDSWordProtocol_eq_ideal_of_cap_zero_or_univ` (sharp `0`-query
  ideal fuel `ucPullBridgeFuel bZ 0` when `cap κ = 0 ∨ C = Finset.univ`). `Computational.Close`
  follows directly via `Computational.Close.of_eval_eq`.
* Concrete `Game.IndistinguishableWithin` realizations in `ucTypedPushGame`:
  `typedPush_multiDSWord_dummy_indistinguishableWithin_of_card_le`,
  `typedPush_multiDSWord_indistinguishableWithin_of_card_le`,
  `typedPush_multiDSWord_compose_indistinguishableWithin_of_card_le`,
  `typedPush_multiDSWord_dummy_indistinguishableWithin`,
  `typedPush_multiDSWord_indistinguishableWithin`, and
  `typedPush_multiDSWord_indistinguishableWithin_of_cap_zero_or_univ`.
* `Computational.Profile.execCut` strict-PPT lifts:
  `isPPT_real_exec_multiDS_execCut_dummy_typedPush`,
  `isPPT_ideal_exec_multiDS_execCut_dummy_typedPush`,
  `isPPT_real_exec_multiDS_execCut_typedPush`, and
  `isPPT_ideal_exec_multiDS_execCut_typedPush`.
* Separations and sharpness in `ucTypedPushGame`:
  `not_typedPush_multiDSWord_indistinguishableWithin_of_lt_card` (per-`C` threshold sharpness
  lifting `multiDSEquivTest` against every unbounded simulator at every ideal fuel, even at
  `msgCap κ = 0`), plus `multiDSBroadcastStepProbeEnv` and
  `typedPush_multiDSWord_broadcastStepProbe_sharp` (exact `6`-vs-`7` real and `8`-vs-`9` ideal
  fuel separation witnessing `multiDSWordSim` spending `2` external queries in one activation).

## Model and scope

Every statement lives in the fixed-`(n, t)`, static-corruption, pull-to-push embedded wrapper
model (`ucEnvComp`, `ucAdvComp`, `ucProtoComp` only; arbitrary native `PushComponent` adversaries
and `EnvComponent` environments are out of scope). No equivalence with interactive Turing machine
UC [Canetti2020] is claimed. `multiDSWordProtocol` runs over the local ideal `fMultiSyncSigWord`
hybrid without the two-value relay cap or `O(n^2)` communication bound of [DolevStrong1983]
Theorem 3. `Profile.execCut` lifts inherit `SteadyAdversaryAdmissible` and `HasPolyRequestCost`
from `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiExecCut.lean`; strict-PPT
eligibility alone does not supply external-query
bounds, so `bZ` and `tA` appear as explicit hypotheses for the pull-to-push bridge. Dummy-adversary
`execCut` strict-PPT laws need no extra adversary query hypothesis, with tight real-only fuel
`ucPullBridgeFuel (bZ κ z) 1` on `isPPT_real_exec_multiDS_execCut_dummy_typedPush` and
`ucPullBridgeFuel (bZ κ z) 2` on `isPPT_ideal_exec_multiDS_execCut_dummy_typedPush`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  Section 4, Theorem 3 (pp. 662-663).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: Sections 3.1.2, 4, and 6.1.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.TypedPush
open Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc)
open scoped NNReal

/-! ### Internal budget helpers -/

section Budgets

private theorem multiDSWordSim_isBounded (n t : ℕ) (cap msgCap : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin n)) :
    ((multiDSWordSim n t cap msgCap) κ C).IsBounded 2 := by
  simpa only [Polynomial.eval_ofNat] using multiDSWordSim_polyBounded n t cap msgCap κ C

private theorem eval_exec_multiDSWordProtocol_eq_ideal_of_cap_zero_or_univ_aux
    {n κ : ℕ} {AdvQ AdvR : Type} (t : ℕ) (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) AdvQ AdvR)
    (C : Finset (Fin n)) (h : cap κ = 0 ∨ C = Finset.univ)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) :
    (exec (multiDSWordProtocol n t cap msgCap) A C Z κ z).eval =
      (exec (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSim n t cap msgCap) A) C Z κ z).eval := by
  rcases h with hcap | rfl
  · rw [exec_eq_exec_dummy (multiDSWordProtocol n t cap msgCap) A, exec_compSim]
    exact eval_exec_multiDSWordProtocol_eq_ideal_of_cap_zero t cap msgCap C
      (absorbAdversary C A Z) hcap z
  · exact eval_exec_multiDSWordProtocol_eq_ideal_adv t cap msgCap A Finset.univ
      (Or.inr rfl) Z κ z

private theorem compSim_multiDSWordSim_isExtQueryBounded_zero {n κ : ℕ} {Q R : Type}
    (t : ℕ) (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R)
    (C : Finset (Fin n)) (h : cap κ = 0 ∨ C = Finset.univ) {tA : ℕ}
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA) :
    (compSim (multiDSWordSim n t cap msgCap) A κ C).IsExtQueryBounded 0 := by
  rw [show compSim (multiDSWordSim n t cap msgCap) A κ C =
    (A κ C).comp (multiDSWordSim n t cap msgCap κ C) from rfl, ← Nat.mul_zero tA]
  exact Machine.IsExtQueryBounded.comp hA
    (multiDSWordSim_isBounded_zero n t cap msgCap κ h).isExtQueryBounded

end Budgets

/-! ### Exact `0`-error simulations in `ucTypedPushSystem` -/

section ExactSimulations

/-- Exact `0`-error dummy-adversary simulation of `multiDSWordProtocol` against `fMultiBCWord`
inside `ucTypedPushSystem` for `C.card ≤ t ∨ C = Finset.univ` with separate real/ideal fuel
budgets `ucPullBridgeFuel bZ 1 ≤ fuel₁` and `ucPullBridgeFuel bZ 2 ≤ fuel₂`. Apply
`Computational.Close.of_eval_eq` to obtain `Computational.Close`. -/
theorem eval_exec_ucTypedPushSystem_multiDSWordProtocol_eq_ideal {n : ℕ} (t : ℕ)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (κ : ℕ) (z : List Bool) {bZ fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel₁ : ucPullBridgeFuel bZ 1 ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ 2 ≤ fuel₂) :
    (TypedPush.exec (ucTypedPushSystem (multiDSWordProtocol n t cap msgCap)
        (dummyAdversary n _ _) C Z κ) z fuel₁).eval =
      (TypedPush.exec (ucTypedPushSystem (fMultiBCWord n cap msgCap).toProtocol
        (multiDSWordSim n t cap msgCap) C Z κ) z fuel₂).eval := by
  rw [eval_exec_ucTypedPushSystem _ (dummyAdversary n _ _) C Z κ z hZ
        (Machine.isExtQueryBounded_id _) hfuel₁,
    eval_exec_ucTypedPushSystem _ (multiDSWordSim n t cap msgCap) C Z κ z hZ
      (multiDSWordSim_isBounded n t cap msgCap κ C).isExtQueryBounded hfuel₂]
  exact eval_exec_multiDSWordProtocol_eq_ideal t cap msgCap C hC Z κ z

/-- Exact `0`-error general-adversary simulation of `multiDSWordProtocol` against `fMultiBCWord`
inside `ucTypedPushSystem` under `C.card ≤ t ∨ C = Finset.univ`, per-run environment query bound
`bZ`, per-activation adversary external-query bound `tA`, and separate real/ideal fuel budgets
`ucPullBridgeFuel bZ tA ≤ fuel₁` and `ucPullBridgeFuel bZ (tA * 2) ≤ fuel₂`. Apply
`Computational.Close.of_eval_eq` to obtain `Computational.Close`. -/
theorem eval_exec_ucTypedPushSystem_multiDSWordProtocol_eq_ideal_adv {n : ℕ} {Q R : Type}
    (t : ℕ) (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (tA * 2) ≤ fuel₂) :
    (TypedPush.exec (ucTypedPushSystem (multiDSWordProtocol n t cap msgCap) A C Z κ)
        z fuel₁).eval =
      (TypedPush.exec (ucTypedPushSystem (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSim n t cap msgCap) A) C Z κ) z fuel₂).eval := by
  rw [eval_exec_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁,
    eval_exec_ucTypedPushSystem _ (compSim (multiDSWordSim n t cap msgCap) A) C Z κ z hZ
      (Machine.IsExtQueryBounded.comp hA
        (multiDSWordSim_isBounded n t cap msgCap κ C).isExtQueryBounded) hfuel₂]
  exact eval_exec_multiDSWordProtocol_eq_ideal_adv t cap msgCap A C hC Z κ z

/-- Exact `0`-error simulation at `cap κ = 0 ∨ C = Finset.univ` for arbitrary `t`, `C`, and `A`:
because `multiDSWordSim` is `0`-bounded there, the ideal side requires only
`ucPullBridgeFuel bZ 0` steps (`= 2 * bZ + 1`) regardless of `tA`. -/
theorem eval_exec_ucTypedPushSystem_multiDSWordProtocol_eq_ideal_of_cap_zero_or_univ
    {n κ : ℕ} {Q R : Type} (t : ℕ) (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R)
    (C : Finset (Fin n)) (h : cap κ = 0 ∨ C = Finset.univ)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R)
    (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ 0 ≤ fuel₂) :
    (TypedPush.exec (ucTypedPushSystem (multiDSWordProtocol n t cap msgCap) A C Z κ)
        z fuel₁).eval =
      (TypedPush.exec (ucTypedPushSystem (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSim n t cap msgCap) A) C Z κ) z fuel₂).eval := by
  rw [eval_exec_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁,
    eval_exec_ucTypedPushSystem _ (compSim (multiDSWordSim n t cap msgCap) A) C Z κ z hZ
      (compSim_multiDSWordSim_isExtQueryBounded_zero t cap msgCap A C h hA) hfuel₂]
  exact eval_exec_multiDSWordProtocol_eq_ideal_of_cap_zero_or_univ_aux t cap msgCap A C h Z z

end ExactSimulations

/-! ### Concrete `Game.IndistinguishableWithin` realizations in `ucTypedPushGame` -/

section ConcreteGames

/-- Concrete `0`-error threshold-`t` dummy realization of `fMultiBCWord` by `multiDSWordProtocol`
inside `ucTypedPushGame`. -/
theorem typedPush_multiDSWord_dummy_indistinguishableWithin_of_card_le {n : ℕ} (t : ℕ)
    (cap msgCap : ℕ → ℕ) {Res : Type*}
    {Within : ℕ → Res → UCTest n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))) → Prop}
    {f₁ f₂ : ℕ → List Bool → ℕ}
    (hTh : ∀ κ r test, Within κ r test → DSThresholdWithin (Resource := Res) t κ r test)
    (h₁ : ∀ κ r test, Within κ r test →
      ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
        ucPullBridgeFuel b 1 ≤ f₁ κ test.aux)
    (h₂ : ∀ κ r test, Within κ r test →
      ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
        ucPullBridgeFuel b 2 ≤ f₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (multiDSWordProtocol n t cap msgCap) (dummyAdversary n _ _) f₁)
      (ucTypedPushGame (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n t cap msgCap) f₂)
      Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw =>
      multiDSWord_indistinguishableWithin_dummy_of_card_le t cap msgCap κ r test (hTh κ r test hw))
    (fun κ r test hw => let ⟨b, hZ, hf⟩ := h₁ κ r test hw
      ⟨b, 1, hZ, Machine.isExtQueryBounded_id _, hf⟩)
    (fun κ r test hw => let ⟨b, hZ, hf⟩ := h₂ κ r test hw
      ⟨b, 2, hZ, (multiDSWordSim_isBounded n t cap msgCap κ _).isExtQueryBounded, hf⟩)

/-- Concrete `0`-error threshold-`t` general-adversary realization inside `ucTypedPushGame`,
requiring only a per-activation external-query bound `tA κ` on `A`. -/
theorem typedPush_multiDSWord_indistinguishableWithin_of_card_le {n : ℕ} (t : ℕ)
    (cap msgCap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R)
    {tA : ℕ → ℕ}
    (hA : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    {Res : Type*}
    {Within : ℕ → Res → UCTest n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R → Prop}
    {f₁ f₂ : ℕ → List Bool → ℕ}
    (hTh : ∀ κ r test, Within κ r test → DSThresholdWithin (Resource := Res) t κ r test)
    (h₁ : ∀ κ r test, Within κ r test →
      ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
        ucPullBridgeFuel b (tA κ) ≤ f₁ κ test.aux)
    (h₂ : ∀ κ r test, Within κ r test →
      ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
        ucPullBridgeFuel b (tA κ * 2) ≤ f₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (multiDSWordProtocol n t cap msgCap) A f₁)
      (ucTypedPushGame (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSim n t cap msgCap) A) f₂)
      Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw =>
      multiDSWord_indistinguishableWithin_of_card_le t cap msgCap A κ r test (hTh κ r test hw))
    (fun κ r test hw => let ⟨b, hZ, hf⟩ := h₁ κ r test hw
      ⟨b, tA κ, hZ, hA κ test.corrupted, hf⟩)
    (fun κ r test hw => let ⟨b, hZ, hf⟩ := h₂ κ r test hw
      ⟨b, tA κ * 2, hZ, Machine.IsExtQueryBounded.comp (hA κ _)
        (multiDSWordSim_isBounded n t cap msgCap κ _).isExtQueryBounded, hf⟩)

/-- Concrete `0`-error threshold-`t` realization stated directly for
`UC.compose (multiDSHybrid n t cap msgCap) (fMultiSyncSigWord n (t + 1) cap msgCap).toProtocol`
inside `ucTypedPushGame`. -/
theorem typedPush_multiDSWord_compose_indistinguishableWithin_of_card_le {n : ℕ} (t : ℕ)
    (cap msgCap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R)
    {tA : ℕ → ℕ}
    (hA : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    {Res : Type*}
    {Within : ℕ → Res → UCTest n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R → Prop}
    {f₁ f₂ : ℕ → List Bool → ℕ}
    (hTh : ∀ κ r test, Within κ r test → DSThresholdWithin (Resource := Res) t κ r test)
    (h₁ : ∀ κ r test, Within κ r test →
      ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
        ucPullBridgeFuel b (tA κ) ≤ f₁ κ test.aux)
    (h₂ : ∀ κ r test, Within κ r test →
      ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
        ucPullBridgeFuel b (tA κ * 2) ≤ f₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (UC.compose (multiDSHybrid n t cap msgCap)
        (fMultiSyncSigWord n (t + 1) cap msgCap).toProtocol) A f₁)
      (ucTypedPushGame (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSim n t cap msgCap) A) f₂)
      Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw =>
      multiDSWord_compose_indistinguishableWithin_of_card_le t cap msgCap A κ r test
        (hTh κ r test hw))
    (fun κ r test hw => let ⟨b, hZ, hf⟩ := h₁ κ r test hw
      ⟨b, tA κ, hZ, hA κ test.corrupted, hf⟩)
    (fun κ r test hw => let ⟨b, hZ, hf⟩ := h₂ κ r test hw
      ⟨b, tA κ * 2, hZ, Machine.IsExtQueryBounded.comp (hA κ _)
        (multiDSWordSim_isBounded n t cap msgCap κ _).isExtQueryBounded, hf⟩)

/-- Concrete `0`-error dishonest-majority (`t = n - 1`) dummy realization in `ucTypedPushGame`. -/
theorem typedPush_multiDSWord_dummy_indistinguishableWithin {n : ℕ}
    (cap msgCap : ℕ → ℕ) {Res : Type*}
    {Within : ℕ → Res → UCTest n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))) → Prop}
    {f₁ f₂ : ℕ → List Bool → ℕ}
    (h₁ : ∀ κ r test, Within κ r test →
      ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
        ucPullBridgeFuel b 1 ≤ f₁ κ test.aux)
    (h₂ : ∀ κ r test, Within κ r test →
      ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
        ucPullBridgeFuel b 2 ≤ f₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (multiDSWordProtocol n (n - 1) cap msgCap) (dummyAdversary n _ _) f₁)
      (ucTypedPushGame (fMultiBCWord n cap msgCap).toProtocol
        (multiDSWordSim n (n - 1) cap msgCap) f₂)
      Within (fun _ _ => 0) :=
  typedPush_multiDSWord_dummy_indistinguishableWithin_of_card_le (n - 1) cap msgCap
    (fun _ _ test _ => card_le_pred_or_eq_univ test.corrupted) h₁ h₂

/-- Concrete `0`-error dishonest-majority (`t = n - 1`) general-adversary lift in
`ucTypedPushGame`, pairing the composed simulator's total-call bound `ucCompSimBound 2 (qA κ)` with
`Game.IndistinguishableWithin`. For adversaries with only an external-query bound, apply
`typedPush_multiDSWord_indistinguishableWithin_of_card_le` at `t = n - 1` with
`card_le_pred_or_eq_univ`. -/
theorem typedPush_multiDSWord_indistinguishableWithin {n : ℕ}
    (cap msgCap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Res : Type*}
    {Within : ℕ → Res → UCTest n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R → Prop}
    {f₁ f₂ : ℕ → List Bool → ℕ}
    (h₁ : ∀ κ r test, Within κ r test →
      ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
        ucPullBridgeFuel b (qA κ) ≤ f₁ κ test.aux)
    (h₂ : ∀ κ r test, Within κ r test →
      ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
        ucPullBridgeFuel b (qA κ * 2) ≤ f₂ κ test.aux) :
    (∀ κ C, ((compSim (multiDSWordSim n (n - 1) cap msgCap) A) κ C).IsBounded
        (ucCompSimBound 2 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (multiDSWordProtocol n (n - 1) cap msgCap) A f₁)
        (ucTypedPushGame (fMultiBCWord n cap msgCap).toProtocol
          (compSim (multiDSWordSim n (n - 1) cap msgCap) A) f₂)
        Within (fun _ _ => 0) :=
  ⟨fun κ C => (hA κ C).comp (multiDSWordSim_isBounded n (n - 1) cap msgCap κ C),
    typedPush_multiDSWord_indistinguishableWithin_of_card_le (n - 1) cap msgCap A
      (fun κ C => (hA κ C).isExtQueryBounded)
      (fun _ _ test _ => card_le_pred_or_eq_univ test.corrupted) h₁ h₂⟩

/-- Concrete `0`-error realization at `cap κ = 0 ∨ test.corrupted = Finset.univ` across all `t`
and `A`, using tight `0`-query ideal fuel `ucPullBridgeFuel b 0`. -/
theorem typedPush_multiDSWord_indistinguishableWithin_of_cap_zero_or_univ {n : ℕ} (t : ℕ)
    (cap msgCap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R)
    {tA : ℕ → ℕ}
    (hA : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    {Res : Type*}
    {Within : ℕ → Res → UCTest n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R → Prop}
    {f₁ f₂ : ℕ → List Bool → ℕ}
    (h0 : ∀ κ r test, Within κ r test → cap κ = 0 ∨ test.corrupted = Finset.univ)
    (h₁ : ∀ κ r test, Within κ r test →
      ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
        ucPullBridgeFuel b (tA κ) ≤ f₁ κ test.aux)
    (h₂ : ∀ κ r test, Within κ r test →
      ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b ∧
        ucPullBridgeFuel b 0 ≤ f₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (multiDSWordProtocol n t cap msgCap) A f₁)
      (ucTypedPushGame (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSim n t cap msgCap) A) f₂)
      Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => by
      simp only [ucGame,
        eval_exec_multiDSWordProtocol_eq_ideal_of_cap_zero_or_univ_aux t cap msgCap A
          test.corrupted (h0 κ r test hw) test.env test.aux,
        Game.advantage_self, le_rfl])
    (fun κ r test hw => let ⟨b, hZ, hf⟩ := h₁ κ r test hw
      ⟨b, tA κ, hZ, hA κ test.corrupted, hf⟩)
    (fun κ r test hw => let ⟨b, hZ, hf⟩ := h₂ κ r test hw
      ⟨b, 0, hZ, compSim_multiDSWordSim_isExtQueryBounded_zero t cap msgCap A test.corrupted
        (h0 κ r test hw) (hA κ test.corrupted), hf⟩)

end ConcreteGames

/-! ### `Profile.execCut` strict-PPT lifts -/

section ExecCutLifts

/-- Closed uniform strict-PPT output law for fueled real `multiDSWordProtocol` runs against
`dummyAdversary` (arbitrary `t` and `C`), at tight real-only fuel `ucPullBridgeFuel (bZ κ z) 1`. -/
theorem isPPT_real_exec_multiDS_execCut_dummy_typedPush (n t : ℕ) [NeZero n]
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {C : Finset (Fin n)}
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)))}
    (hZ : (multiDSExecCutSource n (multiDSRoutedNetPort n)).Tests
      (multiBCPartyPort n) (multiDSRoutedNetPort n) (dummyAdversary n _ _) C Z)
    {bZ fuel : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (multiDSWordProtocol n t cap msgCap) (dummyAdversary n _ _) C Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_real_exec_multiDS_execCut n t hcap hmsgCap (multiDSRoutedNetPort n)
      (multiDSWordSource_eligible_dummy n) hZ)
    hZb (fun _ => Machine.isExtQueryBounded_id _) hfuel

/-- Closed uniform strict-PPT output law for fueled ideal `fMultiBCWord` runs with
`multiDSWordSim` (arbitrary `t` and `C`), with no extra adversary query-bound hypothesis. -/
theorem isPPT_ideal_exec_multiDS_execCut_dummy_typedPush (n t : ℕ) [NeZero n]
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {C : Finset (Fin n)}
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)))}
    (hZ : (multiDSExecCutSource n (multiDSRoutedNetPort n)).Tests
      (multiBCPartyPort n) (multiDSRoutedNetPort n) (dummyAdversary n _ _) C Z)
    {bZ fuel : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) 2 ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n t cap msgCap) C Z κ)
      z (fuel κ z)) :=
  have hS : (multiDSWordSim n t cap msgCap).IsPPT (multiBCNetPort n) (multiDSRoutedNetPort n) :=
    multiDSWordSim_isPPT n t hcap hmsgCap
  isPPT_typedPush_of_eq
    (isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiBCInputPort n))
      (fMultiBCWord_isPPT n hcap hmsgCap).toProtocol hS hZ.1 C
      ((hS.liftAdversary (party := multiBCPartyPort n)).replyCapOn_of_cost C Z hZ.2)
      (protocolCap_fMultiBCWord_multiDSWordSim n t cap msgCap C Z hZ.2))
    hZb (fun κ => (multiDSWordSim_isBounded n t cap msgCap κ C).isExtQueryBounded) hfuel

/-- Closed uniform strict-PPT output law for fueled real `multiDSWordProtocol` runs against any
eligible adversary `A` (arbitrary `t` and `C`). -/
theorem isPPT_real_exec_multiDS_execCut_typedPush (n t : ℕ) [NeZero n]
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutSource n control).Eligible control A)
    {C : Finset (Fin n)}
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R}
    (hZ : (multiDSExecCutSource n control).Tests (multiBCPartyPort n) control A C Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (multiDSWordProtocol n t cap msgCap) A C Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq (isPPT_real_exec_multiDS_execCut n t hcap hmsgCap control hA hZ)
    hZb hAb hfuel

/-- Closed uniform strict-PPT output law for fueled ideal `fMultiBCWord` runs with
`compSim (multiDSWordSim n t cap msgCap) A` (arbitrary `t` and `C`). -/
theorem isPPT_ideal_exec_multiDS_execCut_typedPush (n t : ℕ) [NeZero n]
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutSource n control).Eligible control A)
    {C : Finset (Fin n)}
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R}
    (hZ : (multiDSExecCutSource n control).Tests (multiBCPartyPort n) control A C Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (fMultiBCWord n cap msgCap).toProtocol (compSim (multiDSWordSim n t cap msgCap) A)
      C Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq (isPPT_ideal_exec_multiDS_execCut n t hcap hmsgCap control hA hZ)
    hZb
    (fun κ => Machine.IsExtQueryBounded.comp (hAb κ)
      (multiDSWordSim_isBounded n t cap msgCap κ C).isExtQueryBounded)
    hfuel

end ExecCutLifts

/-! ### Per-`C` threshold sharpness and exact 2-query fuel separation -/

section Sharpness

/-- Per-`C` threshold sharpness lifted into `ucTypedPushGame`: when `t < C.card`,
`C.card + 2 ≤ n`, `0 < cap κ`, `(t + 1) * (n - C.card + 1) + 5 ≤ qZ`, and real fuel covers
the attack's own query count, no simulator `Sim` (with no query or runtime bound) achieves
`ε κ qZ < 1` at any ideal fuel schedule `f₂` (even when `msgCap κ = 0`). -/
theorem not_typedPush_multiDSWord_indistinguishableWithin_of_lt_card {n t κ qZ : ℕ}
    (cap msgCap : ℕ → ℕ)
    (Sim : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    {f₁ f₂ : ℕ → List Bool → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (C : Finset (Fin n)) (ht : t < C.card) (hhon : C.card + 2 ≤ n) (hcap : 0 < cap κ)
    (hq : (t + 1) * (n - C.card + 1) + 5 ≤ qZ)
    (hfuel₁ : ucPullBridgeFuel ((t + 1) * (n - C.card + 1) + 5) 1 ≤ f₁ κ [])
    (hε : ε κ qZ < 1) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (multiDSWordProtocol n t cap msgCap) (dummyAdversary n _ _) f₁)
      (ucTypedPushGame (fMultiBCWord n cap msgCap).toProtocol Sim f₂)
      (fun κ q test => test.corrupted = C ∧ ucWithinCalls κ q test) ε := by
  classical
  have htake : (C.toList.take (t + 1)).length = t + 1 :=
    List.length_take.trans (Nat.min_eq_left (Finset.length_toList C ▸ ht))
  cases hch : C.toList.take (t + 1) with
  | nil => simp [hch] at htake
  | cons sender cosigners =>
    obtain ⟨h₁, hh₁, h₂, hh₂, hne⟩ := (Finset.one_lt_card (s := Cᶜ)).mp
      (by simpa only [Finset.card_compl, Fintype.card_fin] using (by omega : 1 < n - C.card))
    let test := multiDSEquivTest n t C sender cosigners h₁ h₂ []
    have hcalls₀ := multiDSEquivTest_ucWithinCalls n t C sender cosigners h₁ h₂ [] κ
    have hZ₀ : ProbOracleComp.IsQueryBounded (test.env κ test.aux)
        ((t + 1) * (n - C.card + 1) + 5) :=
      hcalls₀.of_le fun q => by cases q <;> simp
    have hreal : ucTypedPushGame (multiDSWordProtocol n t cap msgCap)
        (dummyAdversary n _ _) f₁ test κ = PMF.pure true := by
      rw [ucTypedPushGame_eq_ucGame (multiDSWordProtocol n t cap msgCap)
        (dummyAdversary n _ _) f₁ hZ₀ (Machine.isExtQueryBounded_id _) hfuel₁]
      exact ucDummyGame_multiDSWord_equivTest_eq_pure_true cap msgCap [] hcap
        (by simpa [hch] using htake) (hch ▸ C.nodup_toList.take)
        (fun p hp => Finset.mem_toList.mp (List.mem_of_mem_take (hch ▸ hp)))
        (Finset.mem_compl.mp hh₁) (Finset.mem_compl.mp hh₂) hne
    have hideal : ucTypedPushGame (fMultiBCWord n cap msgCap).toProtocol Sim f₂ test κ =
        PMF.pure false :=
      eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false
        (fMultiBCWord n cap msgCap).toProtocol Sim test.corrupted test.env κ test.aux
        (ucGame_fMultiBCWord_equivTest_eq_pure_false cap msgCap Sim C sender cosigners
          h₁ h₂ [])
        (f₂ κ test.aux)
    intro hind
    have hle := hind κ qZ test ⟨rfl, hcalls₀.mono hq⟩
    rw [hreal, hideal] at hle
    have h1 : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
      simp [Game.advantage, Game.succProbability, PMF.pure_apply]
    exact ((h1.symm.le.trans hle).trans_lt hε).false

/-- Two-query probe triggering a `2`-query `multiDSWordSim` activation: `sender` broadcasts `[]`
in session `⟨0, sender⟩`, then the environment queries `stepParty sender` and returns `true`. -/
@[expose] def multiDSBroadcastStepProbeEnv {n : ℕ} (sender : Fin n) :
    Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))) := fun _ _ => do
  let k : MultiBCSid n := ⟨0, sender⟩
  let _ ← queryParty sender (k, .broadcast [])
  let _ ← queryAdv (.inr (.inl (k, .stepParty sender)))
  pure true

private theorem eval_exec_multiDSBroadcastStepProbeEnv {n : ℕ} {NetQ NetR : Type}
    (π : Protocol n (MultiBCInput n) (BroadcastOutput (List Bool)) NetQ NetR)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool)) NetQ NetR
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (C : Finset (Fin n)) (sender : Fin n) (κ : ℕ) (z : List Bool) :
    (exec π A C (multiDSBroadcastStepProbeEnv sender) κ z).eval = PMF.pure true := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  refine PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  have h : multiDSBroadcastStepProbeEnv sender κ z =
      (fun _ => true) <$> (queryParty sender (⟨0, sender⟩, .broadcast []) >>= fun _ =>
        queryAdv (.inr (.inl (⟨0, sender⟩, .stepParty sender)))) := by
    simp [multiDSBroadcastStepProbeEnv, map_bind]
  rw [h, Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp]
  exact PMF.map_const _ _

section BroadcastStepProbe

open ProbOracleComp (simulate_bind simulate_query simulate_pure sample_pure)
open Equiv (coe_fn_mk coe_fn_symm_mk)
open DSWordSimState (equivWordState)
open PMF (mem_support_map_iff mem_support_iff)
open SchedulerState (initial)
open ProbComp (eval_bind eval_map eval_pure)

private theorem ucEnvAction_advance_query {n : ℕ} {I O Q R : Type} (q : (Fin n × I) ⊕ Q)
    (k : execSpec n I O Q R q → ProbOracleComp (execSpec n I O Q R) Bool) :
    ucEnvAction <$> advance (PFunctor.FreeM.bind (OracleComp.query (.inr q)) k) =
      pure (q.elim (EnvOutcome.emit PushEnvOut.partyQuery) (EnvOutcome.emit PushEnvOut.advQuery),
        some ⟨q, k⟩) := by
  cases q <;> exact (congrArg (ucEnvAction <$> ·) (advance_query _ _)).trans (map_pure _ _)

private theorem eval_run_multiDSBroadcastStepProbe_ideal_eight {n : ℕ}
    (t κ : ℕ) (cap msgCap : ℕ → ℕ) (sender : Fin n) (C : Finset (Fin n)) (z : List Bool)
    (hs : sender ∉ C) (hcap : 0 < cap κ) :
    (TypedPush.run (ucTypedPushSystem (fMultiBCWord n cap msgCap).toProtocol
        (multiDSWordSim n t cap msgCap) C (multiDSBroadcastStepProbeEnv sender) κ) z 8).eval =
      PMF.pure none := by
  let φ := (fMultiBCWord n cap msgCap).toProtocol
  let sim := multiDSWordSim n t cap msgCap
  let k : MultiBCSid n := ⟨0, sender⟩
  let q : RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n) := .inr (.inl (k, .stepParty sender))
  let sA0 : (sim κ C).State := []
  let sP0 := MultiBCState.init (cap κ) (msgCap κ) C
  let sP1 := (sP0.onInput sender (k, .broadcast [])).2
  let sP1' : (φ κ C).State := sP1
  let sP1b' : (φ κ C).State := (sP1.onBackdoor (k, .poll)).2
  obtain ⟨kP, sA1, hAc1, hAc2⟩ : ∃ kP sA1, (ucAdvComp sim κ C).handle ⟨.advQuery, q⟩ (.idle sA0) =
      pure (.emit .netQuery (.inr (k, .poll)), .waiting kP) ∧ (ucAdvComp sim κ C).handle
        ⟨.netReply, .inr (.status (some []) none ∅)⟩ (.waiting kP) = pure (.emit .netQuery
          (.inr (k, .finalize)), .waiting fun _ => pure (.inr (.inl .ack), sA1)) := by
    apply Exists.intro
    · apply Exists.intro
      · refine ⟨?_, ?_⟩
        · change ucAdvAction <$> advance (((sim κ C).handle q).run sA0) = _
          simp only [sim, multiDSWordSim, StateT.run, q, sA0, multiDSNetQFits, k, hcap, hs,
            not_false_eq_true, and_self, decide_true, ↓reduceIte, multiDSFullNetQEquiv, coe_fn_mk,
            multiDSSimGetSession, List.lookup_nil, Option.getD_none, multiDSSimInitSession,
            equivWordState, coe_fn_symm_mk, multiDSInitSession, dsWordSim, simulate_bind, map_bind,
            queryNet, simulate_query, multiDSLiftSimQuery, bcBackQFits, bind_map_left]
          exact (congrArg (ucAdvAction <$> ·) (advance_query _ _)).trans (map_pure _ _)
        · simp only [ucAdvComp, multiDSClampReply, List.length_nil, Nat.zero_le, ↓reduceIte,
            simulate_bind, queryNet, simulate_query, multiDSLiftSimQuery, bcBackQFits,
            simulate_pure, map_bind, map_pure]
          exact (congrArg (ucAdvAction <$> ·) (advance_query _ _)).trans (map_pure _ _)
  rw [eval_run_ucTypedPush_pure_init φ sim C _ κ z 8 (sA := sA0) (sP := sP0) rfl rfl,
    show (8 : ℕ) = 6 + 2 from rfl, runFrom_party_round rfl rfl rfl
      (by exact ucEnvAction_advance_query (.inl (sender, (k, BroadcastInput.broadcast []))) _)
      (by rw [corruptRouter_handle_inl_of_notMem C _ hs]
          simp only [φ, fMultiBCWord, IdealFunctionality.toProtocol, StateT.run, sample_pure]
          exact congrArg pure (Prod.ext (show (sP0.onInput sender (k, .broadcast [])).1 = none by
            simp [sP0, k, bcInputFits, MultiBCState.onInput, hcap, hs, MultiBCState.getSession,
              MultiBCState.init, MultiBCState.initSession, BroadcastState.onInput]) rfl))]
  refine (congrArg (fun st => ((fun x => x.1.output) <$> runFrom _ 6 _ st).eval)
    (ucSysState_updateProto φ sim C _ κ (some ⟨.inl (sender, (k, .broadcast [])),
      fun _ => queryAdv q >>= fun _ => pure true⟩) (.idle sA0) (sP0 : (φ κ C).State) sP1')).trans ?_
  rw [runFrom_env_ucSysState (f := 5) rfl rfl (by exact ucEnvAction_advance_query (.inr q) _),
    runFrom_adv_ucSysState (f := 4) rfl rfl (by simp [initial]) hAc1,
    runFrom_proto_ucSysState (f := 3) (sP' := sP1b') rfl rfl (by simp [initial])
      ((ucProtoComp_handle_net_inr φ C κ (k, .poll) sP1).trans (by
        simp only [φ, fMultiBCWord, IdealFunctionality.toProtocol, StateT.run, sample_pure,
          Machine.closeProgram_pure, map_pure]
        rw [show (sP1.onBackdoor (k, .poll)).1 = .status (some []) none ∅ by simp [sP1, sP0, k,
          bcInputFits, bcBackQFits, MultiBCState.onInput, MultiBCState.onBackdoor, hcap, hs,
          MultiBCState.getSession, MultiBCState.init, MultiBCState.initSession, lookup_upsertAssoc,
          BroadcastState.onInput, BroadcastState.onBackdoor]])),
    runFrom_adv_ucSysState (f := 2) rfl rfl (by simp [initial]) hAc2,
    runFrom_succ_node _ 1 rfl rfl (by simp [initial]), ucSysState_node_proto, map_bind, eval_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun x hx => ?_
  rcases (mem_support_map_iff _ _ _).mp ((mem_support_iff _ _).mpr (by
    rw [← eval_map, ← ucProtoComp_handle_net_inr φ C κ (k, .finalize) sP1b']
    exact (mem_support_iff _ _).mp hx : (PMF.map (fun y => (PushOutcome.emit PushProtoOut.netReply
      (Sum.inr y.1 : RoutedNetR _ (BroadcastBackR n (List Bool))), y.2)) (Machine.closeProgram
        (((φ κ C).handle (.inr (k, .finalize))).run sP1b')).eval) x ≠ 0)) with ⟨a, _, rfl⟩
  rw [ucSysState_updateProto, runFrom_adv_ucSysState (f := 0) (sA' := .idle sA1)
      (out := .emit .advReply (.inr (.inl .ack))) rfl rfl (by simp [initial])
      (by simp [ucAdvComp, advance_pure, ucAdvAction]), runFrom_zero, map_pure, eval_pure]
  simp [initial]

/-- **Exact 2-query simulator fuel separation:** whenever `sender ∉ C` and `0 < cap κ`,
`multiDSBroadcastStepProbeEnv sender` completes at fuel `7` (timing out at `6`) against
`multiDSWordProtocol` with `dummyAdversary`, whereas against `fMultiBCWord` with `multiDSWordSim`
it times out at fuel `8` (completing at `9`), giving advantage `1` at `(7, 8)` and `0` at
`(7, 9)`. Holds even when `msgCap κ = 0`. -/
theorem typedPush_multiDSWord_broadcastStepProbe_sharp {n : ℕ} (t κ : ℕ)
    (cap msgCap : ℕ → ℕ) (sender : Fin n) (C : Finset (Fin n)) (z : List Bool)
    (hs : sender ∉ C) (hcap : 0 < cap κ) :
    typedPushTimeoutGame (ucTypedPushSystem (multiDSWordProtocol n t cap msgCap)
        (dummyAdversary n _ _) C (multiDSBroadcastStepProbeEnv sender) κ) z 6 true = 1 ∧
      typedPushTimeoutGame (ucTypedPushSystem (multiDSWordProtocol n t cap msgCap)
        (dummyAdversary n _ _) C (multiDSBroadcastStepProbeEnv sender) κ) z 7 true = 0 ∧
      typedPushTimeoutGame (ucTypedPushSystem (fMultiBCWord n cap msgCap).toProtocol
        (multiDSWordSim n t cap msgCap) C (multiDSBroadcastStepProbeEnv sender) κ) z 8 true = 1 ∧
      typedPushTimeoutGame (ucTypedPushSystem (fMultiBCWord n cap msgCap).toProtocol
        (multiDSWordSim n t cap msgCap) C (multiDSBroadcastStepProbeEnv sender) κ) z 9 true = 0 ∧
      Game.advantage
        (typedPushGame (ucTypedPushSystem (multiDSWordProtocol n t cap msgCap)
          (dummyAdversary n _ _) C (multiDSBroadcastStepProbeEnv sender) κ) z 7)
        (typedPushGame (ucTypedPushSystem (fMultiBCWord n cap msgCap).toProtocol
          (multiDSWordSim n t cap msgCap) C (multiDSBroadcastStepProbeEnv sender) κ) z 8) = 1 ∧
      Game.advantage
        (typedPushGame (ucTypedPushSystem (multiDSWordProtocol n t cap msgCap)
          (dummyAdversary n _ _) C (multiDSBroadcastStepProbeEnv sender) κ) z 7)
        (typedPushGame (ucTypedPushSystem (fMultiBCWord n cap msgCap).toProtocol
          (multiDSWordSim n t cap msgCap) C (multiDSBroadcastStepProbeEnv sender) κ) z 9) = 0 := by
  have hcost (tA : ℕ) : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (tA + 1))))
      (multiDSBroadcastStepProbeEnv sender κ z) (2 + 2 * (tA + 1)) :=
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure true 0
  have hr6 : (TypedPush.run (ucTypedPushSystem (multiDSWordProtocol n t cap msgCap)
      (dummyAdversary n _ _) C (multiDSBroadcastStepProbeEnv sender) κ) z 6).eval =
      PMF.pure none :=
    eval_run_ucTypedPushSystem_dummy_eq_none _ C _ κ z
      (HasMinDummyStepsFor.query_party fun _ =>
        HasMinDummyStepsFor.query_adv fun _ => HasMinDummyStepsFor.pure_zero true) le_rfl
  have hr7 : (TypedPush.run (ucTypedPushSystem (multiDSWordProtocol n t cap msgCap)
      (dummyAdversary n _ _) C (multiDSBroadcastStepProbeEnv sender) κ) z 7).eval =
      PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary n _ _) C _ κ z (hcost 1)
      (Machine.isExtQueryBounded_id _) le_rfl,
      eval_exec_multiDSBroadcastStepProbeEnv, PMF.pure_map]
  have hi8 := eval_run_multiDSBroadcastStepProbe_ideal_eight t κ cap msgCap sender C z hs hcap
  have hi9 : (TypedPush.run (ucTypedPushSystem (fMultiBCWord n cap msgCap).toProtocol
      (multiDSWordSim n t cap msgCap) C (multiDSBroadcastStepProbeEnv sender) κ) z 9).eval =
      PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ _ C _ κ z (hcost 2)
      (multiDSWordSim_isBounded n t cap msgCap κ C).isExtQueryBounded le_rfl,
      eval_exec_multiDSBroadcastStepProbeEnv, PMF.pure_map]
  exact ⟨by simp [eval_typedPushTimeoutGame_true, hr6],
    by simp [eval_typedPushTimeoutGame_true, hr7],
    by simp [eval_typedPushTimeoutGame_true, hi8],
    by simp [eval_typedPushTimeoutGame_true, hi9],
    by simp [typedPushGame, eval_exec, hr7, hi8, Game.advantage, Game.succProbability],
    by simp [typedPushGame, eval_exec, hr7, hi9, Game.advantage, Game.succProbability]⟩

end BroadcastStepProbe

end Sharpness

/-! ### Closed non-vacuous sanity checks -/

private example :
    let env : Environment 2 (MultiBCInput 2) (BroadcastOutput (List Bool))
        (RoutedNetQ 2 (MultiBCInput 2) (MultiDSFullNetQ 2))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 2 (List Bool))) := fun _ _ => do
      let r₁ ← queryParty 0 (⟨0, 0⟩, .broadcast [])
      let r₂ ← queryAdv (.inr (.inl (⟨0, 0⟩, .stepParty 0)))
      pure (decide (r₁ = none ∧ r₂ = .inr (.inl .ack)))
    (TypedPush.exec (ucTypedPushSystem (multiDSWordProtocol 2 1 (fun _ => 1) (fun _ => 1))
        (dummyAdversary 2 _ _) {1} env 0) [] (ucPullBridgeFuel 2 1)).eval =
      (TypedPush.exec (ucTypedPushSystem (fMultiBCWord 2 (fun _ => 1) (fun _ => 1)).toProtocol
        (multiDSWordSim 2 1 (fun _ => 1) (fun _ => 1)) {1} env 0) []
        (ucPullBridgeFuel 2 2)).eval :=
  eval_exec_ucTypedPushSystem_multiDSWordProtocol_eq_ideal 1 (fun _ => 1) (fun _ => 1) {1}
    (Or.inl (by decide)) _ 0 [] ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0) le_rfl le_rfl

private example :
    Game.advantage
      (ucTypedPushGame (multiDSWordProtocol 2 1 (fun _ => 1) (fun _ => 0))
        (dummyAdversary 2 _ _) (fun _ _ => 4)
        ⟨{1}, pushProbeEnv (.inr (.inl (⟨0, 0⟩, .stepParty 0))), []⟩ 0)
      (ucGame (fMultiBCWord 2 (fun _ => 1) (fun _ => 0)).toProtocol
        (multiDSWordSim 2 1 (fun _ => 1) (fun _ => 0))
        ⟨{1}, pushProbeEnv (.inr (.inl (⟨0, 0⟩, .stepParty 0))), []⟩ 0) = 1 :=
  (advantage_ucTypedPushGame_pushProbeEnv
    (multiDSWordProtocol 2 1 (fun _ => 1) (fun _ => 0))
    (fMultiBCWord 2 (fun _ => 1) (fun _ => 0)).toProtocol
    (multiDSWordSim 2 1 (fun _ => 1) (fun _ => 0))
    {1} (.inr (.inl (⟨0, 0⟩, .stepParty 0))) 0 []).1

private example :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (multiDSWordProtocol 3 0 (fun _ => 1) (fun _ => 0))
        (dummyAdversary 3 _ _) (fun _ _ => ucPullBridgeFuel 8 1))
      (ucTypedPushGame (fMultiBCWord 3 (fun _ => 1) (fun _ => 0)).toProtocol
        (multiDSWordSim 3 0 (fun _ => 1) (fun _ => 0)) (fun _ _ => 0))
      (fun κ q test => test.corrupted = {0} ∧ ucWithinCalls κ q test) (fun _ _ => 0) :=
  not_typedPush_multiDSWord_indistinguishableWithin_of_lt_card
    (t := 0) (κ := 0) (qZ := 8) (fun _ => 1) (fun _ => 0)
    (multiDSWordSim 3 0 (fun _ => 1) (fun _ => 0)) {0}
    (by decide) (by decide) (by decide) (by decide) le_rfl zero_lt_one

private example :
    let sysR := ucTypedPushSystem (multiDSWordProtocol 2 1 (fun _ => 1) (fun _ => 0))
      (dummyAdversary 2 _ _) {1} (multiDSBroadcastStepProbeEnv 0) 0
    let sysI := ucTypedPushSystem (fMultiBCWord 2 (fun _ => 1) (fun _ => 0)).toProtocol
      (multiDSWordSim 2 1 (fun _ => 1) (fun _ => 0)) {1} (multiDSBroadcastStepProbeEnv 0) 0
    Game.advantage (typedPushGame sysR [] 7) (typedPushGame sysI [] 8) = 1 ∧
      Game.advantage (typedPushGame sysR [] 7) (typedPushGame sysI [] 9) = 0 :=
  let ⟨_, _, _, _, hsep, heq⟩ :=
    typedPush_multiDSWord_broadcastStepProbe_sharp 1 0 (fun _ => 1) (fun _ => 0) 0 {1} []
      (by decide) (by decide)
  ⟨hsep, heq⟩

private example :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
        (multiDSWordProtocol 2 1 (fun _ => 1) (fun _ => 1)) (dummyAdversary 2 _ _) {1}
        (pushProbeEnv (.inr (.inl (⟨0, 0⟩, .stepParty 0)))) κ) z (ucPullBridgeFuel 1 1)) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
        (fMultiBCWord 2 (fun _ => 1) (fun _ => 1)).toProtocol
        (multiDSWordSim 2 1 (fun _ => 1) (fun _ => 1)) {1}
        (pushProbeEnv (.inr (.inl (⟨0, 0⟩, .stepParty 0)))) κ) z (ucPullBridgeFuel 1 2)) := by
  let q : RoutedNetQ 2 (MultiBCInput 2) (MultiDSFullNetQ 2) := .inr (.inl (⟨0, 0⟩, .stepParty 0))
  let env := pushProbeEnv (n := 2) (In := MultiBCInput 2) (Out := BroadcastOutput (List Bool))
    (AdvR := RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 2 (List Bool))) q
  let iface := WordInterface.exec (multiBCPartyPort 2) (multiDSRoutedNetPort 2)
  have hppt : env.IsPPT (multiBCPartyPort 2) (multiDSRoutedNetPort 2) :=
    iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => Sum.inr q) (.const _) (.const _)
      (by fun_prop) (iface.isOraclePPTOn_lowerWith_pure (.const true))
  have hcost : ∀ κ z, OracleComp.IsCostBounded iface.requestCost
      (env κ z) (iface.requestCost (Sum.inr (Sum.inr q))) := fun _ _ =>
    (OracleComp.IsCostBounded.query (cost := iface.requestCost) _).bind fun _ => .pure true 0
  have hZ : (multiDSExecCutSource 2 (multiDSRoutedNetPort 2)).Tests (multiBCPartyPort 2)
      (multiDSRoutedNetPort 2) (dummyAdversary 2 _ _) {1} env :=
    ⟨hppt, fun _ => iface.requestCost (Sum.inr (Sum.inr q)), .const _, hcost⟩
  have hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (env κ z) 1 := fun κ z =>
    (repeatPushProbeEnv_isQueryBounded q 1 κ z).of_le fun q' => by cases q' <;> simp
  exact ⟨isPPT_real_exec_multiDS_execCut_dummy_typedPush 2 1 (.const 1) (.const 1) hZ hZb
      (fun _ _ => le_rfl),
    isPPT_ideal_exec_multiDS_execCut_dummy_typedPush 2 1 (.const 1) (.const 1) hZ hZb
      (fun _ _ => le_rfl)⟩

end Cslib.Crypto.Protocols.UC.DolevStrong
