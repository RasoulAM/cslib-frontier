/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.WordState
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Statically Typed Push-Bridge Lift of UC Dolev–Strong Broadcast

Lifts the uncapped `fsyncSig`-hybrid and word-state `fSyncSigWord`-hybrid Dolev–Strong broadcast
realizations (`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Protocol.lean` and
`Realize.lean`, `Concrete.lean`, `WordRealize.lean`, `ExecCut.lean`; adapted from
`[DolevStrong1983]` §4, Theorem 3, pp. 662–663; `#1212`) across the statically typed
three-role pull-to-push bridge (`UC.TypedPush`).

## Main definitions and results

* Single-word `fsyncSig`-hybrid lifts: `eval_exec_ucTypedPushSystem_dsProtocol_eq_ideal` (exact
  `0`-error dummy simulation), `eval_exec_ucTypedPushSystem_dsProtocol_honest_complete` (using
  `honestBroadcastEnv_isQueryBounded`), concrete threshold-`t` and dishonest-majority realizations
  (`typedPush_dsProtocol_dummy_indistinguishableWithin_of_card_le`,
  `typedPush_dsProtocol_indistinguishableWithin_of_card_le`,
  `typedPush_dsProtocol_dummy_indistinguishableWithin`,
  `typedPush_dsProtocol_indistinguishableWithin`), `composeDyn` lift
  (`typedPush_dsProtocol_composeDyn_dummy_indistinguishableWithin`), and
  `typedPush_of_realizesWithin_dolevStrong`.
* Word-state `fSyncSigWord`-hybrid and `Profile.execCut` lifts: exact dummy and general-adversary
  simulations (`eval_exec_ucTypedPushSystem_dsWordProtocol_eq_ideal`,
  `eval_exec_ucTypedPushSystem_dsWordProtocol_eq_ideal_adv`; `Computational.Close` follows directly
  via `Computational.Close.of_eval_eq`),
  `eval_exec_ucTypedPushSystem_dsWordProtocol_honest_complete`, and uniform closed strict-PPT output
  laws (`isPPT_ideal_exec_dsWord_execCut_dummy_typedPush`,
  `isPPT_real_exec_dsWord_execCut_dummy_typedPush`,
  `isPPT_ideal_exec_dsWord_execCut_typedPush_of_card_le`,
  `isPPT_real_exec_dsWord_execCut_typedPush_of_card_le`,
  `isPPT_ideal_exec_dsWord_execCut_typedPush`, `isPPT_real_exec_dsWord_execCut_typedPush`).
* Fuel sharpness: `dsStepProbeEnv` and `typedPush_dsProtocol_stepProbe_sharp` attain
  `ucPullBridgeFuel 1 1 = 5` (`4` vs `5`, advantage `1`), and `dsPollProbeEnv` and
  `typedPush_dsProtocol_pollProbe_sharp` attain `2`-vs-`3` party-port sharpness (advantage `1`) for
  every `C`.

## Model and scope

Fixed-`n`, fixed-`t`, static-corruption, pull-to-push embedded wrapper model (`ucEnvComp`,
`ucAdvComp`, `ucProtoComp` only; arbitrary native `PushComponent` adversaries and `EnvComponent`
environments are out of scope). No equivalence with interactive Turing machine UC `[Canetti2020]`
is claimed. `dsProtocol` and `dsWordProtocol` run over ideal `fsyncSig` / `fSyncSigWord` hybrids
without `[DolevStrong1983]` Theorem 3's two-value relay cap or `O(n²)` communication bound.
Word-state `Computational.Close` follows directly from
`eval_exec_ucTypedPushSystem_dsWordProtocol_eq_ideal` and
`eval_exec_ucTypedPushSystem_dsWordProtocol_eq_ideal_adv` via `Computational.Close.of_eval_eq`
without `Profile.execCut` hypotheses. `Profile.execCut` strict-PPT lifts inherit
`SteadyAdversaryAdmissible` (`#5293`) from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/ExecCut.lean`. Dummy-adversary
`execCut` strict-PPT lifts take a per-run external-query bound `bZ κ z` and need no extra adversary
query hypothesis (`tA = 1`, `tS = 2`; `isPPT_ideal_exec_dsWord_execCut_dummy_typedPush` uses
`ucPullBridgeFuel (bZ κ z) 2`, and `isPPT_real_exec_dsWord_execCut_dummy_typedPush` uses tight
real-only fuel `ucPullBridgeFuel (bZ κ z) 1`); general-adversary `execCut` strict-PPT lifts
additionally take an explicit per-activation external-query bound `tA κ`. Sharpness covers
single-query probes against `dummyAdversary`, not general `(bZ, tA)`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: §3.1.2, §4, and §6.1.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.TypedPush
open Cslib.Probability Turing.MultiTapeTM

/-! ### Internal component-budget helpers -/

section Budgets

private theorem dsSim_isBounded (n : ℕ) (sender : Fin n) (t : ℕ) (M : Type) [DecidableEq M]
    (κ : ℕ) (C : Finset (Fin n)) : ((dsSim n sender t M) κ C).IsBounded 2 := by
  simpa only [Polynomial.eval_ofNat] using dsSim_polyBounded n sender t M κ C

private theorem dsWordSim_isBounded (n : ℕ) (sender : Fin n) (t : ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    ((dsWordSim n sender t) κ C).IsBounded 2 := by
  simpa only [Polynomial.eval_ofNat] using dsWordSim_polyBounded n sender t κ C

private theorem ucPullBridgeFuel_mono_right (bZ : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    ucPullBridgeFuel bZ t₁ ≤ ucPullBridgeFuel bZ t₂ :=
  Nat.add_le_add_right (Nat.mul_le_mul_left (2 * bZ) (Nat.add_le_add_right ht 1)) 1

end Budgets

/-! ### Single-word `fsyncSig`-hybrid pull-to-push lifts -/

section SingleWordLifts

variable {n : ℕ} {M : Type} [DecidableEq M]

/-- Exact `0`-error dummy-adversary simulation of `dsProtocol` against `fbc` inside
`ucTypedPushSystem` for `C.card ≤ t ∨ C = Finset.univ` once `ucPullBridgeFuel bZ 2 ≤ fuel`. -/
theorem eval_exec_ucTypedPushSystem_dsProtocol_eq_ideal (sender : Fin n) (t : ℕ)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
      (RoutedNetR (BroadcastOutput M) (DSFullNetR n M))) (κ : ℕ) (z : List Bool) {bZ fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hfuel : ucPullBridgeFuel bZ 2 ≤ fuel) :
    (TypedPush.exec (ucTypedPushSystem (dsProtocol n sender t M) (dummyAdversary n _ _) C Z κ)
      z fuel).eval = (TypedPush.exec (ucTypedPushSystem (fbc n sender M).toProtocol
      (dsSim n sender t M) C Z κ) z fuel).eval := by
  rw [eval_exec_ucTypedPushSystem _ (dummyAdversary n _ _) C Z κ z hZ
        (Machine.isExtQueryBounded_id _)
        ((ucPullBridgeFuel_mono_right bZ (by omega : 1 ≤ 2)).trans hfuel),
    eval_exec_ucTypedPushSystem _ (dsSim n sender t M) C Z κ z hZ
      (dsSim_isBounded n sender t M κ C).isExtQueryBounded hfuel]
  exact eval_exec_dolevStrong_eq_ideal sender t C hC Z κ z

/-- Honest completeness of `dsProtocol` inside `ucTypedPushSystem` on `honestBroadcastEnv`,
discharging the environment's external-query bound via `honestBroadcastEnv_isQueryBounded`. -/
theorem eval_exec_ucTypedPushSystem_dsProtocol_honest_complete (sender : Fin n) (t : ℕ) (m : M)
    (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hfuel : ucPullBridgeFuel ((t + 3) * n + t + 2) 1 ≤ fuel) :
    (TypedPush.exec (ucTypedPushSystem (dsProtocol n sender t M) (dummyAdversary n _ _) ∅
      (honestBroadcastEnv n sender t M m) κ) z fuel).eval = PMF.pure true := by
  rw [eval_exec_ucTypedPushSystem _ (dummyAdversary n _ _) ∅ _ κ z
    (honestBroadcastEnv_isQueryBounded n sender t M m κ z)
    (Machine.isExtQueryBounded_id _) hfuel]
  exact eval_exec_dolevStrong_honest_complete sender t m κ z

/-- Concrete `0`-error threshold-`t` dummy realization inside `ucTypedPushGame`. -/
theorem typedPush_dsProtocol_dummy_indistinguishableWithin_of_card_le (sender : Fin n) (t : ℕ)
    {Res : Type*} {Within : ℕ → Res → UCTest n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
      (RoutedNetR (BroadcastOutput M) (DSFullNetR n M)) → Prop} {f₁ f₂ : ℕ → List Bool → ℕ}
    (hTh : ∀ κ r test, Within κ r test → DSThresholdWithin (Resource := Res) t κ r test)
    (h₁ : ∀ κ r test, Within κ r test → ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b
      ∧ ucPullBridgeFuel b 1 ≤ f₁ κ test.aux)
    (h₂ : ∀ κ r test, Within κ r test → ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b
      ∧ ucPullBridgeFuel b 2 ≤ f₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (dsProtocol n sender t M)
      (dummyAdversary n _ _) f₁) (ucTypedPushGame (fbc n sender M).toProtocol (dsSim n sender t M)
      f₂) Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => ds_indistinguishableWithin_dummy_of_card_le sender t κ r test
      (hTh κ r test hw))
    (fun κ r test hw => let ⟨b, hZ, hf⟩ := h₁ κ r test hw
      ⟨b, 1, hZ, Machine.isExtQueryBounded_id _, hf⟩)
    (fun κ r test hw => let ⟨b, hZ, hf⟩ := h₂ κ r test hw
      ⟨b, 2, hZ, (dsSim_isBounded n sender t M κ _).isExtQueryBounded, hf⟩)

/-- Concrete `0`-error threshold-`t` general-adversary realization inside `ucTypedPushGame`,
requiring only a per-activation external-query bound `tA κ` on `A` and ideal fuel
`ucPullBridgeFuel b (tA κ * 2)`. -/
theorem typedPush_dsProtocol_indistinguishableWithin_of_card_le (sender : Fin n) (t : ℕ)
    {Q R : Type} (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (DSFullNetQ n M) (DSFullNetR n M) Q R) {tA : ℕ → ℕ}
    (hA : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    {Res : Type*} {Within : ℕ → Res → UCTest n (BroadcastInput M) (BroadcastOutput M) Q R → Prop}
    {f₁ f₂ : ℕ → List Bool → ℕ}
    (hTh : ∀ κ r test, Within κ r test → DSThresholdWithin (Resource := Res) t κ r test)
    (h₁ : ∀ κ r test, Within κ r test → ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b
      ∧ ucPullBridgeFuel b (tA κ) ≤ f₁ κ test.aux)
    (h₂ : ∀ κ r test, Within κ r test → ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b
      ∧ ucPullBridgeFuel b (tA κ * 2) ≤ f₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (dsProtocol n sender t M) A f₁)
      (ucTypedPushGame (fbc n sender M).toProtocol (compSim (dsSim n sender t M) A) f₂)
      Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => ds_indistinguishableWithin_of_card_le sender t A κ r test
      (hTh κ r test hw))
    (fun κ r test hw => let ⟨b, hZ, hf⟩ := h₁ κ r test hw
      ⟨b, tA κ, hZ, hA κ test.corrupted, hf⟩)
    (fun κ r test hw => let ⟨b, hZ, hf⟩ := h₂ κ r test hw
      ⟨b, tA κ * 2, hZ, Machine.IsExtQueryBounded.comp (hA κ _)
        (dsSim_isBounded n sender t M κ _).isExtQueryBounded, hf⟩)

/-- Concrete `0`-error dishonest-majority (`t = n - 1`) dummy realization in `ucTypedPushGame`. -/
theorem typedPush_dsProtocol_dummy_indistinguishableWithin (sender : Fin n) {Res : Type*}
    {Within : ℕ → Res → UCTest n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
      (RoutedNetR (BroadcastOutput M) (DSFullNetR n M)) → Prop} {f₁ f₂ : ℕ → List Bool → ℕ}
    (h₁ : ∀ κ r test, Within κ r test → ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b
      ∧ ucPullBridgeFuel b 1 ≤ f₁ κ test.aux)
    (h₂ : ∀ κ r test, Within κ r test → ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b
      ∧ ucPullBridgeFuel b 2 ≤ f₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (dsProtocol n sender (n - 1) M)
      (dummyAdversary n _ _) f₁) (ucTypedPushGame (fbc n sender M).toProtocol
      (dsSim n sender (n - 1) M) f₂) Within (fun _ _ => 0) :=
  typedPush_dsProtocol_dummy_indistinguishableWithin_of_card_le sender (n - 1)
    (fun _ _ test _ => card_le_pred_or_eq_univ test.corrupted) h₁ h₂

/-- Concrete `0`-error dishonest-majority (`t = n - 1`) general-adversary lift in
`ucTypedPushGame`, pairing the composed simulator's total-call bound `ucCompSimBound 2 (qA κ)`
(from `hA`) with `Game.IndistinguishableWithin` under per-test external-query bounds
(`ProbOracleComp.IsQueryBounded`) on the environment and ideal fuel
`ucPullBridgeFuel b (qA κ * 2)`. For adversaries with only an external-query bound, apply
`typedPush_dsProtocol_indistinguishableWithin_of_card_le` at `t = n - 1` with
`card_le_pred_or_eq_univ`. -/
theorem typedPush_dsProtocol_indistinguishableWithin (sender : Fin n) {Q R : Type}
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (DSFullNetQ n M) (DSFullNetR n M) Q R) {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Res : Type*} {Within : ℕ → Res → UCTest n (BroadcastInput M) (BroadcastOutput M) Q R → Prop}
    {f₁ f₂ : ℕ → List Bool → ℕ}
    (h₁ : ∀ κ r test, Within κ r test → ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b
      ∧ ucPullBridgeFuel b (qA κ) ≤ f₁ κ test.aux)
    (h₂ : ∀ κ r test, Within κ r test → ∃ b, ProbOracleComp.IsQueryBounded (test.env κ test.aux) b
      ∧ ucPullBridgeFuel b (qA κ * 2) ≤ f₂ κ test.aux) :
    (∀ κ C, ((compSim (dsSim n sender (n - 1) M) A) κ C).IsBounded (ucCompSimBound 2 (qA κ))) ∧
      Game.IndistinguishableWithin (ucTypedPushGame (dsProtocol n sender (n - 1) M) A f₁)
        (ucTypedPushGame (fbc n sender M).toProtocol (compSim (dsSim n sender (n - 1) M) A) f₂)
        Within (fun _ _ => 0) :=
  ⟨fun κ C => (hA κ C).comp (dsSim_isBounded n sender (n - 1) M κ C),
    typedPush_dsProtocol_indistinguishableWithin_of_card_le sender (n - 1) A
      (fun κ C => (hA κ C).isExtQueryBounded)
      (fun _ _ test _ => card_le_pred_or_eq_univ test.corrupted) h₁ h₂⟩

/-- Concrete `0`-error dynamic multi-session (`composeDyn`) lift under `ucWithinCalls` at ideal fuel
`ucPullBridgeFuel qZ 2`: `dynHybridSim` makes at most `2` external queries per activation (`.inl`
and `.outer` make `1`; `.sub` draws `dsSim`'s initial state privately with `0` external queries and
lifts at most `2` external queries through `liftDynSubNet`). -/
theorem typedPush_dsProtocol_composeDyn_dummy_indistinguishableWithin
    {SID I O NQ NR : Type} [DecidableEq SID] (sender : Fin n)
    (ρ : DynHybridProtocol SID n I O NQ NR (BroadcastInput M) (BroadcastOutput M))
    {qρ : ℕ → ℕ} (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) {f₁ f₂ : ℕ → List Bool → ℕ}
    (h₁ : ∀ κ qZ (test : UCTest n I O (RoutedNetQ n I (DynNetQ SID NQ (RoutedNetQ n
      (BroadcastInput M) (DSFullNetQ n M)))) (RoutedNetR O (NR ⊕ RoutedNetR (BroadcastOutput M)
      (DSFullNetR n M)))), ucWithinCalls κ qZ test → ucPullBridgeFuel qZ 1 ≤ f₁ κ test.aux)
    (h₂ : ∀ κ qZ (test : UCTest n I O (RoutedNetQ n I (DynNetQ SID NQ (RoutedNetQ n
      (BroadcastInput M) (DSFullNetQ n M)))) (RoutedNetR O (NR ⊕ RoutedNetR (BroadcastOutput M)
      (DSFullNetR n M)))), ucWithinCalls κ qZ test → ucPullBridgeFuel qZ 2 ≤ f₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (composeDyn ρ (dsProtocol n sender (n - 1) M))
      (dummyAdversary n _ _) f₁) (ucTypedPushGame (composeDyn ρ (fbc n sender M).toProtocol)
      (dynHybridSim (SID := SID) (In := I) (Out := O) (NetQ := NQ) (NetR := NR)
        (dsSim n sender (n - 1) M)) f₂) ucWithinCalls (fun _ _ => 0) :=
  have hS : ∀ κ C, ((dynHybridSim (SID := SID) (In := I) (Out := O) (NetQ := NQ) (NetR := NR)
      (dsSim n sender (n - 1) M)) κ C).IsExtQueryBounded 2 := fun κ C q s => by
    match q with
    | .inl _ | .inr (.outer _) =>
      exact (OracleComp.isCostBounded_run_lift_map s).mpr
        ((ProbOracleComp.IsQueryBounded.query _).mono (by omega))
    | .inr (.sub sid sq) =>
      dsimp only [dynHybridSim, dynHybridSimMachine, liftDynSubNet, StateT.run] at s ⊢
      change ProbOracleComp.IsQueryBounded _ (0 + 2)
      cases s sid <;> refine OracleComp.IsCostBounded.bind ?_ (fun st => by
        refine OracleComp.IsCostBounded.interpret (fun q => ?_)
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((dsSim_isBounded n sender (n - 1) M κ C).isExtQueryBounded sq st))
        cases q with
        | inl k => exact OracleComp.IsCostBounded.query (Sum.inl k)
        | inr _ =>
          exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (ProbOracleComp.IsQueryBounded.query _))
      · exact ProbOracleComp.IsQueryBounded.sample _
      · exact .pure _ 0
  ucTypedPushGame_indistinguishableWithin (ds_composeDyn_indistinguishableWithin_dummy sender ρ hρ)
    (fun κ qZ test hw => ⟨qZ, 1, hw.of_le fun q => by cases q <;> simp,
      Machine.isExtQueryBounded_id _, h₁ κ qZ test hw⟩)
    (fun κ qZ test hw => ⟨qZ, 2, hw.of_le fun q => by cases q <;> simp,
      hS κ test.corrupted, h₂ κ qZ test hw⟩)

/-- Lift of `realizesWithin_dolevStrong` into embedded `ucTypedPushSystem` runs (`= 0`). -/
theorem typedPush_of_realizesWithin_dolevStrong (sender : Fin n) {Q R : Type}
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (DSFullNetQ n M) (DSFullNetR n M) Q R) {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : ExecAdversary n (BroadcastInput M) (BroadcastOutput M) (BroadcastBackQ n M)
      (BroadcastBackR n M) Q R) (pS : Polynomial ℕ), S.PolyBounded pS ∧
      SimPolyBound (compSimPoly 2) pA pS ∧ ∀ (C : Finset (Fin n)) (Z : Environment n
        (BroadcastInput M) (BroadcastOutput M) Q R) {pZ : Polynomial ℕ}, Z.PolyBounded pZ →
        ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
          ucPullBridgeFuel (pZ.eval κ) (max (pA.eval κ) (pS.eval κ)) ≤ fuel →
          Game.advantage (TypedPush.exec (ucTypedPushSystem (dsProtocol n sender (n - 1) M)
            A C Z κ) z fuel).eval (TypedPush.exec (ucTypedPushSystem (fbc n sender M).toProtocol
            S C Z κ) z fuel).eval = 0 := by
  obtain ⟨S, pS, hS, hSg, hle⟩ :=
    typedPush_of_emulatesWithin (realizesWithin_dolevStrong sender) A hA
  exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z fuel hf => nonpos_iff_eq_zero.mp (hle C Z hZ κ z hf)⟩

end SingleWordLifts

/-! ### Word-state `fSyncSigWord`-hybrid and `Profile.execCut` lifts -/

section WordAndExecCutLifts

/-- Exact `0`-error dummy-adversary simulation of `dsWordProtocol` inside `ucTypedPushSystem` once
`ucPullBridgeFuel bZ 2 ≤ fuel`. Apply `Computational.Close.of_eval_eq` to obtain
`Computational.Close` (and `card_le_pred_or_eq_univ` for dishonest majority `t = n - 1`). -/
theorem eval_exec_ucTypedPushSystem_dsWordProtocol_eq_ideal {n : ℕ} (sender : Fin n) (t : ℕ)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (κ : ℕ) (z : List Bool) {bZ fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel : ucPullBridgeFuel bZ 2 ≤ fuel) :
    (TypedPush.exec (ucTypedPushSystem (dsWordProtocol n sender t) (dummyAdversary n _ _) C Z κ)
      z fuel).eval = (TypedPush.exec (ucTypedPushSystem (fbc n sender (List Bool)).toProtocol
      (dsWordSim n sender t) C Z κ) z fuel).eval := by
  rw [eval_exec_ucTypedPushSystem _ (dummyAdversary n _ _) C Z κ z hZ
        (Machine.isExtQueryBounded_id _)
        ((ucPullBridgeFuel_mono_right bZ (by omega : 1 ≤ 2)).trans hfuel),
    eval_exec_ucTypedPushSystem _ (dsWordSim n sender t) C Z κ z hZ
      (dsWordSim_isBounded n sender t κ C).isExtQueryBounded hfuel]
  exact eval_exec_dsWordProtocol_eq_ideal sender t C hC Z κ z

/-- Exact `0`-error general-adversary simulation of `dsWordProtocol` inside `ucTypedPushSystem`.
Apply `Computational.Close.of_eval_eq` to obtain `Computational.Close` without `Profile.execCut`
hypotheses (and `card_le_pred_or_eq_univ` for dishonest majority `t = n - 1`). -/
theorem eval_exec_ucTypedPushSystem_dsWordProtocol_eq_ideal_adv {n : ℕ} {Q R : Type}
    (sender : Fin n) (t : ℕ) (A : ExecAdversary n (BroadcastInput (List Bool))
      (BroadcastOutput (List Bool)) (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ (tA * 2) ≤ fuel) :
    (TypedPush.exec (ucTypedPushSystem (dsWordProtocol n sender t) A C Z κ) z fuel).eval =
    (TypedPush.exec (ucTypedPushSystem (fbc n sender (List Bool)).toProtocol
      (compSim (dsWordSim n sender t) A) C Z κ) z fuel).eval := by
  rw [eval_exec_ucTypedPushSystem _ _ C Z κ z hZ hA
      ((ucPullBridgeFuel_mono_right bZ (by omega : tA ≤ tA * 2)).trans hfuel),
    eval_exec_ucTypedPushSystem _ (compSim (dsWordSim n sender t) A) C Z κ z hZ
      (Machine.IsExtQueryBounded.comp hA (dsWordSim_isBounded n sender t κ C).isExtQueryBounded)
      hfuel]
  exact eval_exec_dsWordProtocol_eq_ideal_adv sender t A C hC Z κ z

/-- Honest completeness of `dsWordProtocol` inside `ucTypedPushSystem` on `honestBroadcastEnv`,
discharging the environment's external-query bound via `honestBroadcastEnv_isQueryBounded`. -/
theorem eval_exec_ucTypedPushSystem_dsWordProtocol_honest_complete {n : ℕ} (sender : Fin n)
    (t : ℕ) (m : List Bool) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hfuel : ucPullBridgeFuel ((t + 3) * n + t + 2) 1 ≤ fuel) :
    (TypedPush.exec (ucTypedPushSystem (dsWordProtocol n sender t) (dummyAdversary n _ _) ∅
      (honestBroadcastEnv n sender t (List Bool) m) κ) z fuel).eval = PMF.pure true := by
  rw [eval_exec_ucTypedPushSystem _ (dummyAdversary n _ _) ∅ _ κ z
    (honestBroadcastEnv_isQueryBounded n sender t (List Bool) m κ z)
    (Machine.isExtQueryBounded_id _) hfuel]
  exact eval_exec_dsWordProtocol_honest_complete sender t m κ z

private theorem isPPT_ideal_exec_dsWord_execCut_dummy (n : ℕ) [NeZero n] (sender : Fin n)
    (C : Finset (Fin n)) (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput
      (List Bool)) (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (hZ : (dsWordExecCutSource n (dsRoutedNetPort n)).Tests (broadcastPartyPort n .bits)
      (dsRoutedNetPort n) (dummyAdversary n _ _) C Z) :
    IsPPT encBool (fun κ z => exec (fbc n sender (List Bool)).toProtocol
      (dsWordSim n sender (n - 1)) C Z κ z) :=
  (dsWord_execCut_dummy_witness n sender).isPPT_ideal_exec rfl
    (fun ht => ((Computational.Profile.tests_execCut_iff (broadcastPartyPort n .bits)
      (broadcastBackPort n .bits) (dsRoutedNetPort n) (fbc n sender (List Bool)).toProtocol _
      C Z).mp ht).2)
    (WordPort.computable_partyIndex (broadcastInputPort .bits)) (fbc_isPPT sender .bits).toProtocol
    hZ

/-- Uniform closed strict-PPT output law for the dummy-adversary `execCut` ideal execution. -/
theorem isPPT_ideal_exec_dsWord_execCut_dummy_typedPush (n : ℕ) [NeZero n] (sender : Fin n)
    (C : Finset (Fin n)) (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput
      (List Bool)) (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (hZ : (dsWordExecCutSource n (dsRoutedNetPort n)).Tests (broadcastPartyPort n .bits)
      (dsRoutedNetPort n) (dummyAdversary n _ _) C Z) {bZ : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) {fuel : ℕ → List Bool → ℕ}
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) 2 ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (fbc n sender (List Bool)).toProtocol (dsWordSim n sender (n - 1)) C Z κ) z (fuel κ z)) :=
  (isPPT_ideal_exec_dsWord_execCut_dummy n sender C Z hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ _ C Z κ z (hZb κ z)
      (dsWordSim_isBounded n sender (n - 1) κ C).isExtQueryBounded (hfuel κ z)).symm

/-- Uniform closed strict-PPT output law for the dummy-adversary `execCut` real execution at tight
real-only fuel `ucPullBridgeFuel (bZ κ z) 1` (`= 4 * bZ κ z + 1`). -/
theorem isPPT_real_exec_dsWord_execCut_dummy_typedPush (n : ℕ) [NeZero n] (sender : Fin n)
    (C : Finset (Fin n)) (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput
      (List Bool)) (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (hZ : (dsWordExecCutSource n (dsRoutedNetPort n)).Tests (broadcastPartyPort n .bits)
      (dsRoutedNetPort n) (dummyAdversary n _ _) C Z) {bZ : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) {fuel : ℕ → List Bool → ℕ}
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (dsWordProtocol n sender (n - 1))
      (dummyAdversary n _ _) C Z κ) z (fuel κ z)) :=
  (isPPT_ideal_exec_dsWord_execCut_dummy n sender C Z hZ).congr fun κ z => by
    rw [eval_exec_ucTypedPushSystem _ (dummyAdversary n _ _) C Z κ z (hZb κ z)
      (Machine.isExtQueryBounded_id _) (hfuel κ z)]
    exact (eval_exec_dsWordProtocol_eq_ideal sender (n - 1) C
      (card_le_pred_or_eq_univ C) Z κ z).symm

/-- Uniform closed strict-PPT output law for the threshold-`t` ideal execution. -/
theorem isPPT_ideal_exec_dsWord_execCut_typedPush_of_card_le (n : ℕ) [NeZero n] (sender : Fin n)
    (t : ℕ) {Q R : Type} (ctrl : WordPort Q R) {A : ExecAdversary n (BroadcastInput (List Bool))
      (BroadcastOutput (List Bool)) (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutThresholdSource n t ctrl).Eligible ctrl A) (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R}
    (hZ : (dsWordExecCutThresholdSource n t ctrl).Tests (broadcastPartyPort n .bits) ctrl A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (fbc n sender
      (List Bool)).toProtocol (compSim (dsWordSim n sender t) A) C Z κ) z (fuel κ z)) :=
  (isPPT_ideal_exec_dsWord_execCut_of_card_le n sender t ctrl hA C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ (compSim (dsWordSim n sender t) A) C Z κ z (hZb κ z)
      (Machine.IsExtQueryBounded.comp (hAb κ)
        (dsWordSim_isBounded n sender t κ C).isExtQueryBounded) (hfuel κ z)).symm

/-- Uniform closed strict-PPT output law for the threshold-`t` real execution. -/
theorem isPPT_real_exec_dsWord_execCut_typedPush_of_card_le (n : ℕ) [NeZero n] (sender : Fin n)
    (t : ℕ) {Q R : Type} (ctrl : WordPort Q R) {A : ExecAdversary n (BroadcastInput (List Bool))
      (BroadcastOutput (List Bool)) (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutThresholdSource n t ctrl).Eligible ctrl A) (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R}
    (hZ : (dsWordExecCutThresholdSource n t ctrl).Tests (broadcastPartyPort n .bits) ctrl A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (dsWordProtocol n sender t)
      A C Z κ) z (fuel κ z)) :=
  (isPPT_real_exec_dsWord_execCut_of_card_le n sender t ctrl hA C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ _ C Z κ z (hZb κ z) (hAb κ) (hfuel κ z)).symm

/-- Uniform closed strict-PPT output law for the dishonest-majority ideal execution. -/
theorem isPPT_ideal_exec_dsWord_execCut_typedPush (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (ctrl : WordPort Q R) {A : ExecAdversary n (BroadcastInput (List Bool))
      (BroadcastOutput (List Bool)) (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutSource n ctrl).Eligible ctrl A) (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R}
    (hZ : (dsWordExecCutSource n ctrl).Tests (broadcastPartyPort n .bits) ctrl A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (fbc n sender
      (List Bool)).toProtocol (compSim (dsWordSim n sender (n - 1)) A) C Z κ) z (fuel κ z)) :=
  isPPT_ideal_exec_dsWord_execCut_typedPush_of_card_le n sender (n - 1) ctrl hA C
    ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩ hZb hAb hfuel

/-- Uniform closed strict-PPT output law for the dishonest-majority real execution. -/
theorem isPPT_real_exec_dsWord_execCut_typedPush (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (ctrl : WordPort Q R) {A : ExecAdversary n (BroadcastInput (List Bool))
      (BroadcastOutput (List Bool)) (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutSource n ctrl).Eligible ctrl A) (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R}
    (hZ : (dsWordExecCutSource n ctrl).Tests (broadcastPartyPort n .bits) ctrl A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (dsWordProtocol n sender (n - 1))
      A C Z κ) z (fuel κ z)) :=
  isPPT_real_exec_dsWord_execCut_typedPush_of_card_le n sender (n - 1) ctrl hA C
    ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩ hZb hAb hfuel

end WordAndExecCutLifts

/-! ### Exact fuel-timeout sharpness separations -/

section Sharpness

/-- One-query adversary-port probe sending `DSNetQ.stepParty i` and returning `true`. -/
@[expose] def dsStepProbeEnv {n : ℕ} {M : Type} (i : Fin n) :
    Environment n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
      (RoutedNetR (BroadcastOutput M) (DSFullNetR n M)) := fun _ _ => do
  let _ ← queryAdv (.inr (.inl (.stepParty i)))
  pure true

/-- One-query party-port probe polling party `i` and returning `true`. -/
@[expose] def dsPollProbeEnv {n : ℕ} {M : Type} (i : Fin n) :
    Environment n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
      (RoutedNetR (BroadcastOutput M) (DSFullNetR n M)) := fun _ _ => do
  let _ ← queryParty i .poll
  pure true

private abbrev DSEnvQ (n : ℕ) (M : Type) := RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M)
private abbrev DSEnvR (n : ℕ) (M : Type) := RoutedNetR (BroadcastOutput M) (DSFullNetR n M)
private abbrev DSSched (n : ℕ) (M : Type) :=
  SchedulerState (ucEnvSig n (BroadcastInput M) (BroadcastOutput M) (DSEnvQ n M) (DSEnvR n M))
    (ucNodeSig n (BroadcastInput M) (BroadcastOutput M) (DSFullNetQ n M) (DSFullNetR n M)
      (DSEnvQ n M) (DSEnvR n M))
private abbrev DSAdvSt (n : ℕ) (M : Type) :=
  UCAdvState n (BroadcastInput M) (BroadcastOutput M) (DSFullNetQ n M) (DSFullNetR n M)
    (DSEnvR n M) PUnit
private abbrev DSEnvSt (n : ℕ) (M : Type) :=
  Option (UCEnvCont n (BroadcastInput M) (BroadcastOutput M) (DSEnvQ n M) (DSEnvR n M))
private abbrev DSEnvTy (n : ℕ) (M : Type) :=
  Environment n (BroadcastInput M) (BroadcastOutput M) (DSEnvQ n M) (DSEnvR n M)

private theorem eval_runFrom_env_pure {Node : Type} [DecidableEq Node] {envSig : PortSig}
    {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig) (f : ℕ)
    (ts : SchedulerState envSig nodeSig) (d : EnvDelivery envSig) (st st' : SystemState S)
    (out : EnvOutcome envSig) (sE' : S.env.State) (hp : ts.output = none) (ht : ts.token = .env d)
    (he : (S.env.handle d st.env).eval = PMF.pure (out, sE'))
    (hst' : ({ st with env := sE' } : SystemState S) = st') :
    PMF.map (fun x => x.1.output) (TypedPush.runFrom S (f + 1) ts st).eval =
      PMF.map (fun x => x.1.output) (TypedPush.runFrom S f (ts.stepEnv S.wiring out) st').eval := by
  rw [runFrom_succ_env S f hp ht, ProbComp.eval_bind, he, PMF.pure_bind, hst']

private theorem eval_runFrom_node_pure {Node : Type} [DecidableEq Node] {envSig : PortSig}
    {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig) (f : ℕ)
    (ts : SchedulerState envSig nodeSig) (r : Node) (inp : PortInput (nodeSig r))
    (st st' : SystemState S) (out : PushOutcome (nodeSig r)) (sN' : (S.comp r).State)
    (hp : ts.output = none) (ht : ts.token = .node r inp) (hh : r ∉ ts.halted)
    (hn : ((S.comp r).handle inp (st.node r)).eval = PMF.pure (out, sN'))
    (hst' : st.updateNode r sN' = st') :
    PMF.map (fun x => x.1.output) (TypedPush.runFrom S (f + 1) ts st).eval =
      PMF.map (fun x => x.1.output)
        (TypedPush.runFrom S f (ts.stepNode S.wiring r out) st').eval := by
  rw [runFrom_succ_node S f hp ht hh, ProbComp.eval_bind, hn, PMF.pure_bind, hst']

private abbrev dsPushState {n : ℕ} {M : Type} [DecidableEq M] (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n)) (Z : DSEnvTy n M) (sE : DSEnvSt n M) (sA : DSAdvSt n M)
    (sP : DSHybridState n M × SyncSigState n M) :
    SystemState (ucTypedPushSystem (dsProtocol n sender t M) (dummyAdversary n _ _) C Z κ) :=
  ⟨sE, fun | PushRole.adv => sA | PushRole.proto => sP⟩

private theorem dsPushState_updateAdv {n : ℕ} {M : Type} [DecidableEq M] (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n)) (Z : DSEnvTy n M) (sE : DSEnvSt n M) (sA sA' : DSAdvSt n M)
    (sP : DSHybridState n M × SyncSigState n M) :
    (dsPushState (M := M) sender t κ C Z sE sA sP).updateNode .adv sA' =
      dsPushState sender t κ C Z sE sA' sP :=
  congrArg (SystemState.mk (S := ucTypedPushSystem (dsProtocol n sender t M)
    (dummyAdversary n _ _) C Z κ) sE) (funext fun | .adv => rfl | .proto => rfl)

private theorem dsPushState_updateProto {n : ℕ} {M : Type} [DecidableEq M] (sender : Fin n)
    (t κ : ℕ) (C : Finset (Fin n)) (Z : DSEnvTy n M) (sE : DSEnvSt n M) (sA : DSAdvSt n M)
    (sP sP' : DSHybridState n M × SyncSigState n M) :
    (dsPushState (M := M) sender t κ C Z sE sA sP).updateNode .proto sP' =
      dsPushState sender t κ C Z sE sA sP' :=
  congrArg (SystemState.mk (S := ucTypedPushSystem (dsProtocol n sender t M)
    (dummyAdversary n _ _) C Z κ) sE) (funext fun | .adv => rfl | .proto => rfl)

private theorem eval_init_dsDummy {n : ℕ} {M : Type} [DecidableEq M] (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n)) (Z : DSEnvTy n M) :
    (initSystem (ucTypedPushSystem (dsProtocol n sender t M) (dummyAdversary n _ _) C Z κ)).eval =
      PMF.pure (dsPushState sender t κ C Z none (.idle PUnit.unit) ({}, { corrupt := C })) := by
  have hinitP : (dsProtocol n sender t M κ C).init.eval = PMF.pure ({}, { corrupt := C }) := by
    simp only [dsProtocol, compose, Machine.comp, hybridWrap, dsHybrid, fsyncSig,
      IdealFunctionality.toProtocol, pure_bind]
    rfl
  rw [eval_init_ucTypedPushSystem]
  simp only [dummyAdversary, Machine.id, ProbComp.eval_pure, PMF.pure_bind, hinitP]
  refine (PMF.pure_map _ _).trans (congrArg PMF.pure (congrArg (SystemState.mk
    (S := ucTypedPushSystem (dsProtocol n sender t M) (dummyAdversary n _ _) C Z κ) none)
    (funext fun j => ?_)))
  cases j <;> rfl

private theorem eval_ucEnv_retTrue {n : ℕ} {I O Q R : Type} :
    (ucEnvAction (n := n) (In := I) (Out := O) (AdvQ := Q) (AdvR := R) <$> advance (pure true)).eval
      = PMF.pure (.decide true, none) := by
  rw [advance_pure]
  simp [ucEnvAction]

private theorem eval_dummyAdv_relay {n : ℕ} {I O NQ NR : Type}
    (π : Protocol n I O NQ NR) (C : Finset (Fin n))
    (Z : Environment n I O (RoutedNetQ n I NQ) (RoutedNetR O NR)) (κ : ℕ)
    (q : RoutedNetQ n I NQ) (r : RoutedNetR O NR) :
    let S := ucTypedPushSystem π (dummyAdversary n _ _) C Z κ
    ((S.comp .adv).handle ⟨.advQuery, q⟩ (.idle PUnit.unit)).eval =
        PMF.pure (.emit .netQuery q, .waiting fun rr => pure (rr, PUnit.unit)) ∧
      ((S.comp .adv).handle ⟨.netReply, r⟩ (.waiting fun rr => pure (rr, PUnit.unit))).eval =
        PMF.pure (.emit .advReply r, .idle PUnit.unit) :=
  ⟨by
    change (ucAdvAction <$> advance (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q))
      fun rr => pure (rr, PUnit.unit))).eval = _
    rw [advance_query, map_pure, ProbComp.eval_pure]
    rfl,
   by
    change (ucAdvAction <$> advance (pure (r, PUnit.unit))).eval = _
    rw [advance_pure, map_pure, ProbComp.eval_pure]
    rfl⟩

private theorem eval_run_dsStepProbe {n : ℕ} {M : Type} [DecidableEq M]
    (sender i : Fin n) (t κ : ℕ) (C : Finset (Fin n)) (z : List Bool) (f : ℕ) (hf : f = 4 ∨ f = 5) :
    (TypedPush.run (ucTypedPushSystem (dsProtocol n sender t M) (dummyAdversary n _ _) C
      (dsStepProbeEnv i) κ) z f).eval =
      if f = 4 then PMF.pure none else PMF.pure (some true) := by
  let S := ucTypedPushSystem (dsProtocol n sender t M) (dummyAdversary n _ _) C
    (dsStepProbeEnv i) κ
  let qAdv : DSEnvQ n M := Sum.inr (Sum.inl (DSNetQ.stepParty i))
  let rAck : DSEnvR n M := Sum.inr (Sum.inl DSNetR.ack)
  let sA0 : DSAdvSt n M := .idle PUnit.unit
  let sA1 : DSAdvSt n M := .waiting fun rr => pure (rr, PUnit.unit)
  let sE1 : DSEnvSt n M := some ⟨Sum.inr qAdv, fun _ => pure true⟩
  obtain ⟨stP', hproto⟩ : ∃ stP', ((S.comp .proto).handle ⟨.netQuery, qAdv⟩
      ({}, { corrupt := C })).eval = PMF.pure (.emit .netReply rAck, stP') := ⟨_, by
    dsimp only [S, ucTypedPushSystem, execSystem, ucProtoComp]
    rw [ProbComp.eval_bind, show (Machine.closeProgram (((corruptRouter C
      (dsProtocol n sender t M κ C)).handle (.inr qAdv)).run ({}, { corrupt := C }))).eval =
      PMF.pure (rAck, _) from closeEval_real_stepParty sender t κ C i {} _]
    exact PMF.pure_bind _ _⟩
  have he1 : (S.env.handle (.start z) none).eval = PMF.pure (.emit .advQuery qAdv, sE1) := by
    change (ucEnvAction <$> advance (PFunctor.FreeM.bind (OracleComp.query (Sum.inr
      (Sum.inr qAdv))) fun _ => pure true)).eval = _
    rw [advance_query]
    simp [ucEnvAction, sE1]
  obtain ⟨ha1, ha2⟩ := eval_dummyAdv_relay (dsProtocol n sender t M) C
    (dsStepProbeEnv i) κ qAdv rAck
  have he2 : (S.env.handle (.deliver ⟨.advReply, rAck⟩) sE1).eval =
      PMF.pure (.decide true, none) := eval_ucEnv_retTrue
  let mkS := dsPushState (M := M) sender t κ C (dsStepProbeEnv i)
  have h1 := dsPushState_updateAdv sender t κ C (dsStepProbeEnv i) sE1 sA0 sA1
    ({}, { corrupt := C })
  have h2 := dsPushState_updateProto sender t κ C (dsStepProbeEnv i) sE1 sA1
    ({}, { corrupt := C }) stP'
  have h3 := dsPushState_updateAdv sender t κ C (dsStepProbeEnv i) sE1 sA1 sA0 stP'
  let ts0 : DSSched n M := SchedulerState.initial z
  let ts1 := ts0.stepEnv S.wiring (.emit .advQuery qAdv)
  let ts2 := ts1.stepNode S.wiring .adv (.emit .netQuery qAdv)
  let ts3 := ts2.stepNode S.wiring .proto (.emit .netReply rAck)
  let ts4 := ts3.stepNode S.wiring .adv (.emit .advReply rAck)
  have hpre : ∀ k, PMF.map (fun x => x.1.output) (TypedPush.runFrom S (k + 4) ts0
      (mkS none sA0 ({}, { corrupt := C }))).eval =
      PMF.map (fun x => x.1.output) (TypedPush.runFrom S k ts4 (mkS sE1 sA0 stP')).eval := fun k =>
    (eval_runFrom_env_pure S (k + 3) ts0 (.start z) (mkS none sA0 ({}, { corrupt := C }))
        (mkS sE1 sA0 ({}, { corrupt := C })) (.emit .advQuery qAdv) sE1 rfl rfl he1 rfl).trans
      ((eval_runFrom_node_pure S (k + 2) ts1 .adv ⟨.advQuery, qAdv⟩
          (mkS sE1 sA0 ({}, { corrupt := C })) (mkS sE1 sA1 ({}, { corrupt := C }))
          (.emit .netQuery qAdv) sA1 rfl rfl (by simp [ts1, ts0, SchedulerState.initial]) ha1
          h1).trans ((eval_runFrom_node_pure S (k + 1) ts2 .proto ⟨.netQuery, qAdv⟩
            (mkS sE1 sA1 ({}, { corrupt := C })) (mkS sE1 sA1 stP') (.emit .netReply rAck) stP'
            rfl rfl (by simp [ts2, ts1, ts0, SchedulerState.initial]) hproto h2).trans
          (eval_runFrom_node_pure S k ts3 .adv ⟨.netReply, rAck⟩ (mkS sE1 sA1 stP')
            (mkS sE1 sA0 stP') (.emit .advReply rAck) sA0 rfl rfl
            (by simp [ts3, ts2, ts1, ts0, SchedulerState.initial]) ha2 h3)))
  rw [eval_run, eval_init_dsDummy, PMF.pure_bind]
  rcases hf with rfl | rfl
  · rw [hpre 0, runFrom_zero]
    simp [ts4, ts3, ts2, ts1, ts0, SchedulerState.initial]
  · rw [hpre 1, eval_runFrom_env_pure S 0 ts4 (.deliver ⟨.advReply, rAck⟩) (mkS sE1 sA0 stP')
      (mkS none sA0 stP') (.decide true) none rfl rfl he2 rfl, runFrom_zero]
    simp [ts4, ts3, ts2, ts1, ts0]

private theorem eval_run_dsPollProbe {n : ℕ} {M : Type} [DecidableEq M]
    (sender i : Fin n) (t κ : ℕ) (C : Finset (Fin n)) (z : List Bool) (f : ℕ) (hf : f = 2 ∨ f = 3) :
    (TypedPush.run (ucTypedPushSystem (dsProtocol n sender t M) (dummyAdversary n _ _) C
      (dsPollProbeEnv i) κ) z f).eval =
      if f = 2 then PMF.pure none else PMF.pure (some true) := by
  let S := ucTypedPushSystem (dsProtocol n sender t M) (dummyAdversary n _ _) C
    (dsPollProbeEnv i) κ
  let sE1 : DSEnvSt n M := some ⟨Sum.inl (i, BroadcastInput.poll), fun _ => pure true⟩
  have hproto : ((S.comp .proto).handle ⟨.partyQuery, (i, BroadcastInput.poll)⟩
      ({}, { corrupt := C })).eval = PMF.pure (.emit .partyReply none, ({}, { corrupt := C })) := by
    dsimp only [S, ucTypedPushSystem, execSystem, ucProtoComp]
    have hcl := closeEval_real_party sender t κ C i .poll ({} : DSHybridState n M) { corrupt := C }
    have hcl' : (Machine.closeProgram (((corruptRouter C (dsProtocol n sender t M κ C)).handle
        (.inl (i, .poll))).run ({}, { corrupt := C }))).eval =
        PMF.pure (none, ({}, { corrupt := C })) := by
      rw [show (Machine.closeProgram (((corruptRouter C (dsProtocol n sender t M κ C)).handle
          (.inl (i, .poll))).run ({}, { corrupt := C }))).eval = _ from hcl]
      simp only [DSHybridState.decided, eq_false (Nat.succ_ne_zero (t + 1)).symm, ↓reduceIte,
        Option.map_none, ite_self]
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext
        (congrArg (DSHybridState.mk _ _) (funext fun _ => Finset.ext fun _ => by simp)) rfl))
    rw [ProbComp.eval_bind, hcl']
    exact PMF.pure_bind _ _
  have he1 : (S.env.handle (.start z) none).eval =
      PMF.pure (.emit .partyQuery (i, BroadcastInput.poll), sE1) := by
    change (ucEnvAction <$> advance (PFunctor.FreeM.bind (OracleComp.query (Sum.inr
      (Sum.inl (i, BroadcastInput.poll)))) fun _ => pure true)).eval = _
    rw [advance_query]
    simp [ucEnvAction, sE1]
  have he2 : (S.env.handle (.deliver ⟨.partyReply, none⟩) sE1).eval =
      PMF.pure (.decide true, none) := eval_ucEnv_retTrue
  let mkS (e : DSEnvSt n M) := dsPushState sender t κ C (dsPollProbeEnv i) e (.idle PUnit.unit)
    ({}, { corrupt := C })
  have hp1 := dsPushState_updateProto sender t κ C (dsPollProbeEnv i) sE1 (.idle PUnit.unit)
    ({}, { corrupt := C }) ({}, { corrupt := C })
  let ts0 : DSSched n M := SchedulerState.initial z
  let ts1 := ts0.stepEnv S.wiring (.emit .partyQuery (i, BroadcastInput.poll))
  let ts2 := ts1.stepNode S.wiring .proto (.emit .partyReply none)
  have hpre : ∀ k, PMF.map (fun x => x.1.output) (TypedPush.runFrom S (k + 2) ts0 (mkS none)).eval =
      PMF.map (fun x => x.1.output) (TypedPush.runFrom S k ts2 (mkS sE1)).eval := fun k => by
    rw [eval_runFrom_env_pure S (k + 1) ts0 (.start z) _ (mkS sE1) _ sE1 rfl rfl he1 rfl,
      eval_runFrom_node_pure S k ts1 .proto ⟨.partyQuery, (i, BroadcastInput.poll)⟩ _ (mkS sE1)
        _ _ rfl rfl (by simp [ts1, ts0, SchedulerState.initial]) hproto hp1]
  rw [eval_run, eval_init_dsDummy, PMF.pure_bind]
  rcases hf with rfl | rfl
  · rw [hpre 0, runFrom_zero]
    simp [ts2, ts1, ts0, SchedulerState.initial]
  · rw [hpre 1, eval_runFrom_env_pure S 0 ts2 (.deliver ⟨.partyReply, none⟩) _ (mkS none) _ none
      rfl rfl he2 rfl, runFrom_zero]
    simp [ts2, ts1, ts0]

/-- **Exact sharpness of `ucPullBridgeFuel 1 1 = 5`:** for every `n, sender, t, M, C, κ, z`,
`dsStepProbeEnv` times out with prob `1` at fuel `4`, completes at fuel `5`, advantage `1`. -/
theorem typedPush_dsProtocol_stepProbe_sharp {n : ℕ} {M : Type} [DecidableEq M]
    (sender i : Fin n) (t κ : ℕ) (C : Finset (Fin n)) (z : List Bool) :
    typedPushTimeoutGame (ucTypedPushSystem (dsProtocol n sender t M) (dummyAdversary n _ _) C
        (dsStepProbeEnv i) κ) z 4 true = 1 ∧ typedPushTimeoutGame (ucTypedPushSystem
        (dsProtocol n sender t M) (dummyAdversary n _ _) C (dsStepProbeEnv i) κ) z 5 true = 0 ∧
      Game.advantage (typedPushGame (ucTypedPushSystem (dsProtocol n sender t M)
          (dummyAdversary n _ _) C (dsStepProbeEnv i) κ) z 4)
        (typedPushGame (ucTypedPushSystem (dsProtocol n sender t M)
          (dummyAdversary n _ _) C (dsStepProbeEnv i) κ) z 5) = 1 := by
  have h4 := eval_run_dsStepProbe (M := M) sender i t κ C z 4 (Or.inl rfl)
  have h5 := eval_run_dsStepProbe (M := M) sender i t κ C z 5 (Or.inr rfl)
  simp only [↓reduceIte] at h4
  simp only [show (5 = 4) = False by decide, ↓reduceIte] at h5
  exact ⟨by simp [eval_typedPushTimeoutGame_true, h4], by simp [eval_typedPushTimeoutGame_true, h5],
    by simp [typedPushGame, eval_exec, h4, h5, Game.advantage, Game.succProbability]⟩

/-- **Exact `2`-vs-`3` party-port sharpness:** `dsPollProbeEnv` times out with prob `1` at fuel
`2`, completes at fuel `3`, and achieves advantage `1`. -/
theorem typedPush_dsProtocol_pollProbe_sharp {n : ℕ} {M : Type} [DecidableEq M]
    (sender i : Fin n) (t κ : ℕ) (C : Finset (Fin n)) (z : List Bool) :
    typedPushTimeoutGame (ucTypedPushSystem (dsProtocol n sender t M) (dummyAdversary n _ _) C
        (dsPollProbeEnv i) κ) z 2 true = 1 ∧ typedPushTimeoutGame (ucTypedPushSystem
        (dsProtocol n sender t M) (dummyAdversary n _ _) C (dsPollProbeEnv i) κ) z 3 true = 0 ∧
      Game.advantage (typedPushGame (ucTypedPushSystem (dsProtocol n sender t M)
          (dummyAdversary n _ _) C (dsPollProbeEnv i) κ) z 2)
        (typedPushGame (ucTypedPushSystem (dsProtocol n sender t M)
          (dummyAdversary n _ _) C (dsPollProbeEnv i) κ) z 3) = 1 := by
  have h2 := eval_run_dsPollProbe (M := M) sender i t κ C z 2 (Or.inl rfl)
  have h3 := eval_run_dsPollProbe (M := M) sender i t κ C z 3 (Or.inr rfl)
  simp only [↓reduceIte] at h2
  simp only [show (3 = 2) = False by decide, ↓reduceIte] at h3
  exact ⟨by simp [eval_typedPushTimeoutGame_true, h2], by simp [eval_typedPushTimeoutGame_true, h3],
    by simp [typedPushGame, eval_exec, h2, h3, Game.advantage, Game.succProbability]⟩

end Sharpness

/-! ### Closed non-vacuous sanity checks -/

private example : Game.advantage (typedPushGame (ucTypedPushSystem (dsProtocol 2 0 1 Bool)
      (dummyAdversary 2 _ _) {1} (dsStepProbeEnv 0) 0) [] 4) (typedPushGame (ucTypedPushSystem
      (dsProtocol 2 0 1 Bool) (dummyAdversary 2 _ _) {1} (dsStepProbeEnv 0) 0) [] 5) = 1 :=
  match typedPush_dsProtocol_stepProbe_sharp 0 0 1 0 {1} [] with | ⟨_, _, h⟩ => h

private example : (TypedPush.exec (ucTypedPushSystem (dsProtocol 3 0 1 Bool) (dummyAdversary 3 _ _)
      {1} (dsStepProbeEnv 0) 0) [] (ucPullBridgeFuel 1 2)).eval = (TypedPush.exec
      (ucTypedPushSystem (fbc 3 0 Bool).toProtocol (dsSim 3 0 1 Bool) {1} (dsStepProbeEnv 0) 0)
      [] (ucPullBridgeFuel 1 2)).eval :=
  eval_exec_ucTypedPushSystem_dsProtocol_eq_ideal 0 1 {1} (Or.inl (by decide)) (dsStepProbeEnv 0)
    0 [] ((OracleComp.IsCostBounded.liftBind _ _ 0 fun _ => .pure true 0).mono (by simp)) le_rfl

private example :
    Computational.Close (fun κ z => TypedPush.exec (ucTypedPushSystem (dsWordProtocol 2 0 1)
        (dummyAdversary 2 _ _) ∅ (dsPollProbeEnv 0) κ) z (ucPullBridgeFuel 1 2))
      (fun κ z => TypedPush.exec (ucTypedPushSystem (fbc 2 0 (List Bool)).toProtocol
        (dsWordSim 2 0 1) ∅ (dsPollProbeEnv 0) κ) z (ucPullBridgeFuel 1 2)) :=
  Computational.Close.of_eval_eq fun κ z =>
    eval_exec_ucTypedPushSystem_dsWordProtocol_eq_ideal 0 1 ∅ (Or.inl (by decide))
      (dsPollProbeEnv 0) κ z
      ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure true 0) le_rfl

private example :
    (TypedPush.exec (ucTypedPushSystem (dsProtocol 2 0 1 Bool) (dummyAdversary 2 _ _) ∅
        (honestBroadcastEnv 2 0 1 Bool true) 0) [] (ucPullBridgeFuel 11 1)).eval = PMF.pure true ∧
      (TypedPush.exec (ucTypedPushSystem (dsWordProtocol 2 0 1) (dummyAdversary 2 _ _) ∅
        (honestBroadcastEnv 2 0 1 (List Bool) [true]) 0) [] (ucPullBridgeFuel 11 1)).eval =
        PMF.pure true ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
        (fbc 2 0 (List Bool)).toProtocol (dsWordSim 2 0 1) {1} (dsPollProbeEnv 0) κ) z
        (ucPullBridgeFuel 1 2)) := by
  let iface := WordInterface.exec (broadcastPartyPort 2 .bits) (dsRoutedNetPort 2)
  let q : (Fin 2 × BroadcastInput (List Bool)) ⊕ DSEnvQ 2 (List Bool) :=
    Sum.inl (0, BroadcastInput.poll)
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hppt : (dsPollProbeEnv (n := 2) (M := List Bool) 0).IsPPT
      (broadcastPartyPort 2 .bits) (dsRoutedNetPort 2) :=
    iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => q) (.const _) (.const _) hlim
      (iface.isOraclePPTOn_lowerWith_pure (.const true))
  have hcost : ∀ κ z, OracleComp.IsCostBounded iface.requestCost
      (dsPollProbeEnv 0 κ z) (iface.requestCost (Sum.inr q)) := fun _ _ =>
    (OracleComp.IsCostBounded.query (cost := iface.requestCost) (Sum.inr q)).bind
      fun _ => .pure true 0
  exact ⟨eval_exec_ucTypedPushSystem_dsProtocol_honest_complete 0 1 true 0 [] le_rfl,
    eval_exec_ucTypedPushSystem_dsWordProtocol_honest_complete 0 1 [true] 0 [] le_rfl,
    isPPT_ideal_exec_dsWord_execCut_dummy_typedPush 2 0 {1} (dsPollProbeEnv 0)
      ⟨hppt, fun _ => iface.requestCost (Sum.inr q), .const _, hcost⟩ (bZ := fun _ _ => 1)
      (fun _ _ => (ProbOracleComp.IsQueryBounded.query q).bind fun _ => .pure true 0)
      (fun _ _ => le_rfl)⟩

end Cslib.Crypto.Protocols.UC.DolevStrong
