/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.JointStateTypedPush.Budgets
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# `UC.TypedPush` Pull-Bridge Lift for Joint-State `SyncSig`

Original library formulation (no cited theorem claimed) lifting
`CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/JointStateExecCut/Subroutine.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/JointStateExecCut.lean` into the
statically typed three-role pull-to-push bridge `ucTypedPushSystem` (reusing
`UC.TypedPush.Potential`, `SyncSig.MultiWordTypedPush`, and
`SyncSig.JointStateTypedPush.Budgets`).

## Model and scope

* **Wrapper-only static-corruption embedding (not ITM JUC/UC):** all theorems quantify over
  embedded pull-model wrappers (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`) inside `ucTypedPushSystem`
  for fixed `m, n, rounds`, static corruptions `C`, and the opaque round-`0` rogue-key-capable PKI
  `fMultiSyncNet`. No equivalence with [CanettiRabin2003] or [Canetti2020] interactive Turing
  machines is claimed.
* **Amortized linear simulator fuel:** `not_isExtQueryBounded_jucMultiSyncSigSim` rules out any
  uniform per-activation external-query bound on `jucMultiSyncSigSim` in the active regime.
  Transporting `multiSyncSigSimPot` yields linear amortized fuel
  `ucPullBridgeFuel bZ (tA * multiSyncSigSimQueryFactor n (m * cap κ) rounds C)` for the subroutine
  simulator and `ucPullBridgeFuel bZ (tA * max 1 (multiSyncSigSimQueryFactor n (m * cap κ) rounds
  C))` for composed `hybridSim` and `jointDemuxRelay` simulators, while real-side `IsPPT` needs
  only tight real-only fuel `ucPullBridgeFuel (bZ κ z) (tA κ)`.
* **Security hypotheses:** `execCut` closeness theorems assume `WordSignatureScheme.EUFCMA` and
  inherit `SteadyAdversaryAdmissible`, `HasPolyRequestCost`, and direct per-run environment query
  bounds `hZb`. The `*_typedPush_indistinguishableWithin_of_eufCma_reduction` theorems are
  conditional algebraic transfer steps taking caller-supplied reduction membership `hMap` outside
  `IsExactMultiSyncSigRegime`. Concrete EUF-CMA bounds (factor `1` in `m` and `cap`), exact-regime
  equalities, closed `IsPPT` output laws (with no `SteadyAdversaryAdmissible` or `S.EUFCMA`),
  inactive sampling budgets, and fuel-sharpness theorems are unconditional.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729 (background context only).
* [R. Canetti, *Universally Composable Security*][Canetti2020] (background context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC.TypedPush
open Turing.MultiTapeTM (ComputableInPolyTime encBits encBool encFinite encNat encUnary)
open DolevStrong (MultiSyncSigIn multiSyncSigBackPort multiSyncSigInPort fMultiSyncSigWord)
open scoped NNReal

/-! ### 1. Exact-regime equalities, concrete EUF-CMA bounds, and conditional transfer -/

section ConcreteSecurity

variable {m n : ℕ} [NeZero m] (S : WordSignatureScheme) (rounds : ℕ) (cap msgCap : ℕ → ℕ)

/-- Exact `0`-error pull-model equality for `jucMultiSyncSigProtocol` on
`IsExactMultiSyncSigRegime rounds (m * cap κ) C`. -/
theorem eval_exec_jucMultiSyncSig_of_exact {AdvQ AdvR : Type} (A : JucMultiSyncSigAdv m n AdvQ AdvR)
    {C : Finset (Fin n)} (Z : JucMultiSyncSigEnv m n AdvQ AdvR) {κ : ℕ}
    (hex : IsExactMultiSyncSigRegime rounds (m * cap κ) C) (z : List Bool) :
    (UC.exec (jucMultiSyncSigProtocol S m n rounds cap msgCap) A C Z κ z).eval =
      (UC.exec ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z κ z).eval := by
  rw [eval_exec_jucMultiSyncSigReal_eq, eval_exec_jucMultiSyncSigIdeal_eq]
  simpa only [exec_compSim, absorbAdversary_dummy] using
    eval_exec_multiSyncSigProtocol_of_exact S rounds (fun k => m * cap k) msgCap
      (dummyAdversary n _ _) (jucMultiSyncSigLiftEnv m (absorbAdversary C A Z)) hex z

/-- Exact `0`-error pull-model equality for composed `jucMultiSyncSigProtocol` on
`IsExactMultiSyncSigRegime rounds (m * cap κ) C`. -/
theorem eval_exec_jucMultiSyncSigCompose_of_exact {In Out NetQ NetR AdvQ AdvR : Type}
    (ρ : JucMultiSyncSigHybrid m n In Out NetQ NetR)
    (A : JucMultiSyncSigComposeAdv m n In Out NetQ NetR AdvQ AdvR)
    {C : Finset (Fin n)} (Z : Environment n In Out AdvQ AdvR) {κ : ℕ}
    (hex : IsExactMultiSyncSigRegime rounds (m * cap κ) C) (z : List Bool) :
    (UC.exec (compose ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap)) A C Z κ z).eval =
      (UC.exec (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        C Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compose_dummy, ← exec_compose_toJoint_multiSession_relay,
    exec_compSim, eval_exec_compose_hybridSim]
  simpa only [exec_compSim, absorbAdversary_dummy] using
    eval_exec_jucMultiSyncSig_of_exact S rounds cap msgCap (dummyAdversary n _ _)
      (Computational.innerTester ρ.toJoint C A Z) hex z

/-- Exact `0`-error `ucTypedPushGame` indistinguishability for `(jucMultiSyncSigProtocol,
dummyAdversary)` vs `(fMultiSyncSigWord.multiSession, jucMultiSyncSigSim)` on
`IsExactMultiSyncSigRegime`. -/
theorem jucMultiSyncSig_exact_dummy_typedPush_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → UCTest n (SubSessionInput (Fin m) (MultiSyncSigIn n))
      (SyncSigOut n (List Bool)) (JucMultiSyncSigRealQ m n) (SyncSigRealR n) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hC : ∀ κ r t, Within κ r t → IsExactMultiSyncSigRegime rounds (m * cap κ) t.corrupted)
    (hZb : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfR : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ t.aux)
    (hfI : ∀ κ r t, Within κ r t →
      ucPullBridgeFuel (bZ κ r) (multiSyncSigSimQueryFactor n (m * cap κ) rounds t.corrupted) ≤
        fuelI κ t.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (jucMultiSyncSigProtocol S m n rounds cap msgCap)
        (dummyAdversary n _ _) fuelR)
      (ucTypedPushGame ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (jucMultiSyncSigSim S m n rounds cap) fuelI) Within (fun _ _ => 0) := fun κ r t hW => by
  rw [ucTypedPushGame_eq_ucGame _ (dummyAdversary n _ _) fuelR (hZb κ r t hW)
      (Machine.isExtQueryBounded_id _) (hfR κ r t hW),
    show ucTypedPushGame _ _ fuelI t κ = _ from
      eval_exec_ucTypedPushSystem_jucMultiSyncSigSim S rounds cap msgCap t.corrupted t.env κ t.aux
        (hZb κ r t hW) (hfI κ r t hW)]
  have heq := eval_exec_jucMultiSyncSig_of_exact S rounds cap msgCap (dummyAdversary n _ _) t.env
    (hC κ r t hW) t.aux
  rw [exec_compSim, absorbAdversary_dummy] at heq
  simp only [ucGame, heq, Game.advantage_self, le_rfl]

/-- Exact `0`-error `ucTypedPushGame` indistinguishability for composed `jucMultiSyncSigProtocol`
against `composeMulti ρ (fMultiSyncSigWord ...)` on `IsExactMultiSyncSigRegime`. -/
theorem jucMultiSyncSigCompose_exact_typedPush_indistinguishableWithin
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (ρ : JucMultiSyncSigHybrid m n In Out NetQ NetR)
    (A : JucMultiSyncSigComposeAdv m n In Out NetQ NetR AdvQ AdvR)
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {tA : ℕ → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hC : ∀ κ r t, Within κ r t → IsExactMultiSyncSigRegime rounds (m * cap κ) t.corrupted)
    (hA : ∀ κ r t, Within κ r t → (A κ t.corrupted).IsExtQueryBounded (tA κ))
    (hZb : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfR : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ t.aux)
    (hfI : ∀ κ r t, Within κ r t →
      ucPullBridgeFuel (bZ κ r)
        (tA κ * max 1 (multiSyncSigSimQueryFactor n (m * cap κ) rounds t.corrupted)) ≤
        fuelI κ t.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (compose ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap))
        A fuelR)
      (ucTypedPushGame (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        fuelI) Within (fun _ _ => 0) := fun κ r t hW => by
  rw [ucTypedPushGame_eq_ucGame _ A fuelR (hZb κ r t hW) (hA κ r t hW) (hfR κ r t hW),
    show ucTypedPushGame _ _ fuelI t κ = _ from
      eval_exec_ucTypedPushSystem_composeMulti_jucMultiSyncSigSim S rounds cap msgCap t.corrupted
        A t.env κ t.aux ρ (hZb κ r t hW) (hA κ r t hW) (hfI κ r t hW),
    ucGame, eval_exec_jucMultiSyncSigCompose_of_exact S rounds cap msgCap ρ A t.env
      (hC κ r t hW) t.aux, Game.advantage_self]

/-- Concrete `(n - C.card)`-loss EUF-CMA advantage bound for `jucMultiSyncSigProtocol` in
`ucTypedPushSystem` (factor `1` in `m` and `cap`; query/fuel bounds needed only on
`(draw κ).eval.support`; no `S.EUFCMA` or `IsPPT`). -/
theorem advantage_jucMultiSyncSig_typedPush_le_eufCma {AdvQ AdvR : Type}
    (A : JucMultiSyncSigAdv m n AdvQ AdvR) (C : Finset (Fin n))
    (Z : JucMultiSyncSigEnv m n AdvQ AdvR) (draw : Computational.Sampler) (κ : ℕ)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hA : (A κ C).IsExtQueryBounded tA)
    (hZb : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hfR : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuelR κ z)
    (hfI : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (tA * multiSyncSigSimQueryFactor n (m * cap κ) rounds C) ≤
        fuelI κ z) :
    Game.advantage
        (Computational.sampled (fun κ' z => TypedPush.exec
          (ucTypedPushSystem (jucMultiSyncSigProtocol S m n rounds cap msgCap) A C Z κ')
          z (fuelR κ' z)) draw κ)
        (Computational.sampled (fun κ' z => TypedPush.exec
          (ucTypedPushSystem
            ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
            (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z κ')
          z (fuelI κ' z)) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame (multiSyncSigForger S n rounds (fun k => m * cap k)
          msgCap C (jucMultiSyncSigLiftEnv m (absorbAdversary C A Z)) draw) κ).eval := by
  have hR := PMF.bind_congr_on_support (draw κ).eval _ _ fun z hz =>
    eval_exec_ucTypedPushSystem (jucMultiSyncSigProtocol S m n rounds cap msgCap) A C Z κ z
      (hZb z hz) hA (hfR z hz)
  have hI := PMF.bind_congr_on_support (draw κ).eval _ _ fun z hz =>
    eval_exec_ucTypedPushSystem_compSim_jucMultiSyncSigSim S rounds cap msgCap C A Z κ z
      (hZb z hz) hA (hfI z hz)
  rw [Computational.sampled, Computational.sampled, hR, hI]
  exact advantage_jucMultiSyncSig_le_eufCma S m rounds cap msgCap A C Z draw κ

/-- Concrete `(n - C.card)`-loss EUF-CMA advantage bound for composed `jucMultiSyncSigProtocol`
against `composeMulti ρ (fMultiSyncSigWord ...)` in `ucTypedPushSystem` (factor `1` in `m` and
`cap`; query/fuel bounds needed only on `(draw κ).eval.support`; no `S.EUFCMA` or `IsPPT`). -/
theorem advantage_jucMultiSyncSigCompose_typedPush_le_eufCma {In Out NetQ NetR AdvQ AdvR : Type}
    (ρ : JucMultiSyncSigHybrid m n In Out NetQ NetR)
    (A : JucMultiSyncSigComposeAdv m n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hA : (A κ C).IsExtQueryBounded tA)
    (hZb : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hfR : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuelR κ z)
    (hfI : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (tA * max 1 (multiSyncSigSimQueryFactor n (m * cap κ) rounds C)) ≤
        fuelI κ z) :
    Game.advantage
        (Computational.sampled (fun κ' z => TypedPush.exec
          (ucTypedPushSystem (compose ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap))
            A C Z κ') z (fuelR κ' z)) draw κ)
        (Computational.sampled (fun κ' z => TypedPush.exec
          (ucTypedPushSystem (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
            (compSim jointDemuxRelay
              (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A)) C Z κ')
          z (fuelI κ' z)) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame (multiSyncSigForger S n rounds (fun k => m * cap k)
          msgCap C (jucMultiSyncSigLiftEnv m (Computational.innerTester ρ.toJoint C A Z)) draw)
          κ).eval := by
  have hR := PMF.bind_congr_on_support (draw κ).eval _ _ fun z hz =>
    eval_exec_ucTypedPushSystem (compose ρ.toJoint
      (jucMultiSyncSigProtocol S m n rounds cap msgCap)) A C Z κ z (hZb z hz) hA (hfR z hz)
  have hI := PMF.bind_congr_on_support (draw κ).eval _ _ fun z hz =>
    eval_exec_ucTypedPushSystem_composeMulti_jucMultiSyncSigSim S rounds cap msgCap C A Z κ z ρ
      (hZb z hz) hA (hfI z hz)
  rw [Computational.sampled, Computational.sampled, hR, hI]
  exact advantage_jucMultiSyncSigCompose_le_eufCma S rounds cap msgCap ρ A C Z draw κ

open Classical in
/-- **Conditional algebraic transfer step (caller supplies `hMap` outside
`IsExactMultiSyncSigRegime`):** lifts EUF-CMA `Game.SuccWithin` to `ucTypedPushGame` for
`jucMultiSyncSigProtocol` with exact `0` / `(n - 1) * εF` error (no `m` or `cap` factor). -/
theorem jucMultiSyncSig_typedPush_indistinguishableWithin_of_eufCma_reduction
    {AdvQ AdvR : Type} {UCRes FRes : Type*}
    (A : JucMultiSyncSigAdv m n AdvQ AdvR)
    {WithinUC : ℕ → UCRes →
      UCTest n (SubSessionInput (Fin m) (MultiSyncSigIn n)) (SyncSigOut n (List Bool))
        AdvQ AdvR → Prop}
    {WithinF : ℕ → FRes → Forger → Prop} {εF : ℕ → FRes → ℝ≥0} (mapRes : ℕ → UCRes → FRes)
    {bZ : ℕ → UCRes → ℕ} {tA : ℕ → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hA : ∀ κ r t, WithinUC κ r t → (A κ t.corrupted).IsExtQueryBounded (tA κ))
    (hZb : ∀ κ r t, WithinUC κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfR : ∀ κ r t, WithinUC κ r t → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ t.aux)
    (hfI : ∀ κ r t, WithinUC κ r t →
      ucPullBridgeFuel (bZ κ r)
        (tA κ * multiSyncSigSimQueryFactor n (m * cap κ) rounds t.corrupted) ≤ fuelI κ t.aux)
    (hEUF : Game.SuccWithin (fun f κ => (S.eufCmaGame f κ).eval) WithinF εF)
    (hMap : ∀ κ r t, WithinUC κ r t → ¬ IsExactMultiSyncSigRegime rounds (m * cap κ) t.corrupted →
      WithinF κ (mapRes κ r) (multiSyncSigForger S n rounds (fun k => m * cap k) msgCap
        t.corrupted (jucMultiSyncSigLiftEnv m (absorbAdversary t.corrupted A t.env))
        (fun _ => pure t.aux))) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (jucMultiSyncSigProtocol S m n rounds cap msgCap) A fuelR)
      (ucTypedPushGame ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) fuelI) WithinUC
      (fun κ r => if ∀ t, WithinUC κ r t → IsExactMultiSyncSigRegime rounds (m * cap κ) t.corrupted
        then 0 else ((n - 1 : ℕ) : ℝ≥0) * εF κ (mapRes κ r)) := fun κ r t hW => by
  by_cases hct : IsExactMultiSyncSigRegime rounds (m * cap κ) t.corrupted
  · rw [ucTypedPushGame_eq_ucGame _ A fuelR (hZb κ r t hW) (hA κ r t hW) (hfR κ r t hW),
      show ucTypedPushGame _ _ fuelI t κ = _ from
        eval_exec_ucTypedPushSystem_compSim_jucMultiSyncSigSim S rounds cap msgCap t.corrupted A
          t.env κ t.aux (hZb κ r t hW) (hA κ r t hW) (hfI κ r t hW),
      ucGame, eval_exec_jucMultiSyncSig_of_exact S rounds cap msgCap A t.env hct t.aux,
      Game.advantage_self]
    exact zero_le
  · have hno : ¬ ∀ t', WithinUC κ r t' →
        IsExactMultiSyncSigRegime rounds (m * cap κ) t'.corrupted := fun hall => hct (hall t hW)
    dsimp only
    rw [ite_eq_right hno]
    have hadv := advantage_jucMultiSyncSig_typedPush_le_eufCma S rounds cap msgCap A t.corrupted
      t.env (fun _ => pure t.aux) κ (bZ := fun _ => bZ κ r) (fuelR := fuelR) (fuelI := fuelI)
      (hA κ r t hW)
      (fun _ hz => by supp_cases hz [ProbComp.eval_pure]; exact hZb κ r t hW)
      (fun _ hz => by supp_cases hz [ProbComp.eval_pure]; exact hfR κ r t hW)
      (fun _ hz => by supp_cases hz [ProbComp.eval_pure]; exact hfI κ r t hW)
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] at hadv
    have hpos : 1 ≤ t.corrupted.card := Finset.card_pos.mpr
      (Finset.ne_empty_iff_nonempty.mp fun h0 => hct (Or.inr (Or.inr (Or.inl h0))))
    exact hadv.trans (mul_le_mul' (Nat.cast_le.mpr (by omega))
      (hEUF κ (mapRes κ r) _ (hMap κ r t hW hct)))

open Classical in
/-- **Conditional algebraic transfer step (caller supplies `hMap` outside
`IsExactMultiSyncSigRegime`):** composed counterpart of
`jucMultiSyncSig_typedPush_indistinguishableWithin_of_eufCma_reduction` (factor `1` in `m` and
`cap`). -/
theorem jucMultiSyncSigCompose_typedPush_indistinguishableWithin_of_eufCma_reduction
    {In Out NetQ NetR AdvQ AdvR : Type} {UCRes FRes : Type*}
    (ρ : JucMultiSyncSigHybrid m n In Out NetQ NetR)
    (A : JucMultiSyncSigComposeAdv m n In Out NetQ NetR AdvQ AdvR)
    {WithinUC : ℕ → UCRes → UCTest n In Out AdvQ AdvR → Prop}
    {WithinF : ℕ → FRes → Forger → Prop} {εF : ℕ → FRes → ℝ≥0} (mapRes : ℕ → UCRes → FRes)
    {bZ : ℕ → UCRes → ℕ} {tA : ℕ → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hA : ∀ κ r t, WithinUC κ r t → (A κ t.corrupted).IsExtQueryBounded (tA κ))
    (hZb : ∀ κ r t, WithinUC κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfR : ∀ κ r t, WithinUC κ r t → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ t.aux)
    (hfI : ∀ κ r t, WithinUC κ r t →
      ucPullBridgeFuel (bZ κ r)
        (tA κ * max 1 (multiSyncSigSimQueryFactor n (m * cap κ) rounds t.corrupted)) ≤
        fuelI κ t.aux)
    (hEUF : Game.SuccWithin (fun f κ => (S.eufCmaGame f κ).eval) WithinF εF)
    (hMap : ∀ κ r t, WithinUC κ r t → ¬ IsExactMultiSyncSigRegime rounds (m * cap κ) t.corrupted →
      WithinF κ (mapRes κ r) (multiSyncSigForger S n rounds (fun k => m * cap k) msgCap
        t.corrupted (jucMultiSyncSigLiftEnv m (Computational.innerTester ρ.toJoint t.corrupted A
          t.env)) (fun _ => pure t.aux))) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (compose ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap))
        A fuelR)
      (ucTypedPushGame (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        fuelI) WithinUC
      (fun κ r => if ∀ t, WithinUC κ r t → IsExactMultiSyncSigRegime rounds (m * cap κ) t.corrupted
        then 0 else ((n - 1 : ℕ) : ℝ≥0) * εF κ (mapRes κ r)) := fun κ r t hW => by
  by_cases hct : IsExactMultiSyncSigRegime rounds (m * cap κ) t.corrupted
  · rw [ucTypedPushGame_eq_ucGame _ A fuelR (hZb κ r t hW) (hA κ r t hW) (hfR κ r t hW),
      show ucTypedPushGame _ _ fuelI t κ = _ from
        eval_exec_ucTypedPushSystem_composeMulti_jucMultiSyncSigSim S rounds cap msgCap t.corrupted
          A t.env κ t.aux ρ (hZb κ r t hW) (hA κ r t hW) (hfI κ r t hW),
      ucGame, eval_exec_jucMultiSyncSigCompose_of_exact S rounds cap msgCap ρ A t.env hct t.aux,
      Game.advantage_self]
    exact zero_le
  · have hno : ¬ ∀ t', WithinUC κ r t' →
        IsExactMultiSyncSigRegime rounds (m * cap κ) t'.corrupted := fun hall => hct (hall t hW)
    dsimp only
    rw [ite_eq_right hno]
    have hadv := advantage_jucMultiSyncSigCompose_typedPush_le_eufCma S rounds cap msgCap ρ A
      t.corrupted t.env (fun _ => pure t.aux) κ (bZ := fun _ => bZ κ r) (fuelR := fuelR)
      (fuelI := fuelI) (hA κ r t hW)
      (fun _ hz => by supp_cases hz [ProbComp.eval_pure]; exact hZb κ r t hW)
      (fun _ hz => by supp_cases hz [ProbComp.eval_pure]; exact hfR κ r t hW)
      (fun _ hz => by supp_cases hz [ProbComp.eval_pure]; exact hfI κ r t hW)
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] at hadv
    have hpos : 1 ≤ t.corrupted.card := Finset.card_pos.mpr
      (Finset.ne_empty_iff_nonempty.mp fun h0 => hct (Or.inr (Or.inr (Or.inl h0))))
    exact hadv.trans (mul_le_mul' (Nat.cast_le.mpr (by omega))
      (hEUF κ (mapRes κ r) _ (hMap κ r t hW hct)))

end ConcreteSecurity

/-! ### 2. `Profile.execCut` EUF-CMA closeness and closed strict-PPT output laws -/

section ExecCut

variable {m n : ℕ} [NeZero m] [NeZero n] (S : WordSignatureScheme) (rounds : ℕ)
  {cap msgCap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
  (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
include hcap hmsgCap

/-- Asymptotic `Profile.execCut` EUF-CMA `Computational.Close` for `(jucMultiSyncSigProtocol,
dummyAdversary)` vs `(fMultiSyncSigWord.multiSession, jucMultiSyncSigSim)`. -/
theorem jucMultiSyncSig_execCut_dummy_typedPush_close (hS : S.EUFCMA) (C : Finset (Fin n))
    {Z : JucMultiSyncSigEnv m n (JucMultiSyncSigRealQ m n) (SyncSigRealR n)}
    (hZ : (jucMultiSyncSigSubSource m n (jucMultiSyncSigRealNetPort m n)).Tests
      (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigRealNetPort m n) (dummyAdversary n _ _) C Z)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfR : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuelR κ z)
    (hfI : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (multiSyncSigSimQueryFactor n (m * cap κ) rounds C) ≤ fuelI κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        (jucMultiSyncSigProtocol S m n rounds cap msgCap) (dummyAdversary n _ _) C Z κ)
        z (fuelR κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (jucMultiSyncSigSim S m n rounds cap) C Z κ) z (fuelI κ z)) :=
  (Computational.Close.of_eval_eq fun κ z => eval_exec_ucTypedPushSystem _ (dummyAdversary n _ _)
    C Z κ z (hZb κ z) (Machine.isExtQueryBounded_id _) (hfR κ z)).trans
    (((jucMultiSyncSig_execCut_dummy_witness S hS m n rounds hcap hmsgCap).close C Z hZ).trans
      (Computational.Close.of_eval_eq fun κ z => (eval_exec_ucTypedPushSystem_jucMultiSyncSigSim S
        rounds cap msgCap C Z κ z (hZb κ z) (hfI κ z)).symm))

/-- Asymptotic `Profile.execCut` EUF-CMA `Computational.Close` for eligible `A` against
`compSim (jucMultiSyncSigSim ...) A` (inherits `SteadyAdversaryAdmissible` and
`HasPolyRequestCost`). -/
theorem jucMultiSyncSig_execCut_admissible_typedPush_close (hS : S.EUFCMA) {Q R : Type}
    (control : WordPort Q R) {A : JucMultiSyncSigAdv m n Q R}
    (hA : (jucMultiSyncSigSubSource m n control).Eligible control A) (C : Finset (Fin n))
    {tA : ℕ → ℕ} (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    {Z : JucMultiSyncSigEnv m n Q R}
    (hZ : (jucMultiSyncSigSubSource m n control).Tests (jucMultiSyncSigPartyPort m n) control A C Z)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfI : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * multiSyncSigSimQueryFactor n (m * cap κ) rounds C) ≤
        fuelI κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        (jucMultiSyncSigProtocol S m n rounds cap msgCap) A C Z κ) z (fuelR κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z κ) z (fuelI κ z)) :=
  (Computational.Close.of_eval_eq fun κ z => eval_exec_ucTypedPushSystem _ A C Z κ z (hZb κ z)
    (hAext κ) (hfR κ z)).trans
    (((jucMultiSyncSig_execCut_admissible_witness S hS m n rounds hcap hmsgCap control hA).close
      C Z hZ).trans (Computational.Close.of_eval_eq fun κ z =>
        (eval_exec_ucTypedPushSystem_compSim_jucMultiSyncSigSim S rounds cap msgCap C A Z κ z
          (hZb κ z) (hAext κ) (hfI κ z)).symm))

section ComposeExecCut

variable {In Out NetQ NetR AdvQ AdvR : Type}
  (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
  (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1) encBits
    (encFinite (Fin n))) {ρ : JucMultiSyncSigHybrid m n In Out NetQ NetR}
  (hρ : SteadyMultiHybrid party raw (multiSyncSigInPort n) ρ)
  (control : WordPort AdvQ AdvR)
  {A : JucMultiSyncSigComposeAdv m n In Out NetQ NetR AdvQ AdvR}
  (C : Finset (Fin n)) {tA : ℕ → ℕ} (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
  {Z : Environment n In Out AdvQ AdvR}
  {bZ fuelR fuelI : ℕ → List Bool → ℕ}
  (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
  (hfR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
  (hfI : ∀ κ z,
    ucPullBridgeFuel (bZ κ z)
      (tA κ * max 1 (multiSyncSigSimQueryFactor n (m * cap κ) rounds C)) ≤ fuelI κ z)
include hparty hρ hAext hZb hfR hfI

/-- Asymptotic `Profile.execCut` EUF-CMA `Computational.Close` for composed
`jucMultiSyncSigProtocol` against `composeMulti ρ (fMultiSyncSigWord ...)` (wrapper-only;
inherits `SteadyMultiHybrid`, `SteadyAdversaryAdmissible`, and `HasPolyRequestCost`). -/
theorem jucMultiSyncSigCompose_execCut_admissible_typedPush_close (hS : S.EUFCMA)
    (hA : (jucMultiSyncSigComposeSource m n party raw control).Eligible control A)
    (hZ : (jucMultiSyncSigComposeSource m n party raw control).Tests party control A C Z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        (compose ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap)) A C Z κ)
        z (fuelR κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        C Z κ) z (fuelI κ z)) :=
  (Computational.Close.of_eval_eq fun κ z => eval_exec_ucTypedPushSystem _ A C Z κ z (hZb κ z)
    (hAext κ) (hfR κ z)).trans
    (((jucMultiSyncSigCompose_execCut_admissible_witness party raw S rounds hparty hρ hcap hmsgCap
      hS control hA).close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z =>
        (eval_exec_ucTypedPushSystem_composeMulti_jucMultiSyncSigSim S rounds cap msgCap C A Z κ z
          ρ (hZb κ z) (hAext κ) (hfI κ z)).symm))

/-- Closed uniform strict-PPT output laws (`IsPPT encBool`) on the real, hybrid, and ideal
`ucTypedPushSystem` endpoints (no `S.EUFCMA` or `SteadyAdversaryAdmissible`). Real-side fuel is
tight `ucPullBridgeFuel (bZ κ z) (tA κ)`; hybrid and ideal use linear amortized fuel. -/
theorem isPPT_exec_jucMultiSyncSigCompose_typedPush_of_cost
    (hA : A.IsPPT (WordPort.sum party (jointRealNetPort m n raw (multiSyncSigInPort n)
      (jucMultiSyncSigNetPort m n))) control)
    (hA_cost : AdversaryRequestCostBounded (WordPort.sum party (jointRealNetPort m n raw
      (multiSyncSigInPort n) (jucMultiSyncSigNetPort m n))) control A)
    (hZ : Z.IsPPT party control) (hZ_cost : HasPolyRequestCost party control Z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
        (compose ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap)) A C Z κ)
        z (fuelR κ z)) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
        (compose ρ.toJoint
          ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol)
        (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A) C Z κ) z (fuelI κ z)) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
        (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        C Z κ) z (fuelI κ z)) := by
  let compRealNet := WordPort.sum party (jointRealNetPort m n raw (multiSyncSigInPort n)
    (jucMultiSyncSigNetPort m n))
  have hSimH := (jucMultiSyncSigSim_isPPT S m n rounds hcap).hybridSim party raw
  have hAZ_ppt : (absorbAdversary C A Z).IsPPT party compRealNet :=
    hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := party)).replyCapOn_of_cost C Z hZ_cost)
  have hAZ_cost : HasPolyRequestCost party compRealNet (absorbAdversary C A Z) :=
    hasPolyRequestCost_absorbAdversary party compRealNet control hA_cost C Z hZ_cost
  have hCap := execCap_jucMultiSyncSigHybrid_of_cost party raw S rounds hparty hρ hcap hmsgCap
    control hA hA_cost C Z hZ_cost
  have hSimH_cap : Computational.ExecCap party (jointHybridNetPort m n raw (multiSyncSigInPort n)
      (multiSyncSigBackPort n)) compRealNet
      (compose ρ.toJoint ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol)
      (hybridSim (jucMultiSyncSigSim S m n rounds cap)) C (absorbAdversary C A Z) :=
    ⟨(hSimH.liftAdversary (party := party)).replyCapOn_of_cost C _ hAZ_cost, by
      change Computational.ReplyCap _ _ _ _ _
        (absorbAdversary C (hybridSim (jucMultiSyncSigSim S m n rounds cap))
          (absorbAdversary C A Z))
      rw [← absorbAdversary_compSim]
      exact hCap.2⟩
  have hR := isPPT_exec_of_cost hparty (hρ.isPPT_compose_toJoint
    (jucMultiSyncSigProtocol_isPPT S m n rounds hcap hmsgCap)) hA hA_cost C hZ hZ_cost
  obtain ⟨hH, hI⟩ := (isPPT_exec_jucMultiSyncSigCompose_of_cost party raw S rounds hparty hρ
    hcap hmsgCap compRealNet (Adversary.isPPT_dummyAdversary n _)
    (steadyAdversaryAdmissible_dummy n _).requestCostBounded C hAZ_ppt hAZ_cost hSimH hSimH_cap).2
  refine ⟨hR.congr fun κ z =>
      (eval_exec_ucTypedPushSystem _ A C Z κ z (hZb κ z) (hAext κ) (hfR κ z)).symm,
    hH.congr fun κ z => ?_, hI.congr fun κ z => ?_⟩
  · exact (exec_compSim _ _ _ C Z κ z).symm ▸
      (eval_exec_ucTypedPushSystem_hybridSim_jucMultiSyncSigSim S rounds cap msgCap C A Z κ z ρ
        (hZb κ z) (hAext κ) (hfI κ z)).symm
  · have hEq : (UC.exec (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (hybridSim (jucMultiSyncSigSim S m n rounds cap))) C
        (absorbAdversary C A Z) κ z).eval =
      (UC.exec (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        C Z κ z).eval := by
      rw [exec_compSim, exec_compSim, absorbAdversary_compSim]
    exact hEq.symm ▸ (eval_exec_ucTypedPushSystem_composeMulti_jucMultiSyncSigSim S rounds cap
      msgCap C A Z κ z ρ (hZb κ z) (hAext κ) (hfI κ z)).symm

end ComposeExecCut
end ExecCut

/-! ### 3. Exact zero-timeout fuel sharpness & real-vs-simulator fuel-gap separations -/

/-- Universal zero-coin `bZ`-query witness on `jucMultiSyncSigProtocol` attaining both tight
thresholds: `ucPullBridgeFuel bZ 1 = 4 * bZ + 1` (real) and `ucPullBridgeFuel bZ (n + 1)`
(simulator). -/
@[expose] def jucMultiSyncSigFuelEnv (m n : ℕ) [NeZero m] [NeZero n] (bZ : ℕ) :
    JucMultiSyncSigEnv m n (JucMultiSyncSigRealQ m n) (SyncSigRealR n) :=
  fun _ _ => advQueryLoop bZ fun j =>
    .inr ⟨⟨0, NeZero.pos m⟩, .inr (.inr (⟨j, 0⟩, .advanceRound))⟩

/-- `jucMultiSyncSigFuelEnv m n bZ` makes at most `bZ` total calls (`0` private coins). -/
theorem isQueryBounded_jucMultiSyncSigFuelEnv {m n : ℕ} [NeZero m] [NeZero n] (bZ κ : ℕ)
    (z : List Bool) :
    OracleComp.IsQueryBounded (jucMultiSyncSigFuelEnv m n bZ κ z) bZ :=
  isQueryBounded_advQueryLoop bZ _

section FuelSharpness

variable {m n : ℕ} [NeZero m] [NeZero n] (S : WordSignatureScheme) (rounds : ℕ)
  (cap msgCap : ℕ → ℕ)

/-- Exact real-side fuel sharpness at `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`. -/
theorem jucMultiSyncSigFuelEnv_real_typedPush_fuel_sharp (C : Finset (Fin n)) (κ bZ : ℕ)
    (z : List Bool) {fuel₁ fuel₂ : ℕ} (h₁ : fuel₁ < ucPullBridgeFuel bZ 1)
    (h₂ : ucPullBridgeFuel bZ 1 ≤ fuel₂) :
    let sys := ucTypedPushSystem (jucMultiSyncSigProtocol S m n rounds cap msgCap)
      (dummyAdversary n _ _) C (jucMultiSyncSigFuelEnv m n bZ) κ
    (run sys z fuel₁).eval = PMF.pure none ∧ (run sys z fuel₂).eval = PMF.pure (some true) ∧
      Game.advantage (typedPushGame sys z fuel₁) (typedPushGame sys z fuel₂) = 1 :=
  fuelSharp_of_eval (advQueryLoop_run_none (jucMultiSyncSigProtocol S m n rounds cap msgCap)
      (dummyAdversary n _ _) C κ bZ 1 fuel₁
      (fun j => .inr ⟨⟨0, NeZero.pos m⟩, .inr (.inr (⟨j, 0⟩, .advanceRound))⟩) z
      (fun _ _ => True) (fun _ _ => trivial)
      (fun _ _ _ _ => .query _ (fun r => Pure.pure (r, ())) 0 (fun r => .pure r () trivial)) h₁)
    ((eval_run_ucTypedPushSystem (jucMultiSyncSigProtocol S m n rounds cap msgCap)
      (dummyAdversary n _ _) C (jucMultiSyncSigFuelEnv m n bZ) κ z
      ((isQueryBounded_jucMultiSyncSigFuelEnv bZ κ z).of_le fun q => by cases q <;> simp)
      (Machine.isExtQueryBounded_id _) h₂).trans
      ((congrArg (PMF.map some) (eval_exec_advQueryLoop _ _ C κ z bZ _)).trans (PMF.pure_map ..)))

/-- Exact ideal-simulator fuel sharpness at `ucPullBridgeFuel bZ (n + 1)` (`C = Finset.univ`,
`1 ≤ rounds`, `bZ ≤ cap κ`). -/
theorem jucMultiSyncSigFuelEnv_sim_typedPush_fuel_sharp {rounds : ℕ} (hr : 1 ≤ rounds) {κ bZ : ℕ}
    (hcap : bZ ≤ cap κ) (z : List Bool) {fuel₁ fuel₂ : ℕ}
    (h₁ : fuel₁ < ucPullBridgeFuel bZ (n + 1)) (h₂ : ucPullBridgeFuel bZ (n + 1) ≤ fuel₂) :
    let sys := ucTypedPushSystem
      ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
      (jucMultiSyncSigSim S m n rounds cap) Finset.univ (jucMultiSyncSigFuelEnv m n bZ) κ
    (run sys z fuel₁).eval = PMF.pure none ∧ (run sys z fuel₂).eval = PMF.pure (some true) ∧
      Game.advantage (typedPushGame sys z fuel₁) (typedPushGame sys z fuel₂) = 1 :=
  fuelSharp_of_eval (advQueryLoop_run_none
      ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
      (jucMultiSyncSigSim S m n rounds cap) Finset.univ κ bZ (n + 1) fuel₁
      (fun j => .inr ⟨⟨0, NeZero.pos m⟩, .inr (.inr (⟨j, 0⟩, .advanceRound))⟩) z
      (fun j sS => ∀ e ∈ sS.sessions, m * j ≤ e.1.sid) (fun sS hsS => by
        dsimp only [jucMultiSyncSigSim, reindexSim, multiSyncSigSim] at hsS
        supp_cases hsS with ⟨_, _, rfl⟩
        exact fun _ he => nomatch he)
      (fun j sS hj hInv => by
        have hm : 0 < m := NeZero.pos m
        have hlt : m * j < m * cap κ := Nat.mul_lt_mul_of_pos_left (hj.trans_le hcap) hm
        have hgt : ∀ e ∈ sS.sessions, m * j < e.1.sid := fun e he =>
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self j) hm) (hInv e he)
        have hpk : jucPackMultiRealQ m (.inr ⟨⟨0, hm⟩, .inr (.inr (⟨j, 0⟩, .advanceRound))⟩) =
            .inr (.inr (.inr (⟨m * j, (0 : Fin n)⟩, .advanceRound))) := by
          simp [jucPackMultiRealQ, jucPackMultiNetQ, jucPackSid, multiSyncSigFullNetQEquiv]
        dsimp only [jucMultiSyncSigSim, reindexSim]
        rw [hpk]
        exact minExtQueriesInv_simulate (minExtQueriesInv_multiSyncSigSim_advance S
          (cap := fun k => m * cap k) hr hlt sS hgt fun _ h => h)) h₁)
    ((eval_run_ucTypedPushSystem_jucMultiSyncSigSim S rounds cap msgCap Finset.univ
      (jucMultiSyncSigFuelEnv m n bZ) κ z
      ((isQueryBounded_jucMultiSyncSigFuelEnv bZ κ z).of_le fun q => by cases q <;> simp) (by
        have hfac : multiSyncSigSimQueryFactor n (m * cap κ) rounds Finset.univ ≤ n + 1 := by
          simp only [multiSyncSigSimQueryFactor, multiSyncSigSimZeroBound]
          split_ifs <;> omega
        exact (ucPullBridgeFuel_mono le_rfl hfac).trans h₂)).trans
      ((congrArg (PMF.map some) (eval_exec_advQueryLoop _ _ Finset.univ κ z bZ _)).trans
        (PMF.pure_map ..)))

/-- Real-vs-simulator fuel-gap separation: at `C = Finset.univ` (`0` pull error), any
`ucPullBridgeFuel bZ 1 ≤ fuelR` vs `fuelI < ucPullBridgeFuel bZ (n + 1)` gives advantage `1`. -/
theorem advantage_jucMultiSyncSigFuelEnv_real_vs_sim_eq_one {rounds : ℕ} (hr : 1 ≤ rounds)
    {κ bZ fuelR fuelI : ℕ} (hcap : bZ ≤ cap κ) (z : List Bool)
    (hfR : ucPullBridgeFuel bZ 1 ≤ fuelR) (hfI : fuelI < ucPullBridgeFuel bZ (n + 1)) :
    Game.advantage
      (typedPushGame (ucTypedPushSystem (jucMultiSyncSigProtocol S m n rounds cap msgCap)
        (dummyAdversary n _ _) Finset.univ (jucMultiSyncSigFuelEnv m n bZ) κ) z fuelR)
      (typedPushGame (ucTypedPushSystem
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (jucMultiSyncSigSim S m n rounds cap) Finset.univ (jucMultiSyncSigFuelEnv m n bZ) κ)
        z fuelI) = 1 := by
  have ⟨_, hreal, _⟩ := jucMultiSyncSigFuelEnv_real_typedPush_fuel_sharp (m := m) (n := n) S rounds
    cap msgCap Finset.univ κ bZ z (fuel₁ := 0) (Nat.succ_pos _) hfR
  have ⟨hlt, _, _⟩ := jucMultiSyncSigFuelEnv_sim_typedPush_fuel_sharp (m := m) (n := n) S cap msgCap
    hr hcap z hfI le_rfl
  simp only [typedPushGame, TypedPush.eval_exec, hreal, hlt, PMF.pure_map, Option.getD_some,
    Option.getD_none, Game.advantage_pure_false, Game.succProbability_pure_true]

end FuelSharpness

/-! ### 4. Closed non-vacuous inline witnesses -/

private def jucWitSig : WordSignatureScheme :=
  ⟨fun _ => pure ([], []), fun _ _ => pure [], fun _ _ _ => true,
    (ComputableInPolyTime.const ([], [])).isPPTOn, (ComputableInPolyTime.const []).isPPTOn,
    ComputableInPolyTime.const true, fun _ _ _ _ _ _ _ => rfl⟩

private example :
    let C : Finset (Fin 2) := {1}
    let A : JucMultiSyncSigAdv 2 2 (JucMultiSyncSigRealQ 2 2) (SyncSigRealR 2) :=
      dummyAdversary 2 _ _
    let Z : JucMultiSyncSigEnv 2 2 (JucMultiSyncSigRealQ 2 2) (SyncSigRealR 2) :=
      fun _ _ => pure true
    let rSys := ucTypedPushSystem (jucMultiSyncSigProtocol jucWitSig 2 2 1 (fun _ => 2)
      (fun _ => 0)) A Finset.univ (jucMultiSyncSigFuelEnv 2 2 2) 0
    let iSys := ucTypedPushSystem
      ((fMultiSyncSigWord 2 1 (fun _ => 2) (fun _ => 0)).multiSession (Fin 2)).toProtocol
      (jucMultiSyncSigSim jucWitSig 2 2 1 (fun _ => 2)) Finset.univ
      (jucMultiSyncSigFuelEnv 2 2 2) 0
    (¬ (jucMultiSyncSigSim jucWitSig 2 2 1 (fun _ => 2) 0 C).IsExtQueryBounded 5) ∧
      (run (execSystem (ucUntagJointProto (pushMultiSession (Fin 2)
          (ucProtoComp (fMultiSyncSigWord 2 1 (fun _ => 2) (fun _ => 0)).toProtocol 0 C)))
        (ucAdvComp (compSim (jucMultiSyncSigSim jucWitSig 2 2 1 (fun _ => 2)) A) 0 C)
        (ucEnvComp Z 0)) [] 1).eval = PMF.pure (some true) ∧
      Game.advantage (typedPushGame rSys [] 8) (typedPushGame rSys [] 9) = 1 ∧
      Game.advantage (typedPushGame iSys [] 16) (typedPushGame iSys [] 17) = 1 ∧
      Game.advantage (typedPushGame rSys [] 9) (typedPushGame iSys [] 9) = 1 := by
  intro C A Z rSys iSys
  have ⟨_, _, hR⟩ := jucMultiSyncSigFuelEnv_real_typedPush_fuel_sharp (m := 2) (n := 2) jucWitSig
    1 (fun _ => 2) (fun _ => 0) Finset.univ 0 2 [] (fuel₁ := 8) (fuel₂ := 9) (by decide) (by decide)
  have ⟨_, _, hI⟩ := jucMultiSyncSigFuelEnv_sim_typedPush_fuel_sharp (m := 2) (n := 2) jucWitSig
    (fun _ => 2) (fun _ => 0) (rounds := 1) le_rfl (κ := 0) (bZ := 2) le_rfl []
    (fuel₁ := 16) (fuel₂ := 17) (by decide) (by decide)
  have hpush := eval_run_jucMultiSyncSig_pushMultiSession_eq (m := 2) (n := 2) jucWitSig 1
    (fun _ => 2) (fun _ => 0) C A Z 0 [] (bZ := 0) (tA := 1) (fuel := 1)
    (.pure _ 0) (Machine.isExtQueryBounded_id _) (by decide)
  refine ⟨not_isExtQueryBounded_jucMultiSyncSigSim jucWitSig (fun _ => 2) 0 C (by omega) le_rfl
      (by omega) 5, ?_, hR, hI,
    advantage_jucMultiSyncSigFuelEnv_real_vs_sim_eq_one (m := 2) (n := 2) jucWitSig _ _
      le_rfl le_rfl [] (by decide) (by decide)⟩
  exact hpush.trans (by
    simp only [Z, UC.exec, Machine.run, Machine.link, Machine.runFrom_pure, map_pure,
      Machine.closeProgram_bind, Machine.closeProgram_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_const, PMF.pure_map])

private example (S : WordSignatureScheme) :
    let C : Finset (Fin 2) := {1}
    let A : JucMultiSyncSigComposeAdv 2 2 _ _ Unit Unit _ _ := dummyAdversary 2 _ _
    let Z : Environment 2 (SubSessionInput (Fin 2) (MultiSyncSigIn 2))
      (SyncSigOut 2 (List Bool)) _ _ := fun _ _ => pure true
    ¬ IsExactMultiSyncSigRegime 1 (2 * 2) C ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
        (compose (fwdMulti 2 2 _ _).toJoint
          (jucMultiSyncSigProtocol S 2 2 1 (fun _ => 2) (fun _ => 8))) A C Z κ) z 1) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
        (composeMulti (fwdMulti 2 2 _ _)
          (fMultiSyncSigWord 2 1 (fun _ => 2) (fun _ => 8)).toProtocol)
        (compSim jointDemuxRelay
          (compSim (hybridSim (jucMultiSyncSigSim S 2 2 1 (fun _ => 2))) A)) C Z κ) z 1) ∧
      (S.EUFCMA → Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem
          (compose (fwdMulti 2 2 _ _).toJoint
            (jucMultiSyncSigProtocol S 2 2 1 (fun _ => 2) (fun _ => 8))) A C Z κ) z 1)
        (fun κ z => TypedPush.exec (ucTypedPushSystem
          (composeMulti (fwdMulti 2 2 _ _)
            (fMultiSyncSigWord 2 1 (fun _ => 2) (fun _ => 8)).toProtocol)
          (compSim jointDemuxRelay
            (compSim (hybridSim (jucMultiSyncSigSim S 2 2 1 (fun _ => 2))) A)) C Z κ) z 1)) := by
  intro C A Z
  let s := multiSyncSigInPort 2
  let p := jointSubPartyPort 2 2 s
  let net := WordPort.sum p (jointRealNetPort 2 2 unitNetPort s (jucMultiSyncSigNetPort 2 2))
  have hp : ComputableInPolyTime (fun w => (p.queryDecoder.decode w).1) encBits
      (encFinite (Fin 2)) :=
    WordPort.computable_partyIndex (subSessionInputPort (WordPort.finDecoder 2) s)
  have hρ := fwdMultiSteady (m := 2) (n := 2) s
  have hA := jucMultiSyncSigComposeSource_eligible_dummy (m := 2) (n := 2) p unitNetPort
  have hZppt : Z.IsPPT p net := WordInterface.isOraclePPTOn_lowerWith_pure _ (.const true)
  have hZcost : HasPolyRequestCost p net Z := ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  obtain ⟨hPR, -, hPI⟩ := isPPT_exec_jucMultiSyncSigCompose_typedPush_of_cost S 1 (.const 2)
    (.const 8) p unitNetPort hp hρ net C (fun _ => Machine.isExtQueryBounded_id _)
    (bZ := fun _ _ => 0) (fuelR := fun _ _ => 1) (fuelI := fun _ _ => 1)
    (fun _ _ => .pure _ 0) (fun _ _ => by decide) (fun _ _ => by decide)
    hA.1 hA.2.requestCostBounded hZppt hZcost
  exact ⟨by decide, hPR, hPI, fun hS =>
    jucMultiSyncSigCompose_execCut_admissible_typedPush_close S 1 (.const 2) (.const 8)
      p unitNetPort hp hρ net C (fun _ => Machine.isExtQueryBounded_id _)
      (bZ := fun _ _ => 0) (fuelR := fun _ _ => 1) (fuelI := fun _ _ => 1)
      (fun _ _ => .pure _ 0) (fun _ _ => by decide) (fun _ _ => by decide)
      hS hA ⟨hZppt, hZcost⟩⟩

end Cslib.Crypto.Protocols.UC
end
