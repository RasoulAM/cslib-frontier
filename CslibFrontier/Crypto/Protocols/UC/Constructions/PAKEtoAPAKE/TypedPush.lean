/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Realize
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Concrete

/-!
# Typed-Push (`UC.TypedPush`) Realizations of Salted-Hash `PAKE-to-aPAKE`

Original library results (no cited theorem is claimed; no computational hardness assumption) lifting
the positive local programmable-RO results for the two-party, static-corruption salted-hash
`PAKE-to-aPAKE` compiler (`PAKEtoAPAKE.Realize`, `PAKEtoAPAKE.Concrete`, `PAKEtoAPAKE.ExecCut`)
into the statically typed single-token pull-bridge embedding `ucTypedPushSystem`. Companion module
`CslibFrontier/Crypto/Protocols/UC/Constructions/PAKEtoAPAKE/TypedPushSeparations.lean` carries the
matching local exact timeout lower bounds, stolen-verifier separation, offline-budget sharpness,
and fuel-timeout sharpness, and
`CslibFrontier/Crypto/Protocols/UC/Constructions/PAKEtoAPAKE/TypedPushGlobal.lean` carries the
global-RO (`gRO` and authenticated `goroSetup`) impossibility lifts in `ucGTypedPushSystem`.

## Main results

* **Tight budgets, sampling, and completion:** `pakeToApakeLocal_isBounded_three` (down from `27`),
  `pakeToApakeSim_isExtQueryBounded_iff`, `pakeToApakeSimClean_isBounded_seven`,
  `pakeToApakeSimClean_isExtQueryBounded_iff`, `isQueryBounded_run_pakeToApakeLocal_typedPush`,
  `isQueryBounded_run_selectFapake_sim_typedPush`,
  `isQueryBounded_run_selectFapake_compSim_typedPush`,
  `eval_run_selectFapake_sim_typedPush_none_eq_zero`,
  `eval_run_selectFapake_compSim_typedPush_none_eq_zero`,
  `eval_run_pakeToApakeSimClean_typedPush_eq` (real-side zero-timeout completion is directly
  `eval_run_ucTypedPushSystem_none_eq_zero`).
* **Concrete realization and honest completion:**
  `pakeToApakeStatic_typedPush_dummy_indistinguishableWithin`,
  `pakeToApakeLocal_typedPush_noCompromise_dummy_indistinguishableWithin`,
  `pakeToApakeStatic_typedPush_indistinguishableWithin_ext`,
  `pakeToApakeStatic_typedPush_indistinguishableWithin`,
  `pakeToApake_typedPush_corruptBoth_indistinguishableWithin`,
  `pakeToApakeLocal_typedPush_serverCorrupt_indistinguishableWithin`,
  `pakeToApakeHonestCompleteEnv_isQueryBounded`,
  `pakeToApakeLocal_typedPush_honest_complete` (`47` steps, tightening
  `ucPullBridgeFuel 14 1 = 57`; exact `fuel ≤ 46` timeout is in `TypedPushSeparations.lean`).
* **Asymptotic, `Profile.execCut`, and closed `IsPPT` output laws:**
  `pakeToApakeStatic_typedPush_callBounded`,
  `pakeToApakeStatic_typedPush_dummy_execCut`, `pakeToApakeStatic_typedPush_execCut`,
  `pakeToApakeLocal_typedPush_corruptServer_dummy_execCut`,
  `pakeToApakeLocal_typedPush_corruptServer_execCut`,
  `isPPT_ideal_exec_selectFapake_typedPush_of_cost`,
  `isPPT_real_exec_pakeToApake_typedPush_of_cost`,
  `isPPT_ideal_exec_pakeToApake_typedPush_of_cost`,
  `isPPT_ideal_exec_pakeToApakeSim_dummy_typedPush_of_cost`.

## Scope and model boundary

* **Embedded pull-bridge wrappers only:** quantifies strictly over `ucTypedPushSystem`
  (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent` or
  `EnvComponent` participants. No equivalence to ITM UC [Canetti2020] is claimed.
* **Protocol and corruption model:** fixed two parties (server `0`, client `1`), static corruption
  `C : Finset (Fin 2)`, local simulator-programmable `(fpakeBundle, froBits)`-hybrid (multi-user
  and multi-session within one protocol instance, as in `fapake`; not global setup
  [CanettiDPW2007]). `pakeToApakeStaticProtocol` realizes `fapakeStaticUniform` for all `C`;
  `pakeToApakeLocalProtocol` realizes unmodified `fapakeUniform` for `0 ∈ C` and for
  `NoCompromiseLocalEnv`, and is refuted at `C = {1}` with `compromiseFile` in
  `TypedPushSeparations.lean`.
* **Budgets, `ExecCut`, and `IsPPT`:** `IsExtQueryBounded q ↔ 3 ≤ q` holds for every `C` because
  `serverCorrupt` and `clientCorrupt` live in `PAKEtoAPAKESimState` and `IsExtQueryBounded`
  quantifies over all states (including unreachable ones). `Profile.execCut` lifts use the sanitized
  proxy `pakeToApakeSimClean` and retain `SteadyAdversaryAdmissible` and `HasPolyRequestCost` (no
  `Computational.BoundedEmulation`, as in `PAKEtoAPAKE.ExecCut`, and no lower bound on `keyLen`).
  Closed `IsPPT encBool` theorems are steadiness-free output-law certificates (no scheduler
  running-time certificate). External-query and fuel budgets are explicit hypotheses, not derived
  from strict PPT.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC model context only.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: shared global-setup UC model context only.
* [S. Jarecki, H. Krawczyk, J. Xu, *OPAQUE: An Asymmetric PAKE Protocol Secure Against
  Pre-Computation Attacks*][JareckiKrawczykXu2018]: aPAKE background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC.PAKE Cslib.Crypto.Protocols.UC.APAKE
open Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
open scoped NNReal

private theorem ext_of_total {ι α : Type} {spec : ι → Type} {p : ProbOracleComp spec α} {n : ℕ}
    (h : OracleComp.IsQueryBounded p n) : ProbOracleComp.IsQueryBounded p n :=
  h.of_le fun q => by cases q <;> simp

private theorem selectFapake_isBounded (allow : Bool) (keyLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) : ((selectFapake allow keyLen).toProtocol κ C).IsBounded 1 := by
  refine ⟨.pure _ 1, fun q s => ?_⟩
  rcases q with ⟨_, _⟩ | bq
  · exact Machine.isQueryBounded_sample (.pure _ 1)
  · have h := (fapakeUniform_polyBounded keyLen κ C).2 (.inr bq) s
    rw [Polynomial.eval_one] at h
    exact h

private theorem pakeToApakeSim_isBounded_seven (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) : (pakeToApakeSim saltLen outLen keyLen kcLen κ C).IsBounded 7 := by
  simpa only [Polynomial.eval_C] using pakeToApakeSim_polyBounded saltLen outLen keyLen kcLen κ C

/-! ### 1. Tight local budgets, reachable-run sampling, and completion -/

/-- Every initialization and activation of the composed local `(fpakeBundle, froBits)`-hybrid
protocol makes at most `3` sampling calls (tightening `27` in `pakeToApakeLocalProtocol_polyBounded`
and `pakeToApakeStaticProtocol_polyBounded`: `fpakeBundle` party calls are pure, `froBits` draws at
most once, and `fpakeBundle` backdoor calls draw at most `3` times). -/
theorem pakeToApakeLocal_isBounded_three (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
      (pakeToApakeSubProtocols outLen keyLen kcLen) κ C).IsBounded 3 := by
  let subCost : ℕ ⊕ (Σ j : Fin 2, (Fin 2 × pakeToApakeSubIn j) ⊕
      RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j)) → ℕ
    | .inl _ | .inr ⟨_, .inl _⟩ => 1
    | .inr ⟨_, .inr _⟩ => 3
  have hhyb : (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen κ C).IsBounded 2 := by
    simpa only [Polynomial.eval_ofNat] using
      pakeToApakeLocalHybrid_polyBounded allowEnvCompromise saltLen keyLen κ C
  have hlift {α : Type} {p : ProbOracleComp
      (hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut) α}
      (hp : OracleComp.IsQueryBounded p 2) :
      OracleComp.IsCostBounded subCost (liftHetMultiParty
        (NQ := fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
        (NR := fun j => RoutedNetR (pakeToApakeSubOut j) (pakeToApakeSubBackR j)) p) 3 :=
    (OracleComp.IsCostBounded.interpret (cost := fun _ => 1) (cost' := subCost)
      (fun
        | Sum.inl k => OracleComp.IsCostBounded.query (cost := subCost) (Sum.inl k)
        | Sum.inr c => OracleComp.IsCostBounded.query (cost := subCost)
            (Sum.inr ⟨c.session, Sum.inl (c.party, c.input)⟩)) hp).mono (by omega)
  have hsub (j : Fin 2) : (corruptRouter C
      (pakeToApakeSubProtocols outLen keyLen kcLen j κ C)).IsBounded 3 :=
    isBounded_routeCorrupt C (by
      simpa only [Polynomial.eval_C] using
        pakeToApakeSubProtocols_polyBounded outLen keyLen kcLen j κ C)
  have hro : (corruptRouter C ((froBits outLen).toProtocol κ C)).IsBounded 1 :=
    isBounded_routeCorrupt C (by
      simpa only [Polynomial.eval_one] using froBits_polyBounded outLen κ C)
  refine ⟨?_, fun q ⟨sH, sR⟩ => ?_⟩
  · simp only [composeHetFamily, pkgComposeHetFamily, Machine.comp, pkgMultiHybridWrap,
      hetSessionRouter, SSP.parFinDep, OracleComp.pi_succ, OracleComp.pi_zero,
      pakeToApakeLocalHybrid, pakeToApakeCore, corruptRouter, pakeToApakeSubProtocols,
      pakeToApakeSubFuncs, IdealFunctionality.toProtocol, fpakeBundle, fpake, froBits, fro,
      map_pure, pure_bind]
    exact .pure _ 3
  · have hwrap : OracleComp.IsCostBounded subCost
        (((pkgMultiHybridWrap (hetReplyPkg 2 pakeToApakeSubOut pakeToApakeSubBackR).inj
          (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen κ C)).handle q).run sH) 3 := by
      rcases q with p | (nq | ⟨j, sq⟩)
      · exact hlift (hhyb.2 (.inl p) sH)
      · exact hlift ((hhyb.2 (.inr nq) sH).bind fun _ => .pure _ 0)
      · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query (cost := subCost)
            (Sum.inr ⟨j, Sum.inr sq⟩))).bind fun _ => .pure _ 0
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.run_interpret (cost := subCost) (fun q' s' => ?_) hwrap sR)
    rcases q' with k | ⟨j, ⟨i, x⟩ | rq⟩
    · change OracleComp.IsQueryBounded
        ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s') 1
      rw [StateT.run_lift, bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (Machine.isQueryBounded_sample (.query k))
    · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      fin_cases j
      · by_cases hi : i ∈ C
        · rw [corruptRouter_handle_inl_of_mem _ _ hi]
          exact .pure _ 1
        · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
          exact Machine.isQueryBounded_sample (.pure _ 1)
      · exact hro.2 (.inl (i, x)) (s' 1)
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((hsub j).2 (.inr rq) (s' j))

/-- Exact per-activation external-query characterization of `pakeToApakeSim` across all
`C : Finset (Fin 2)` (quantifying over all `PAKEtoAPAKESimState`, including unreachable ones). -/
theorem pakeToApakeSim_isExtQueryBounded_iff (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q : ℕ) :
    (pakeToApakeSim saltLen outLen keyLen kcLen κ C).IsExtQueryBounded q ↔ 3 ≤ q :=
  ⟨fun h => by
    by_contra hlt
    exact not_isExtQueryBounded_two_pakeToApakeSim saltLen outLen keyLen kcLen κ C
      (h.mono (by omega)),
   (pakeToApakeSim_isExtQueryBounded_three saltLen outLen keyLen kcLen κ C).mono⟩

/-- `pakeToApakeSimClean` inherits the total-call budget `7` of `pakeToApakeSim`. -/
theorem pakeToApakeSimClean_isBounded_seven (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) : (pakeToApakeSimClean saltLen outLen keyLen kcLen κ C).IsBounded 7 :=
  ⟨(pakeToApakeSim_isBounded_seven saltLen outLen keyLen kcLen κ C).1,
   fun q s => (pakeToApakeSim_isBounded_seven saltLen outLen keyLen kcLen κ C).2 q
     (cleanSimState saltLen outLen κ s)⟩

/-- Exact per-activation external-query characterization of the sanitized simulator
`pakeToApakeSimClean` across all `C : Finset (Fin 2)`. -/
theorem pakeToApakeSimClean_isExtQueryBounded_iff (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q : ℕ) :
    (pakeToApakeSimClean saltLen outLen keyLen kcLen κ C).IsExtQueryBounded q ↔ 3 ≤ q := by
  refine ⟨fun h => ?_, fun hq rq s =>
    (pakeToApakeSim_isExtQueryBounded_three saltLen outLen keyLen kcLen κ C rq
      (cleanSimState saltLen outLen κ s)).mono hq⟩
  by_contra hlt
  let cr : SimClientRec :=
    { uid := ⟨[]⟩, salt := [], pakeStatus := .fresh,
      pakeBundle := some { key := [], kcS := [], kcC := [] } }
  let s₀ : PAKEtoAPAKESimState :=
    { secParam := κ, serverCorrupt := false, clientCorrupt := false,
      clientSessions := [(⟨[]⟩, cr)] }
  have hs := (h (.inr (.outer (.deliverServerConfirm ⟨[]⟩ []))) s₀).mono (show q ≤ 2 by omega)
  simp only [pakeToApakeSimClean, cleanSimState, pakeToApakeSim, simHandleOuterNet,
    simEnsureServer, queryIdealBackdoor, StateT.run, PAKEtoAPAKESimState.getClient,
    PAKEtoAPAKESimState.getServer, PAKEtoAPAKESimState.setClient, s₀, cr, List.map_nil,
    List.lookup_cons, List.lookup_nil, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    bind_assoc, pure_bind] at hs
  have hpeel {α : Type} {rq : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))}
      {k : APAKEIdealNetSpec rq → ProbOracleComp APAKEIdealNetSpec α} {n : ℕ}
      (hb : ProbOracleComp.IsQueryBounded (ProbOracleComp.query rq >>= k) n)
      (r : APAKEIdealNetSpec rq) : 1 ≤ n ∧ ProbOracleComp.IsQueryBounded (k r) (n - 1) :=
    ⟨(OracleComp.IsCostBounded.liftBind_iff.mp hb).1,
      (OracleComp.IsCostBounded.liftBind_iff.mp hb).2 r⟩
  have h1 := (hpeel hs (.inr (.sessionList [({ party := 0, sid := ⟨[]⟩ },
    { uid := ⟨[]⟩, status := .fresh, completed := false })]))).2
  simp only [simEnsureFile, queryIdealBackdoor, PAKEtoAPAKESimState.getFile,
    PAKEtoAPAKESimState.flushServerKeys, PAKEtoAPAKESimState.addPakeKey, List.foldl_cons,
    List.foldl_nil, List.lookup_cons, List.lookup_nil, List.not_mem_nil, beq_self_eq_true,
    ↓reduceIte, bind_assoc, pure_bind] at h1
  have h2 := (hpeel h1 (.inr (.fileStatus none))).2
  simp only [pure_bind] at h2
  exact absurd (hpeel h2 (.inr (.keyDelivered none))).1 (by omega)

private theorem simClean_ext3 (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (pakeToApakeSimClean saltLen outLen keyLen kcLen κ C).IsExtQueryBounded 3 :=
  (pakeToApakeSimClean_isExtQueryBounded_iff saltLen outLen keyLen kcLen κ C 3).mpr le_rfl

section Runs

variable (allowEnvCompromise : Bool) (saltLen outLen keyLen kcLen : ℕ → ℕ) {AdvQ AdvR : Type}
  {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
    PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR}
  {C : Finset (Fin 2)} {Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) AdvQ AdvR}
  {ZD : Environment 2 APAKEInput (APAKEOutput (List Bool))
    (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)}
  {κ bZ tA tZ fuel : ℕ} {z : List Bool}

/-- Reachable-run sampling-call budget for a `fuel`-step typed-push run of the composed local
`PAKE-to-aPAKE` protocol (`false` = `pakeToApakeStaticProtocol`, `true` =
`pakeToApakeLocalProtocol`), using the tightened `3`-call protocol budget. -/
theorem isQueryBounded_run_pakeToApakeLocal_typedPush (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen
        keyLen) (pakeToApakeSubProtocols outLen keyLen kcLen)) A C Z κ) z fuel).IsQueryBounded
      (tA + 3 + fuel * max tZ (max tA 3)) :=
  isQueryBounded_run_ucTypedPushSystem
    (pakeToApakeLocal_isBounded_three allowEnvCompromise saltLen outLen keyLen kcLen κ C)
    hA hZ fuel

/-- Reachable-run sampling-call budget for `selectFapake` with direct `pakeToApakeSim` and with
sanitized `pakeToApakeSimClean`. -/
theorem isQueryBounded_run_selectFapake_sim_typedPush
    (hZ : OracleComp.IsQueryBounded (ZD κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
        (pakeToApakeSim saltLen outLen keyLen kcLen) C ZD κ) z fuel).IsQueryBounded
      (8 + fuel * max tZ 7) ∧
    (run (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
        (pakeToApakeSimClean saltLen outLen keyLen kcLen) C ZD κ) z fuel).IsQueryBounded
      (8 + fuel * max tZ 7) :=
  ⟨by simpa only [show 7 + 1 = 8 from rfl, show max 7 1 = 7 from rfl] using
      isQueryBounded_run_ucTypedPushSystem (selectFapake_isBounded allowEnvCompromise keyLen κ C)
        (pakeToApakeSim_isBounded_seven saltLen outLen keyLen kcLen κ C) hZ fuel,
   by simpa only [show 7 + 1 = 8 from rfl, show max 7 1 = 7 from rfl] using
      isQueryBounded_run_ucTypedPushSystem (selectFapake_isBounded allowEnvCompromise keyLen κ C)
        (pakeToApakeSimClean_isBounded_seven saltLen outLen keyLen kcLen κ C) hZ fuel⟩

/-- Reachable-run sampling-call budget for `selectFapake` with `compSim` over `pakeToApakeSim` and
over `pakeToApakeSimClean`. -/
theorem isQueryBounded_run_selectFapake_compSim_typedPush (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
        (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) C Z κ) z fuel).IsQueryBounded
      (ucCompSimBound 7 tA + 1 + fuel * max tZ (ucCompSimBound 7 tA)) ∧
    (run (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
        (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) C Z κ) z fuel).IsQueryBounded
      (ucCompSimBound 7 tA + 1 + fuel * max tZ (ucCompSimBound 7 tA)) := by
  have hm : max (tA * (7 + 1) + 7) 1 = tA * (7 + 1) + 7 := max_eq_left (by omega)
  have hF := selectFapake_isBounded allowEnvCompromise keyLen κ C
  refine ⟨?_, ?_⟩
  · have h := isQueryBounded_run_ucTypedPushSystem
      (A := compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) hF
      (hA.comp (pakeToApakeSim_isBounded_seven saltLen outLen keyLen kcLen κ C)) hZ fuel
    rwa [hm] at h
  · have h := isQueryBounded_run_ucTypedPushSystem
      (A := compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) hF
      (hA.comp (pakeToApakeSimClean_isBounded_seven saltLen outLen keyLen kcLen κ C)) hZ fuel
    rwa [hm] at h

/-- Zero timeout probability for `selectFapake` with direct `pakeToApakeSim` and
`pakeToApakeSimClean` once `ucPullBridgeFuel bZ 3 ≤ fuel`. -/
theorem eval_run_selectFapake_sim_typedPush_none_eq_zero
    (hZ : ProbOracleComp.IsQueryBounded (ZD κ z) bZ) (hfuel : ucPullBridgeFuel bZ 3 ≤ fuel) :
    (run (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
        (pakeToApakeSim saltLen outLen keyLen kcLen) C ZD κ) z fuel).eval none = 0 ∧
    (run (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
        (pakeToApakeSimClean saltLen outLen keyLen kcLen) C ZD κ) z fuel).eval none = 0 :=
  ⟨eval_run_ucTypedPushSystem_none_eq_zero _ _ C ZD κ z hZ
      (pakeToApakeSim_isExtQueryBounded_three _ _ _ _ κ C) hfuel,
   eval_run_ucTypedPushSystem_none_eq_zero _ _ C ZD κ z hZ
      (simClean_ext3 _ _ _ _ κ C) hfuel⟩

/-- Zero timeout probability for `selectFapake` with `compSim` over `pakeToApakeSim` and
`pakeToApakeSimClean` once `ucPullBridgeFuel bZ (tA * 3) ≤ fuel`. -/
theorem eval_run_selectFapake_compSim_typedPush_none_eq_zero
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ (tA * 3) ≤ fuel) :
    (run (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
        (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) C Z κ) z fuel).eval none = 0 ∧
    (run (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
        (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) C Z κ)
        z fuel).eval none = 0 :=
  ⟨eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
      (hA.comp (pakeToApakeSim_isExtQueryBounded_three _ _ _ _ κ C)) hfuel,
   eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
      (hA.comp (simClean_ext3 _ _ _ _ κ C)) hfuel⟩

/-- Exact `PMF (Option Bool)` equality between `compSim (pakeToApakeSimClean ...) A` and
`compSim (pakeToApakeSim ...) A` in `ucTypedPushSystem` for every ideal protocol `F` once
`ucPullBridgeFuel bZ (tA * 3) ≤ fuel`. -/
theorem eval_run_pakeToApakeSimClean_typedPush_eq
    (F : UC.Protocol 2 APAKEInput (APAKEOutput (List Bool)) (APAKEBackQ (List Bool)) APAKEBackR)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ (tA * 3) ≤ fuel) :
    (run (ucTypedPushSystem F (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A)
        C Z κ) z fuel).eval =
      (run (ucTypedPushSystem F (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A)
        C Z κ) z fuel).eval := by
  rw [eval_run_ucTypedPushSystem F (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A)
      C Z κ z hZ (hA.comp (simClean_ext3 _ _ _ _ κ C)) hfuel,
    eval_run_ucTypedPushSystem F (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A)
      C Z κ z hZ (hA.comp (pakeToApakeSim_isExtQueryBounded_three _ _ _ _ κ C)) hfuel,
    exec_compSim, exec_compSim, eval_exec_pakeToApakeSimClean_eq]

end Runs

/-! ### 2. Concrete `ucTypedPushGame` realization and honest-run completeness -/

section ConcreteRealize

variable {Resource : Type*} (saltLen outLen keyLen kcLen : ℕ → ℕ)
  {fuel₁ fuel₂ : ℕ → List Bool → ℕ}

/-- Concrete external-query-only dummy-adversary lift of `pakeToApakeStaticProtocol` realizing
`fapakeStaticUniform` (private coins of `Z` are uncharged), with real fuel
`ucPullBridgeFuel (bZ κ r) 1` and ideal fuel `ucPullBridgeFuel (bZ κ r) 3`. -/
theorem pakeToApakeStatic_typedPush_dummy_indistinguishableWithin
    {Within : ℕ → Resource → UCTest 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) → Prop}
    {bZ : ℕ → Resource → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 3 ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
        (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fapakeStaticUniform keyLen).toProtocol
        (pakeToApakeSim saltLen outLen keyLen kcLen) fuel₂)
      Within (fun κ r => pakeToApakeLocalDummyError saltLen outLen kcLen (bZ κ r) κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => advantage_pakeToApakeStatic_dummy_le saltLen outLen keyLen kcLen
      test.corrupted test.env κ test.aux (hZ κ r test hw))
    (fun κ r test hw => ⟨bZ κ r, 1, hZ κ r test hw, Machine.isExtQueryBounded_id _,
      hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨bZ κ r, 3, hZ κ r test hw,
      pakeToApakeSim_isExtQueryBounded_three _ _ _ _ κ test.corrupted, hfuel₂ κ r test hw⟩)

/-- Concrete dummy-adversary lift of `pakeToApakeLocalProtocol` against unmodified `fapakeUniform`
across all `C` for `NoCompromiseLocalEnv` environments (external-query-only `bZ`). -/
theorem pakeToApakeLocal_typedPush_noCompromise_dummy_indistinguishableWithin
    {Within : ℕ → Resource → UCTest 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) → Prop}
    {bZ : ℕ → Resource → ℕ}
    (hW : ∀ κ r test, Within κ r test →
      NoCompromiseLocalEnv test.env ∧ ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 3 ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
        (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fapakeUniform keyLen).toProtocol
        (pakeToApakeSim saltLen outLen keyLen kcLen) fuel₂)
      Within (fun κ r => pakeToApakeLocalDummyError saltLen outLen kcLen (bZ κ r) κ) :=
  ucTypedPushGame_indistinguishableWithin
    ((pakeToApakeLocal_noCompromise_dummy_indistinguishableWithin
      saltLen outLen keyLen kcLen).of_within bZ hW)
    (fun κ r test hw => ⟨bZ κ r, 1, (hW κ r test hw).2, Machine.isExtQueryBounded_id _,
      hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨bZ κ r, 3, (hW κ r test hw).2,
      pakeToApakeSim_isExtQueryBounded_three _ _ _ _ κ test.corrupted, hfuel₂ κ r test hw⟩)

variable {AdvQ AdvR : Type}
  (A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
    PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR)
  {Within : ℕ → Resource → UCTest 2 APAKEInput (APAKEOutput (List Bool)) AdvQ AdvR → Prop}

/-- Tight external-query general-adversary lift of `pakeToApakeStaticProtocol` realizing
`fapakeStaticUniform`: private coins of `A` and `Z` are uncharged, `compSim` makes at most
`qA κ * 3` external queries per activation, and ideal fuel scales by `qA κ * 3`. -/
theorem pakeToApakeStatic_typedPush_indistinguishableWithin_ext
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsExtQueryBounded (qA κ)) {bZ : ℕ → Resource → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (qA κ * 3) ≤ fuel₂ κ test.aux) :
    (∀ κ C, (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A κ C).IsExtQueryBounded
        (qA κ * 3)) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen) A fuel₁)
        (ucTypedPushGame (fapakeStaticUniform keyLen).toProtocol
          (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) fuel₂)
        Within (fun κ r =>
          pakeToApakeLocalDummyError saltLen outLen kcLen (max (qA κ) 1 * bZ κ r) κ) := by
  obtain ⟨hS, hInd⟩ :=
    pakeToApakeStatic_indistinguishableWithin_ext saltLen outLen keyLen kcLen A qA hA
  exact ⟨hS, ucTypedPushGame_indistinguishableWithin (hInd.of_within bZ hZ)
    (fun κ r test hw => ⟨bZ κ r, qA κ, hZ κ r test hw, hA κ test.corrupted, hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨bZ κ r, qA κ * 3, hZ κ r test hw, hS κ test.corrupted,
      hfuel₂ κ r test hw⟩)⟩

/-- Total-call general-adversary lift of `pakeToApakeStaticProtocol` pairing the `ucCompSimBound 7`
total-call simulator certificate with the tighter `qA κ * 3` ideal fuel and `max (qA κ) 1 * qZ`
absorbed query count (via `Machine.IsBounded.isExtQueryBounded`). -/
theorem pakeToApakeStatic_typedPush_indistinguishableWithin
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) {qZ : ℕ → Resource → ℕ}
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (qZ κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (qZ κ r) (qA κ * 3) ≤ fuel₂ κ test.aux) :
    (∀ κ C, (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A κ C).IsBounded
        (ucCompSimBound 7 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen) A fuel₁)
        (ucTypedPushGame (fapakeStaticUniform keyLen).toProtocol
          (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) fuel₂)
        Within (fun κ r =>
          pakeToApakeLocalDummyError saltLen outLen kcLen (max (qA κ) 1 * qZ κ r) κ) :=
  ⟨fun κ C => (hA κ C).comp (pakeToApakeSim_isBounded_seven saltLen outLen keyLen kcLen κ C),
   (pakeToApakeStatic_typedPush_indistinguishableWithin_ext saltLen outLen keyLen kcLen A
     (fun κ C => (hA κ C).isExtQueryBounded)
     (fun κ r test hw => ext_of_total (hW κ r test hw)) hfuel₁ hfuel₂).2⟩

/-- Exact zero-error embedded typed-push realization at `C = {0, 1}` for both compromise modes
(`true` = `pakeToApakeLocalProtocol` vs. `fapakeUniform`, `false` = `pakeToApakeStaticProtocol` vs.
`fapakeStaticUniform`), needing only external-query bounds at `{0, 1}`. -/
theorem pakeToApake_typedPush_corruptBoth_indistinguishableWithin (allowEnvCompromise : Bool)
    {tA : ℕ → ℕ} {bZ : ℕ → Resource → ℕ}
    (hC : ∀ κ r test, Within κ r test → test.corrupted = {0, 1})
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hA : ∀ κ, (A κ {0, 1}).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (tA κ * 3) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen)) A fuel₁)
      (ucTypedPushGame (selectFapake allowEnvCompromise keyLen).toProtocol
        (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) fuel₂)
      Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    ((pakeToApake_corruptBoth_indistinguishableWithin saltLen outLen keyLen kcLen
      allowEnvCompromise A).of_within (fun _ _ => ()) hC)
    (fun κ r test hw => ⟨bZ κ r, tA κ, hZ κ r test hw, hC κ r test hw ▸ hA κ, hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨bZ κ r, tA κ * 3, hZ κ r test hw,
      (hC κ r test hw ▸ hA κ).comp
        (pakeToApakeSim_isExtQueryBounded_three _ _ _ _ κ test.corrupted),
      hfuel₂ κ r test hw⟩)

/-- Concrete general-adversary lift of `pakeToApakeLocalProtocol` against unmodified `fapakeUniform`
for every server-corrupted set `0 ∈ C` (`{0}` and `{0, 1}`), with external-query-only budgets. -/
theorem pakeToApakeLocal_typedPush_serverCorrupt_indistinguishableWithin
    {qA : ℕ → ℕ} (hA : ∀ κ C, (0 : Fin 2) ∈ C → (A κ C).IsExtQueryBounded (qA κ))
    {bZ : ℕ → Resource → ℕ}
    (hW : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∈ test.corrupted ∧ ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (qA κ * 3) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen) A fuel₁)
      (ucTypedPushGame (fapakeUniform keyLen).toProtocol
        (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) fuel₂)
      Within (fun κ r =>
        pakeToApakeLocalDummyError saltLen outLen kcLen (max (qA κ) 1 * bZ κ r) κ) :=
  ucTypedPushGame_indistinguishableWithin
    ((pakeToApakeLocal_serverCorrupt_indistinguishableWithin
      saltLen outLen keyLen kcLen A qA hA).of_within bZ hW)
    (fun κ r test hw => ⟨bZ κ r, qA κ, (hW κ r test hw).2,
      hA κ test.corrupted (hW κ r test hw).1, hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨bZ κ r, qA κ * 3, (hW κ r test hw).2,
      (hA κ test.corrupted (hW κ r test hw).1).comp
        (pakeToApakeSim_isExtQueryBounded_three _ _ _ _ κ test.corrupted),
      hfuel₂ κ r test hw⟩)

end ConcreteRealize

private theorem honestCompleteEnv_cost (uid : APAKEUserId) (sid : PAKESessionId) (pw : List Bool)
    (cS cP cA κ : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => cS) (Sum.elim (fun _ => cP) (fun _ => cA)))
      (pakeToApakeHonestCompleteEnv uid sid pw κ z) (5 * cP + 9 * cA) := by
  let cost : ℕ ⊕ ((Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ) → ℕ :=
    Sum.elim (fun _ => cS) (Sum.elim (fun _ => cP) (fun _ => cA))
  have hq {q m} {k : PAKEtoAPAKELocalExecSpec q → ProbOracleComp PAKEtoAPAKELocalExecSpec Bool}
      (hk : ∀ r, OracleComp.IsCostBounded cost (k r) m) :
      OracleComp.IsCostBounded cost (ProbOracleComp.query q >>= k) (cost (.inr q) + m) :=
    (OracleComp.IsCostBounded.query (cost := cost) (.inr q)).bind hk
  have h : OracleComp.IsCostBounded cost (pakeToApakeHonestCompleteEnv uid sid pw κ z)
      (cP + (cA + (cP + (cA + (cP + (cA + (cA + (cA + (cA + (cA +
        (cA + (cA + (cP + (cP + 0)))))))))))))) := by
    unfold pakeToApakeHonestCompleteEnv
    refine hq fun _ => hq fun _ => hq fun _ => hq fun _ => ?_
    split
    · refine hq fun _ => hq fun _ => hq fun _ => hq fun _ => hq fun _ => hq fun _ => ?_
      split
      · exact hq fun _ => hq fun _ => hq fun _ => hq fun _ => .pure _ 0
      · exact .pure _ _
    · exact .pure _ _
  exact h.mono (by omega)

/-- `pakeToApakeHonestCompleteEnv` makes at most `14` total calls (`5` party and `9` adversary
queries, `0` private coin draws). -/
theorem pakeToApakeHonestCompleteEnv_isQueryBounded (uid : APAKEUserId) (sid : PAKESessionId)
    (pw : List Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (pakeToApakeHonestCompleteEnv uid sid pw κ z) 14 :=
  (honestCompleteEnv_cost uid sid pw 1 1 1 κ z).of_le fun
    | .inl _ | .inr (.inl _) | .inr (.inr _) => le_rfl

/-- Honest-run completion in `ucTypedPushSystem` at `47` scheduler steps (`5 * 2 + 9 * 4 + 1`,
tightening `ucPullBridgeFuel 14 1 = 57` by `10` steps): at `C = ∅`, for both compromise modes and
every `(uid, sid, pw)`, `pakeToApakeHonestCompleteEnv` outputs `some true` (matching non-abort keys,
zero timeout) for every `47 ≤ fuel`. The matching `fuel ≤ 46` timeout is
`pakeToApakeLocal_typedPush_honest_complete_eq_none` in `TypedPushSeparations.lean`. -/
theorem pakeToApakeLocal_typedPush_honest_complete (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (uid : APAKEUserId) (sid : PAKESessionId)
    (pw : List Bool) (κ : ℕ) (z : List Bool) {fuel : ℕ} (hfuel : 47 ≤ fuel) :
    (run (ucTypedPushSystem
      (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen))
      (dummyAdversary 2 _ _) ∅ (pakeToApakeHonestCompleteEnv uid sid pw) κ) z fuel).eval =
      PMF.pure (some true) := by
  rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 2 _ _) ∅ _ κ z
      (honestCompleteEnv_cost uid sid pw 0 2 4 κ z) (Machine.isExtQueryBounded_id _) hfuel,
    eval_exec_pakeToApakeLocal_honest_complete, PMF.pure_map]

/-! ### 3. Asymptotic call-bounded, `Profile.execCut`, and closed strict-PPT output-law lifts -/

section Asymptotic

/-- Asymptotic call-bounded statistical embedded typed-push lift of `pakeToApakeStaticProtocol`
realizing `fapakeStaticUniform` (simulator budget `pA * 8 + 7`, negligible error
`pakeToApakeLocalError`, tight ideal fuel `ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * 3)`). -/
theorem pakeToApakeStatic_typedPush_callBounded {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltLen κ) (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outLen κ)
    (hKc : ∀ᶠ κ in Filter.atTop, κ ≤ kcLen κ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A).PolyBounded (pA * 8 + 7) ∧
      ∀ pZ : Polynomial ℕ, Negligible (pakeToApakeLocalError saltLen outLen kcLen pA pZ) ∧
        ∀ (C : Finset (Fin 2)) (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) AdvQ AdvR),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ},
            ucPullBridgeFuel (pZ.eval κ) (pA.eval κ) ≤ fuel₁ →
            ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * 3) ≤ fuel₂ →
            Game.advantage
              (exec (ucTypedPushSystem (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
                A C Z κ) z fuel₁).eval
              (exec (ucTypedPushSystem (fapakeStaticUniform keyLen).toProtocol
                (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) C Z κ) z fuel₂).eval ≤
              pakeToApakeLocalError saltLen outLen kcLen pA pZ κ := by
  refine ⟨?_, fun pZ => ⟨negligible_pakeToApakeLocalDummyError hSalt hOut hKc (absorbPoly pZ pA),
    fun C Z hZ κ z _ _ hf1 hf2 => ?_⟩⟩
  · simpa only [map_ofNat, show (7 : Polynomial ℕ) + 1 = 8 by norm_num] using
      compSim_polyBounded (pakeToApakeSim_polyBounded saltLen outLen keyLen kcLen) hA
  · rw [eval_exec_ucTypedPushSystem _ A C Z κ z (ext_of_total (hZ κ z))
        (hA κ C).isExtQueryBounded hf1,
      eval_exec_ucTypedPushSystem _ (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A)
        C Z κ z (ext_of_total (hZ κ z))
        ((hA κ C).isExtQueryBounded.comp
          (pakeToApakeSim_isExtQueryBounded_three _ _ _ _ κ C)) hf2]
    have hbd := (pakeToApakeStatic_indistinguishableWithin saltLen outLen keyLen kcLen A
      (fun k => pA.eval k) hA).2 κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)
    simpa only [ucGame, pakeToApakeLocalError, eval_absorbPoly, ucAbsorbBound] using hbd

section ExecCutLifts

variable {saltLen outLen keyLen kcLen : ℕ → ℕ}
  (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
  (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltLen κ) (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outLen κ)
  (hKc : ∀ᶠ κ in Filter.atTop, κ ≤ kcLen κ)
include hP hSalt hOut hKc

/-- `Profile.execCut`-hardened dummy-adversary lift of `pakeToApakeStaticProtocol` into
`ucTypedPushSystem` via `pakeToApakeSimClean` across all `C : Finset (Fin 2)` (no lower bound on
`keyLen`). -/
theorem pakeToApakeStatic_typedPush_dummy_execCut :
    (pakeToApakeExecCutTarget keyLen pakeToApakeRealNetPort).Eligible pakeToApakeRealNetPort
        (pakeToApakeSimClean saltLen outLen keyLen kcLen) ∧
      ∀ C Z, (pakeToApakeExecCutSource pakeToApakeRealNetPort).Tests apakePartyPort
          pakeToApakeRealNetPort (dummyAdversary 2 _ _) C Z →
        (pakeToApakeExecCutTarget keyLen pakeToApakeRealNetPort).Tests apakePartyPort
            pakeToApakeRealNetPort (pakeToApakeSimClean saltLen outLen keyLen kcLen) C Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) 3 ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => exec (ucTypedPushSystem
                (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
                (dummyAdversary 2 _ _) C Z κ) z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem (fapakeStaticUniform keyLen).toProtocol
                (pakeToApakeSimClean saltLen outLen keyLen kcLen) C Z κ) z (fuel₂ κ z)) := by
  have hw := pakeToApakeStatic_execCut_dummy_witness hP hSalt hOut hKc
  exact ⟨hw.eligible, fun C Z hZ => ⟨hw.carry C Z hZ, fun hZb hf1 hf2 =>
    typedPush_of_close_two_fuel (hw.close C Z hZ) hZb (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => simClean_ext3 _ _ _ _ κ C) hf1 hf2⟩⟩

/-- `Profile.execCut`-hardened admissible-adversary lift of `pakeToApakeStaticProtocol` into
`ucTypedPushSystem` via `compSim (pakeToApakeSimClean ...) A` across all `C : Finset (Fin 2)`. -/
theorem pakeToApakeStatic_typedPush_execCut {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R}
    (hA : (pakeToApakeExecCutSource control).Eligible control A) :
    (pakeToApakeExecCutTarget keyLen control).Eligible control
        (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) ∧
      ∀ C Z, (pakeToApakeExecCutSource control).Tests apakePartyPort control A C Z →
        (pakeToApakeExecCutTarget keyLen control).Tests apakePartyPort control
            (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) C Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 3) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => exec (ucTypedPushSystem
                (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen) A C Z κ) z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem (fapakeStaticUniform keyLen).toProtocol
                (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) C Z κ)
                z (fuel₂ κ z)) := by
  have hw := pakeToApakeStatic_execCut_witness hP hSalt hOut hKc control hA
  exact ⟨hw.eligible, fun C Z hZ => ⟨hw.carry C Z hZ, fun hZb hAb hf1 hf2 =>
    typedPush_of_close_two_fuel (hw.close C Z hZ) hZb hAb
      (fun κ => (hAb κ).comp (simClean_ext3 _ _ _ _ κ C)) hf1 hf2⟩⟩

/-- `Profile.execCut`-hardened corrupt-server (`0 ∈ C`) dummy-adversary lift of
`pakeToApakeLocalProtocol` directly against unmodified `fapakeUniform`. -/
theorem pakeToApakeLocal_typedPush_corruptServer_dummy_execCut :
    (fapakeExecCutTarget keyLen pakeToApakeRealNetPort).Eligible pakeToApakeRealNetPort
        (pakeToApakeSimClean saltLen outLen keyLen kcLen) ∧
      ∀ C Z, (pakeToApakeCorruptServerExecCutSource pakeToApakeRealNetPort).Tests apakePartyPort
          pakeToApakeRealNetPort (dummyAdversary 2 _ _) C Z →
        (fapakeExecCutTarget keyLen pakeToApakeRealNetPort).Tests apakePartyPort
            pakeToApakeRealNetPort (pakeToApakeSimClean saltLen outLen keyLen kcLen) C Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) 3 ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => exec (ucTypedPushSystem
                (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
                (dummyAdversary 2 _ _) C Z κ) z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem (fapakeUniform keyLen).toProtocol
                (pakeToApakeSimClean saltLen outLen keyLen kcLen) C Z κ) z (fuel₂ κ z)) := by
  have hw := pakeToApakeLocal_execCut_corruptServer_dummy_witness hP hSalt hOut hKc
  exact ⟨hw.eligible, fun C Z hZ => ⟨hw.carry C Z hZ, fun hZb hf1 hf2 =>
    typedPush_of_close_two_fuel (hw.close C Z hZ) hZb (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => simClean_ext3 _ _ _ _ κ C) hf1 hf2⟩⟩

/-- `Profile.execCut`-hardened corrupt-server (`0 ∈ C`) admissible-adversary lift of
`pakeToApakeLocalProtocol` directly against unmodified `fapakeUniform`. -/
theorem pakeToApakeLocal_typedPush_corruptServer_execCut {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R}
    (hA : (pakeToApakeCorruptServerExecCutSource control).Eligible control A) :
    (fapakeExecCutTarget keyLen control).Eligible control
        (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) ∧
      ∀ C Z, (pakeToApakeCorruptServerExecCutSource control).Tests apakePartyPort control A C Z →
        (fapakeExecCutTarget keyLen control).Tests apakePartyPort control
            (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) C Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 3) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => exec (ucTypedPushSystem
                (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen) A C Z κ) z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem (fapakeUniform keyLen).toProtocol
                (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) C Z κ)
                z (fuel₂ κ z)) := by
  have hw := pakeToApakeLocal_execCut_corruptServer_witness hP hSalt hOut hKc control hA
  exact ⟨hw.eligible, fun C Z hZ => ⟨hw.carry C Z hZ, fun hZb hAb hf1 hf2 =>
    typedPush_of_close_two_fuel (hw.close C Z hZ) hZb hAb
      (fun κ => (hAb κ).comp (simClean_ext3 _ _ _ _ κ C)) hf1 hf2⟩⟩

end ExecCutLifts

section OutputPPT

/-- Steadiness-free closed strict-PPT output law for the fueled ideal `selectFapake` run with any
strict-PPT, external-query-bounded simulator `S` (no `AdversaryRequestCostBounded` on `S`, no
lower bound on `keyLen`). -/
theorem isPPT_ideal_exec_selectFapake_typedPush_of_cost (allowEnvCompromise : Bool)
    {keyLen : ℕ → ℕ} (hKey : ComputableInPolyTime keyLen encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR Q R}
    (hS : S.IsPPT apakeIdealNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT apakePartyPort control) (hZ_cost : HasPolyRequestCost apakePartyPort control Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tS : ℕ → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hSb : ∀ κ, (S κ C).IsExtQueryBounded (tS κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol S C Z κ)
        z (fuel κ z) :=
  (isPPT_ideal_exec_selectFapake_of_cost allowEnvCompromise hKey control hS C hZ hZ_cost).congr
    fun κ z => (eval_exec_ucTypedPushSystem _ S C Z κ z (hZb κ z) (hSb κ) (hfuel κ z)).symm

section WithAdv

variable (allowEnvCompromise : Bool) {saltLen outLen keyLen kcLen : ℕ → ℕ}
  (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
  {Q R : Type} (control : WordPort Q R)
  {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
    PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R}
  (hA : A.IsPPT pakeToApakeRealNetPort control)
  (hA_cost : AdversaryRequestCostBounded pakeToApakeRealNetPort control A) (C : Finset (Fin 2))
  {Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R}
  (hZ : Z.IsPPT apakePartyPort control) (hZ_cost : HasPolyRequestCost apakePartyPort control Z)
  {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
  (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
  (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
include hP hA hA_cost hZ hZ_cost hZb hAb

/-- Steadiness-free closed strict-PPT output law for the fueled real run of the composed local
`PAKE-to-aPAKE` protocol (real-only fuel `ucPullBridgeFuel (bZ κ z) (tA κ)`, no length lower
bounds). -/
theorem isPPT_real_exec_pakeToApake_typedPush_of_cost
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen
        keyLen) (pakeToApakeSubProtocols outLen keyLen kcLen)) A C Z κ) z (fuel κ z) :=
  (isPPT_real_exec_pakeToApake_of_cost allowEnvCompromise hP control hA hA_cost C hZ hZ_cost).congr
    fun κ z => (eval_exec_ucTypedPushSystem _ A C Z κ z (hZb κ z) (hAb κ) (hfuel κ z)).symm

/-- Steadiness-free closed strict-PPT output laws for the fueled ideal `selectFapake` runs with
both `compSim (pakeToApakeSimClean ...) A` and unsanitized `compSim (pakeToApakeSim ...) A`. -/
theorem isPPT_ideal_exec_pakeToApake_typedPush_of_cost
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 3) ≤ fuel κ z) :
    IsPPT encBool (fun κ z =>
      exec (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
        (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) C Z κ) z (fuel κ z)) ∧
    IsPPT encBool (fun κ z =>
      exec (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
        (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) C Z κ) z (fuel κ z)) :=
  ⟨(isPPT_ideal_exec_pakeToApake_of_cost allowEnvCompromise hP control hA hA_cost C hZ
      hZ_cost).congr fun κ z => (eval_exec_ucTypedPushSystem _
        (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A) C Z κ z (hZb κ z)
        ((hAb κ).comp (simClean_ext3 _ _ _ _ κ C)) (hfuel κ z)).symm,
   (isPPT_ideal_exec_pakeToApakeSim_of_cost allowEnvCompromise hP control hA hA_cost C hZ
      hZ_cost).congr fun κ z => (eval_exec_ucTypedPushSystem _
        (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) C Z κ z (hZb κ z)
        ((hAb κ).comp (pakeToApakeSim_isExtQueryBounded_three _ _ _ _ κ C)) (hfuel κ z)).symm⟩

end WithAdv

/-- Closed strict-PPT output laws for the fueled ideal `selectFapake` runs with direct
`pakeToApakeSimClean` and direct `pakeToApakeSim` (no length lower bounds). -/
theorem isPPT_ideal_exec_pakeToApakeSim_dummy_typedPush_of_cost (allowEnvCompromise : Bool)
    {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen) (C : Finset (Fin 2))
    {ZD : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)}
    (hZ : ZD.IsPPT apakePartyPort pakeToApakeRealNetPort)
    (hZ_cost : HasPolyRequestCost apakePartyPort pakeToApakeRealNetPort ZD)
    {bZ fuel : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (ZD κ z) (bZ κ z))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) 3 ≤ fuel κ z) :
    IsPPT encBool (fun κ z =>
      exec (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
        (pakeToApakeSimClean saltLen outLen keyLen kcLen) C ZD κ) z (fuel κ z)) ∧
    IsPPT encBool (fun κ z =>
      exec (ucTypedPushSystem (selectFapake allowEnvCompromise keyLen).toProtocol
        (pakeToApakeSim saltLen outLen keyLen kcLen) C ZD κ) z (fuel κ z)) := by
  have ⟨hDppt, hDadm⟩ := pakeToApakeExecCutSource_eligible_dummy
  have hbase := isPPT_ideal_exec_pakeToApake_of_cost allowEnvCompromise hP pakeToApakeRealNetPort
    hDppt hDadm.requestCostBounded C hZ hZ_cost
  refine ⟨hbase.congr fun κ z => ?_, hbase.congr fun κ z => ?_⟩
  · rw [exec_compSim, absorbAdversary_dummy, eval_exec_ucTypedPushSystem _ _ C ZD κ z (hZb κ z)
      (simClean_ext3 _ _ _ _ κ C) (hfuel κ z)]
  · rw [exec_compSim, absorbAdversary_dummy, eval_exec_pakeToApakeSimClean_eq,
      eval_exec_ucTypedPushSystem _ _ C ZD κ z (hZb κ z)
        (pakeToApakeSim_isExtQueryBounded_three _ _ _ _ κ C) (hfuel κ z)]

end OutputPPT
end Asymptotic

/-! ### 4. Closed non-vacuity witnesses -/

-- Concrete `id` schedule: error slack at `(qZ = 14, κ = 20)`, `ucTypedPushGame` realization at
-- `(57, 113)`, honest completion at `47`, and `C = {0, 1}` exact zero error.
private example :
    let D := dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
    pakeToApakeLocalDummyError id id id 14 20 < 1 / 2 ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (pakeToApakeStaticProtocol id id id id) D fun _ _ => 57)
        (ucTypedPushGame (fapakeStaticUniform id).toProtocol (pakeToApakeSim id id id id)
          fun _ _ => 113)
        (fun κ (_ : Unit) test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) 14)
        (fun κ _ => pakeToApakeLocalDummyError id id id 14 κ) ∧
      (run (ucTypedPushSystem (pakeToApakeStaticProtocol id id id id) D ∅
        (pakeToApakeHonestCompleteEnv ⟨[]⟩ ⟨[]⟩ []) 20) [] 47).eval = PMF.pure (some true) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (pakeToApakeLocalProtocol id id id id) D fun _ _ => 5)
        (ucTypedPushGame (fapakeUniform id).toProtocol (compSim (pakeToApakeSim id id id id) D)
          fun _ _ => 9)
        (fun κ (_ : Unit) test => test.corrupted = {0, 1} ∧
          ProbOracleComp.IsQueryBounded (test.env κ test.aux) 1) (fun _ _ => 0) :=
  ⟨by norm_num [pakeToApakeLocalDummyError, Nat.choose],
   pakeToApakeStatic_typedPush_dummy_indistinguishableWithin id id id id (bZ := fun _ _ => 14)
     (fun _ _ _ h => h) (fun _ _ _ _ => by decide) (fun _ _ _ _ => by decide),
   pakeToApakeLocal_typedPush_honest_complete false id id id id ⟨[]⟩ ⟨[]⟩ [] 20 [] le_rfl,
   pakeToApake_typedPush_corruptBoth_indistinguishableWithin id id id id _ true
     (tA := fun _ => 1) (bZ := fun _ _ => 1) (fun _ _ _ h => h.1) (fun _ _ _ h => h.2)
     (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ _ _ => by decide)
     (fun _ _ _ _ => by decide)⟩

-- Closed interactive `Profile.execCut` and strict-PPT witness at `PAKEtoAPAKEParamsEfficient.id`
-- for both `pakeToApakeStaticProtocol` (`C = ∅`) and `pakeToApakeLocalProtocol` (`C = {0}`).
private example :
    let q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ := .inr (.sub 0 (.inr .listSessions))
    let Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) := pushProbeEnv q
    let D := dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
    let RS κ z := exec (ucTypedPushSystem (pakeToApakeStaticProtocol id id id id) D ∅ Z κ) z 5
    let IS κ z := exec (ucTypedPushSystem (fapakeStaticUniform id).toProtocol
      (pakeToApakeSimClean id id id id) ∅ Z κ) z 9
    let RL κ z := exec (ucTypedPushSystem (pakeToApakeLocalProtocol id id id id) D {0} Z κ) z 5
    let IL κ z := exec (ucTypedPushSystem (fapakeUniform id).toProtocol
      (pakeToApakeSimClean id id id id) {0} Z κ) z 9
    Computational.Close RS IS ∧ Computational.Close RL IL ∧
      IsPPT encBool RS ∧ IsPPT encBool IS := by
  intro q Z D RS IS RL IL
  let iE := WordInterface.exec apakePartyPort pakeToApakeRealNetPort
  have hqPPT := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (pakeToApakeRealNetPort.query q))
    (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by fun_prop)
  have hZppt : Z.IsPPT apakePartyPort pakeToApakeRealNetPort :=
    (hqPPT.bind_with (second := fun _ _ => pure true)
      (ComputableInPolyTime.const true).isOraclePPTOn).congr fun _ _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [Z, pushProbeEnv, queryAdv, map_eq_bind_pure_comp, ProbOracleComp.lowerWith,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure, WordInterface.lowerQuery, bind_assoc, pure_bind,
          Function.comp_def, iE, WordInterface.exec, WordInterface.sum, WordInterface.net]
        rfl)
  have hZcost : HasPolyRequestCost apakePartyPort pakeToApakeRealNetPort Z :=
    ⟨fun _ => (pakeToApakeRealNetPort.query q).length + 1, .const _, fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩
  have hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) 1 := fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have hId : ∀ᶠ κ : ℕ in Filter.atTop, κ ≤ id κ := .of_forall fun _ => le_rfl
  have ⟨hDppt, hDadm⟩ := pakeToApakeExecCutSource_eligible_dummy
  obtain ⟨-, hS⟩ := pakeToApakeStatic_typedPush_dummy_execCut .id hId hId hId
  obtain ⟨-, hL⟩ := pakeToApakeLocal_typedPush_corruptServer_dummy_execCut .id hId hId hId
  exact ⟨(hS ∅ Z ⟨hZppt, hZcost⟩).2 hZb (fun _ _ => by decide) (fun _ _ => by decide),
    (hL {0} Z ⟨hZppt, hZcost, Finset.mem_singleton_self 0⟩).2 hZb
      (fun _ _ => by decide) (fun _ _ => by decide),
    isPPT_real_exec_pakeToApake_typedPush_of_cost false .id pakeToApakeRealNetPort hDppt
      hDadm.requestCostBounded ∅ hZppt hZcost hZb (fun _ => Machine.isExtQueryBounded_id _)
      (fun _ _ => by decide),
    (isPPT_ideal_exec_pakeToApakeSim_dummy_typedPush_of_cost false .id ∅ hZppt hZcost hZb
      (fun _ _ => by decide)).1⟩

end Cslib.Crypto.Protocols.UC.TypedPush
