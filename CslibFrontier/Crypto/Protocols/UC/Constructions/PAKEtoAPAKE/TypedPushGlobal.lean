/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Concrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup.Defs
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Activation
import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup

/-!
# Typed-Push (`UC.TypedPush`) Global-RO Impossibility for `PAKE-to-aPAKE`

Original library results (no cited theorem is claimed; no computational hardness assumption) lifting
the shared non-programmable `gRO` and authenticated observable `goroSetup` impossibility and
`qS = 0` digest-width sharpness theorems for salted-hash `PAKE-to-aPAKE` (`PAKEtoAPAKE.Concrete`,
`PAKEtoAPAKE.ImpossibilityGRO`, `PAKEtoAPAKE.ImpossibilityGORO`) into the statically typed
four-role pull-bridge embedding `ucGTypedPushSystem`. Local programmable-RO realizations live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/PAKEtoAPAKE/TypedPush.lean`, and local
stolen-verifier and fuel-timeout separations live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/PAKEtoAPAKE/TypedPushSeparations.lean`.

## Main results

* **Tightened global-RO query budgets:** `pakeToApakeGROProtocol_isExtQueryBounded_one`,
  `pakeToApakeGOROProtocol_isExtQueryBounded_one` (both `1` external setup query per activation,
  down from `19` total calls), `globalOfflineCheckEnv_isExtQueryBounded`,
  `goroOfflineCheckEnv_isExtQueryBounded` (`4` external queries, excluding the password sample).
* **`gRO` impossibility and `qS = 0` sharpness:**
  `eval_run_pakeToApakeGRO_typedPush_offlineCheck`,
  `advantage_pakeToApakeGRO_typedPush_offlineCheck_ge`,
  `not_negligible_pakeToApakeGRO_typedPush_offlineCheck`,
  `exists_sim_gro_typedPush_offlineCheck_zero_eval_eq`.
* **Authenticated `goroSetup` impossibility and `qS = 0` sharpness:**
  `eval_run_pakeToApakeGORO_typedPush_offlineCheck`,
  `advantage_pakeToApakeGORO_typedPush_offlineCheck_ge`,
  `not_negligible_pakeToApakeGORO_typedPush_offlineCheck`,
  `exists_scopedSim_goro_typedPush_offlineCheck_zero_eval_eq`.

## Scope and model boundary

* **Embedded pull-bridge wrappers only:** quantifies strictly over `ucGTypedPushSystem`
  (`ucGSetupComp`, `ucGProtoComp`, `ucGAdvComp`, `ucGEnvComp`), not arbitrary native
  `PushComponent` or `EnvComponent` participants; statistical, unbounded-local-computation, fixed
  two-party, static-corruption (`C = {0}`, corrupt server and honest client) model. No equivalence
  to ITM UC [Canetti2020] or GUC [CanettiDPW2007] is claimed.
* **Fuels and caller stamps:** real-world runs complete at `ucGPullBridgeFuel 4 1 1 = 25` (down
  from `ucGPullBridgeFuel 5 1 19 = 211`). Because `TypedPush.exec` maps timeouts (`none`) to
  `false`, every ideal acceptance upper bound and advantage lower bound holds for **every** ideal
  fuel `fuel₂ : ℕ`, with an explicit zero-timeout clause once `ucPullBridgeFuel 4 qS ≤ fuel₂`
  (since `fapakeUniform.toGlobalProtocol` makes `0` setup queries). Under `goroSetup`, the
  distinguisher `goroOfflineCheckEnv` is `.environment`-stamped and the protocol is installed via
  `bindTarget (inside Set.univ)`, while the lower bounds hold even against arbitrary raw unstamped
  simulators on `GOROSpec outBits`; the `qS = 0` sharpness witness is an authenticated `ScopedAdv`
  (no `qS ≥ 1` global-RO dictionary-scan witness is constructed).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC model context only.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: shared global-setup UC model context only.
* [S. Jarecki, H. Krawczyk, J. Xu, *OPAQUE: An Asymmetric PAKE Protocol Secure Against
  Pre-Computation Attacks*][JareckiKrawczykXu2018]: aPAKE background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC.PAKE Cslib.Crypto.Protocols.UC.APAKE
open Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
open Cslib.Crypto.Protocols.UC.GlobalPort Cslib.Crypto.Protocols.UC.ObservableRO
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open scoped NNReal ENNReal

private abbrev GlobalRQ : Type := RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ
private abbrev GlobalRR : Type := RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR

/-! ### 1. Tightened external setup-query budgets -/

private theorem toGlobalProtocol_isExtQueryBounded_zero {n : ℕ} {In Out BQ BR ιG : Type}
    {GSpec : ιG → Type} (F : IdealFunctionality n In Out BQ BR) (κ : ℕ) (C : Finset (Fin n)) :
    (F.toGlobalProtocol (GSpec := GSpec) κ C).IsExtQueryBounded 0 := by
  rintro (⟨_, _⟩ | _) _ <;> exact ProbOracleComp.IsQueryBounded.sample _

private theorem pakeToApakeGlobal_isExtQueryBounded_one {ιG : Type} {GSpec : ιG → Type}
    (allow : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery →
      ProbOracleComp (partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (List Bool))
    (hro : ∀ p hq, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) (roCall p hq) 1)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (gCompose (fun κ' C' => pakeToApakeCore allow saltLen keyLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (Sum.inl (p, x)))
        roCall κ' C')
      (fpakeBundle keyLen kcLen).toGlobalProtocol κ C).IsExtQueryBounded 1 := by
  let Sp := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec
  let cIn : (Fin 2 × PAKEInput) ⊕ ιG → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  let cMid : ((Fin 2 × PAKEInput) ⊕ RoutedNetQ 2 PAKEInput (PAKEBackQ PAKEKeyBundle)) ⊕ ιG → ℕ :=
    Sum.elim (fun _ => 0) (fun _ => 1)
  let pk : Fin 2 → PAKEInput → ProbOracleComp Sp (Option (PAKEOutput PAKEKeyBundle)) :=
    fun p x => ProbOracleComp.query (spec := Sp) (Sum.inl (p, x))
  have hcore (q) (s : PAKEtoAPAKEState) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cIn)
      (((pakeToApakeCore allow saltLen keyLen pk roCall κ C).handle q).run s) 1 := by
    have h0 {α β : Type} {m : ProbOracleComp Sp α} {k : α → ProbOracleComp Sp β}
        (hm : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cIn) m 0)
        (hk : ∀ a, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cIn) (k a) 1) :
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cIn) (m >>= k) 1 :=
      (hm.bind hk).mono (Nat.zero_add 1).le
    have h1 {α β : Type} {m : ProbOracleComp Sp α} {k : α → ProbOracleComp Sp β}
        (hm : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cIn) m 1)
        (hk : ∀ a, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cIn) (k a) 0) :
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cIn) (m >>= k) 1 :=
      hm.bind hk
    rcases q with ⟨_, _ | _ | _ | _ | _ | _⟩ | (_ | _ | _ | _ | _ | _ | _ | _) <;>
      dsimp only [pakeToApakeCore, StateT.run, pk] <;>
      repeat' first
        | exact .pure _ _
        | refine h0 (ProbOracleComp.isCostBounded_sample cIn _) fun _ => ?_
        | refine h0 (ProbOracleComp.isCostBounded_query (spec := Sp) cIn (Sum.inl _)) fun _ => ?_
        | refine h1 (hro _ _) fun _ => ?_
        | exact (ProbOracleComp.isCostBounded_query (spec := Sp) cIn (Sum.inl _)).bind
            fun _ => .pure _ 0
        | split
  have hlift {α : Type} {p : ProbOracleComp Sp α}
      (hp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cIn) p 1) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cMid)
        (liftPartyWithG (NetQ := RoutedNetQ 2 PAKEInput (PAKEBackQ PAKEKeyBundle))
          (NetR := RoutedNetR (PAKEOutput PAKEKeyBundle) PAKEBackR) p) 1 :=
    OracleComp.IsCostBounded.interpret (cost' := Sum.elim (fun _ => 0) cMid) (fun
      | Sum.inl k => .query (Sum.inl k)
      | Sum.inr (Sum.inl p) => .query (Sum.inr (Sum.inl (Sum.inl p)))
      | Sum.inr (Sum.inr g) => .query (Sum.inr (Sum.inr g))) hp
  intro q ⟨sH, sP⟩
  have hwrap : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cMid)
      (((gHybridWrap (NQ := RoutedNetQ 2 PAKEInput (PAKEBackQ PAKEKeyBundle))
        (NR := RoutedNetR (PAKEOutput PAKEKeyBundle) PAKEBackR)
        (pakeToApakeCore allow saltLen keyLen pk roCall κ C)).handle q).run sH) 1 := by
    rcases q with p | (nq | sq)
    · exact hlift (hcore (.inl p) sH)
    · exact hlift ((hcore (.inr nq) sH).bind fun _ => .pure _ 0)
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((ProbOracleComp.isCostBounded_query cMid (Sum.inl (Sum.inr sq))).mono
          (Nat.zero_le 1))).bind fun _ => .pure _ 0
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsCostBounded.run_interpret (cost := cMid) (cost' := fun _ => 1)
      (fun q' s' => ?_) hwrap sP)
  rcases q' with pq | g
  · exact UC.isCostBounded_routeCorrupt C
      (toGlobalProtocol_isExtQueryBounded_zero (fpakeBundle keyLen kcLen) κ C) pq s'
  · exact (ProbOracleComp.IsQueryBounded.query g).bind fun _ => .pure _ 0

/-- `pakeToApakeGROProtocol` issues at most `1` external `gRO` query per activation (tightening the
`19`-call total budget of `pakeToApakeGROProtocol_polyBounded` for `ucGPullBridgeFuel`). -/
theorem pakeToApakeGROProtocol_isExtQueryBounded_one (saltLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (pakeToApakeGROProtocol saltLen keyLen kcLen κ C).IsExtQueryBounded 1 :=
  pakeToApakeGlobal_isExtQueryBounded_one true saltLen keyLen kcLen _
    (fun _ hq => ProbOracleComp.isCostBounded_query
      (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inr hq.encode)) κ C

/-- Installed `pakeToApakeGOROProtocol` issues at most `1` external `goroSetup` query per activation
(tightening the `19`-call total budget of `pakeToApakeGOROProtocol_polyBounded`). -/
theorem pakeToApakeGOROProtocol_isExtQueryBounded_one (outBits : ℕ) (allowEnvCompromise : Bool)
    (saltLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (bindTarget (B := GOROSpec outBits) (inside Set.univ)
      (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen)
      κ C).IsExtQueryBounded 1 := by
  rw [bindTarget_inside_pakeToApakeGOROProtocol]
  exact pakeToApakeGlobal_isExtQueryBounded_one allowEnvCompromise saltLen keyLen kcLen _
    (fun p hq => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inr (Caller.component (Position.mk () (some p)), ObsRequest.hash () hq)))) κ C

/-- `globalOfflineCheckEnv` makes at most `4` external queries (`1` uncharged password sample, `5`
total calls). -/
theorem globalOfflineCheckEnv_isExtQueryBounded {ιG : Type} {GSpec : ιG → Type}
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (globalOfflineCheckEnv envHashQ toBits κ z) 4 := by
  have hq {ι : Type} {Sp : ι → Type} {q : ι} {m : ℕ} {k : Sp q → ProbOracleComp Sp Bool}
      (hk : ∀ r, ProbOracleComp.IsQueryBounded (k r) m) :
      ProbOracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (1 + m) :=
    (ProbOracleComp.IsQueryBounded.query q).bind hk
  unfold globalOfflineCheckEnv
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
    hq fun _ => hq fun _ => hq fun _ => ?_ :
    ProbOracleComp.IsQueryBounded _ (0 + (1 + (1 + (1 + 1)))))
  split
  · exact hq fun _ => .pure _ 0
  · exact .pure _ 1

/-- The `.environment`-stamped `goroOfflineCheckEnv outBits` makes at most `4` external queries. -/
theorem goroOfflineCheckEnv_isExtQueryBounded (outBits κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (goroOfflineCheckEnv outBits κ z) 4 := by
  rw [goroOfflineCheckEnv_eq]
  exact globalOfflineCheckEnv_isExtQueryBounded _ _ κ z

private theorem gDummy_isExtQueryBounded_one {ιG : Type} (GSpec : ιG → Type) (κ : ℕ)
    (C : Finset (Fin 2)) :
    (gDummyAdversary 2 GlobalRQ GlobalRR GSpec κ C).IsExtQueryBounded 1 :=
  ((gDummyAdversary_polyBounded 2 GlobalRQ GlobalRR GSpec κ C).mono
    (by simp only [Polynomial.eval_one, le_rfl])).isExtQueryBounded

/-! ### 2. Shared offline-check lift and `gRO` / `goroSetup` theorems -/

private theorem global_offline_typedPush_sep {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec)
    (π : GlobalProtocol 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKEGlobalNetQ PAKEtoAPAKEGlobalNetR GSpec)
    (keyLen : ℕ → ℕ)
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR GlobalRQ GlobalRR GSpec)
    (Z : GlobalEnvironment 2 APAKEInput (APAKEOutput (List Bool)) GlobalRQ GlobalRR GSpec)
    {κ qS bits fuel₁ : ℕ} (z : List Bool) (fuel₂ : ℕ)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 4) (hS : (S κ {0}).IsBounded qS)
    (hR : (run (ucGTypedPushSystem G π (gDummyAdversary 2 _ _ _) {0} Z κ) z fuel₁).eval =
      PMF.pure (some true))
    (hIle : Game.succProbability
      (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0} Z κ z).eval ≤
      pakeToApakeGlobalOfflineIdealBound qS κ bits) :
    let SI := ucGTypedPushSystem G (fapakeUniform keyLen).toGlobalProtocol S {0} Z κ
    Game.succProbability (exec SI z fuel₂).eval ≤ pakeToApakeGlobalOfflineIdealBound qS κ bits ∧
      1 - pakeToApakeGlobalOfflineIdealBound qS κ bits ≤
        Game.advantage
          (exec (ucGTypedPushSystem G π (gDummyAdversary 2 _ _ _) {0} Z κ) z fuel₁).eval
          (exec SI z fuel₂).eval ∧
      (ucPullBridgeFuel 4 qS ≤ fuel₂ → (run SI z fuel₂).eval none = 0) := by
  intro SI
  have hIrun (f : ℕ) (hf : ucPullBridgeFuel 4 qS ≤ f) : (run SI z f).eval =
      (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0} Z κ z).eval.map some :=
    eval_run_ucGTypedPushSystem G (fapakeUniform keyLen).toGlobalProtocol S {0} Z κ z hZ
      hS.isExtQueryBounded (toGlobalProtocol_isExtQueryBounded_zero (fapakeUniform keyLen) κ {0})
      (by rwa [ucGPullBridgeFuel_zero_right])
  have hsucc : Game.succProbability (exec SI z fuel₂).eval ≤
      pakeToApakeGlobalOfflineIdealBound qS κ bits :=
    (succProbability_exec_le_of_run_eq SI z (hIrun _ le_rfl) fuel₂).trans hIle
  refine ⟨hsucc, one_sub_le_advantage_exec_of_run_eq hR hsucc, fun hf => ?_⟩
  rw [hIrun fuel₂ hf, PMF.map_apply]
  simp

private theorem global_zero_sim_typedPush {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (keyLen : ℕ → ℕ)
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR GlobalRQ GlobalRR GSpec)
    (Z : GlobalEnvironment 2 APAKEInput (APAKEOutput (List Bool)) GlobalRQ GlobalRR GSpec)
    {κ bits fuel₂ : ℕ} (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 4)
    (hS : (S κ {0}).IsBounded 0) (hfuel₂ : ucPullBridgeFuel 4 0 ≤ fuel₂)
    (heq : Game.succProbability
      (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0} Z κ z).eval =
      (1 : ℝ≥0) / (2 : ℝ≥0) ^ bits) :
    let SI := ucGTypedPushSystem G (fapakeUniform keyLen).toGlobalProtocol S {0} Z κ
    (run SI z fuel₂).eval none = 0 ∧
      Game.succProbability (exec SI z fuel₂).eval = (1 : ℝ≥0) / (2 : ℝ≥0) ^ bits := by
  have hf : ucGPullBridgeFuel 4 0 0 ≤ fuel₂ := by rwa [ucGPullBridgeFuel_zero_right]
  have hP := toGlobalProtocol_isExtQueryBounded_zero (GSpec := GSpec) (fapakeUniform keyLen) κ {0}
  exact ⟨eval_run_ucGTypedPushSystem_none_eq_zero G (fapakeUniform keyLen).toGlobalProtocol
      S {0} Z κ z hZ hS.isExtQueryBounded hP hf,
    by rw [eval_exec_ucGTypedPushSystem G (fapakeUniform keyLen).toGlobalProtocol
      S {0} Z κ z hZ hS.isExtQueryBounded hP hf, heq]⟩

section GRO

variable (saltLen outLen keyLen kcLen : ℕ → ℕ)
  (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
    (APAKEBackQ (List Bool)) APAKEBackR
    (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
    (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
    (netSpec (List Bool) (List Bool)))

/-- Real-world `ucGTypedPushSystem` execution of `groOfflineCheckEnv` against
`pakeToApakeGROProtocol` on `C = {0}` outputs `some true` once `ucGPullBridgeFuel 4 1 1 ≤ fuel₁`
(`25` steps, down from `ucGPullBridgeFuel 5 1 19 = 211`). -/
theorem eval_run_pakeToApakeGRO_typedPush_offlineCheck (κ : ℕ) (z : List Bool) {fuel₁ : ℕ}
    (hfuel₁ : ucGPullBridgeFuel 4 1 1 ≤ fuel₁) :
    (run (ucGTypedPushSystem (gRO outLen) (pakeToApakeGROProtocol saltLen keyLen kcLen)
      (gDummyAdversary 2 _ _ _) {0} groOfflineCheckEnv κ) z fuel₁).eval = PMF.pure (some true) := by
  rw [eval_run_ucGTypedPushSystem (gRO outLen) (pakeToApakeGROProtocol saltLen keyLen kcLen)
      (gDummyAdversary 2 GlobalRQ GlobalRR _) {0} groOfflineCheckEnv κ z
      (globalOfflineCheckEnv_isExtQueryBounded _ _ κ z) (gDummy_isExtQueryBounded_one _ κ {0})
      (pakeToApakeGROProtocol_isExtQueryBounded_one saltLen keyLen kcLen κ {0}) hfuel₁,
    eval_globalExec_pakeToApakeGRO_offlineCheck, PMF.pure_map]

/-- Pointwise `gRO` offline-check separation in `ucGTypedPushSystem` at `C = {0}` for any
`qS`-bounded simulator `S`, `ucGPullBridgeFuel 4 1 1 ≤ fuel₁`, and **every** `fuel₂ : ℕ`, with zero
ideal timeout once `ucPullBridgeFuel 4 qS ≤ fuel₂`. -/
theorem advantage_pakeToApakeGRO_typedPush_offlineCheck_ge {κ qS fuel₁ : ℕ}
    (hS : (S κ {0}).IsBounded qS) (z : List Bool)
    (hfuel₁ : ucGPullBridgeFuel 4 1 1 ≤ fuel₁) (fuel₂ : ℕ) :
    let SR := ucGTypedPushSystem (gRO outLen) (pakeToApakeGROProtocol saltLen keyLen kcLen)
      (gDummyAdversary 2 _ _ _) {0} groOfflineCheckEnv κ
    let SI := ucGTypedPushSystem (gRO outLen) (fapakeUniform keyLen).toGlobalProtocol S {0}
      groOfflineCheckEnv κ
    Game.succProbability (exec SI z fuel₂).eval ≤
        pakeToApakeGlobalOfflineIdealBound qS κ (outLen κ) ∧
      1 - pakeToApakeGlobalOfflineIdealBound qS κ (outLen κ) ≤
        Game.advantage (exec SR z fuel₁).eval (exec SI z fuel₂).eval ∧
      (ucPullBridgeFuel 4 qS ≤ fuel₂ → (run SI z fuel₂).eval none = 0) :=
  global_offline_typedPush_sep _ _ keyLen S groOfflineCheckEnv z fuel₂
    (globalOfflineCheckEnv_isExtQueryBounded _ _ κ z) hS
    (eval_run_pakeToApakeGRO_typedPush_offlineCheck saltLen outLen keyLen kcLen κ z hfuel₁)
    (eval_globalExec_fapake_gro_offlineCheck_le_of_isBounded outLen keyLen S hS z)

/-- Asymptotic `gRO` non-negligibility in `ucGTypedPushSystem` whenever `1 ≤ outLen κ` eventually,
against every `PolyBounded` embedded simulator and arbitrary ideal fuel schedule `fuel₂`. -/
theorem not_negligible_pakeToApakeGRO_typedPush_offlineCheck
    (hout : ∀ᶠ κ in Filter.atTop, 1 ≤ outLen κ) {pS : Polynomial ℕ} (hS : S.PolyBounded pS)
    (z : ℕ → List Bool) {fuel₁ : ℕ → ℕ} (hfuel₁ : ∀ κ, ucGPullBridgeFuel 4 1 1 ≤ fuel₁ κ)
    (fuel₂ : ℕ → ℕ) :
    ¬ Negligible fun κ => Game.advantage
      (exec (ucGTypedPushSystem (gRO outLen) (pakeToApakeGROProtocol saltLen keyLen kcLen)
        (gDummyAdversary 2 _ _ _) {0} groOfflineCheckEnv κ) (z κ) (fuel₁ κ)).eval
      (exec (ucGTypedPushSystem (gRO outLen) (fapakeUniform keyLen).toGlobalProtocol S {0}
        groOfflineCheckEnv κ) (z κ) (fuel₂ κ)).eval :=
  not_negligible_of_offlineCheck_ge (pS := pS) hout fun κ => by
    obtain ⟨-, hadv, -⟩ := advantage_pakeToApakeGRO_typedPush_offlineCheck_ge
      saltLen outLen keyLen kcLen S (hS κ {0}) (z κ) (hfuel₁ κ) (fuel₂ κ)
    simpa only [pakeToApakeGlobalOfflineIdealBound, ← add_assoc] using tsub_le_iff_right.mp hadv

/-- Exact `qS = 0` digest-width sharpness for `gRO` in `ucGTypedPushSystem` at
`ucPullBridgeFuel 4 0 = 9` steps (zero timeout, exact acceptance `1 / 2 ^ outLen κ`). -/
theorem exists_sim_gro_typedPush_offlineCheck_zero_eval_eq (κ : ℕ) :
    ∃ S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
        (APAKEBackQ (List Bool)) APAKEBackR
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
        (netSpec (List Bool) (List Bool)),
      (∀ κ' C', (S κ' C').IsBounded 0) ∧
      ∀ (z : List Bool) {fuel₂ : ℕ}, ucPullBridgeFuel 4 0 ≤ fuel₂ →
        (run (ucGTypedPushSystem (gRO outLen) (fapakeUniform keyLen).toGlobalProtocol S {0}
          groOfflineCheckEnv κ) z fuel₂).eval none = 0 ∧
        Game.succProbability (exec (ucGTypedPushSystem (gRO outLen)
          (fapakeUniform keyLen).toGlobalProtocol S {0} groOfflineCheckEnv κ) z fuel₂).eval =
          (1 : ℝ≥0) / (2 : ℝ≥0) ^ outLen κ := by
  obtain ⟨S₀, hS, heq⟩ := exists_sim_gro_offlineCheck_zero_eval_eq outLen keyLen κ
  exact ⟨S₀, hS, fun z _ hf => global_zero_sim_typedPush _ keyLen S₀ _ z
    (globalOfflineCheckEnv_isExtQueryBounded _ _ κ z) (hS κ {0}) hf (heq z)⟩

end GRO

section GORO

variable (outBits : ℕ) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
  (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
    (APAKEBackQ (List Bool)) APAKEBackR
    (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
    (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) (GOROSpec outBits))

/-- Real-world `ucGTypedPushSystem` execution of `.environment`-stamped `goroOfflineCheckEnv`
against installed `pakeToApakeGOROProtocol` on `C = {0}` outputs `some true` once
`ucGPullBridgeFuel 4 1 1 ≤ fuel₁` (`25` steps). -/
theorem eval_run_pakeToApakeGORO_typedPush_offlineCheck (κ : ℕ) (z : List Bool) {fuel₁ : ℕ}
    (hfuel₁ : ucGPullBridgeFuel 4 1 1 ≤ fuel₁) :
    (run (ucGTypedPushSystem (goroSetup outBits)
      (bindTarget (inside Set.univ)
        (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen))
      (gDummyAdversary 2 _ _ _) {0} (goroOfflineCheckEnv outBits) κ) z fuel₁).eval =
      PMF.pure (some true) := by
  rw [eval_run_ucGTypedPushSystem (goroSetup outBits)
      (bindTarget (B := GOROSpec outBits) (inside Set.univ)
        (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen))
      (gDummyAdversary 2 GlobalRQ GlobalRR _) {0} (goroOfflineCheckEnv outBits) κ z
      (goroOfflineCheckEnv_isExtQueryBounded outBits κ z) (gDummy_isExtQueryBounded_one _ κ {0})
      (pakeToApakeGOROProtocol_isExtQueryBounded_one outBits allowEnvCompromise
        saltLen keyLen kcLen κ {0}) hfuel₁,
    eval_globalExec_pakeToApakeGORO_offlineCheck, PMF.pure_map]

/-- Pointwise authenticated `goroSetup` offline-check separation in `ucGTypedPushSystem` at
`C = {0}` (holding even against arbitrary unstamped `qS`-bounded simulators `S` on
`GOROSpec outBits`, for both `allowEnvCompromise` modes and **every** `fuel₂ : ℕ`). -/
theorem advantage_pakeToApakeGORO_typedPush_offlineCheck_ge {κ qS fuel₁ : ℕ}
    (hS : (S κ {0}).IsBounded qS) (z : List Bool)
    (hfuel₁ : ucGPullBridgeFuel 4 1 1 ≤ fuel₁) (fuel₂ : ℕ) :
    let SR := ucGTypedPushSystem (goroSetup outBits)
      (bindTarget (inside Set.univ)
        (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen))
      (gDummyAdversary 2 _ _ _) {0} (goroOfflineCheckEnv outBits) κ
    let SI := ucGTypedPushSystem (goroSetup outBits) (fapakeUniform keyLen).toGlobalProtocol S {0}
      (goroOfflineCheckEnv outBits) κ
    Game.succProbability (exec SI z fuel₂).eval ≤
        pakeToApakeGlobalOfflineIdealBound qS κ outBits ∧
      1 - pakeToApakeGlobalOfflineIdealBound qS κ outBits ≤
        Game.advantage (exec SR z fuel₁).eval (exec SI z fuel₂).eval ∧
      (ucPullBridgeFuel 4 qS ≤ fuel₂ → (run SI z fuel₂).eval none = 0) :=
  global_offline_typedPush_sep _ _ keyLen S (goroOfflineCheckEnv outBits) z fuel₂
    (goroOfflineCheckEnv_isExtQueryBounded outBits κ z) hS
    (eval_run_pakeToApakeGORO_typedPush_offlineCheck outBits allowEnvCompromise
      saltLen keyLen kcLen κ z hfuel₁)
    (eval_globalExec_fapake_goro_offlineCheck_le_of_isBounded outBits keyLen S hS z)

/-- Asymptotic `goroSetup` non-negligibility in `ucGTypedPushSystem` for `1 ≤ outBits`, even against
arbitrary unstamped `PolyBounded` embedded simulators and arbitrary ideal fuel schedule `fuel₂`. -/
theorem not_negligible_pakeToApakeGORO_typedPush_offlineCheck (hout : 1 ≤ outBits)
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (z : ℕ → List Bool) {fuel₁ : ℕ → ℕ}
    (hfuel₁ : ∀ κ, ucGPullBridgeFuel 4 1 1 ≤ fuel₁ κ) (fuel₂ : ℕ → ℕ) :
    ¬ Negligible fun κ => Game.advantage
      (exec (ucGTypedPushSystem (goroSetup outBits)
        (bindTarget (inside Set.univ)
          (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen))
        (gDummyAdversary 2 _ _ _) {0} (goroOfflineCheckEnv outBits) κ) (z κ) (fuel₁ κ)).eval
      (exec (ucGTypedPushSystem (goroSetup outBits) (fapakeUniform keyLen).toGlobalProtocol S {0}
        (goroOfflineCheckEnv outBits) κ) (z κ) (fuel₂ κ)).eval :=
  not_negligible_of_offlineCheck_ge (bits := fun _ => outBits) (pS := pS)
    (.of_forall fun _ => hout) fun κ => by
      obtain ⟨-, hadv, -⟩ := advantage_pakeToApakeGORO_typedPush_offlineCheck_ge
        outBits allowEnvCompromise saltLen keyLen kcLen S (hS κ {0}) (z κ) (hfuel₁ κ) (fuel₂ κ)
      simpa only [pakeToApakeGlobalOfflineIdealBound, ← add_assoc] using tsub_le_iff_right.mp hadv

/-- Exact `qS = 0` digest-width sharpness for authenticated `goroSetup` in `ucGTypedPushSystem` via
a `0`-call `ScopedAdv` simulator at `ucPullBridgeFuel 4 0 = 9` steps. -/
theorem exists_scopedSim_goro_typedPush_offlineCheck_zero_eval_eq (κ : ℕ) :
    ∃ S : ScopedAdv (Set.univ : Set (Position Unit 2)) Position.party
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
        (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
        (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) (ObsReply Unit (GOROVal outBits)),
      (∀ κ' C', (S κ' C').IsBounded 0) ∧
      ∀ (z : List Bool) {fuel₂ : ℕ}, ucPullBridgeFuel 4 0 ≤ fuel₂ →
        (run (ucGTypedPushSystem (goroSetup outBits) (fapakeUniform keyLen).toGlobalProtocol
          (routeAccess S) {0} (goroOfflineCheckEnv outBits) κ) z fuel₂).eval none = 0 ∧
        Game.succProbability (exec (ucGTypedPushSystem (goroSetup outBits)
          (fapakeUniform keyLen).toGlobalProtocol (routeAccess S) {0}
          (goroOfflineCheckEnv outBits) κ) z fuel₂).eval = (1 : ℝ≥0) / (2 : ℝ≥0) ^ outBits := by
  obtain ⟨S₀, hS, heq⟩ := exists_scopedSim_goro_offlineCheck_zero_eval_eq outBits keyLen κ
  have hr : (routeAccess S₀ κ {0}).IsBounded 0 := by
    simpa only [Polynomial.eval_zero] using routeAccess_polyBounded (p := 0)
      (fun k C => by simpa only [Polynomial.eval_zero] using hS k C) κ {0}
  exact ⟨S₀, hS, fun z _ hf => global_zero_sim_typedPush _ keyLen (routeAccess S₀) _ z
    (goroOfflineCheckEnv_isExtQueryBounded outBits κ z) hr hf (heq z)⟩

end GORO

-- Closed digest-width boundary witness: `outBits = 1, qS = 0` gives advantage `≥ 1 / 2` at
-- `(25, 9)` (zero ideal timeout), while `outBits = 0` and `outLen = 0` reach acceptance `1` at `9`.
private example (SG : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR GlobalRQ GlobalRR (GOROSpec 1))
    (hSG : (SG 0 {0}).IsBounded 0) :
    (1 / 2 : ℝ≥0) ≤ Game.advantage
        (exec (ucGTypedPushSystem (goroSetup 1)
          (bindTarget (inside Set.univ) (pakeToApakeGOROProtocol 1 false id id id))
          (gDummyAdversary 2 _ _ _) {0} (goroOfflineCheckEnv 1) 0) [] 25).eval
        (exec (ucGTypedPushSystem (goroSetup 1) (fapakeUniform id).toGlobalProtocol SG {0}
          (goroOfflineCheckEnv 1) 0) [] 9).eval ∧
      (∃ S : ScopedAdv (Set.univ : Set (Position Unit 2)) Position.party GlobalRQ GlobalRR
          (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
          (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) (ObsReply Unit (GOROVal 0)),
        Game.succProbability (exec (ucGTypedPushSystem (goroSetup 0)
          (fapakeUniform id).toGlobalProtocol (routeAccess S) {0}
          (goroOfflineCheckEnv 0) 10) [] 9).eval = 1) ∧
      (∃ S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
          (APAKEBackQ (List Bool)) APAKEBackR GlobalRQ GlobalRR (netSpec (List Bool) (List Bool)),
        Game.succProbability (exec (ucGTypedPushSystem (gRO fun _ => 0)
          (fapakeUniform id).toGlobalProtocol S {0} groOfflineCheckEnv 10) [] 9).eval = 1) := by
  obtain ⟨-, hgoro, -⟩ := advantage_pakeToApakeGORO_typedPush_offlineCheck_ge 1 false id id id
    SG hSG [] (fuel₁ := 25) (by decide) 9
  obtain ⟨S0, -, h0⟩ := exists_scopedSim_goro_typedPush_offlineCheck_zero_eval_eq 0 id 10
  obtain ⟨S1, -, h1⟩ := exists_sim_gro_typedPush_offlineCheck_zero_eval_eq (fun _ => 0) id 10
  exact ⟨le_trans (le_tsub_of_add_le_right
      (by norm_num [pakeToApakeGlobalOfflineIdealBound])) hgoro,
    ⟨S0, by simpa using (h0 [] (fuel₂ := 9) (by decide)).2⟩,
    ⟨S1, by simpa using (h1 [] (fuel₂ := 9) (by decide)).2⟩⟩

end Cslib.Crypto.Protocols.UC.TypedPush
