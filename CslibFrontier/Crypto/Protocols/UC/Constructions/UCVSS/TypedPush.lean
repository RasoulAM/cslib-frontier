/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Sampling.F4
import CslibFrontier.Tactic.UniformRelabel

/-!
# Statically Typed Pull-to-Push (`UC.TypedPush`) Lift for Feldman VSS (`UCVSS`)

Lifts the `n`-party `(fsmt, fbc)`-hybrid Feldman VSS protocol `vssProtocol`, ideal `fvss`
(`fvssCommitted`, `fvssHiding`), `2`-call simulator `vssSim`, `compSim`, concrete security,
`fvssHiding` separation, and `vssExecCutSource` / `Computational.Profile.execCut` realizations
(`UCVSS.Protocol`, `UCVSS.Realize`, `UCVSS.Concrete`, `UCVSS.ExecCut`) into `UC.TypedPush` via
`ucTypedPushSystem` (`#11047`). Original library infrastructure (no cited
quantitative theorem), mirroring `TypedPush.PullBridgeConcrete` and `TypedPush.Concrete`.

## Scope and model boundary

* **Embedded pull-bridge only (no ITM UC equivalence).** Covers pull-model components in
  `ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not native `PushComponent` or
  `EnvComponent`; honest-input blocking relies on the runtime `i ∈ C` check in `UC.corruptRouter`.
  No ITM UC equivalence [Canetti2020] is claimed.
* **Fixed-instance, single-session, static threshold corruption.** `(n, dealer, F, G, params, g,
  codec)` are fixed (`#5285`); `C : Finset (Fin n)` is static. Positive `fvssCommitted` lifts
  assume `g ≠ 0` and `VSSCorruptAdmissible dealer params.threshold C` (`C.card ≤ params.threshold`
  if `dealer ∉ C`; `params.threshold + C.card < n` if `dealer ∈ C`), excluding `Finset.univ` and
  over-threshold sets. Unrestricted `UC.Emulates`, `UC.Realizes`, `Computational.Realizes`, and
  `Computational.BoundedEmulation` are not claimed.
* **External-query fuel vs. total sampling budgets.** `ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) +
  1` counts external queries only: `1` for `dummyAdversary`, `2` for `vssSim`, `tA * 2` for
  `compSim (vssSim ...) A` (tighter than total-call `ucCompSimBound 2 tA = tA * 3 + 2`), and
  `tA * 2` for `compSim (hybridSim (vssSim ...)) A` (`hybridSim` makes `max 1 2 = 2` external
  queries per activation).
* **`fvssCommitted` leakage & early-open (`#11047`).** Leaks `s • g` (determining `s` when `g ≠ 0`
  unboundedly, and in constant time for fixed finite `F, G`), not statistical secrecy of `s`;
  unlocks `openedSecret` on the first single honest `.openReq` after `.deliverDeal`.
* **Execution-capped strict-PPT layer (`#5293`).** Inherits `[NeZero n]`, `[Finite G]`,
  polytime `codec.dec`, dyadic `∃ k, Fintype.card F ^ params.threshold = 2 ^ k`,
  `HasPolyRequestCost` on `Z`, uniform strict-PPT samplers (`Computational.Close`), and
  `SteadyAdversaryAdmissible` on general `A` (dropped in `isPPT_exec_vss_typedPush`, which certifies
  output laws via pull equivalence `eval_exec_ucTypedPushSystem` rather than a TM running
  `TypedPush`).
  `vss_execCut_dummy_typedPush_close` extracts a polytime-computable `bZ` from `HasPolyRequestCost`;
  general `A` takes a request-uniform `Machine.IsExtQueryBounded` bound `tA` and derives `tA * 2`.
* **Sharpness & `fvssHiding` separation.** On `vssProbeEnv`, `ucPullBridgeFuel bZ 1 = 4 * bZ + 1` is
  single-step sharp for `(vssProtocol, dummyAdversary)`, while `(fvssCommitted, vssSim)` decides at
  `2 * bZ + 1` (advantage `1` on `2 * bZ + 1 ≤ f < 4 * bZ + 1`, `0` at `4 * bZ + 1`).
  `ucPullBridgeFuel bZ 2` is not claimed tight from init; `not_vssSim_isExtQueryBounded_one` shows
  `vssSim`'s per-activation bound `2` is tight when some party is honest. Against `fvssHiding`,
  `commitLeakEnv` (`C = ∅`, `3` external queries, `1` coin) gives exact advantage `1 / 2` for any
  `Machine.IsExtQueryBounded` simulator at sufficient real and ideal fuel, and refutes
  `Game.IndistinguishableWithin` (at sufficient real fuel) and `Computational.Close` (at eventually
  sufficient real fuel) for arbitrary simulators (no `Machine.IsExtQueryBounded` bound) and
  arbitrary ideal fuel schedules.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCVSS.vssProbeEnv`: `bZ`-query `.commitB .poll` probe environment.

## Main results

* **Sampling budgets:** `isQueryBounded_run_fvss_typedPush`,
  `isQueryBounded_run_vssProtocol_typedPush`.
* **`fvssCommitted` lifts:** `eval_exec_vssProtocol_dummy_typedPush_eq`,
  `eval_exec_vssProtocol_compSim_typedPush_eq`,
  `vssProtocol_dummy_typedPush_indistinguishableWithin`,
  `vssProtocol_compSim_typedPush_indistinguishableWithin`,
  `vssProtocol_compose_typedPush_indistinguishableWithin`,
  `vssProtocol_threshold_typedPush_indistinguishableWithin`,
  `vssProtocol_typedPush_of_polyBounded`, `vssProtocol_typedPush_indistinguishable`.
* **`Profile.execCut` lifts:** `isPPT_exec_vss_typedPush`, `vss_execCut_dummy_typedPush_concrete`,
  `vss_execCut_typedPush_concrete`, `vss_execCut_dummy_typedPush_close`,
  `vss_execCut_typedPush_close`.
* **Separation & sharpness:** `advantage_vssProtocol_fvssHiding_typedPush_commitLeakTest`,
  `not_vssProtocol_fvssHiding_typedPush_indistinguishableWithin`,
  `not_vssProtocol_fvssHiding_typedPush_close`, `vss_typedPush_fuel_sharpness`,
  `not_vssSim_isExtQueryBounded_one`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.UCVSS.vssProbeEnv_isQueryBounded`: total-call budget `bZ`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], [P. Feldman, *A Practical Scheme for
  Non-interactive Verifiable Secret Sharing*][Feldman1987], and [D. Boneh, V. Shoup, *A Graduate
  Course in Applied Cryptography*, Version 0.6][BonehShoup2023]: background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS

open Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability Turing.MultiTapeTM
open _root_.Cslib.Crypto.Protocols.UC.Computational (ConcreteProfile RuntimeBudget Sampler sampled)
open scoped NNReal

/-! ### 1. Reachable-run sampling budgets -/

/-- Reachable-run sampling-call budget for `fvss` (`fvssCommitted`, `fvssHiding`), all `C, fuel`. -/
theorem isQueryBounded_run_fvss_typedPush (n : ℕ) (dealer : Fin n) (S L : Type) (leak : S → L)
    {AdvQ AdvR : Type}
    {A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR}
    {C : Finset (Fin n)} {Z : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR}
    {κ tA tZ : ℕ} {z : List Bool} (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (ucTypedPushSystem (fvss n dealer S L leak).toProtocol A C Z κ) z
      fuel).IsQueryBounded (tA + fuel * max tZ tA) := by
  have hF : ((fvss n dealer S L leak).toProtocol κ C).IsBounded 0 := by
    simpa only [Polynomial.eval_zero] using fvss_polyBounded n dealer S L leak κ C
  simpa only [Nat.add_zero, Nat.max_zero] using isQueryBounded_run_ucTypedPushSystem hF hA hZ fuel

/-- Reachable-run sampling-call budget for `(vssProtocol, A)` (all `C`, all `fuel`, no `g ≠ 0`). -/
theorem isQueryBounded_run_vssProtocol_typedPush (n : ℕ) (dealer : Fin n) (F G : Type) [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) {AdvQ AdvR : Type}
    {A : ExecAdversary n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) AdvQ AdvR}
    {C : Finset (Fin n)} {Z : Environment n (VSSInput F) (VSSOutput F) AdvQ AdvR}
    {κ tA tZ : ℕ} {z : List Bool} (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (ucTypedPushSystem (vssProtocol n dealer F G params g codec) A C Z κ) z
      fuel).IsQueryBounded (tA + (n + 3) + fuel * max tZ (max tA (n + 3))) :=
  isQueryBounded_run_ucTypedPushSystem (by
    simpa only [Polynomial.eval_C] using vssProtocol_polyBounded n dealer F G params g codec κ C)
    hA hZ fuel

/-! ### 2. Exact `0`-error, concrete, and composition lifts for `fvssCommitted` -/

section CommittedRealization

variable (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
  [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
  {g : G} (hg : g ≠ 0) (codec : ShareCodec F)

include hg

/-- Exact `0`-error dummy-adversary `TypedPush.exec` equality under `VSSCorruptAdmissible`. -/
theorem eval_exec_vssProtocol_dummy_typedPush_eq (C : Finset (Fin n))
    (Z : Environment n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)))
    (κ : ℕ) (z : List Bool) {bZ fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel₁ : ucPullBridgeFuel bZ 1 ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ 2 ≤ fuel₂)
    (hC : VSSCorruptAdmissible dealer params.threshold C) :
    (TypedPush.exec (ucTypedPushSystem (vssProtocol n dealer F G params g codec)
        (dummyAdversary n _ _) C Z κ) z fuel₁).eval =
      (TypedPush.exec (ucTypedPushSystem (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) C Z κ) z fuel₂).eval := by
  rw [eval_exec_ucTypedPushSystem _ (dummyAdversary n _ _) C Z κ z hZ
      (Machine.isExtQueryBounded_id _) hfuel₁,
    eval_exec_ucTypedPushSystem _ (vssSim n dealer F G params g codec) C Z κ z hZ
      (vssSim_isBounded n dealer F G params g codec κ C).isExtQueryBounded hfuel₂,
    exec_dummyAdversary]
  exact eval_exec_vssProtocol_eq_ideal dealer params hg codec κ C hC.1 hC.2 (Z κ z)

/-- Concrete `0`-error `Game.IndistinguishableWithin` lift for `(dummyAdversary, vssSim)`. -/
theorem vssProtocol_dummy_typedPush_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → UCTest n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hAdm : ∀ κ r t, Within κ r t → VSSCorruptAdmissible dealer params.threshold t.corrupted)
    (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ t.aux)
    (hfuel₂ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) 2 ≤ fuel₂ κ t.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (vssProtocol n dealer F G params g codec) (dummyAdversary n _ _) fuel₁)
      (ucTypedPushGame (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) fuel₂) Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    ((vssProtocol_dummy_indistinguishableWithin n dealer F G params hg codec).of_within
      (fun _ r => r) hAdm)
    (fun κ r t hw => ⟨bZ κ r, 1, hZ κ r t hw, Machine.isExtQueryBounded_id _, hfuel₁ κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, 2, hZ κ r t hw,
      (vssSim_isBounded n dealer F G params g codec κ t.corrupted).isExtQueryBounded,
      hfuel₂ κ r t hw⟩)

/-- Concrete `0`-error single-session UC composition lift in `ucTypedPushGame` for any hybrid
protocol `ρ`, with simulator external-query budget `tA κ * 2` (`hybridSim` makes `max 1 2 = 2`
external queries per activation). -/
theorem vssProtocol_compose_typedPush_indistinguishableWithin
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (ρ : HybridProtocol n In Out NetQ NetR (VSSInput F) (VSSOutput F)) (A : ExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (NetR ⊕ RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)) AdvQ AdvR)
    {tA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hAdm : ∀ κ r t, Within κ r t → VSSCorruptAdmissible dealer params.threshold t.corrupted)
    (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuel₁ κ t.aux)
    (hfuel₂ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) (tA κ * 2) ≤ fuel₂ κ t.aux) :
    (∀ κ C, (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (vssSim n dealer F G params g codec)) A κ C).IsExtQueryBounded (tA κ * 2)) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (UC.compose ρ (vssProtocol n dealer F G params g codec)) A fuel₁)
        (ucTypedPushGame (UC.compose ρ (fvssCommitted n dealer F G g).toProtocol)
          (compSim (hybridSim (vssSim n dealer F G params g codec)) A) fuel₂)
        Within (fun _ _ => 0) := by
  have hS κ C : (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (vssSim n dealer F G params g codec)) A κ C).IsExtQueryBounded (tA κ * 2) := by
    refine (hA κ C).comp fun q s => ?_
    have hfwd (rq : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n (VSSInput F) (VSSBackQ n F))) :
        ProbOracleComp.IsQueryBounded
          ((StateT.lift (outerReply (OuterR₁ := RoutedNetR (VSSOutput F)
            (VSSFullNetR n F G params.threshold)) <$>
            queryNet (NetR := RoutedNetR Out
              (NetR ⊕ RoutedNetR (VSSOutput F) (VSSBackR n F G))) rq)).run s) 2 := by
      simp only [StateT.run_lift, bind_pure_comp, Functor.map_map,
        OracleComp.isCostBounded_map_iff]
      exact (ProbOracleComp.IsQueryBounded.query rq).mono (by omega)
    rcases q with p | q | q
    · exact hfwd (.inl p)
    · exact hfwd (.inr (.inl q))
    · let S₀ := vssSim n dealer F G params g codec κ C
      let emb : RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) →
          RoutedNetR Out (NetR ⊕ RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)) :=
        fun r => .inr (.inr r)
      have hmap : liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
          ((emb <$> S₀.handle q).run s) =
          (fun p => (emb p.1, p.2)) <$> liftSubNet ((S₀.handle q).run s) :=
        (congrArg liftSubNet (StateT.run_map _ _ _)).trans (OracleComp.interpret_map _ _ _)
      change ProbOracleComp.IsQueryBounded (liftSubNet ((emb <$> S₀.handle q).run s)) 2
      rw [hmap]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      exact ((vssSim_isBounded n dealer F G params g codec κ C).isExtQueryBounded q s).interpret
        fun
          | .inl _ => OracleComp.IsCostBounded.query _
          | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
              (ProbOracleComp.IsQueryBounded.query _)
  exact ⟨hS, ucTypedPushGame_indistinguishableWithin
    ((vssProtocol_compose_indistinguishableWithin n dealer F G params hg codec ρ A).of_within
      (fun _ r => r) hAdm)
    (fun κ r t hw => ⟨bZ κ r, tA κ, hZ κ r t hw, hA κ t.corrupted, hfuel₁ κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, tA κ * 2, hZ κ r t hw, hS κ t.corrupted, hfuel₂ κ r t hw⟩)⟩

section GeneralAdv

variable {AdvQ AdvR : Type}
  (A : ExecAdversary n (VSSInput F) (VSSOutput F)
    (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) AdvQ AdvR)

/-- Exact `0`-error `TypedPush.exec` equality for `(vssProtocol, A)` vs. `compSim vssSim A`. -/
theorem eval_exec_vssProtocol_compSim_typedPush_eq (C : Finset (Fin n))
    (hC : VSSCorruptAdmissible dealer params.threshold C)
    (Z : Environment n (VSSInput F) (VSSOutput F) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * 2) ≤ fuel₂) :
    (TypedPush.exec (ucTypedPushSystem (vssProtocol n dealer F G params g codec) A C Z κ)
        z fuel₁).eval = (TypedPush.exec (ucTypedPushSystem (fvssCommitted n dealer F G g).toProtocol
        (compSim (vssSim n dealer F G params g codec) A) C Z κ) z fuel₂).eval := by
  rw [eval_exec_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁,
    eval_exec_ucTypedPushSystem _ (compSim (vssSim n dealer F G params g codec) A) C Z κ z hZ
      (hA.comp (vssSim_isBounded n dealer F G params g codec κ C).isExtQueryBounded) hfuel₂,
    exec_eq_exec_dummy, exec_dummyAdversary, exec_compSim]
  exact eval_exec_vssProtocol_eq_ideal dealer params hg codec κ C hC.1 hC.2
    (absorbAdversary C A Z κ z)

section ConcreteGame

variable {Resource : Type*} {tA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsExtQueryBounded (tA κ))
  {Within : ℕ → Resource → UCTest n (VSSInput F) (VSSOutput F) AdvQ AdvR → Prop}
  {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
  (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
  (hfuel₁ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuel₁ κ t.aux)
  (hfuel₂ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) (tA κ * 2) ≤ fuel₂ κ t.aux)

include hA hZ hfuel₁ hfuel₂

/-- Concrete `0`-error `compSim (vssSim ...) A` lift with external-query budget `tA κ * 2`. -/
theorem vssProtocol_compSim_typedPush_indistinguishableWithin
    (hAdm : ∀ κ r t, Within κ r t → VSSCorruptAdmissible dealer params.threshold t.corrupted) :
    (∀ κ C, (compSim (vssSim n dealer F G params g codec) A κ C).IsExtQueryBounded (tA κ * 2)) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (vssProtocol n dealer F G params g codec) A fuel₁)
        (ucTypedPushGame (fvssCommitted n dealer F G g).toProtocol
          (compSim (vssSim n dealer F G params g codec) A) fuel₂) Within (fun _ _ => 0) :=
  have hS κ C := (hA κ C).comp (vssSim_isBounded n dealer F G params g codec κ C).isExtQueryBounded
  ⟨hS, ucTypedPushGame_indistinguishableWithin
    ((vssProtocol_compSim_indistinguishableWithin n dealer F G params hg codec A).of_within
      (fun _ r => r) hAdm)
    (fun κ r t hw => ⟨bZ κ r, tA κ, hZ κ r t hw, hA κ t.corrupted, hfuel₁ κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, tA κ * 2, hZ κ r t hw, hS κ t.corrupted, hfuel₂ κ r t hw⟩)⟩

/-- Honest-majority (`2 * params.threshold < n`) concrete `0`-error typed-push lift. -/
theorem vssProtocol_threshold_typedPush_indistinguishableWithin (h2t : 2 * params.threshold < n)
    (hCard : ∀ κ r t, Within κ r t → t.corrupted.card ≤ params.threshold) :
    Game.IndistinguishableWithin (ucTypedPushGame (vssProtocol n dealer F G params g codec) A fuel₁)
      (ucTypedPushGame (fvssCommitted n dealer F G g).toProtocol
        (compSim (vssSim n dealer F G params g codec) A) fuel₂) Within (fun _ _ => 0) :=
  (vssProtocol_compSim_typedPush_indistinguishableWithin n dealer F G params hg codec A hA
    hZ hfuel₁ hfuel₂ fun κ r t hw => ⟨fun _ => hCard κ r t hw, fun _ =>
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (hCard κ r t hw) params.threshold) (by omega)⟩).2

end ConcreteGame

/-! ### 3. Polynomial-call-bounded and asymptotic statistical lifts -/

/-- `VSSCorruptAdmissible`-guarded polynomial-call-bounded lift: `compSim (vssSim ...) A` has
total-call budget `pA * 3 + 2` (`SimPolyBound (compSimPoly 2)`) and exact `0` advantage. -/
theorem vssProtocol_typedPush_of_polyBounded {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    (compSim (vssSim n dealer F G params g codec) A).PolyBounded (pA * 3 + 2) ∧
      SimPolyBound (compSimPoly 2) pA (pA * 3 + 2) ∧
      ∀ (C : Finset (Fin n)), VSSCorruptAdmissible dealer params.threshold C →
        ∀ (Z : Environment n (VSSInput F) (VSSOutput F) AdvQ AdvR) {pZ : Polynomial ℕ},
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ},
            ucPullBridgeFuel (pZ.eval κ) (pA.eval κ) ≤ fuel₁ →
            ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * 2) ≤ fuel₂ →
            Game.advantage
              (TypedPush.exec (ucTypedPushSystem (vssProtocol n dealer F G params g codec)
                A C Z κ) z fuel₁).eval
              (TypedPush.exec (ucTypedPushSystem (fvssCommitted n dealer F G g).toProtocol
                (compSim (vssSim n dealer F G params g codec) A) C Z κ) z fuel₂).eval = 0 := by
  have hSim : (vssSim n dealer F G params g codec).PolyBounded 2 := fun κ C => by
    simpa only [Polynomial.eval_ofNat] using vssSim_isBounded n dealer F G params g codec κ C
  have hpoly : pA * (2 + 1) + 2 = pA * 3 + 2 := by norm_num
  refine ⟨hpoly ▸ compSim_polyBounded hSim hA, hpoly ▸ simPolyBound_compSim 2 pA,
    fun C hC Z pZ hZ κ z _ _ hf₁ hf₂ => ?_⟩
  rw [eval_exec_vssProtocol_compSim_typedPush_eq n dealer F G params hg codec A C hC Z κ z
    ((hZ κ z).of_le fun q => by cases q <;> simp) (hA κ C).isExtQueryBounded hf₁ hf₂,
    Game.advantage_self]

/-- Asymptotic `Game.Indistinguishable` lift for `pA`-bounded `A` over `VSSCorruptAdmissible` tests
with a polynomial budget `pZ` and eventually sufficient `(fuel₁, fuel₂)`. -/
theorem vssProtocol_typedPush_indistinguishable {pA : Polynomial ℕ} (hA : A.PolyBounded pA)
    (fuel₁ fuel₂ : ℕ → List Bool → ℕ) :
    Game.Indistinguishable (ucTypedPushGame (vssProtocol n dealer F G params g codec) A fuel₁)
      (ucTypedPushGame (fvssCommitted n dealer F G g).toProtocol
        (compSim (vssSim n dealer F G params g codec) A) fuel₂)
      (fun test => VSSCorruptAdmissible dealer params.threshold test.corrupted ∧
        ∃ pZ : Polynomial ℕ, test.env.PolyBounded pZ ∧ ∀ᶠ κ in Filter.atTop,
          ucPullBridgeFuel (pZ.eval κ) (pA.eval κ) ≤ fuel₁ κ test.aux ∧
            ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * 2) ≤ fuel₂ κ test.aux) := by
  obtain ⟨_, _, hadv⟩ := vssProtocol_typedPush_of_polyBounded n dealer F G params hg codec A hA
  rintro test ⟨hC, pZ, hZ, hfuel⟩ c
  refine (negligible_zero c).congr' ?_
  filter_upwards [hfuel] with κ ⟨hf₁, hf₂⟩
  dsimp only [ucTypedPushGame, typedPushGame]
  rw [hadv test.corrupted hC test.env hZ κ test.aux hf₁ hf₂]

end GeneralAdv

end CommittedRealization

/-! ### 4. Execution-capped (`vssExecCutSource` / `Profile.execCut`) lifts -/

private theorem ucPullBridgeFuel_mono_right (bZ : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    ucPullBridgeFuel bZ t₁ ≤ ucPullBridgeFuel bZ t₂ :=
  Nat.add_le_add_right (Nat.mul_le_mul_left (2 * bZ) (Nat.add_le_add_right h 1)) 1

private theorem sampled_typedPush_eq_on_support {n : ℕ} {I O NQ NR Q R : Type}
    (π : Protocol n I O NQ NR) (A : ExecAdversary n I O NQ NR Q R) (C : Finset (Fin n))
    (Z : Environment n I O Q R) (draw : Sampler) (fuel : ℕ → List Bool → ℕ) (κ : ℕ)
    {bZ : List Bool → ℕ} {tA : ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel κ z) :
    sampled (fun κ' z => TypedPush.exec (ucTypedPushSystem π A C Z κ') z (fuel κ' z)) draw κ =
      sampled (UC.exec π A C Z) draw κ :=
  PMF.bind_congr_on_support (draw κ).eval _ _ fun z hz =>
    eval_exec_ucTypedPushSystem π A C Z κ z (hZ z hz) hA (hfuel z hz)

section ExecCut

variable (n : ℕ) [NeZero n] (dealer : Fin n) {F G : Type}
  [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] [Finite G]
  (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
  {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
  (hdec : ComputableInPolyTime codec.dec encBits (encSilentOption encF))
  (hdyad : ∃ k, Fintype.card F ^ params.threshold = 2 ^ k)

include hdec hdyad

/-- Uniform closed strict-PPT output laws for sufficiently fueled embedded `(vssProtocol, A)` and
`(fvssCommitted, compSim vssSim A)` (all `C`, no `g ≠ 0`, no `SteadyAdversaryAdmissible`),
certified via pull equivalence (`eval_exec_ucTypedPushSystem`) rather than a TM running
`TypedPush`. -/
theorem isPPT_exec_vss_typedPush {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) Q R}
    (hA : A.IsPPT (vssRealNetPort n params.threshold decF decG) control)
    (hACost : AdversaryRequestCostBounded (vssRealNetPort n params.threshold decF decG) control A)
    (C : Finset (Fin n)) {Z : Environment n (VSSInput F) (VSSOutput F) Q R}
    (hZ : Z.IsPPT (vssPartyPort n decF) control)
    (hZCost : HasPolyRequestCost (vssPartyPort n decF) control Z)
    {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZext : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ fuel₂ κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
        (ucTypedPushSystem (vssProtocol n dealer F G params g codec) A C Z κ) z (fuel₁ κ z)) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
        (fvssCommitted n dealer F G g).toProtocol
        (compSim (vssSim n dealer F G params g codec) A) C Z κ) z (fuel₂ κ z)) :=
  ⟨(isPPT_real_exec_vss_execCut n dealer params g codec decF decG hdec hdyad control hA hACost C
      hZ hZCost).congr fun κ z =>
      (eval_exec_ucTypedPushSystem _ A C Z κ z (hZext κ z) (hAext κ) (hfuel₁ κ z)).symm,
    (isPPT_ideal_exec_vss_execCut n dealer params g codec decF decG hdec hdyad control hA hACost C
      hZ hZCost).congr fun κ z =>
      (eval_exec_ucTypedPushSystem _ (compSim (vssSim n dealer F G params g codec) A) C Z κ z
        (hZext κ z) ((hAext κ).comp
          (vssSim_isBounded n dealer F G params g codec κ C).isExtQueryBounded) (hfuel₂ κ z)).symm⟩

section Dummy

variable (C : Finset (Fin n))
  (Z : Environment n (VSSInput F) (VSSOutput F)
    (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
    (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)))

/-- Concrete `RuntimeBudget` `vssExecCutSource` → `vssExecCutTarget` (`Profile.execCut`) lift for
`(dummyAdversary, vssSim)` with query/fuel bounds only on `(draw κ).eval.support`. -/
theorem vss_execCut_dummy_typedPush_concrete (hg : g ≠ 0) (minCap : ℕ → ℕ) (κ : ℕ)
    (r : RuntimeBudget) (draw : Sampler)
    (hTest : let rP := vssRealNetPort n params.threshold decF decG
      (ConcreteProfile.ofRuntime (vssPartyPort n decF) rP
        (vssExecCutSource n dealer params.threshold decF decG rP) minCap).tester
          κ r (dummyAdversary n _ _) C Z draw)
    {bZ : List Bool → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZext : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) 1 ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) 2 ≤ fuel₂ κ z) :
    let rP := vssRealNetPort n params.threshold decF decG
    let S := vssSim n dealer F G params g codec
    (vssExecCutTarget n dealer g decF decG rP).Eligible rP S ∧
      (ConcreteProfile.ofRuntime (vssPartyPort n decF) rP
        (vssExecCutTarget n dealer g decF decG rP) minCap).tester κ r S C Z draw ∧
      Game.advantage (sampled (fun κ' z => TypedPush.exec (ucTypedPushSystem
          (vssProtocol n dealer F G params g codec) (dummyAdversary n _ _) C Z κ')
          z (fuel₁ κ' z)) draw κ)
        (sampled (fun κ' z => TypedPush.exec (ucTypedPushSystem
          (fvssCommitted n dealer F G g).toProtocol S C Z κ') z (fuel₂ κ' z)) draw κ) = 0 := by
  have w := vss_execCut_dummy_concreteWitness n dealer params hg codec decF decG hdec hdyad minCap
  refine ⟨w.eligible, w.carry κ r C Z draw hTest, ?_⟩
  rw [sampled_typedPush_eq_on_support _ (dummyAdversary n _ _) C Z draw fuel₁ κ hZext
      (Machine.isExtQueryBounded_id _) hfuel₁,
    sampled_typedPush_eq_on_support _ (vssSim n dealer F G params g codec) C Z draw fuel₂ κ hZext
      (vssSim_isBounded n dealer F G params g codec κ C).isExtQueryBounded hfuel₂]
  exact le_antisymm (w.bound κ r C Z draw hTest) zero_le

/-- Asymptotic `vssExecCutSource` → `vssExecCutTarget` lift for `(dummyAdversary, vssSim)`:
eligibility, test carry, polytime `bZ` from `HasPolyRequestCost`, and `Computational.Close`. -/
theorem vss_execCut_dummy_typedPush_close (hg : g ≠ 0)
    (hTest : let rP := vssRealNetPort n params.threshold decF decG
      (vssExecCutSource n dealer params.threshold decF decG rP).Tests
        (vssPartyPort n decF) rP (dummyAdversary n _ _) C Z) :
    let rP := vssRealNetPort n params.threshold decF decG
    let S := vssSim n dealer F G params g codec
    (vssExecCutTarget n dealer g decF decG rP).Eligible rP S ∧
      (vssExecCutTarget n dealer g decF decG rP).Tests (vssPartyPort n decF) rP S C Z ∧
      (∃ bZ : ℕ × List Bool → ℕ, ComputableInPolyTime bZ (encProd encUnary encBits) encUnary ∧
        ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ (κ, z))) ∧
      ∀ {bZ fuel : ℕ → List Bool → ℕ}, (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) 2 ≤ fuel κ z) →
        Computational.Close
          (fun κ z => TypedPush.exec (ucTypedPushSystem (vssProtocol n dealer F G params g codec)
            (dummyAdversary n _ _) C Z κ) z (fuel κ z))
          (fun κ z => TypedPush.exec (ucTypedPushSystem (fvssCommitted n dealer F G g).toProtocol
            S C Z κ) z (fuel κ z)) := by
  have ⟨_, ⟨bZ₀, hbZ₀, hcost⟩, _⟩ := hTest
  have w := vss_execCut_dummy_witness n dealer params hg codec decF decG hdec hdyad
  exact ⟨w.eligible, w.carry C Z hTest, ⟨bZ₀, hbZ₀, fun κ z => (hcost κ z).of_le fun
      | .inl _ => le_rfl | .inr _ => Nat.succ_le_succ (Nat.zero_le _)⟩,
    fun {bZ _} hZext hfuel => typedPush_of_close (w.close C Z hTest) hZext
      (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => (vssSim_isBounded n dealer F G params g codec κ C).isExtQueryBounded)
      (fun κ z => (ucPullBridgeFuel_mono_right (bZ κ z) (by omega : 1 ≤ 2)).trans (hfuel κ z))
      hfuel⟩

end Dummy

section General

variable (hg : g ≠ 0) {Q R : Type} (control : WordPort Q R)
  {A : ExecAdversary n (VSSInput F) (VSSOutput F)
    (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) Q R}
  (hA : (vssExecCutSource n dealer params.threshold decF decG control).Eligible control A)
  (C : Finset (Fin n)) (Z : Environment n (VSSInput F) (VSSOutput F) Q R)

include hg hA

/-- Concrete `RuntimeBudget` `vssExecCutSource` → `vssExecCutTarget` (`Profile.execCut`) lift for
eligible `A` and `compSim (vssSim ...) A`, deriving `tA * 2` internally. -/
theorem vss_execCut_typedPush_concrete (minCap : ℕ → ℕ) (κ : ℕ) (r : RuntimeBudget) (draw : Sampler)
    (hTest : (ConcreteProfile.ofRuntime (vssPartyPort n decF) control
      (vssExecCutSource n dealer params.threshold decF decG control) minCap).tester κ r A C Z draw)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZext : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hAext : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (tA * 2) ≤ fuel₂ κ z) :
    let S := compSim (vssSim n dealer F G params g codec) A
    (vssExecCutTarget n dealer g decF decG control).Eligible control S ∧
      (ConcreteProfile.ofRuntime (vssPartyPort n decF) control
        (vssExecCutTarget n dealer g decF decG control) minCap).tester κ r S C Z draw ∧
      Game.advantage (sampled (fun κ' z => TypedPush.exec (ucTypedPushSystem
          (vssProtocol n dealer F G params g codec) A C Z κ') z (fuel₁ κ' z)) draw κ)
        (sampled (fun κ' z => TypedPush.exec (ucTypedPushSystem
          (fvssCommitted n dealer F G g).toProtocol S C Z κ') z (fuel₂ κ' z)) draw κ) = 0 := by
  have w := vss_execCut_concreteWitness n dealer params hg codec decF decG hdec hdyad
    control minCap hA
  refine ⟨w.eligible, w.carry κ r C Z draw hTest, ?_⟩
  rw [sampled_typedPush_eq_on_support _ A C Z draw fuel₁ κ hZext hAext hfuel₁,
    sampled_typedPush_eq_on_support _ (compSim (vssSim n dealer F G params g codec) A) C Z draw
      fuel₂ κ hZext (hAext.comp
        (vssSim_isBounded n dealer F G params g codec κ C).isExtQueryBounded) hfuel₂]
  exact le_antisymm (w.bound κ r C Z draw hTest) zero_le

/-- Asymptotic `vssExecCutSource` → `vssExecCutTarget` (`Profile.execCut`) lift for eligible `A` and
`compSim (vssSim ...) A`, taking explicit `bZ` and request-uniform `tA` and deriving `tA κ * 2`. -/
theorem vss_execCut_typedPush_close
    (hTest : (vssExecCutSource n dealer params.threshold decF decG control).Tests
      (vssPartyPort n decF) control A C Z) {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZext : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ fuel κ z) :
    let S := compSim (vssSim n dealer F G params g codec) A
    (vssExecCutTarget n dealer g decF decG control).Eligible control S ∧
      (vssExecCutTarget n dealer g decF decG control).Tests (vssPartyPort n decF) control S C Z ∧
      Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem (vssProtocol n dealer F G params g codec)
          A C Z κ) z (fuel κ z))
        (fun κ z => TypedPush.exec (ucTypedPushSystem (fvssCommitted n dealer F G g).toProtocol
          S C Z κ) z (fuel κ z)) := by
  have w := vss_execCut_witness n dealer params hg codec decF decG hdec hdyad control hA
  exact ⟨w.eligible, w.carry C Z hTest, typedPush_of_close (w.close C Z hTest) hZext hAext
      (fun κ => (hAext κ).comp (vssSim_isBounded n dealer F G params g codec κ C).isExtQueryBounded)
      (fun κ z => (ucPullBridgeFuel_mono_right (bZ κ z) (by omega : tA κ ≤ tA κ * 2)).trans
        (hfuel κ z)) hfuel⟩

end General

end ExecCut

/-! ### 5. Lifted `1 / 2` separation against `fvssHiding` -/

private theorem commitLeakEnv_isExtQueryBounded (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (commitLeakEnv n dealer F G t g κ z) 3 := by
  dsimp only [commitLeakEnv, queryParty, queryAdv]
  exact ((ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin 1)).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private def truncExt {ι : Type} {spec : ι → Type} {α : Type} (dflt : α) :
    ProbOracleComp spec α → ℕ → ProbOracleComp spec α
  | .pure a, _ => .pure a
  | .liftBind (.inl m) cont, k => .liftBind (.inl m) fun r => truncExt dflt (cont r) k
  | .liftBind (.inr _) _, 0 => .pure dflt
  | .liftBind (.inr q) cont, k + 1 => .liftBind (.inr q) fun r => truncExt dflt (cont r) k

private def truncAdv {n : ℕ} {I O NQ NR Q R : Type} (r₀ : R) (f : ℕ)
    (A : ExecAdversary n I O NQ NR Q R) : ExecAdversary n I O NQ NR Q R := fun κ C =>
  { State := (A κ C).State, init := (A κ C).init,
    handle := fun q s => truncExt (r₀, s) (((A κ C).handle q).run s) f }

private theorem truncExt_isQueryBounded {ι : Type} {spec : ι → Type} {α : Type} (dflt : α)
    (p : ProbOracleComp spec α) (k : ℕ) :
    ProbOracleComp.IsQueryBounded (truncExt dflt p k) k := by
  induction p generalizing k with
  | pure a => exact .pure a k
  | liftBind u _ ih =>
    rcases u with _ | _
    · exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le _, fun r => ih r k⟩
    · cases k with
      | zero => exact .pure dflt 0
      | succ k => exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.succ_pos _, fun r => ih r k⟩

private theorem advance_truncExt_succ {ι : Type} {spec : ι → Type} {α : Type} (dflt : α)
    (p : ProbOracleComp spec α) (k : ℕ) :
    UC.advance (truncExt dflt p (k + 1)) =
      (fun | .done a => .done a | .wait q c => .wait q fun r => truncExt dflt (c r) k) <$>
        UC.advance p := by
  induction p with
  | pure _ => rfl
  | liftBind u _ ih =>
    rcases u with _ | _
    · simp only [truncExt, UC.advance, map_bind]
      exact bind_congr ih
    · rfl

private theorem eval_run_truncAdv {n : ℕ} {I O NQ NR Q R : Type}
    (π : Protocol n I O NQ NR) (A : ExecAdversary n I O NQ NR Q R) (C : Finset (Fin n))
    (Z : Environment n I O Q R) (κ : ℕ) (z : List Bool) (r₀ : R) (f : ℕ) :
    (TypedPush.run (ucTypedPushSystem π A C Z κ) z f).eval =
      (TypedPush.run (ucTypedPushSystem π (truncAdv r₀ f A) C Z κ) z f).eval := by
  let S₁ := ucTypedPushSystem π A C Z κ
  let S₂ := ucTypedPushSystem π (truncAdv r₀ f A) C Z κ
  let Rel (m : ℕ) (a₁ a₂ : UCAdvState n I O NQ NR R (A κ C).State) : Prop :=
    (∃ s, a₁ = .idle s ∧ a₂ = .idle s) ∨
      ∃ d k c, m ≤ k ∧ a₁ = .waiting c ∧ a₂ = .waiting fun r => truncExt d (c r) k
  have hloop : ∀ m, m ≤ f → ∀ ts (st₁ : SystemState S₁) (st₂ : SystemState S₂),
      st₁.env = st₂.env → st₁.node .proto = st₂.node .proto →
      Rel m (st₁.node .adv) (st₂.node .adv) →
      (fun x => x.1.output) <$> runFrom S₁ m ts st₁ =
        (fun x => x.1.output) <$> runFrom S₂ m ts st₂ := by
    intro m
    induction m with
    | zero => exact fun _ _ _ _ _ _ _ => by simp [runFrom_zero]
    | succ m ih =>
      intro hmf ts st₁ st₂ hE hP hA
      have hm := Nat.le_of_succ_le hmf
      have hAm : Rel m _ _ := hA.imp id fun ⟨d, k, c, hk, h1, h2⟩ => ⟨d, k, c, by omega, h1, h2⟩
      cases ho : ts.output with
      | some _ => simp [runFrom_of_output_isSome, ho]
      | none =>
        cases ht : ts.token with
        | env d =>
          simp only [runFrom_succ_env _ m ho ht, map_bind]
          exact (congrArg (· >>= _) (congrArg (S₁.env.handle d) hE)).trans
            (bind_congr fun _ => ih hm _ _ _ rfl hP hAm)
        | node i inp =>
          by_cases hh : i ∈ ts.halted
          · simpa only [runFrom_succ_node_of_mem_halted _ m ho ht hh] using ih hm _ _ _ hE hP hAm
          · simp only [runFrom_succ_node _ m ho ht hh, map_bind]
            cases i with
            | proto =>
              exact (congrArg (· >>= _) (congrArg ((S₁.comp .proto).handle inp) hP)).trans
                (bind_congr fun _ => ih hm _ _ _ hE rfl hAm)
            | adv =>
              have hadv (p) (d : R × (A κ C).State) {k : ℕ} (hk : m + 1 ≤ k) :
                  ((ucAdvAction <$> UC.advance p) >>= fun x => (fun y => y.1.output) <$>
                      runFrom S₁ m (ts.stepNode S₁.wiring .adv x.1) (st₁.updateNode .adv x.2)) =
                    ((ucAdvAction <$> UC.advance (truncExt d p k)) >>= fun x =>
                      (fun y => y.1.output) <$> runFrom S₂ m (ts.stepNode S₂.wiring .adv x.1)
                        (st₂.updateNode .adv x.2)) := by
                obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                simp only [advance_truncExt_succ, bind_map_left]
                exact bind_congr fun
                  | .done (_, s') => ih hm _ _ _ hE hP (.inl ⟨s', rfl, rfl⟩)
                  | .wait _ c => ih hm _ _ _ hE hP (.inr ⟨d, k', c, by omega, rfl, rfl⟩)
              rcases inp with ⟨_ | _, v⟩ <;> rcases hA with ⟨s, h1, h2⟩ | ⟨d, k, c, hk, h1, h2⟩ <;>
                rw [h1, h2]
              · exact hadv _ (r₀, s) hmf
              · exact ih hm _ _ _ hE hP (.inr ⟨d, k, c, by omega, rfl, rfl⟩)
              · exact ih hm _ _ _ hE hP (.inl ⟨s, rfl, rfl⟩)
              · exact hadv (c v) d hk
  simp only [eval_run, eval_init_ucTypedPushSystem, pmf_norm, Function.comp_def]
  refine congrArg _ (funext fun sA => congrArg _ (funext fun sP => ?_))
  simpa only [ProbComp.eval_map] using congrArg ProbComp.eval
    (hloop f le_rfl (SchedulerState.initial z) _ _ rfl rfl (.inl ⟨sA, rfl, rfl⟩))

section HidingSeparation

variable (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
  [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
  {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
  (S : ExecAdversary n (VSSInput F) (VSSOutput F) (VSSBackQ n F) (VSSBackR n F Unit)
    (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
    (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)))

include hg

/-- Exact `1 / 2` advantage of `commitLeakTest` (`C = ∅`) against `fvssHiding` at enough fuel. -/
theorem advantage_vssProtocol_fvssHiding_typedPush_commitLeakTest
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {κ tS : ℕ} (hS : (S κ ∅).IsExtQueryBounded tS)
    (hfuel₁ : ucPullBridgeFuel 3 1 ≤ fuel₁ κ []) (hfuel₂ : ucPullBridgeFuel 3 tS ≤ fuel₂ κ []) :
    let t := commitLeakTest n dealer F G params.threshold g
    Game.advantage
      (ucTypedPushGame (vssProtocol n dealer F G params g codec) (dummyAdversary n _ _) fuel₁ t κ)
      (ucTypedPushGame (fvssHiding n dealer F).toProtocol S fuel₂ t κ) = 1 / 2 := by
  intro t
  have hZ := commitLeakEnv_isExtQueryBounded n dealer F G params.threshold g κ []
  rw [ucTypedPushGame_eq_ucGame _ (dummyAdversary n _ _) fuel₁ (test := t) hZ
      (Machine.isExtQueryBounded_id _) hfuel₁,
    ucTypedPushGame_eq_ucGame _ S fuel₂ (test := t) hZ hS hfuel₂]
  exact advantage_vssProtocol_fvssHiding_commitLeakTest n dealer F G params hg codec S κ

private theorem half_le_advantage_fvssHiding_typedPush {fuel₁ : ℕ → List Bool → ℕ}
    (fuel₂ : ℕ → List Bool → ℕ) {κ : ℕ} (hfuel₁ : ucPullBridgeFuel 3 1 ≤ fuel₁ κ []) :
    let t := commitLeakTest n dealer F G params.threshold g
    (1 / 2 : ℝ≥0) ≤ Game.advantage
      (ucTypedPushGame (vssProtocol n dealer F G params g codec) (dummyAdversary n _ _) fuel₁ t κ)
      (ucTypedPushGame (fvssHiding n dealer F).toProtocol S fuel₂ t κ) := by
  intro t
  let S' := truncAdv (.inl none) (fuel₂ κ []) S
  let f₂' : ℕ → List Bool → ℕ := fun _ _ => ucPullBridgeFuel 3 (fuel₂ κ [])
  have hZ := commitLeakEnv_isExtQueryBounded n dealer F G params.threshold g κ []
  have hmono : (Game.succProbability
      (ucTypedPushGame (fvssHiding n dealer F).toProtocol S fuel₂ t κ) : ℝ) ≤ 1 / 2 := by
    exact_mod_cast show Game.succProbability _ ≤ (1 / 2 : ℝ≥0) by
      rw [← succProbability_fvssHiding_commitLeakTest n dealer F G params.threshold g S' κ,
        ← ucTypedPushGame_eq_ucGame _ S' f₂' (test := t) hZ
          (fun _ _ => truncExt_isQueryBounded _ _ _) le_rfl]
      refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) ?_
      simp only [ucTypedPushGame, t, commitLeakTest, f₂', eval_typedPushGame_true]
      rw [eval_run_truncAdv _ S ∅ _ κ [] (.inl none) (fuel₂ κ [])]
      exact eval_run_some_mono _ [] (by dsimp only [ucPullBridgeFuel]; omega) true
  have hr : (ucGame (vssProtocol n dealer F G params g codec)
      (dummyAdversary n _ _) t κ).succProbability = 1 :=
    succProbability_vssProtocol_commitLeakTest n dealer F G params hg codec κ
  rw [ucTypedPushGame_eq_ucGame _ (dummyAdversary n _ _) fuel₁ (test := t) hZ
      (Machine.isExtQueryBounded_id _) hfuel₁, ← NNReal.coe_le_coe, Game.coe_advantage, hr,
    NNReal.coe_one, abs_of_nonneg (by linarith), show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
  linarith

/-- Concrete impossibility of realizing `fvssHiding` on admissible tests, for any `S` and
`fuel₂` (no `Machine.IsExtQueryBounded` hypothesis on `S`). -/
theorem not_vssProtocol_fvssHiding_typedPush_indistinguishableWithin
    {fuel₁ : ℕ → List Bool → ℕ} (fuel₂ : ℕ → List Bool → ℕ) (ε : ℕ → ℕ → ℝ≥0) {κ : ℕ}
    (hfuel₁ : ucPullBridgeFuel 3 1 ≤ fuel₁ κ []) (hgap : ε κ 4 < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (vssProtocol n dealer F G params g codec) (dummyAdversary n _ _) fuel₁)
        (ucTypedPushGame (fvssHiding n dealer F).toProtocol S fuel₂)
        (fun κ' qZ test => VSSCorruptAdmissible dealer params.threshold test.corrupted ∧
          ucWithinCalls κ' qZ test) ε := fun h =>
  not_lt_of_ge ((half_le_advantage_fvssHiding_typedPush n dealer F G params hg codec
    S fuel₂ hfuel₁).trans (h κ 4 (commitLeakTest n dealer F G params.threshold g)
      ⟨⟨fun _ => Nat.zero_le _, fun hm => (Finset.notMem_empty _ hm).elim⟩,
        ucWithinCalls_commitLeakTest n dealer F G params.threshold g κ⟩)) hgap

/-- Asymptotic separation against `fvssHiding` at `C = ∅` for any simulator `S`, any ideal fuel
schedule `fuel₂`, and any eventually sufficient real fuel schedule `fuel₁`. -/
theorem not_vssProtocol_fvssHiding_typedPush_close {fuel₁ : ℕ → List Bool → ℕ}
    (fuel₂ : ℕ → List Bool → ℕ)
    (hfuel₁ : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel 3 1 ≤ fuel₁ κ []) :
    ¬ Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem (vssProtocol n dealer F G params g codec)
          (dummyAdversary n _ _) ∅ (commitLeakEnv n dealer F G params.threshold g) κ) z (fuel₁ κ z))
        (fun κ z => TypedPush.exec (ucTypedPushSystem (fvssHiding n dealer F).toProtocol
          S ∅ (commitLeakEnv n dealer F G params.threshold g) κ) z (fuel₂ κ z)) := by
  intro hclose
  have hneg := hclose (fun _ => pure [])
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  let t := commitLeakTest n dealer F G params.threshold g
  have ht : Filter.Tendsto (fun κ => Game.advantage
      (ucTypedPushGame (vssProtocol n dealer F G params g codec) (dummyAdversary n _ _) fuel₁ t κ)
      (ucTypedPushGame (fvssHiding n dealer F).toProtocol S fuel₂ t κ)) Filter.atTop (nhds 0) := by
    simpa [sampled, ProbComp.eval_pure, PMF.pure_bind, ucTypedPushGame, typedPushGame, t,
      commitLeakTest] using hneg 0
  obtain ⟨κ, hκ, hf₁⟩ :=
    ((ht.eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1 / 2)).and hfuel₁).exists
  exact not_lt_of_ge (half_le_advantage_fvssHiding_typedPush n dealer F G params hg codec
    S fuel₂ hf₁) hκ

end HidingSeparation

/-! ### 6. Exact fuel-timeout sharpness separation and `vssSim` query-bound tightness -/

/-- Deterministic probe environment issuing `bZ` `.commitB .poll` queries, then `true`. -/
@[expose] def vssProbeEnv (n : ℕ) (F G : Type) (t : ℕ) : ℕ →
    Environment n (VSSInput F) (VSSOutput F) (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))
  | 0 => fun _ _ => pure true
  | k + 1 => fun κ z => do
    let _ ← queryAdv (.inr (.inr (.inr (.commitB .poll))))
    vssProbeEnv n F G t k κ z

/-- `vssProbeEnv n F G t bZ` makes at most `bZ` total calls (hence `≤ bZ` external queries). -/
theorem vssProbeEnv_isQueryBounded (n : ℕ) (F G : Type) (t bZ κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (vssProbeEnv n F G t bZ κ z) bZ := by
  induction bZ with
  | zero => exact .pure true 0
  | succ k ih =>
    dsimp only [vssProbeEnv, queryAdv, ProbOracleComp.query]
    exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => ih).mono (by omega)

private theorem eval_run_probe {n t bZ κ : ℕ} {F G NQ NR : Type}
    (π : Protocol n (VSSInput F) (VSSOutput F) NQ NR)
    (A : ExecAdversary n (VSSInput F) (VSSOutput F) NQ NR
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)))
    (C : Finset (Fin n)) (z : List Bool) (m : ℕ) (done : Bool)
    (hround : let S := ucTypedPushSystem π A C (vssProbeEnv n F G t bZ) κ
      let q : RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t) := .inr (.inr (.inr (.commitB .poll)))
      ∀ (ts : SchedulerState (ucEnvSig n (VSSInput F) (VSSOutput F) _ _)
          (ucNodeSig n (VSSInput F) (VSSOutput F) NQ NR _ _))
        (st : SystemState S) (sA : (A κ C).State),
        ts.output = none → ts.halted = ∅ → ts.token = .node PushRole.adv ⟨PushAdvIn.advQuery, q⟩ →
        st.node .adv = .idle sA → ∀ x ∈ (runFrom S m ts st).eval.support,
          x.1.output = none ∧ x.1.halted = ∅ ∧ x.2.env = st.env ∧
            (∃ r, x.1.token = .env (.deliver ⟨PushEnvIn.advReply, r⟩)) ∧
            ∃ sA', x.2.node .adv = .idle sA') :
    (TypedPush.run (ucTypedPushSystem π A C (vssProbeEnv n F G t bZ) κ) z
      ((m + 1) * bZ + done.toNat)).eval = PMF.pure (if done then some true else none) := by
  let S := ucTypedPushSystem π A C (vssProbeEnv n F G t bZ) κ
  let q : RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t) := .inr (.inr (.inr (.commitB .poll)))
  have hloop : ∀ (k : ℕ) (ts : SchedulerState _ _) (st : SystemState S) (d : EnvDelivery _)
      (sA : (A κ C).State), ts.output = none → ts.halted = ∅ → ts.token = .env d →
      S.env.handle d st.env = ucEnvAction <$> UC.advance (vssProbeEnv n F G t k κ z) →
      st.node .adv = .idle sA →
      (runFrom S ((m + 1) * k + done.toNat) ts st).eval.map (fun x => x.1.output) =
        PMF.pure (if done then some true else none) := by
    intro k
    induction k with
    | zero =>
      intro ts st d _ ho _ ht hE _
      cases done
      · simp [runFrom_zero, ho]
      · rw [Nat.mul_zero, Nat.zero_add, Bool.toNat_true, runFrom_succ_env_of_pure S 0 ho ht hE,
          runFrom_zero]
        simp [typed_push_simps]
    | succ k ih =>
      intro ts st d sA ho hh ht hE hA
      let e' : S.env.State := some ⟨.inr q, fun _ => vssProbeEnv n F G t k κ z⟩
      rw [show (m + 1) * (k + 1) + done.toNat = (m + ((m + 1) * k + done.toNat)) + 1 by ring,
        runFrom_succ_env_of_pure S _ (out := .emit .advQuery q) (e' := e') ho ht hE,
        TypedPush.runFrom_add, ProbComp.eval_bind, PMF.map_bind]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure _) fun x hx => ?_).trans
        (PMF.bind_const _ _)
      obtain ⟨ho', hh', he', ⟨r, ht'⟩, sA', hA'⟩ :=
        hround (ts.stepEnv S.wiring (.emit .advQuery q)) { st with env := e' } sA
          ho (by simp [hh]) rfl hA x hx
      exact ih x.1 x.2 _ sA' ho' hh' ht' ((congrArg _ he').trans rfl) hA'
  simp only [eval_run, eval_init_ucTypedPushSystem, pmf_norm, Function.comp_def]
  drop_uniform with sA
  drop_uniform with sP
  exact hloop bZ (SchedulerState.initial z) _ (.start z) sA rfl rfl rfl rfl rfl

/-- **Exact fuel-timeout sharpness:** on `vssProbeEnv` (all `bZ, C, g`), real times out for
`f < ucPullBridgeFuel bZ 1` (`4 * bZ + 1`) and outputs `some true` at `4 * bZ + 1`; ideal outputs
`some true` for `f ≥ ucPullBridgeFuel bZ 0` (`2 * bZ + 1`), giving advantage `1` on
`2 * bZ + 1 ≤ f < 4 * bZ + 1`, `0` at `4 * bZ + 1` (`ucPullBridgeFuel bZ 2` not claimed tight). -/
theorem vss_typedPush_fuel_sharpness (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) (bZ : ℕ) :
    let Sr := ucTypedPushSystem (vssProtocol n dealer F G params g codec)
      (dummyAdversary n _ _) C (vssProbeEnv n F G params.threshold bZ) κ
    let Si := ucTypedPushSystem (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) C (vssProbeEnv n F G params.threshold bZ) κ
    (∀ f, f < ucPullBridgeFuel bZ 1 → (TypedPush.run Sr z f).eval = PMF.pure none) ∧
      (TypedPush.run Sr z (ucPullBridgeFuel bZ 1)).eval = PMF.pure (some true) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → (TypedPush.run Si z f).eval = PMF.pure (some true)) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → f < ucPullBridgeFuel bZ 1 →
        Game.advantage (typedPushGame Sr z f) (typedPushGame Si z f) = 1) ∧
      Game.advantage (typedPushGame Sr z (ucPullBridgeFuel bZ 1))
        (typedPushGame Si z (ucPullBridgeFuel bZ 1)) = 0 := by
  intro Sr Si
  let q : RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold) :=
    .inr (.inr (.inr (.commitB .poll)))
  have hR (done : Bool) : (TypedPush.run Sr z (4 * bZ + done.toNat)).eval =
      PMF.pure (if done then some true else none) :=
    eval_run_probe _ (dummyAdversary n _ _) C z 3 done fun ts st ⟨⟩ ho hh ht hA x hx => by
      let s₁ : (Sr.comp .adv).State := .waiting fun r => pure (r, PUnit.unit)
      let ts₁ := ts.stepNode Sr.wiring .adv (.emit .netQuery q)
      have hA₁ : (Sr.comp .adv).handle ⟨.advQuery, q⟩ (st.node .adv) =
          pure (.emit .netQuery q, s₁) := (congrArg _ hA).trans rfl
      let p (sP : (Sr.comp .proto).State) : ProbComp (RoutedNetR (VSSOutput F)
          (VSSFullNetR n F G params.threshold) × (Sr.comp .proto).State) := Machine.closeProgram
        (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle (.inr q)).run sP)
      have hP (sP : (Sr.comp .proto).State) : (Sr.comp .proto).handle ⟨.netQuery, q⟩ sP =
          (p sP >>= fun y => pure (.emit .netReply y.1, y.2)) := rfl
      have hx' : x ∈ (runFrom Sr 3 ts st).eval.support := hx
      rw [runFrom_succ_node_of_pure Sr 2 ho ht (by simp [hh]) hA₁,
        runFrom_succ_node Sr 1 (ts := ts₁) (i := .proto) (input := ⟨.netQuery, q⟩)
          ho rfl (by simp [ts₁, hh]), hP, bind_assoc, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hx'
      obtain ⟨y, _, hy⟩ := hx'
      have hA₂ : (Sr.comp .adv).handle ⟨.netReply, y.1⟩ s₁ =
          pure (.emit .advReply y.1, .idle PUnit.unit) := rfl
      rw [pure_bind, runFrom_succ_node Sr 0 (ts := ts₁.stepNode Sr.wiring .proto
          (.emit .netReply y.1)) (i := .adv) (input := ⟨.netReply, y.1⟩) ho rfl (by simp [ts₁, hh]),
        SystemState.updateNode_node_ne _ (by decide : PushRole.adv ≠ .proto),
        SystemState.updateNode_node_self, hA₂, pure_bind, runFrom_zero,
        ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨ho, by simp [ts₁, hh], rfl, ⟨y.1, rfl⟩, ⟨(), SystemState.updateNode_node_self _ _ _⟩⟩
  have hI : (TypedPush.run Si z (2 * bZ + 1)).eval = PMF.pure (some true) :=
    eval_run_probe _ (vssSim n dealer F G params g codec) C z 1 true
      fun ts st sA ho hh ht hA x hx => by
        obtain ⟨r, sA', hA₁⟩ : ∃ r sA', (Si.comp .adv).handle ⟨.advQuery, q⟩ (st.node .adv) =
            pure (.emit .advReply r, .idle sA') := ⟨_, _, (congrArg _ hA).trans rfl⟩
        have hx' : x ∈ (runFrom Si 1 ts st).eval.support := hx
        rw [runFrom_succ_node_of_pure Si 0 ho ht (by simp [hh]) hA₁, runFrom_zero,
          ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hx'
        subst hx'
        exact ⟨ho, by simp [hh], rfl, ⟨r, rfl⟩, ⟨sA', SystemState.updateNode_node_self _ _ _⟩⟩
  have hf : ucPullBridgeFuel bZ 1 = 4 * bZ + 1 ∧ ucPullBridgeFuel bZ 0 = 2 * bZ + 1 := by
    dsimp only [ucPullBridgeFuel]
    omega
  have hRlt f (h : f < ucPullBridgeFuel bZ 1) : (TypedPush.run Sr z f).eval = PMF.pure none := by
    have h1 : (TypedPush.run Sr z f).eval none = 1 := le_antisymm (PMF.coe_le_one _ _)
      (by simpa [show (TypedPush.run Sr z (4 * bZ)).eval = PMF.pure none from hR false] using
        eval_run_none_antitone Sr z (by omega : f ≤ 4 * bZ))
    ext (_ | b)
    · simpa using h1
    · simpa using (PMF.apply_eq_zero_iff _ _).mpr (by simp [(PMF.apply_eq_one_iff _ _).mp h1])
  have hIge f (h : ucPullBridgeFuel bZ 0 ≤ f) : (TypedPush.run Si z f).eval = .pure (some true) :=
    (eval_run_eq_of_none_eq_zero Si z (fuel₀ := 2 * bZ + 1) (by simp [hI]) (by omega)).trans hI
  refine ⟨hRlt, hf.1 ▸ hR true, hIge, fun f hlo hhi => ?_, ?_⟩
  · simp [typedPushGame, eval_exec, hRlt f hhi, hIge f hlo, Game.advantage, Game.succProbability]
  · simp [typedPushGame, eval_exec, hf.1 ▸ hR true, hIge (ucPullBridgeFuel bZ 1) (by omega)]

/-- Tightness of `vssSim`'s per-activation external-query bound `2` whenever `i ∉ C` (with abort
delivered to `i`, reachable in two `commitB` queries when `dealer ∈ C`, `.stepFinishDeal i` emits
two backdoor queries). -/
theorem not_vssSim_isExtQueryBounded_one (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
    (κ : ℕ) {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) :
    ¬ (vssSim n dealer F G params g codec κ C).IsExtQueryBounded 1 := by
  intro h
  let cb : BroadcastState n (Fin (params.threshold + 1) → G) :=
    ⟨decide (dealer ∈ C), none, some none, {i}⟩
  let st : Internal.VSSSimState n F G params :=
    { net := { VSSNetState.init n dealer F G params.threshold κ C with commitBcast := cb } }
  have hq := h (.inr (.inl (.stepFinishDeal i))) st
  simp only [vssSim, StateT.run, Internal.simHandle, Internal.simStepFinishDeal,
    Internal.VSSCtx.stepFin, stepFinishDealPure, VSSNetState.onInput, BroadcastState.onInput,
    st, cb, hi, decide_false, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Finset.mem_singleton, Option.map_some, Function.update_self,
    Internal.sendDealBackdoor, ProbOracleComp.query] at hq
  obtain ⟨_, h1⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp (h1 (.inr .ack))).1
  simp at h2

/-! ### 7. Closed non-vacuity and boundary witnesses (`𝔽₄`, `n = 3`, `t = 1`) -/

section Examples

private abbrev ExF4 : Type := QuadraticAlgebra (ZMod 2) 1 1
private instance : DecidableEq ExF4 := Cslib.F4.equivBits.decidableEq
private def exEncF4 : ExF4 ↪ List Bool :=
  Cslib.F4.equivBits.toEmbedding.trans (encProd encBool encBool)
private def exDecF4 : Decoder exEncF4 := (Decoder.bool.pair .bool).mapEquiv Cslib.F4.equivBits
private def exCodecF4 : ShareCodec ExF4 :=
  ⟨exEncF4, fun w => some (exDecF4.decode w), fun x => congrArg some (exDecF4.decode_enc x)⟩

private def exParamsF4 : Shamir.Params ExF4 (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := Cslib.F4.equivBits.symm (match i with
    | 0 => (true, false) | 1 => (false, true) | 2 => (true, true))
  point_injective i j h := by
    have hp := Cslib.F4.equivBits.symm.injective h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hp (by decide)
  point_nonzero i h := by
    have hp := congrArg Cslib.F4.equivBits h
    rw [Equiv.apply_symm_apply] at hp
    change _ = (false, false) at hp
    fin_cases i <;> exact absurd hp (by decide)

/-- Witness 1: `𝔽₄` honest-dealer (`{2}`), corrupt-dealer (`{0}`), threshold `compSim`, budgets. -/
private example :
    let π := vssProtocol 3 0 ExF4 ExF4 exParamsF4 1 exCodecF4
    let φ := (fvssCommitted 3 0 ExF4 ExF4 (1 : ExF4)).toProtocol
    let S := vssSim 3 0 ExF4 ExF4 exParamsF4 1 exCodecF4
    let Z := commitLeakEnv 3 0 ExF4 ExF4 exParamsF4.threshold 1
    (TypedPush.exec (ucTypedPushSystem π (dummyAdversary 3 _ _) {2} Z 0) [] 13).eval =
        (TypedPush.exec (ucTypedPushSystem φ S {2} Z 0) [] 19).eval ∧
      (TypedPush.exec (ucTypedPushSystem π (dummyAdversary 3 _ _) {0} Z 0) [] 13).eval =
        (TypedPush.exec (ucTypedPushSystem φ S {0} Z 0) [] 19).eval ∧
      (TypedPush.run (ucTypedPushSystem π (dummyAdversary 3 _ _) {2} Z 0) [] 13).IsQueryBounded
        (1 + (3 + 3) + 13 * max 4 (max 1 (3 + 3))) ∧
      (TypedPush.run (ucTypedPushSystem φ S {0} Z 0) [] 19).eval none = 0 ∧
      Game.IndistinguishableWithin (ucTypedPushGame π (dummyAdversary 3 _ _) (fun _ _ => 13))
        (ucTypedPushGame φ (compSim S (dummyAdversary 3 _ _)) (fun _ _ => 19))
        (fun κ (_ : Unit) t => t.corrupted.card ≤ exParamsF4.threshold ∧
          ProbOracleComp.IsQueryBounded (t.env κ t.aux) 3) (fun _ _ => 0) := by
  intro π φ S Z
  generalize h13 : (13 : ℕ) = f13, h19 : (19 : ℕ) = f19
  have h1 : (1 : ExF4) ≠ 0 := one_ne_zero
  have hZ := commitLeakEnv_isExtQueryBounded 3 0 ExF4 ExF4 exParamsF4.threshold 1 0 []
  exact ⟨eval_exec_vssProtocol_dummy_typedPush_eq 3 0 ExF4 ExF4 exParamsF4 h1 exCodecF4
      {2} Z 0 [] hZ h13.le h19.le ⟨fun _ => by decide, fun h => absurd h (by decide)⟩,
    eval_exec_vssProtocol_dummy_typedPush_eq 3 0 ExF4 ExF4 exParamsF4 h1 exCodecF4
      {0} Z 0 [] hZ h13.le h19.le ⟨fun h => absurd (by decide) h, fun _ => by decide⟩,
    isQueryBounded_run_vssProtocol_typedPush 3 0 ExF4 ExF4 exParamsF4 1 exCodecF4
      (A := dummyAdversary 3 _ _) (Z := Z) (Machine.isBounded_id _)
      (ucWithinCalls_commitLeakTest 3 0 ExF4 ExF4 exParamsF4.threshold 1 0) f13,
    eval_run_ucTypedPushSystem_none_eq_zero φ S {0} Z 0 [] hZ
      (vssSim_isBounded 3 0 ExF4 ExF4 exParamsF4 1 exCodecF4 0 {0}).isExtQueryBounded h19.le,
    vssProtocol_threshold_typedPush_indistinguishableWithin 3 0 ExF4 ExF4 exParamsF4 h1
      exCodecF4 (dummyAdversary 3 _ _) (fun _ _ => Machine.isExtQueryBounded_id _)
      (bZ := fun _ _ => 3) (fun _ _ _ h => h.2) (fun _ _ _ _ => h13.le)
      (fun _ _ _ _ => h19.le) (by decide) (fun _ _ _ h => h.1)⟩

/-- Witness 2: `𝔽₄` `vssExecCutSource` → `vssExecCutTarget` lifts and closed `IsPPT` output law. -/
private example :
    let π := vssProtocol 3 0 ExF4 ExF4 exParamsF4 1 exCodecF4
    let φ := (fvssCommitted 3 0 ExF4 ExF4 (1 : ExF4)).toProtocol
    let S := vssSim 3 0 ExF4 ExF4 exParamsF4 1 exCodecF4
    let Z := commitLeakEnv 3 0 ExF4 ExF4 exParamsF4.threshold 1
    let rP := vssRealNetPort 3 exParamsF4.threshold exDecF4 exDecF4
    (vssExecCutTarget 3 0 (1 : ExF4) exDecF4 exDecF4 rP).Eligible rP S ∧
      Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem π (dummyAdversary 3 _ _) {2} Z κ) z 19)
        (fun κ z => TypedPush.exec (ucTypedPushSystem φ S {2} Z κ) z 19) ∧
      Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem π (dummyAdversary 3 _ _) {0} Z κ) z 19)
        (fun κ z => TypedPush.exec
          (ucTypedPushSystem φ (compSim S (dummyAdversary 3 _ _)) {0} Z κ) z 19) ∧
      IsPPT encBool
        (fun κ z => TypedPush.exec (ucTypedPushSystem π (dummyAdversary 3 _ _) {0} Z κ) z 13) := by
  intro π φ S Z rP
  have hdec : ComputableInPolyTime exCodecF4.dec encBits (encSilentOption exEncF4) :=
    (ComputableInPolyTime.of_finite some).comp exDecF4.computableInPolyTime
  have hdy : ∃ k, Fintype.card ExF4 ^ exParamsF4.threshold = 2 ^ k :=
    ⟨2, by simp [exParamsF4, Cslib.F4.card]⟩
  have hZp := commitLeakEnv_isPPT 3 0 exParamsF4.threshold (1 : ExF4) exDecF4 exDecF4
  have hZc := commitLeakEnv_hasPolyRequestCost 3 0 exParamsF4.threshold (1 : ExF4) exDecF4 exDecF4
  have hZe := commitLeakEnv_isExtQueryBounded 3 0 ExF4 ExF4 exParamsF4.threshold 1
  have hD := vssExecCutSource_eligible_dummy 3 0 exParamsF4.threshold exDecF4 exDecF4
  obtain ⟨hel, _, _, h2⟩ := vss_execCut_dummy_typedPush_close 3 0 exParamsF4 1 exCodecF4 exDecF4
    exDecF4 hdec hdy {2} Z one_ne_zero ⟨hZp, hZc, fun _ => by decide, fun h => absurd h (by decide)⟩
  obtain ⟨_, _, h0⟩ := vss_execCut_typedPush_close 3 0 exParamsF4 1 exCodecF4 exDecF4 exDecF4 hdec
    hdy one_ne_zero rP hD {0} Z ⟨hZp, hZc, fun h => absurd (by decide) h, fun _ => by decide⟩
    (fuel := fun _ _ => 19) hZe (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => by decide)
  exact ⟨hel, h2 hZe (fun _ _ => by decide), h0, (isPPT_exec_vss_typedPush 3 0 exParamsF4 1
    exCodecF4 exDecF4 exDecF4 hdec hdy rP hD.1 (adversaryRequestCostBounded_dummyAdversary 3 rP)
    {0} hZp hZc hZe (fun _ => Machine.isExtQueryBounded_id _) (fuel₁ := fun _ _ => 13)
    (fuel₂ := fun _ _ => 19) (fun _ _ => by decide) (fun _ _ => by decide)).1⟩

/-- Witness 3: `𝔽₄` fuel sharpness (`4` vs `5`), `vssSim` tightness, `fvssHiding` separation. -/
private example :
    let π := vssProtocol 3 0 ExF4 ExF4 exParamsF4 1 exCodecF4
    let S := vssSim 3 0 ExF4 ExF4 exParamsF4 1 exCodecF4
    let Zp := vssProbeEnv 3 ExF4 ExF4 exParamsF4.threshold 1
    let Sr := ucTypedPushSystem π (dummyAdversary 3 _ _) ∅ Zp 0
    let Si := ucTypedPushSystem (fvssCommitted 3 0 ExF4 ExF4 (1 : ExF4)).toProtocol S ∅ Zp 0
    let t := commitLeakTest 3 0 ExF4 ExF4 exParamsF4.threshold 1
    let Zc := commitLeakEnv 3 0 ExF4 ExF4 exParamsF4.threshold 1
    Game.succProbability (typedPushTimeoutGame Sr [] 4) = 1 ∧
      Game.advantage (typedPushGame Sr [] 4) (typedPushGame Si [] 4) = 1 ∧
      Game.advantage (typedPushGame Sr [] 5) (typedPushGame Si [] 5) = 0 ∧
      ¬ (S 0 {0}).IsExtQueryBounded 1 ∧
      ∃ S0, Game.advantage (ucTypedPushGame π (dummyAdversary 3 _ _) (fun _ _ => 13) t 0)
          (ucTypedPushGame (fvssHiding 3 0 ExF4).toProtocol S0 (fun _ _ => 7) t 0) = 1 / 2 ∧
        ¬ Computational.Close
          (fun κ z => TypedPush.exec (ucTypedPushSystem π (dummyAdversary 3 _ _) ∅ Zc κ) z 13)
          (fun κ z => TypedPush.exec
            (ucTypedPushSystem (fvssHiding 3 0 ExF4).toProtocol S0 ∅ Zc κ) z 0) := by
  intro π S Zp Sr Si t Zc
  generalize h4 : (4 : ℕ) = f4, h5 : (5 : ℕ) = f5, h7 : (7 : ℕ) = f7, h13 : (13 : ℕ) = f13
  have h1 : (1 : ExF4) ≠ 0 := one_ne_zero
  obtain ⟨hRlt, _, _, ha1, ha0⟩ :=
    vss_typedPush_fuel_sharpness 3 0 ExF4 ExF4 exParamsF4 1 exCodecF4 ∅ 0 [] 1
  refine ⟨?_, ha1 f4 (show 3 ≤ f4 by omega) (show f4 < 5 by omega),
    (show ucPullBridgeFuel 1 1 = f5 from h5) ▸ ha0,
    not_vssSim_isExtQueryBounded_one 3 0 ExF4 ExF4 exParamsF4 1 exCodecF4 0 (i := 1) (by decide),
    fun _ _ => { State := Unit, init := pure (), handle := fun _ () => pure (.inl none, ()) },
    advantage_vssProtocol_fvssHiding_typedPush_commitLeakTest 3 0 ExF4 ExF4 exParamsF4 h1
      exCodecF4 _ (fun _ _ => .pure _ 0) h13.le h7.le,
    not_vssProtocol_fvssHiding_typedPush_close 3 0 ExF4 ExF4 exParamsF4 h1 exCodecF4 _
      (fun _ _ => 0) (.of_forall fun _ => h13.le)⟩
  rw [Game.succProbability, eval_typedPushTimeoutGame_true,
    show (TypedPush.run Sr [] f4).eval = PMF.pure none from hRlt f4 (show f4 < 5 by omega),
    PMF.pure_apply, ite_eq_left rfl, ENNReal.toNNReal_one]

end Examples

end Cslib.Crypto.Protocols.UC.UCVSS

end
