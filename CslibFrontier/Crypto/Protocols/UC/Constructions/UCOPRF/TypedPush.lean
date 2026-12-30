/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Push-Semantics (`UC.TypedPush`) Realization of Hashed-DH (`2HashDH`) UC OPRF

Lifts the static-corruption, single-session, fixed-party (`Fin 2`), pull-based Hashed-DH
(`2HashDH`) UC OPRF realizations (`oprfReal` vs `(foprf, oprfSim)` and fair-coin dyadic
`oprfRealSampled` vs `(foprf, oprfSimSampled)`) into `UC.TypedPush.ucTypedPushSystem`
(original library results; background in [Canetti2020], [JareckiKiayiasKrawczyk2014],
[JareckiKiayiasKrawczykXu2016], [BonehShoup2023] Section 11.6.3, pp. 454-456).

## Model and scope

* Pull-to-push embedding (`ucAdvComp`/`ucEnvComp`/`ucProtoComp` in `ucTypedPushSystem`; not ITM UC,
  native push machines, or adaptive corruptions), keeping `Fin 2`, single-session, static `C`,
  local RO.
* `oprfSim`/`oprfSimSampled` make `<= 2` external queries per activation (`tA -> 2 * tA`); timeout
  vanishes at `ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) + 1`. Call budgets cover `oprfReal`
  (`2 * B + 7`), `foprf` (`max B 1`), `oprfSim` (`6`); sampled variants keep bounds (`0`, `2`).
* Unconditional: completion, budgets, honest agreement, `0 ∈ C` equality / `(5 * q + 1) / 2 ^ κ`,
  pre-delivery `qH2 / M κ`, `0 ∈ C` `Profile.execCut`, fuel sharpness.
  `close_ucTypedPushSystem_oprfReal_of_gapCDH` uses standard `GapCDH`;
  `close_ucTypedPushSystem_oprfRealSampled_execCut_of_oneMoreGapDH` uses novel `OneMoreGapDH`;
  discharging `OneMoreGapDH` from a standard assumption and certifying a sampled-world `IsPPT`
  simulator before registering in `CslibFrontierResults/Entries/` are tracked in #24600.

## Main definitions

* `oprfHonestAgreeEnv`: `8`-query honest-world environment checking `serverEval` agreement.
* `oprfROProbeEnv`: `1`-query local-RO probe witnessing `ucPullBridgeFuel 1 1 = 5` sharpness.

## Main results

* `oprfSim_extQueryBounded`, `compSim_oprfSim_extQueryBounded`,
  `compSim_oprfSimSampled_extQueryBounded`, `oprfReal_isBounded`: query and call budgets.
* `eval_run_ucTypedPushSystem_foprf_compSim_none_eq_zero`,
  `eval_run_ucTypedPushSystem_foprf_compSimSampled_none_eq_zero`,
  `isQueryBounded_run_ucTypedPushSystem_oprfReal`,
  `isQueryBounded_run_ucTypedPushSystem_foprf_compSim`: completion and reachable-run budgets.
* `oprfHonestAgreeEnv_isQueryBounded`, `eval_exec_ucTypedPushSystem_oprfReal_honestAgree`,
  `eval_exec_ucTypedPushSystem_oprfRealSampled_honestAgree`: honest-run agreement at `fuel = 33`.
* `eval_exec_ucTypedPushSystem_oprfReal_of_serverCorrupt`,
  `closeTo_ucTypedPushSystem_oprfRealSampled_of_serverCorrupt`: corrupted-server (`0 ∈ C`) bounds.
* `advantage_ucTypedPushSystem_oprfReal_all_corruptions`,
  `advantage_ucTypedPushSystem_oprfRealSampled_all_corruptions`,
  `ucTypedPushGame_oprfReal_preDeliver_dummy_indistinguishableWithin`: concrete transfers.
* `close_ucTypedPushSystem_oprfReal_of_gapCDH`,
  `close_ucTypedPushSystem_oprfRealSampled_execCut_of_serverCorrupt`,
  `close_ucTypedPushSystem_oprfRealSampled_execCut_of_oneMoreGapDH`: asymptotic lifts (the last
  remains outside `CslibFrontierResults/Entries/`, tracked in #24600).
* `ucTypedPushSystem_oprfReal_fuel_sharpness`,
  `ucTypedPushSystem_oprfRealSampled_fuel_sharpness`: advantage-`1` separations at `fuel = 4`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
* [S. Jarecki, A. Kiayias, H. Krawczyk][JareckiKiayiasKrawczyk2014] (locator not verified).
* [S. Jarecki, A. Kiayias, H. Krawczyk, J. Xu][JareckiKiayiasKrawczykXu2016] (locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6][BonehShoup2023],
  Section 11.6.3, pp. 454-456.
-/
public section

namespace Cslib.Crypto.Protocols.UC.OPRF
open Probability Turing.MultiTapeTM Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.TypedPush (ucTypedPushSystem ucPullBridgeFuel)
open scoped ENNReal NNReal

/-! ### Private helpers -/

private theorem qb_sample_bind_pure {Q α β : Type} {spec : Q → Type}
    (p : ProbComp α) (f : α → β) :
    (ProbOracleComp.sample (spec := spec) p >>= fun a => pure (f a)).IsQueryBounded 0 :=
  ((ProbOracleComp.IsQueryBounded.sample p).bind (m := 0) fun _ => .pure _ 0).mono (by omega)

private theorem qb_query_bind_pure {Q α : Type} {spec : Q → Type}
    (q : Q) (f : spec q → α) :
    (ProbOracleComp.query (spec := spec) q >>= fun a => pure (f a)).IsQueryBounded 1 :=
  ((ProbOracleComp.IsQueryBounded.query q).bind (m := 0) fun _ => .pure _ 0).mono (by omega)

private abbrev OPRFHandle (F : DecodablePrimeOrderGroupFamily) :=
  (q : (Fin 2 × OPRFInput) ⊕ OPRFNetQ) → OPRFProtoState F →
    ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue)
      (protocolSpec 2 OPRFInput (OPRFOutput F.Desc) OPRFNetQ (OPRFNetR F.Desc) q × OPRFProtoState F)

private abbrev OPRFSimAdv (F : DecodablePrimeOrderGroupFamily) :=
  ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) OPRFBackQ (OPRFBackR F.Desc)
    (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))

private abbrev oprfDummyAdv (F : DecodablePrimeOrderGroupFamily) :=
  dummyAdversary 2 (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))

private theorem eval_run_of_init_const {Node : Type} [DecidableEq Node] [FinEnum Node]
    {eSig : TypedPush.PortSig} {nSig : Node → TypedPush.PortSig}
    (S : TypedPush.TypedSystem eSig nSig) (aux : List Bool) (fuel : ℕ) {α : Type}
    (μ : PMF α) (f : α → TypedPush.SystemState S) (out : Option Bool)
    (hinit : (TypedPush.initSystem S).eval = μ.map f) (hrun : ∀ a, (fun x => x.1.output) <$>
      TypedPush.runFrom S fuel (TypedPush.SchedulerState.initial aux) (f a) = pure out) :
    (TypedPush.run S aux fuel).eval = PMF.pure out := by
  rw [TypedPush.eval_run, hinit, PMF.bind_map]
  refine (PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
  dsimp only [Function.comp_def]
  rw [← ProbComp.eval_map, hrun a, ProbComp.eval_pure]
/-! ### External-query and total-call budgets -/

private theorem simHandleRO_extQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : OPRFROQuery F) (c : OPRFSimCore F) :
    ProbOracleComp.IsQueryBounded (simHandleRO F outBits κ C q c) 1 := by
  have hh1 : ∀ x, ProbOracleComp.IsQueryBounded (simEnsureH1 F x c) 0 := fun x => by
    unfold simEnsureH1
    cases c.h1Trapdoor.lookup x <;> first | exact .pure _ 0 | exact qb_sample_bind_pure _ _
  cases q with
  | hashGroup d x =>
    rw [simHandleRO_hashGroup]
    split_ifs
    · exact ((hh1 x).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
    · dsimp only
      cases c.h1Other.lookup (OPRFROQuery.hashGroup d x) with
      | some _ => exact .pure _ 1
      | none => exact (qb_sample_bind_pure _ _).mono (Nat.zero_le 1)
  | hashOut x u => cases hlk : c.h2Cache.lookup (x, u) with
    | some _ =>
      rw [simHandleRO_hashOut_of_some F outBits κ C hlk]
      exact .pure _ 1
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · cases hu : F.isElem (c.desc, u)
        · rw [simHandleRO_hashOut_corruptServer_notElem F outBits κ h01 hlk hu]
          exact (qb_sample_bind_pure _ _).mono (Nat.zero_le 1)
        · rw [simHandleRO_hashOut_corruptServer F outBits κ h01 hlk hu]
          refine ((hh1 x).bind (m := 1) fun (_, _) => ?_).mono (by omega)
          exact ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => by
            rcases r with _ | (_ | (_ | _)) <;>
              first | exact .pure _ 0 | exact qb_sample_bind_pure _ _).mono (by omega)
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · rw [simHandleRO_hashOut_corruptClient F outBits κ h10 hlk]
          refine ((hh1 x).bind (m := 1) fun (_, _) => ?_).mono (by omega)
          dsimp only
          split_ifs
          · exact ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => by
              rcases r with (_ | (_ | _)) | _ <;>
                first | exact .pure _ 0 | exact qb_sample_bind_pure _ _).mono (by omega)
          · exact (qb_sample_bind_pure _ _).mono (Nat.zero_le 1)
        · rw [simHandleRO_hashOut_fresh F outBits κ h01 h10 hlk]
          exact (qb_sample_bind_pure _ _).mono (Nat.zero_le 1)

private theorem simWithCore_extQueryBounded {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (fb : α)
    (k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F)) (s : OPRFSimState F)
    (hk : ∀ st c, ProbOracleComp.IsQueryBounded (k st c) 1) :
    ProbOracleComp.IsQueryBounded (simWithCore F C fb k s) 2 := by
  have hst : ProbOracleComp.IsQueryBounded (simQueryStatus F) 1 :=
    ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => by
      rcases r with _ | (_ | _) <;> exact .pure _ 0).mono (by omega)
  have hinit : ∀ st, ProbOracleComp.IsQueryBounded (simInitCore F st s) 0 := fun st => by
    unfold simInitCore
    cases s.core <;> first | exact .pure _ 0 | exact qb_sample_bind_pure _ _
  have htail : ∀ st c₁, ProbOracleComp.IsQueryBounded
      (k st c₁ >>= fun p => pure (p.1, { s with core := some p.2 })) 1 := fun st c₁ =>
    ((hk st c₁).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [simWithCore_of_mem_client F h1]
    refine (hst.bind (m := 1) fun opt => ?_).mono (by omega)
    cases opt with
    | none => exact .pure _ 1
    | some st => exact ((hinit st).bind (m := 1) (htail st)).mono (by omega)
  · rw [simWithCore_of_not_mem_client F h1]
    refine (hst.bind (m := 1) fun opt => ?_).mono (by omega)
    cases opt with
    | none => exact .pure _ 1
    | some st =>
      refine ((hinit st).bind (m := 1) fun c₀ => ?_).mono (by omega)
      cases st.pending
      · exact ((OracleComp.IsCostBounded.pure _ 0).bind (m := 1) (htail st)).mono
          (by rw [Nat.zero_add])
      · cases c₀.simBlinded with
        | some _ =>
          exact ((OracleComp.IsCostBounded.pure _ 0).bind (m := 1) (htail st)).mono
            (by rw [Nat.zero_add])
        | none =>
          exact ((qb_sample_bind_pure (sampleUnitElem F c₀.desc) _).bind (m := 1) (htail st)).mono
            (by rw [Nat.zero_add])

/-- `oprfSim F outBits` issues at most `2` external queries per activation (`simQueryStatus` plus
at most one `deliver`, `offlineEval`, or corrupted-client `eval` query). -/
theorem oprfSim_extQueryBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) : (oprfSim F outBits κ C).IsExtQueryBounded 2 := by
  intro q s
  rcases q with _ | (netQ | (⟨_, roQ⟩ | roQ))
  · exact .pure _ 2
  · refine simWithCore_extQueryBounded F C _ _ s fun st c => ?_
    refine ((show ProbOracleComp.IsQueryBounded (simHandleNet F C st netQ c) 1 from by
      cases netQ <;> dsimp only [simHandleNet] <;> try exact .pure _ 1
      · split_ifs <;> exact .pure _ 1
      · cases c.simBlinded with
        | none => exact .pure _ 1
        | some _ =>
          dsimp only
          split_ifs
          all_goals first | exact qb_query_bind_pure _ _ | exact .pure _ 1).bind
      (m := 0) fun _ => .pure _ 0).mono (by omega)
  · dsimp only [oprfSim, StateT.run, oprfSimHandle]
    split_ifs
    · exact simWithCore_extQueryBounded F C _ _ s fun _ c =>
        ((simHandleRO_extQueryBounded F outBits s.secParam C roQ c).bind (m := 0) fun _ =>
          .pure _ 0).mono (by omega)
    · exact .pure _ 2
  · exact simWithCore_extQueryBounded F C _ _ s fun _ c =>
      ((simHandleRO_extQueryBounded F outBits s.secParam C roQ c).bind (m := 0) fun _ =>
        .pure _ 0).mono (by omega)

/-- `compSim (oprfSim F outBits) A` makes at most `2 * tA` external queries per activation. -/
theorem compSim_oprfSim_extQueryBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F)
      (OPRFRealNetR F) AdvQ AdvR) {κ tA : ℕ} (C : Finset (Fin 2))
    (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim (oprfSim F outBits) A κ C).IsExtQueryBounded (2 * tA) := by
  simpa only [compSim, Nat.mul_comm] using hA.comp (oprfSim_extQueryBounded F outBits κ C)

/-- `compSim (oprfSimSampled F outBits) A` makes at most `2 * tA` external queries. -/
theorem compSim_oprfSimSampled_extQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) {AdvQ AdvR : Type} (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc)
      (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR) {κ tA : ℕ} (C : Finset (Fin 2))
    (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim (oprfSimSampled F outBits) A κ C).IsExtQueryBounded (2 * tA) := by
  simpa only [compSim, Nat.mul_comm] using
    hA.comp (show (oprfSimSampled F outBits κ C).IsExtQueryBounded 2 from
      oprfSimSampledHandle_isQueryBounded F outBits κ C)

/-- Pointwise total-call budget `2 * B + 7` for `oprfReal` when `(gen κ).IsQueryBounded B`. -/
theorem oprfReal_isBounded (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {κ B : ℕ} (C : Finset (Fin 2))
    (hgen : (gen κ).IsQueryBounded B) :
    (oprfReal F gen outBits κ C).IsBounded (2 * B + 7) := by
  have h := oprfReal_polyBounded F (gen := fun _ => gen κ) (pGen := Polynomial.C B) outBits
    (fun _ => by simpa only [Polynomial.eval_C] using hgen) κ C
  rwa [show ((Polynomial.C B + Polynomial.C 2 + 1) * (1 + 1) + 1 : Polynomial ℕ).eval κ =
      2 * B + 7 by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C]
    omega] at h
/-! ### Zero-timeout completion and reachable-run sampling budgets -/

/-- Zero timeout probability for ideal `(foprf, compSim (oprfSim F outBits) A)`. -/
theorem eval_run_ucTypedPushSystem_foprf_compSim_none_eq_zero {AdvQ AdvR : Type}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ (2 * tA) ≤ fuel) :
    (TypedPush.run (ucTypedPushSystem (foprf gen outBits).toProtocol
      (compSim (oprfSim F outBits) A) C Z κ) z fuel).eval none = 0 :=
  TypedPush.eval_run_ucTypedPushSystem_none_eq_zero (foprf gen outBits).toProtocol
    (compSim (oprfSim F outBits) A) C Z κ z hZ
    (compSim_oprfSim_extQueryBounded F outBits A C hA) hfuel

/-- Zero timeout probability for ideal `(foprf, compSim (oprfSimSampled F outBits) A)`. -/
theorem eval_run_ucTypedPushSystem_foprf_compSimSampled_none_eq_zero {AdvQ AdvR : Type}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ (2 * tA) ≤ fuel) :
    (TypedPush.run (ucTypedPushSystem (foprf gen outBits).toProtocol
      (compSim (oprfSimSampled F outBits) A) C Z κ) z fuel).eval none = 0 :=
  TypedPush.eval_run_ucTypedPushSystem_none_eq_zero (foprf gen outBits).toProtocol
    (compSim (oprfSimSampled F outBits) A) C Z κ z hZ
    (compSim_oprfSimSampled_extQueryBounded F outBits A C hA) hfuel

/-- Reachable-run sampling budget for real `ucTypedPushSystem (oprfReal F gen outBits) A C Z κ`. -/
theorem isQueryBounded_run_ucTypedPushSystem_oprfReal {AdvQ AdvR : Type}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    {κ B tA tZ : ℕ} {z : List Bool}
    (hgen : (gen κ).IsQueryBounded B) (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (ucTypedPushSystem (oprfReal F gen outBits) A C Z κ) z
      fuel).IsQueryBounded (tA + (2 * B + 7) + fuel * max tZ (max tA (2 * B + 7))) :=
  TypedPush.isQueryBounded_run_ucTypedPushSystem (oprfReal_isBounded F gen outBits C hgen) hA hZ _

/-- Reachable-run sampling budget for ideal `(foprf, compSim (oprfSim F outBits) A)`. -/
theorem isQueryBounded_run_ucTypedPushSystem_foprf_compSim {AdvQ AdvR : Type}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    {κ B tA tZ : ℕ} {z : List Bool}
    (hgen : (gen κ).IsQueryBounded B) (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (ucTypedPushSystem (foprf gen outBits).toProtocol
      (compSim (oprfSim F outBits) A) C Z κ) z fuel).IsQueryBounded
      (ucCompSimBound 6 tA + max B 1 + fuel * max tZ (max (ucCompSimBound 6 tA) (max B 1))) := by
  have hS : (compSim (oprfSim F outBits) A κ C).IsBounded (ucCompSimBound 6 tA) :=
    hA.comp (by simpa only [Polynomial.eval_C] using oprfSim_polyBounded F outBits κ C)
  exact TypedPush.isQueryBounded_run_ucTypedPushSystem (foprf_isBounded κ C hgen) hS hZ fuel
/-! ### Honest-run completion and `serverEval` agreement -/

/-- Eight-query environment checking that oblivious evaluation agrees with direct `serverEval x`. -/
@[expose] def oprfHonestAgreeEnv (F : DecodablePrimeOrderGroupFamily) (x : List Bool) :
    Environment 2 OPRFInput (OPRFOutput F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) := fun _ _ => do
    let _ ← ProbOracleComp.query (spec := OPRFExecSpec F) (.inl (0, .allow))
    let _ ← ProbOracleComp.query (spec := OPRFExecSpec F) (.inl (1, .eval x))
    let rB ← ProbOracleComp.query (spec := OPRFExecSpec F) (.inr (.inr (.inl .readBlinded)))
    match rB with
    | .inr (.inl (.msg (some a))) =>
      let _ ← ProbOracleComp.query (spec := OPRFExecSpec F)
        (.inr (.inr (.inl (.deliverToServer a))))
      let rR ← ProbOracleComp.query (spec := OPRFExecSpec F) (.inr (.inr (.inl .readResponse)))
      match rR with
      | .inr (.inl (.msg (some b))) =>
        let _ ← ProbOracleComp.query (spec := OPRFExecSpec F)
          (.inr (.inr (.inl (.deliverToClient b))))
        let o1 ← ProbOracleComp.query (spec := OPRFExecSpec F) (.inl (1, .poll))
        let o2 ← ProbOracleComp.query (spec := OPRFExecSpec F) (.inl (0, .serverEval x))
        match o1, o2 with
        | some (.value y1), some (.value y2) => pure (decide (y1 = y2))
        | _, _ => pure false
      | _ => pure false
    | _ => pure false

/-- `oprfHonestAgreeEnv F x` makes at most `8` total calls (hence `8` external queries). -/
theorem oprfHonestAgreeEnv_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (x : List Bool)
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (oprfHonestAgreeEnv F x κ z) 8 := by
  have hq : ∀ (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)),
      OracleComp.IsCostBounded (fun _ => 1)
        (ProbOracleComp.query (spec := OPRFExecSpec F) q) 1 := fun q =>
    OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)
  unfold oprfHonestAgreeEnv
  refine (hq _).bind (m := 7) fun _ => (hq _).bind (m := 6) fun _ =>
    (hq _).bind (m := 5) fun rB => ?_
  rcases rB with _ | ((_ | (_ | a) | _) | _) <;> try exact .pure false 5
  refine (hq _).bind (m := 4) fun _ => (hq _).bind (m := 3) fun rR => ?_
  rcases rR with _ | ((_ | (_ | b) | _) | _) <;> try exact .pure false 3
  refine (hq _).bind (m := 2) fun _ => (hq _).bind (m := 1) fun o1 =>
    (hq _).bind (m := 0) fun o2 => ?_
  rcases o1 with _ | (_ | _) <;> rcases o2 with _ | (_ | _) <;> exact .pure _ 0

private def oprfAgreePoll (F : DecodablePrimeOrderGroupFamily) (x : List Bool) :
    ProbOracleComp (OPRFExecSpec F) Bool := do
  let o1 ← ProbOracleComp.query (spec := OPRFExecSpec F) (.inl (1, .poll))
  let o2 ← ProbOracleComp.query (spec := OPRFExecSpec F) (.inl (0, .serverEval x))
  match o1, o2 with
  | some (.value y1), some (.value y2) => pure (decide (y1 = y2))
  | _, _ => pure false

private theorem honestAgree_tail (F : DecodablePrimeOrderGroupFamily)
    (roSamp : ℕ → OPRFROQuery F → ProbComp OPRFROValue) (handle : OPRFHandle F)
    [DecidableEq (OPRFROQuery F)] (κ : ℕ) (d : F.Desc) (k : ℕ) (x : List Bool)
    (hkey : (k : ZMod (F.order d)) ≠ 0)
    (hother : ∀ q s, q ≠ .inl (0, .allow) → (∀ x', q ≠ .inl (1, .eval x')) →
      handle q s = oprfHybridHandle F ∅ q s) (u r : (ZMod (F.order d))ˣ) :
    let a := blindWord F d (.ofUnit r) (F.encode d (u • F.generator d))
    let s2 : OPRFProtoState F :=
      { desc := d, key := k, allowed := 1,
        clientPending := some { input := x, blind := .ofUnit r, blindedMsg := a } }
    let ro1 : OPRFROQuery F → Option OPRFROValue := Function.update (fun _ => none)
      (.hashGroup d x) (some (.groupElem (F.encode d (u • F.generator d))))
    (ProbOracleComp.runWith (froRealFnHandler handle roSamp κ ∅)
      (do
        let _ ← ProbOracleComp.query (spec := OPRFExecSpec F)
          (.inr (.inr (.inl (.deliverToServer a))))
        let rR ← ProbOracleComp.query (spec := OPRFExecSpec F) (.inr (.inr (.inl .readResponse)))
        match rR with
        | .inr (.inl (.msg (some b))) =>
          let _ ← ProbOracleComp.query (spec := OPRFExecSpec F)
            (.inr (.inr (.inl (.deliverToClient b))))
          oprfAgreePoll F x
        | _ => pure false) (s2, ro1)).map Prod.fst = PMF.pure true := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro a s2 ro1
  let b := F.smul (d, k, a)
  let s2' : OPRFProtoState F := { s2 with serverResp := some b, used := 1 }
  let h2q : OPRFROQuery F := .hashOut x (F.smul (d, k, F.encode d (u • F.generator d)))
  let o := froRealFnHandler handle roSamp κ ∅
  have hu0 : u • F.generator d ≠ 0 := by
    rw [Units.smul_def]
    exact fun h0 => u.ne_zero ((smul_eq_zero.mp h0).resolve_right (F.generator_ne_zero d))
  have ha : F.isElem (d, a) = true :=
    isElem_blindWord F d (.ofUnit r) (F.isElem_encode d (u • F.generator d))
  have hb : F.isElem (d, b) = true := isElem_blindWord F d ⟨k, 0⟩ ha
  have hane : (a != F.encode d 0) = true := bne_iff_ne.mpr (blindWord_ne_encode_zero F d r hu0)
  have hbne : (b != F.encode d 0) = true :=
    bne_iff_ne.mpr (smul_blindWord_ne_encode_zero F d hkey r hu0)
  have hkmod : (k % F.order d != 0) = true := bne_iff_ne.mpr (mod_order_ne_zero_of_ne_zero F d hkey)
  have hstep : ∀ {q st r}, o q st = PMF.pure r → ∀ k : _ → ProbOracleComp _ Bool,
      ProbOracleComp.runWith o (ProbOracleComp.query q >>= k) st =
      ProbOracleComp.runWith o (k r.1) r.2 := fun h _ => by
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, h, PMF.pure_bind]
  change (ProbOracleComp.runWith o _ (s2, ro1)).map Prod.fst = PMF.pure true
  rw [hstep (r := (Sum.inr (Sum.inl OPRFNetR.ack), (s2', ro1))) (by
    simp [o, froRealFnHandler, hother (.inr (.deliverToServer a)) s2 (by simp) (fun _ => by simp),
      oprfHybridHandle, allowDeliverToServer, s2, s2', hkmod, ha, hane, b])]
  rw [hstep (r := (Sum.inr (Sum.inl (OPRFNetR.msg (some b))), (s2', ro1))) (by
    simp [o, froRealFnHandler, hother (.inr .readResponse) s2' (by simp) (fun _ => by simp),
      oprfHybridHandle, s2'])]
  have hdelC : o (.inr (.inr (.inl (.deliverToClient b)))) (s2', ro1) =
      (roSamp κ h2q).eval.map fun v2 => (.inr (.inl .ack),
        ({ desc := d, key := k, allowed := 1, used := 1,
           clientReady := some (extractDigest (some v2)) },
          Function.update ro1 h2q (some v2))) := by
    dsimp only [o, froRealFnHandler]
    rw [hother (.inr (.deliverToClient b)) s2' (by simp) (fun _ => by simp)]
    simp [oprfHybridHandle, allowDeliverToClient, s2', s2, hb, hbne, b, a,
      unblindWord_smul_blindWord F d k r (u • F.generator d), callRO, froPartyFn, froStepFn,
      RandomOracle.answer_of_none _ ro1 h2q (by simp [ro1]),
      ProbOracleComp.runWith_query, PMF.map_comp, Function.comp_def, h2q, -blindWord_ofUnit_encode]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hdelC, PMF.bind_map, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun v2 _ => ?_).trans (PMF.bind_const _ _)
  let s3 : OPRFProtoState F :=
    { desc := d, key := k, allowed := 1, used := 1, clientReady := some (extractDigest (some v2)) }
  let ro2 := Function.update ro1 h2q (some v2)
  dsimp only [oprfAgreePoll, Function.comp_def]
  rw [hstep (r := (some (.value (extractDigest (some v2))), (s3, ro2))) (by
    simp [o, froRealFnHandler, hother (.inl (1, .poll)) s3 (by simp) (fun _ => by simp),
      oprfHybridHandle, s3, ro2])]
  rw [hstep (r := (some (.value (extractDigest (some v2))), (s3, ro2))) (by
    simp [o, froRealFnHandler, hother (.inl (0, .serverEval x)) s3 (by simp) (fun _ => by simp),
      oprfHybridHandle, s3, bne_iff_ne.mp hkmod, callRO, froPartyFn, froStepFn, extractGroupElem,
      RandomOracle.answer_of_some _ ro2 (.hashGroup d x)
        (.groupElem (F.encode d (u • F.generator d))) (by simp [ro2, ro1, h2q]),
      RandomOracle.answer_of_some _ ro2
        (.hashOut x (F.smul (d, k, F.encode d (u • F.generator d)))) v2 (by simp [ro2, h2q]),
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query])]
  simp [ProbOracleComp.runWith_pure]

private theorem runWith_honestAgree_eq_pure_true (F : DecodablePrimeOrderGroupFamily)
    (roSamp : ℕ → OPRFROQuery F → ProbComp OPRFROValue) (handle : OPRFHandle F)
    [DecidableEq (OPRFROQuery F)] (κ : ℕ) (d : F.Desc) (k : ℕ) (x : List Bool)
    (hkey : (k : ZMod (F.order d)) ≠ 0)
    (hallow : ∀ s, handle (.inl (0, .allow)) s = pure (none, { s with allowed := s.allowed + 1 }))
    (heval : ∀ s, s.desc = d → s.clientPending = none → ∃ blindSamp : ProbComp UnitScalar,
      (∀ sc ∈ blindSamp.eval.support, ∃ r : (ZMod (F.order d))ˣ, sc = UnitScalar.ofUnit r) ∧
      handle (.inl (1, .eval x)) s = do
        let hOpt ← callRO 1 (.hashGroup d x)
        let sc ← ProbOracleComp.sample blindSamp
        return (none, { s with
          clientPending := some
            { input := x, blind := sc, blindedMsg := blindWord F d sc (extractGroupElem hOpt) },
          clientReady := none }))
    (hother : ∀ q s, q ≠ .inl (0, .allow) → (∀ x', q ≠ .inl (1, .eval x')) →
      handle q s = oprfHybridHandle F ∅ q s)
    (hroG : ∀ w ∈ (roSamp κ (.hashGroup d x)).eval.support,
      ∃ u : (ZMod (F.order d))ˣ, w = .groupElem (F.encode d (u • F.generator d))) :
    (ProbOracleComp.runWith (froRealFnHandler handle roSamp κ ∅)
      (oprfHonestAgreeEnv F x κ []) ({ desc := d, key := k }, fun _ => none)).map Prod.fst =
      PMF.pure true := by
  let s0 : OPRFProtoState F := { desc := d, key := k }
  let s1 : OPRFProtoState F := { s0 with allowed := 1 }
  obtain ⟨blindSamp, hblind, hev⟩ := heval s1 rfl rfl
  let o := froRealFnHandler handle roSamp κ ∅
  have h1 : o (.inl (0, .allow)) (s0, fun _ => none) = PMF.pure (none, (s1, fun _ => none)) := by
    simp [o, froRealFnHandler, hallow, s0, s1]
  have h2 : o (.inl (1, .eval x)) (s1, fun _ => none) =
      (roSamp κ (.hashGroup d x)).eval.bind fun v => blindSamp.eval.map fun sc =>
        (none, ({ s1 with
          clientPending := some
            { input := x, blind := sc, blindedMsg := blindWord F d sc (extractGroupElem (some v)) },
          clientReady := none }, Function.update (fun _ => none) (.hashGroup d x) (some v))) := by
    simp [o, froRealFnHandler, hev, callRO, froPartyFn, froStepFn,
      RandomOracle.answer_of_none _ (fun _ => none) (OPRFROQuery.hashGroup d x) rfl,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
      PMF.bind_map, PMF.map_bind, PMF.map_comp, Equiv.prodAssoc, Prod.map, Function.comp_def]
  unfold oprfHonestAgreeEnv
  change (ProbOracleComp.runWith o _ (s0, fun _ => none)).map Prod.fst = PMF.pure true
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, h1, PMF.pure_bind,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, h2, PMF.bind_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
  obtain ⟨u, rfl⟩ := hroG v hv
  rw [PMF.bind_map, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun sc hsc => ?_).trans (PMF.bind_const _ _)
  obtain ⟨r, rfl⟩ := hblind sc hsc
  dsimp only [Function.comp_def, extractGroupElem]
  let a := blindWord F d (.ofUnit r) (F.encode d (u • F.generator d))
  let s2 : OPRFProtoState F :=
    { desc := d, key := k, allowed := 1,
      clientPending := some { input := x, blind := .ofUnit r, blindedMsg := a } }
  let ro1 : OPRFROQuery F → Option OPRFROValue := Function.update (fun _ => none)
    (.hashGroup d x) (some (.groupElem (F.encode d (u • F.generator d))))
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    show o (.inr (.inr (.inl .readBlinded))) (s2, ro1) =
        PMF.pure (.inr (.inl (.msg (some a))), (s2, ro1)) by
      simp [o, froRealFnHandler, hother (.inr .readBlinded) s2 (by simp) (fun _ => by simp),
        oprfHybridHandle, s2], PMF.pure_bind]
  refine Eq.trans ?_ (honestAgree_tail F roSamp handle κ d k x hkey hother u r)
  refine congrArg (fun p => (ProbOracleComp.runWith o p (s2, ro1)).map Prod.fst) ?_
  refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun rR => ?_))
  rcases rR with _ | ((_ | (_ | b) | _) | _) <;> rfl

/-- Exact probability-`1` honest-run completion and `serverEval` agreement of `oprfReal` with
`dummyAdversary` inside `ucTypedPushSystem` at `C = ∅` and `ucPullBridgeFuel 8 1 = 33`. -/
theorem eval_exec_ucTypedPushSystem_oprfReal_honestAgree (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (x : List Bool) (κ : ℕ) {fuel : ℕ}
    (hfuel : ucPullBridgeFuel 8 1 ≤ fuel) :
    (TypedPush.exec (ucTypedPushSystem (oprfReal F gen outBits)
      (dummyAdversary 2 (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
        (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))) ∅
      (oprfHonestAgreeEnv F x) κ) [] fuel).eval = PMF.pure true := by
  classical
  let D := dummyAdversary 2 (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))
  have hZext : ProbOracleComp.IsQueryBounded (oprfHonestAgreeEnv F x κ []) 8 :=
    (oprfHonestAgreeEnv_isQueryBounded F x κ []).of_le fun q => by cases q <;> simp
  rw [TypedPush.eval_exec_ucTypedPushSystem (oprfReal F gen outBits) D ∅ (oprfHonestAgreeEnv F x)
      κ [] hZext (Machine.isExtQueryBounded_id _) hfuel, oprfReal,
    eval_exec_compose_fro_eq_fn (oprfHybrid F gen) (oprfROSample F outBits) D ∅
      (oprfHonestAgreeEnv F x) κ [] (fun _ _ _ hi => (Finset.notMem_empty _ hi).elim)]
  refine (PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans (PMF.bind_const _ _)
  supp_cases hs [oprfHybrid] with ⟨d, _, k, _, rfl⟩
  have hev := runWith_honestAgree_eq_pure_true F (oprfROSample F outBits) (oprfHybridHandle F ∅) κ
    d (k : ZMod (F.order d)).val x (by
      rw [ZMod.natCast_zmod_val]
      exact k.ne_zero) (fun _ => rfl)
    (fun s hd hp => ⟨UnitScalar.ofUnit <$> ProbComp.uniform (ZMod (F.order d))ˣ,
      (fun sc hsc => by
        supp_cases hsc with ⟨r, _, rfl⟩
        exact ⟨r, rfl⟩), (by
        subst hd
        simp only [oprfHybridHandle, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
          Finset.notMem_empty, hp, ProbOracleComp.sample_map, bind_map_left])⟩)
    (fun _ _ _ _ => rfl) (fun w hw => by
      supp_cases hw [oprfROSample] with ⟨p, hp, rfl⟩
      supp_cases hp [sampleUnitElem] with ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩)
  simpa only [D, absorbAdversary_dummy, oprfHybrid, StateT.run] using hev

/-- Exact probability-`1` honest-run completion and `serverEval` agreement of fair-coin
`oprfRealSampled` with `dummyAdversary` inside `ucTypedPushSystem` at `C = ∅` and
`ucPullBridgeFuel 8 1 = 33`. -/
theorem eval_exec_ucTypedPushSystem_oprfRealSampled_honestAgree (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (x : List Bool) (κ : ℕ) {fuel : ℕ}
    (hfuel : ucPullBridgeFuel 8 1 ≤ fuel) :
    (TypedPush.exec (ucTypedPushSystem (oprfRealSampled F gen outBits)
      (dummyAdversary 2 (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
        (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))) ∅
      (oprfHonestAgreeEnv F x) κ) [] fuel).eval = PMF.pure true := by
  classical
  let D := dummyAdversary 2 (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))
  have hZext : ProbOracleComp.IsQueryBounded (oprfHonestAgreeEnv F x κ []) 8 :=
    (oprfHonestAgreeEnv_isQueryBounded F x κ []).of_le fun q => by cases q <;> simp
  rw [TypedPush.eval_exec_ucTypedPushSystem (oprfRealSampled F gen outBits) D ∅
      (oprfHonestAgreeEnv F x) κ [] hZext (Machine.isExtQueryBounded_id _) hfuel, oprfRealSampled,
    eval_exec_compose_fro_eq_fn (oprfHybridSampled F gen) (oprfROSampleDyadic F outBits) D ∅
      (oprfHonestAgreeEnv F x) κ [] (fun _ _ _ hi => (Finset.notMem_empty _ hi).elim)]
  refine (PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans (PMF.bind_const _ _)
  supp_cases hs [oprfHybridSampled] with ⟨d, _, k, hk, rfl⟩
  have hkne := F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp κ d hk
  have hev := runWith_honestAgree_eq_pure_true F (oprfROSampleDyadic F outBits)
    (oprfHybridSampledHandle F κ ∅) κ d k x hkne (fun _ => rfl)
    (fun s hd hp => ⟨Prod.fst <$> sampleUnitElemSampled F κ d,
      (fun sc hsc => by
        supp_cases hsc with ⟨⟨_, _⟩, hsw, rfl⟩
        obtain ⟨r, rfl, -⟩ := mem_support_sampleUnitElemSampled F κ d hsw
        exact ⟨r, rfl⟩), (by
        subst hd
        simp only [oprfHybridSampledHandle, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
          Finset.notMem_empty, hp, ProbOracleComp.sample_map, bind_map_left])⟩)
    (fun q s _ h2 => by
      rcases q with ⟨i, inp⟩ | _ <;> try rfl
      cases inp <;> try rfl
      fin_cases i
      · simp [oprfHybridSampledHandle, oprfHybridHandle]
      · exact absurd rfl (h2 _)) (fun w hw => by
      supp_cases hw [oprfROSampleDyadic] with ⟨⟨_, _⟩, hsw, rfl⟩
      obtain ⟨u, -, rfl⟩ := mem_support_sampleUnitElemSampled F κ d hsw
      exact ⟨u, rfl⟩)
  simpa only [D, absorbAdversary_dummy, oprfHybridSampled, StateT.run] using hev
/-! ### Corrupted-server (`0 ∈ C`) exact equality and fair-coin closeness -/

/-- Exact `PMF Bool` equality in `ucTypedPushSystem` for `oprfReal` whenever `0 ∈ C`. -/
theorem eval_exec_ucTypedPushSystem_oprfReal_of_serverCorrupt {AdvQ AdvR : Type}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (2 * tA) ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (oprfReal F gen outBits) A C Z κ) z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem (foprf gen outBits).toProtocol
        (compSim (oprfSim F outBits) A) C Z κ) z fuelI).eval := by
  rw [TypedPush.eval_exec_ucTypedPushSystem (oprfReal F gen outBits) A C Z κ z hZ hA hfuelR,
    TypedPush.eval_exec_ucTypedPushSystem (foprf gen outBits).toProtocol
      (compSim (oprfSim F outBits) A) C Z κ z hZ
      (compSim_oprfSim_extQueryBounded F outBits A C hA) hfuelI]
  exact eval_exec_oprf_of_serverCorrupt F gen outBits A h0 Z κ z

/-- Unconditional `(5 * q + 1) / 2 ^ κ` closeness in `ucTypedPushSystem` for `oprfRealSampled`
whenever `0 ∈ C` and `absorbAdversary C A Z κ z` makes at most `q` total calls. -/
theorem closeTo_ucTypedPushSystem_oprfRealSampled_of_serverCorrupt {AdvQ AdvR : Type}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {q bZ tA fuelR fuelI : ℕ}
    (hQ : (absorbAdversary C A Z κ z).IsQueryBounded q)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR) (hfuelI : ucPullBridgeFuel bZ (2 * tA) ≤ fuelI) :
    CloseTo (TypedPush.exec (ucTypedPushSystem (oprfRealSampled F gen outBits) A C Z κ) z
        fuelR).eval
      (TypedPush.exec (ucTypedPushSystem (foprf gen outBits).toProtocol
        (compSim (oprfSimSampled F outBits) A) C Z κ) z fuelI).eval
      ((5 * q + 1 : ℝ≥0) / 2 ^ κ) := by
  rw [TypedPush.eval_exec_ucTypedPushSystem (oprfRealSampled F gen outBits) A C Z κ z hZ hA hfuelR,
    TypedPush.eval_exec_ucTypedPushSystem (foprf gen outBits).toProtocol
      (compSim (oprfSimSampled F outBits) A) C Z κ z hZ
      (compSim_oprfSimSampled_extQueryBounded F outBits A C hA) hfuelI,
    show ((5 * q + 1 : ℝ≥0) / 2 ^ κ : ℝ≥0∞) = ↑((5 * q + 1 : ℝ≥0) / 2 ^ κ : ℝ≥0) by
      push_cast
      rfl, Game.closeTo_iff_advantage_le]
  simpa only [UC.advantage, h0, ↓reduceIte] using
    advantage_oprfSampled_all_corruptions F gen outBits A C Z κ z hQ

/-! ### Concrete all-corruption and pre-delivery transfers -/

/-- Concrete all-corruption distinguishing-advantage transfer for `oprfReal` (no assumption). -/
theorem advantage_ucTypedPushSystem_oprfReal_all_corruptions {AdvQ AdvR : Type}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q bZ tA fuelR fuelI : ℕ}
    (hQ : (absorbAdversary C A Z κ z).IsQueryBounded q)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (2 * tA) ≤ fuelI) : Game.advantage
      (TypedPush.exec (ucTypedPushSystem (oprfReal F gen outBits) A C Z κ) z fuelR).eval
      (TypedPush.exec (ucTypedPushSystem (foprf gen outBits).toProtocol
        (compSim (oprfSim F outBits) A) C Z κ) z fuelI).eval ≤
      if (0 : Fin 2) ∈ C then 0
      else if C = ∅ then Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (oprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) + (2 * q : ℝ≥0) / 2 ^ κ
      else F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (oprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ + (q : ℝ≥0) / 2 ^ κ := by
  rw [TypedPush.eval_exec_ucTypedPushSystem (oprfReal F gen outBits) A C Z κ z hZ hA hfuelR,
    TypedPush.eval_exec_ucTypedPushSystem (foprf gen outBits).toProtocol
      (compSim (oprfSim F outBits) A) C Z κ z hZ
      (compSim_oprfSim_extQueryBounded F outBits A C hA) hfuelI]
  exact advantage_oprf_all_corruptions F gen outBits A C Z κ z hQ

/-- Concrete all-corruption transfer for fair-coin `oprfRealSampled` (no assumption). -/
theorem advantage_ucTypedPushSystem_oprfRealSampled_all_corruptions {AdvQ AdvR : Type}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q bZ tA fuelR fuelI : ℕ}
    (hQ : (absorbAdversary C A Z κ z).IsQueryBounded q)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR) (hfuelI : ucPullBridgeFuel bZ (2 * tA) ≤ fuelI) :
    Game.advantage (TypedPush.exec (ucTypedPushSystem (oprfRealSampled F gen outBits) A C Z κ) z
        fuelR).eval
      (TypedPush.exec (ucTypedPushSystem (foprf gen outBits).toProtocol
        (compSim (oprfSimSampled F outBits) A) C Z κ) z fuelI).eval ≤
      if (0 : Fin 2) ∈ C then (5 * q + 1 : ℝ≥0) / 2 ^ κ
      else if C = ∅ then Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (oprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) + (7 * q + 1 : ℝ≥0) / 2 ^ κ
      else F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (oprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ + (6 * q + 1 : ℝ≥0) / 2 ^ κ := by
  rw [TypedPush.eval_exec_ucTypedPushSystem (oprfRealSampled F gen outBits) A C Z κ z hZ hA hfuelR,
    TypedPush.eval_exec_ucTypedPushSystem (foprf gen outBits).toProtocol
      (compSim (oprfSimSampled F outBits) A) C Z κ z hZ
      (compSim_oprfSimSampled_extQueryBounded F outBits A C hA) hfuelI]
  exact advantage_oprfSampled_all_corruptions F gen outBits A C Z κ z hQ

/-- Concrete pre-response dummy UC security (`qH2 / M κ`) lifted into `ucTypedPushGame`. -/
theorem ucTypedPushGame_oprfReal_preDeliver_dummy_indistinguishableWithin
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {M : ℕ → ℕ} (hM : ∀ κ, 0 < M κ)
    (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d - 1)
    (fuelR fuelI : ℕ → List Bool → ℕ) : Game.IndistinguishableWithin
      (TypedPush.ucTypedPushGame (oprfReal F gen outBits) (dummyAdversary 2 _ _) fuelR)
      (TypedPush.ucTypedPushGame (foprf gen outBits).toProtocol (oprfSim F outBits) fuelI)
      (fun κ qH2 test =>
        ((0 : Fin 2) ∈ test.corrupted ∨
          WithinPreServerDeliver F (dummyAdversary 2 _ _)
            (fun κ q t => OracleComp.IsCostBounded (Sum.elim (fun _ => 0) oprfHashOutCost)
              (t.env κ t.aux) q) κ qH2 test) ∧
        ∃ bZ, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
          ucPullBridgeFuel bZ 1 ≤ fuelR κ test.aux ∧ ucPullBridgeFuel bZ 2 ≤ fuelI κ test.aux)
      (fun κ qH2 => (qH2 : ℝ≥0) / (M κ : ℝ≥0)) := by
  intro κ qH2 test ⟨hpre, bZ, hZ, hfR, hfI⟩
  have hD : (dummyAdversary 2 (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) κ test.corrupted).IsExtQueryBounded 1 :=
    Machine.isExtQueryBounded_id _
  change Game.advantage _ _ ≤ _
  rw [TypedPush.ucTypedPushGame, TypedPush.typedPushGame,
    TypedPush.ucTypedPushGame, TypedPush.typedPushGame,
    TypedPush.eval_exec_ucTypedPushSystem (oprfReal F gen outBits) _ test.corrupted test.env κ
      test.aux hZ hD hfR,
    TypedPush.eval_exec_ucTypedPushSystem (foprf gen outBits).toProtocol (oprfSim F outBits)
      test.corrupted test.env κ test.aux hZ (oprfSim_extQueryBounded F outBits κ test.corrupted)
      hfI]
  exact oprf_preDeliver_dummy_indistinguishableWithin F gen outBits hM hgen κ qH2 test hpre

/-! ### Asymptotic `UC.Computational.Close` and `Profile.execCut` lifts -/

/-- Asymptotic `UC.Computational.Close` lift for `oprfReal` covering `C = ∅` and `0 ∈ C` under
standard `DecodablePrimeOrderGroupFamily.GapCDH` (`[KatzLindell2020]`, Section 12.4.4, p. 434). -/
theorem close_ucTypedPushSystem_oprfReal_of_gapCDH {AdvQ AdvR : Type}
    (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (hC : (0 : Fin 2) ∉ C → C = ∅)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (hgap : (0 : Fin 2) ∉ C → F.GapCDH (fun n => (gen n).eval))
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hZ' : (absorbAdversary C A Z).IsPPT (oprfPartyPort F dd) (oprfRealNetPort F dd))
    (helem : ∀ draw : Computational.Sampler, IsPPTOn encUnary encBits draw →
      ∀ κ, ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
        OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary C A Z κ z))
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuel κ z) : Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (oprfReal F gen outBits) A C Z κ) z (fuel κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem (foprf gen outBits).toProtocol
        (compSim (oprfSim F outBits) A) C Z κ) z (fuel κ z)) := by
  have hclose : Computational.Close (exec (oprfReal F gen outBits) A C Z)
      (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) C Z) := by
    by_cases h0 : (0 : Fin 2) ∈ C
    · exact Computational.Close.of_eval_eq fun κ z =>
        eval_exec_oprf_of_serverCorrupt F gen outBits A h0 Z κ z
    · have hCe : C = ∅ := hC h0
      subst hCe
      exact fun draw hdraw =>
        negligible_sampled_advantage_oprf_empty_of_gapCDH F dd gen outBits elemCap A Z draw
          (hgap h0) hgen hdraw houtBits helemCap hZ' (helem draw hdraw)
  exact TypedPush.typedPush_of_close hclose hZq hAq
    (fun κ => compSim_oprfSim_extQueryBounded F outBits A C (hAq κ))
    (fun κ z => (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (by omega) 1)) 1).trans (hfuel κ z)) hfuel

/-- Unconditional corrupted-server (`0 ∈ C`) `Profile.execCut` lift for fair-coin
`oprfRealSampled` into `ucTypedPushSystem`. -/
theorem close_ucTypedPushSystem_oprfRealSampled_execCut_of_serverCorrupt {Q R : Type}
    (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc)
    {gen : ℕ → ProbComp F.Desc} {out : ℕ → ℕ}
    (hgen : IsPPTOn encUnary F.encDesc gen) (hout : ComputableInPolyTime out encUnary encUnary)
    (control : WordPort Q R)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) Q R)
    (ha : SteadyAdversaryAdmissible (oprfRealNetPort F dd) control A)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) Q R)
    (hZ : (oprfExecCutSource F dd control (fun S => (0 : Fin 2) ∈ S)).Tests
      (oprfPartyPort F dd) control A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuel κ z) :
    Computational.ExecCap (oprfPartyPort F dd) (oprfBackPort F dd) control
      (foprf gen out).toProtocol (compSim (oprfSimSampled F out) A) C Z ∧ Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        (oprfRealSampled F gen out) A C Z κ) z (fuel κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        (foprf gen out).toProtocol (compSim (oprfSimSampled F out) A) C Z κ) z (fuel κ z)) := by
  have hw := oprfSampled_execCut_witness F dd hgen hout control _ (Or.inr fun _ h => h) ha
  exact ⟨(hw.carry C Z hZ).2, TypedPush.typedPush_of_close (hw.close C Z hZ) hZq hAq
    (fun κ => compSim_oprfSimSampled_extQueryBounded F out A C (hAq κ))
    (fun κ z => (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1).trans (hfuel κ z))
    hfuel⟩

/-- All-corruption `Profile.execCut` lift for fair-coin `oprfRealSampled` into `ucTypedPushSystem`
under the novel assumption `DecodablePrimeOrderGroupFamily.OneMoreGapDH`. Discharging
`OneMoreGapDH` from a standard assumption and certifying a sampled-world `IsPPT` simulator before
registering this theorem in `CslibFrontierResults/Entries/` are tracked in #24600. -/
theorem close_ucTypedPushSystem_oprfRealSampled_execCut_of_oneMoreGapDH {Q R : Type}
    (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc)
    {gen : ℕ → ProbComp F.Desc} {out : ℕ → ℕ}
    (hgen : IsPPTOn encUnary F.encDesc gen) (hout : ComputableInPolyTime out encUnary encUnary)
    (control : WordPort Q R) (scope : Finset (Fin 2) → Prop)
    (hOM : F.OneMoreGapDH (fun κ => (gen κ).eval))
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) Q R)
    (ha : SteadyAdversaryAdmissible (oprfRealNetPort F dd) control A)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) Q R)
    (hZ : (oprfExecCutSource F dd control scope).Tests (oprfPartyPort F dd) control A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuel κ z) :
    Computational.ExecCap (oprfPartyPort F dd) (oprfBackPort F dd) control
      (foprf gen out).toProtocol (compSim (oprfSimSampled F out) A) C Z ∧ Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        (oprfRealSampled F gen out) A C Z κ) z (fuel κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        (foprf gen out).toProtocol (compSim (oprfSimSampled F out) A) C Z κ) z (fuel κ z)) := by
  have hw := oprfSampled_execCut_witness F dd hgen hout control scope (Or.inl hOM) ha
  exact ⟨(hw.carry C Z hZ).2, TypedPush.typedPush_of_close (hw.close C Z hZ) hZq hAq
    (fun κ => compSim_oprfSimSampled_extQueryBounded F out A C (hAq κ))
    (fun κ z => (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1).trans (hfuel κ z))
    hfuel⟩

/-! ### Exact fuel-timeout sharpness separation witnesses -/

/-- Single-query probe on party `i`'s local RO port returning `true` (`1` external query). -/
@[expose] def oprfROProbeEnv (F : DecodablePrimeOrderGroupFamily) (i : Fin 2) :
    Environment 2 OPRFInput (OPRFOutput F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) := fun _ _ => do
    let _ ← ProbOracleComp.query (spec := OPRFExecSpec F)
      (.inr (.inr (.inr (.inl (i, .hashOut [] [])))))
    pure true

private theorem runFrom_oprfProto_roProbe_four (F : DecodablePrimeOrderGroupFamily)
    (π : Protocol 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F))
    (C : Finset (Fin 2)) (i : Fin 2) (κ : ℕ) (sP : (π κ C).State)
    (hstepP : ((corruptRouter C (π κ C)).handle
      (.inr (.inr (.inr (.inl (i, .hashOut [] [])))))).run sP =
        pure (.inr (.inr (.inl none)), sP)) :
    let SR := ucTypedPushSystem π (oprfDummyAdv F) C (oprfROProbeEnv F i) κ
    let qR : RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) := .inr (.inr (.inl (i, .hashOut [] [])))
    let rR : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F) := .inr (.inr (.inl none))
    let ts4 := (((TypedPush.SchedulerState.initial []).stepEnv SR.wiring
        (TypedPush.EnvOutcome.emit TypedPush.PushEnvOut.advQuery qR))
      |>.stepNode SR.wiring .adv (TypedPush.PushOutcome.emit TypedPush.PushAdvOut.netQuery qR)
      |>.stepNode SR.wiring .proto (TypedPush.PushOutcome.emit TypedPush.PushProtoOut.netReply rR)
      |>.stepNode SR.wiring .adv (TypedPush.PushOutcome.emit TypedPush.PushAdvOut.advReply rR))
    TypedPush.runFrom SR 4 (TypedPush.SchedulerState.initial []) (TypedPush.SystemState.mk none
      fun j => TypedPush.PushRole.rec (TypedPush.UCAdvState.idle PUnit.unit) sP j) =
      pure (ts4, TypedPush.SystemState.mk (some ⟨.inr qR, fun _ => pure true⟩)
        fun j => TypedPush.PushRole.rec (TypedPush.UCAdvState.idle PUnit.unit) sP j) := by
  intro SR qR rR ts4
  have h1 : SR.env.handle (.start []) none = pure (TypedPush.EnvOutcome.emit
      TypedPush.PushEnvOut.advQuery qR, some ⟨.inr qR, fun _ => pure true⟩) := rfl
  have h2 : (SR.comp .adv).handle ⟨.advQuery, qR⟩ (.idle PUnit.unit) = pure
      (TypedPush.PushOutcome.emit TypedPush.PushAdvOut.netQuery qR,
        .waiting fun rr => pure (rr, PUnit.unit)) := rfl
  have h3 : (SR.comp .proto).handle ⟨.netQuery, qR⟩ sP =
      pure (TypedPush.PushOutcome.emit TypedPush.PushProtoOut.netReply rR, sP) := by
    dsimp only [SR, ucTypedPushSystem, TypedPush.execSystem, TypedPush.ucProtoComp, qR, rR]
    simp only [hstepP]
    exact pure_bind _ _
  have h4 : (SR.comp .adv).handle ⟨.netReply, rR⟩ (.waiting fun rr => pure (rr, PUnit.unit)) =
      pure (TypedPush.PushOutcome.emit TypedPush.PushAdvOut.advReply rR, .idle PUnit.unit) := rfl
  rw [TypedPush.runFrom_succ_env_of_pure SR 3 rfl rfl h1,
    TypedPush.runFrom_succ_node_of_pure SR 2 rfl rfl
      (by simp [TypedPush.SchedulerState.initial]) h2,
    TypedPush.runFrom_succ_node_of_pure SR 1 rfl rfl
      (by simp [TypedPush.SchedulerState.initial]) h3,
    TypedPush.runFrom_succ_node_of_pure SR 0 rfl rfl
      (by simp [TypedPush.SchedulerState.initial]) h4, TypedPush.runFrom_zero]
  refine congrArg pure (Prod.ext rfl (congrArg (TypedPush.SystemState.mk _) (funext fun j => ?_)))
  cases j <;> rfl

private theorem eval_run_oprfSim_roProbe_ge_three (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (S : OPRFSimAdv F)
    (C : Finset (Fin 2)) (i : Fin 2) (κ : ℕ) (sS : (S κ C).State)
    (hinitS : (S κ C).init = pure sS)
    (hstepS : ((S κ C).handle (.inr (.inr (.inl (i, .hashOut [] []))))).run sS =
      pure (.inr (.inr (.inl none)), sS)) {m : ℕ} (hm : 3 ≤ m) :
    (TypedPush.run (ucTypedPushSystem (foprf gen outBits).toProtocol S C
      (oprfROProbeEnv F i) κ) [] m).eval = PMF.pure (some true) := by
  let SI := ucTypedPushSystem (foprf gen outBits).toProtocol S C (oprfROProbeEnv F i) κ
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
  have hinitI : (TypedPush.initSystem SI).eval = ((foprf gen outBits).toProtocol κ C).init.eval.map
      fun sP => TypedPush.SystemState.mk none fun j =>
        TypedPush.PushRole.rec (TypedPush.UCAdvState.idle sS) sP j := by
    rw [TypedPush.eval_init_ucTypedPushSystem, hinitS]
    simp only [pmf_norm, PMF.pure_bind]
  refine eval_run_of_init_const SI [] (m' + 3) _ _ (some true) hinitI fun _ => ?_
  let qR : RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) := .inr (.inr (.inl (i, .hashOut [] [])))
  let rR : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F) := .inr (.inr (.inl none))
  have h2 : (SI.comp .adv).handle ⟨.advQuery, qR⟩ (.idle sS) =
      pure (TypedPush.PushOutcome.emit TypedPush.PushAdvOut.advReply rR, .idle sS) := by
    simp only [SI, ucTypedPushSystem, TypedPush.execSystem, TypedPush.ucAdvComp,
      qR, rR, hstepS, UC.advance_pure, map_pure]
    rfl
  rw [TypedPush.runFrom_succ_env_of_pure SI (m' + 2) rfl rfl rfl,
    TypedPush.runFrom_succ_node_of_pure SI (m' + 1) rfl rfl
      (by simp [TypedPush.SchedulerState.initial]) h2,
    TypedPush.runFrom_succ_env_of_pure SI m' rfl rfl rfl,
    TypedPush.runFrom_of_output_isSome SI m' (by simp), map_pure]
  rfl

private theorem oprfReal_fuel_sharpness_of_proto (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (π : Protocol 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F))
    (S : OPRFSimAdv F) (C : Finset (Fin 2)) (i : Fin 2) (κ : ℕ) (sS : (S κ C).State)
    (hstepP : ∀ sP : (π κ C).State, ((corruptRouter C (π κ C)).handle
      (.inr (.inr (.inr (.inl (i, .hashOut [] [])))))).run sP =
        pure (.inr (.inr (.inl none)), sP)) (hinitS : (S κ C).init = pure sS)
    (hstepS : ((S κ C).handle (.inr (.inr (.inl (i, .hashOut [] []))))).run sS =
      pure (.inr (.inr (.inl none)), sS)) :
    let SR := ucTypedPushSystem π (oprfDummyAdv F) C (oprfROProbeEnv F i) κ
    let SI := ucTypedPushSystem (foprf gen outBits).toProtocol S C (oprfROProbeEnv F i) κ
    ProbOracleComp.IsQueryBounded (oprfROProbeEnv F i κ []) 1 ∧
      ucPullBridgeFuel 1 1 = 5 ∧ (TypedPush.run SR [] 4).eval none = 1 ∧
      (TypedPush.run SR [] 5).eval none = 0 ∧ (TypedPush.exec SR [] 5).eval = PMF.pure true ∧
      (TypedPush.exec SI [] 3).eval = PMF.pure true ∧
      Game.advantage (TypedPush.exec SR [] 4).eval (TypedPush.exec SI [] 4).eval = 1 := by
  intro SR SI
  have hinitR : (TypedPush.initSystem SR).eval = (π κ C).init.eval.map fun sP =>
      TypedPush.SystemState.mk none fun j => TypedPush.PushRole.rec
        (TypedPush.UCAdvState.idle PUnit.unit) sP j := by
    rw [TypedPush.eval_init_ucTypedPushSystem]
    simp only [oprfDummyAdv, dummyAdversary, Machine.id, pmf_norm, PMF.pure_bind]
  have hreal4 : (TypedPush.run SR [] 4).eval = PMF.pure none :=
    eval_run_of_init_const SR [] 4 _ _ none hinitR fun sP => by
      have h4 := runFrom_oprfProto_roProbe_four F π C i κ sP (hstepP sP)
      exact (congrArg (Functor.map (fun x => x.1.output)) h4).trans (map_pure _ _)
  have hreal5 : (TypedPush.run SR [] 5).eval = PMF.pure (some true) :=
    eval_run_of_init_const SR [] 5 _ _ (some true) hinitR fun sP => by
      have h4 := runFrom_oprfProto_roProbe_four F π C i κ sP (hstepP sP)
      have h5 := TypedPush.runFrom_add SR 4 1 (TypedPush.SchedulerState.initial [])
        (TypedPush.SystemState.mk none fun j =>
          TypedPush.PushRole.rec (TypedPush.UCAdvState.idle PUnit.unit) sP j)
      rw [show TypedPush.runFrom SR 4 _ _ = pure _ from h4, pure_bind,
        TypedPush.runFrom_succ_env_of_pure SR 0 rfl rfl rfl, TypedPush.runFrom_zero] at h5
      exact (congrArg (Functor.map (fun x => x.1.output)) h5).trans (map_pure _ _)
  have hi3 := eval_run_oprfSim_roProbe_ge_three F gen outBits S C i κ sS hinitS hstepS le_rfl
  have hi4 := eval_run_oprfSim_roProbe_ge_three F gen outBits S C i κ sS hinitS hstepS
    (by omega : 3 ≤ 4)
  have hQ : ProbOracleComp.IsQueryBounded (oprfROProbeEnv F i κ []) 1 :=
    (ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  refine ⟨hQ, rfl, by simp [hreal4], by simp [hreal5],
    (TypedPush.eval_exec SR [] 5).trans ((congrArg (PMF.map _) hreal5).trans (PMF.pure_map _ _)),
    (TypedPush.eval_exec SI [] 3).trans ((congrArg (PMF.map _) hi3).trans (PMF.pure_map _ _)), ?_⟩
  rw [TypedPush.eval_exec, TypedPush.eval_exec, hreal4, hi4, PMF.pure_map, PMF.pure_map,
    Game.advantage]
  simp [Game.succProbability]

/-- Exact fuel-timeout sharpness for `oprfReal` vs `(foprf, oprfSim)` whenever `i ∉ C`. -/
theorem ucTypedPushSystem_oprfReal_fuel_sharpness (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (κ : ℕ) :
    let SR := ucTypedPushSystem (oprfReal F gen outBits)
      (dummyAdversary 2 _ _) C (oprfROProbeEnv F i) κ
    let SI := ucTypedPushSystem (foprf gen outBits).toProtocol (oprfSim F outBits) C
      (oprfROProbeEnv F i) κ
    ProbOracleComp.IsQueryBounded (oprfROProbeEnv F i κ []) 1 ∧
      ucPullBridgeFuel 1 1 = 5 ∧ (TypedPush.run SR [] 4).eval none = 1 ∧
      (TypedPush.run SR [] 5).eval none = 0 ∧ (TypedPush.exec SR [] 5).eval = PMF.pure true ∧
      (TypedPush.exec SI [] 3).eval = PMF.pure true ∧
      Game.advantage (TypedPush.exec SR [] 4).eval (TypedPush.exec SI [] 4).eval = 1 :=
  oprfReal_fuel_sharpness_of_proto F gen outBits (oprfReal F gen outBits) (oprfSim F outBits)
    C i κ { secParam := κ } (fun sP => by
      rw [UC.corruptRouter_handle_inr_inr]
      simp [oprfReal, compose, Machine.comp, hybridWrap, corruptRouter, oprfRO, fro,
        IdealFunctionality.toProtocol, routeNet, StateT.run, StateT.lift, queryAdv,
        Machine.runFrom_map, Machine.runFrom_query, hi, Equiv.prodAssoc, Prod.map]
      rfl) rfl (by simp [oprfSim, oprfSimHandle, hi, StateT.run])

/-- Exact fuel-timeout sharpness for fair-coin `oprfRealSampled` vs `(foprf, oprfSimSampled)`. -/
theorem ucTypedPushSystem_oprfRealSampled_fuel_sharpness (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (κ : ℕ) :
    let SR := ucTypedPushSystem (oprfRealSampled F gen outBits)
      (dummyAdversary 2 _ _) C (oprfROProbeEnv F i) κ
    let SI := ucTypedPushSystem (foprf gen outBits).toProtocol (oprfSimSampled F outBits)
      C (oprfROProbeEnv F i) κ
    ProbOracleComp.IsQueryBounded (oprfROProbeEnv F i κ []) 1 ∧
      ucPullBridgeFuel 1 1 = 5 ∧ (TypedPush.run SR [] 4).eval none = 1 ∧
      (TypedPush.run SR [] 5).eval none = 0 ∧ (TypedPush.exec SR [] 5).eval = PMF.pure true ∧
      (TypedPush.exec SI [] 3).eval = PMF.pure true ∧
      Game.advantage (TypedPush.exec SR [] 4).eval (TypedPush.exec SI [] 4).eval = 1 :=
  oprfReal_fuel_sharpness_of_proto F gen outBits (oprfRealSampled F gen outBits)
    (oprfSimSampled F outBits) C i κ { secParam := κ } (fun sP => by
      rw [UC.corruptRouter_handle_inr_inr]
      simp [oprfRealSampled, compose, Machine.comp, hybridWrap, corruptRouter, oprfROSampled, fro,
        IdealFunctionality.toProtocol, routeNet, StateT.run, StateT.lift, queryAdv,
        Machine.runFrom_map, Machine.runFrom_query, hi, Equiv.prodAssoc, Prod.map]
      rfl) rfl (by simp [oprfSimSampled, oprfSimSampledHandle, hi, StateT.run])

/-! ### Closed non-vacuity and sharpness witnesses on Schnorr subgroup `d23` -/

private noncomputable def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private noncomputable def gen23 : ℕ → ProbComp schnorrDecodableGroups.Desc := fun _ => pure d23
private def out8 : ℕ → ℕ := fun _ => 8

private theorem oprfTypedPush_corrupt_witness_of (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (hgen : ∀ κ, (gen κ).IsQueryBounded 0)
    (κ : ℕ) : let D := oprfDummyAdv F
    let Z := oprfROProbeEnv F 1
    let SR := ucTypedPushSystem (oprfReal F gen outBits) D {0} Z κ
    let SI := ucTypedPushSystem (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) D) {0}
      Z κ
    (TypedPush.run SI [] 7).eval none = 0 ∧
    (TypedPush.run SR [] 5).IsQueryBounded (1 + 7 + 5 * max 1 (max 1 7)) ∧
    (TypedPush.exec SR [] 5).eval = (TypedPush.exec SI [] 7).eval ∧
    CloseTo (TypedPush.exec (ucTypedPushSystem (oprfRealSampled F gen outBits) D {0} Z κ)
        [] 5).eval (TypedPush.exec (ucTypedPushSystem (foprf gen outBits).toProtocol
        (compSim (oprfSimSampled F outBits) D) {0} Z κ) [] 7).eval ((5 * 1 + 1 : ℝ≥0) / 2 ^ κ) := by
  have hZ : OracleComp.IsQueryBounded (oprfROProbeEnv F 1 κ []) 1 :=
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  have hZext : ProbOracleComp.IsQueryBounded (oprfROProbeEnv F 1 κ []) 1 :=
    hZ.of_le fun q => by cases q <;> simp
  have hDext : (oprfDummyAdv F κ {0}).IsExtQueryBounded 1 := Machine.isExtQueryBounded_id _
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := Finset.mem_singleton_self 0
  have hf5 : ucPullBridgeFuel 1 1 ≤ 5 := by simp [ucPullBridgeFuel]
  have hf7 : ucPullBridgeFuel 1 (2 * 1) ≤ 7 := by simp [ucPullBridgeFuel]
  have hcl := closeTo_ucTypedPushSystem_oprfRealSampled_of_serverCorrupt F gen outBits
    (oprfDummyAdv F) h0 (oprfROProbeEnv F 1) κ [] (q := 1)
    ((congrFun (congrFun (absorbAdversary_dummy {0} (oprfROProbeEnv F 1)) κ) []).symm ▸ hZext)
    hZext hDext hf5 hf7
  exact ⟨eval_run_ucTypedPushSystem_foprf_compSim_none_eq_zero F gen outBits _ {0} _ κ [] hZext
      hDext hf7, isQueryBounded_run_ucTypedPushSystem_oprfReal F gen outBits _ {0} _ (hgen κ)
      (Machine.isBounded_id _) hZ 5, eval_exec_ucTypedPushSystem_oprfReal_of_serverCorrupt F gen
      outBits _ h0 _ κ [] hZext hDext hf5 hf7, by simpa only [Nat.cast_one] using hcl⟩

private theorem oprfTypedPush_honest_sharp_of (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (x : List Bool) (κ : ℕ) :
    let D := oprfDummyAdv F
    let Z := oprfROProbeEnv F 1
    (TypedPush.exec (ucTypedPushSystem (oprfReal F gen outBits) D ∅ (oprfHonestAgreeEnv F x) κ)
      [] 33).eval = PMF.pure true ∧
    (TypedPush.exec (ucTypedPushSystem (oprfRealSampled F gen outBits) D ∅
      (oprfHonestAgreeEnv F x) κ) [] 33).eval = PMF.pure true ∧
    Game.advantage (TypedPush.exec (ucTypedPushSystem (oprfReal F gen outBits) D {0} Z κ) []
      4).eval (TypedPush.exec (ucTypedPushSystem (foprf gen outBits).toProtocol (oprfSim F outBits)
      {0} Z κ) [] 4).eval = 1 ∧
    Game.advantage (TypedPush.exec (ucTypedPushSystem (oprfRealSampled F gen outBits) D {0} Z κ)
      [] 4).eval (TypedPush.exec (ucTypedPushSystem (foprf gen outBits).toProtocol
      (oprfSimSampled F outBits) {0} Z κ) [] 4).eval = 1 := by
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  obtain ⟨_, _, _, _, _, _, hr⟩ := ucTypedPushSystem_oprfReal_fuel_sharpness F gen outBits h1 κ
  obtain ⟨_, _, _, _, _, _, hs⟩ :=
    ucTypedPushSystem_oprfRealSampled_fuel_sharpness F gen outBits h1 κ
  exact ⟨eval_exec_ucTypedPushSystem_oprfReal_honestAgree F gen outBits x κ (by decide),
    eval_exec_ucTypedPushSystem_oprfRealSampled_honestAgree F gen outBits x κ (by decide), hr, hs⟩

private theorem oprfTypedPush_guessOnce_of (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (hord : ∀ κ', ∀ d ∈ (gen κ').eval.support, F.order d - 1 = 10) (κ : ℕ) :
    let fR : ℕ → List Bool → ℕ := fun _ _ => ucPullBridgeFuel 2 1
    let fI : ℕ → List Bool → ℕ := fun _ _ => ucPullBridgeFuel 2 2
    Game.advantage (TypedPush.ucTypedPushGame (oprfReal F gen outBits) (oprfDummyAdv F) fR
      (oprfGuessOnceTest F []) κ) (TypedPush.ucTypedPushGame (foprf gen outBits).toProtocol
      (oprfSim F outBits) fI (oprfGuessOnceTest F []) κ) ≤ (1 : ℝ≥0) / 10 ∧
    Game.succProbability (oprfBadDummyGame F gen outBits (oprfGuessOnceTest F []) κ) =
      (10 : ℝ≥0)⁻¹ := by
  intro fR fI
  have hZ : ProbOracleComp.IsQueryBounded ((oprfGuessOnceTest F []).env κ []) 2 :=
    (oprfGuessOnceTest_ucWithinCalls F [] κ).of_le fun q => by cases q <;> simp
  refine ⟨?_, succProbability_oprfBadDummyGame_guessOnce_eq F gen outBits [] (hord κ)⟩
  simpa using ucTypedPushGame_oprfReal_preDeliver_dummy_indistinguishableWithin F gen outBits
    (M := fun _ => 10) (fun _ => by decide) (fun κ' d hd => (hord κ' d hd).ge)
    fR fI κ 1 (oprfGuessOnceTest F [])
    ⟨Or.inr (oprfGuessOnceTest_withinPreServerDeliver F [] κ), 2, hZ, le_rfl, le_rfl⟩

-- Closed witnesses on Schnorr subgroup `d23` (order `11` in `(ZMod 23)ˣ`).
private example (κ : ℕ) := oprfTypedPush_corrupt_witness_of schnorrDecodableGroups gen23 out8
  (fun _ => OracleComp.IsCostBounded.pure _ 0) κ
private example (x : List Bool) (κ : ℕ) :=
  oprfTypedPush_honest_sharp_of schnorrDecodableGroups gen23 out8 x κ
private example (κ : ℕ) := oprfTypedPush_guessOnce_of schnorrDecodableGroups gen23 out8
  (fun _ d hd => by
    rw [gen23, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hd
    subst hd
    rfl) κ
end Cslib.Crypto.Protocols.UC.OPRF
end
