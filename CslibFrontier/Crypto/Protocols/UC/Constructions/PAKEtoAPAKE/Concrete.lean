/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCallProfile
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityGORO
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityGRO
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.StolenVerifier
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.AuthenticatedConcrete
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalBridges
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Call Budgets, Security Bounds, and Separations for `PAKE-to-aPAKE`

Concrete (pointwise, non-polynomial) call budgets, `Game.IndistinguishableWithin` and
`Computational.ConcreteEmulates` bounds, stolen-verifier and global-RO impossibility refutations,
and sharp corruption-set and offline-query-budget separations for the salted-hash `PAKE-to-aPAKE`
compiler (Part of #10521, #8377).

All results are original local-model bounds in the statistical, unbounded-local-computation,
static-corruption, pull-only UC/GUC port model (no cited theorem is claimed; budgets count oracle
queries and/or private coin draws, not running time). `ucWithinCalls`, `gWithinCalls`,
`GlobalPort.authWithinCalls`, and `Machine.IsBounded` charge `1` per external query and `1` per
private sample; `ProbOracleComp.IsQueryBounded` and `Machine.IsExtQueryBounded` charge external
queries only.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeOfflineTestCost`: cost charging `1` per ideal
  `APAKEBackQ.offlineTestPwd` query and `0` elsewhere.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeStolenVerifierIdealBound`: ideal-world
  acceptance bound `4 * qS / 2 ^ κ` for `stolenVerifierImpersonateEnv`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeGlobalOfflineIdealBound`: ideal-world
  acceptance bound `2 * qS / 2 ^ κ + 1 / 2 ^ bits` for `globalOfflineCheckEnv`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.stolenVerifierGuessSim`: call-bounded ideal-world
  dictionary-scanning simulator witnessing offline-query-budget sharpness on `C = {1}`.

## Main results

* **Exact budgets:** `pakeToApakeCore_isBounded_zero_of_corruptBoth`,
  `not_isExtQueryBounded_one_pakeToApakeLocalHybrid`, `not_isBounded_one_pakeToApakeLocalHybrid`,
  `pakeToApakeSim_isExtQueryBounded_three`, `not_isExtQueryBounded_two_pakeToApakeSim`,
  `not_isBounded_six_pakeToApakeSim`, `pakeToApakeSim_offlineTestCost_le`, and
  `not_offlineTestCost_zero_pakeToApakeSim`.
* **Concrete realization:** `pakeToApakeLocalDummyError_mono`,
  `pakeToApakeStatic_dummy_indistinguishableWithin`,
  `pakeToApakeStatic_indistinguishableWithin_ext`, `pakeToApakeStatic_indistinguishableWithin`,
  `pakeToApakeStatic_concreteEmulates`, `pakeToApake_corruptBoth_indistinguishableWithin`,
  `pakeToApakeLocal_corruptBoth_concreteEmulates`,
  `pakeToApakeLocal_serverCorrupt_indistinguishableWithin`,
  `pakeToApakeLocal_serverCorrupt_concreteEmulates`, and
  `pakeToApakeLocal_noCompromise_dummy_indistinguishableWithin`.
* **Stolen-verifier and corruption-set separations:** `eval_exec_pakeToApake_stolenVerifier`,
  `advantage_pakeToApakeLocal_stolenVerifier_sim_eq_one`,
  `eval_exec_fapake_stolenVerifier_le_of_isBounded`,
  `advantage_pakeToApakeLocal_stolenVerifier_ge_of_isBounded`,
  `not_indistinguishableWithin_pakeToApakeLocal_fapake`,
  `not_concreteEmulates_fixedC_pakeToApakeLocal_fapake`,
  `not_concreteEmulates_pakeToApakeLocal_fapake`, and `not_realizesWithin_pakeToApakeLocal_fapake`.
* **Global-RO impossibility:** `eval_globalExec_fapake_gro_offlineCheck_le_of_isBounded`,
  `gAdvantage_pakeToApakeGRO_offlineCheck_ge_of_isBounded`,
  `not_gIndistinguishableWithin_pakeToApakeGRO`, `not_gRealizesWithin_pakeToApakeGRO`,
  `eval_globalExec_fapake_goro_offlineCheck_le_of_isBounded`,
  `gAdvantage_pakeToApakeGORO_offlineCheck_ge_of_isBounded`,
  `not_authIndistinguishableWithin_pakeToApakeGORO`, and
  `not_authEmulatesWithin_pakeToApakeGORO_of_lt`.
* **Offline-budget and digest-width sharpness:** `stolenVerifierGuessSim_isBounded`,
  `eval_exec_fapake_stolenVerifierGuessSim`, `exists_sim_gro_offlineCheck_zero_eval_eq`, and
  `exists_scopedSim_goro_offlineCheck_zero_eval_eq`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC model context only.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: shared global-setup UC model context only.
* [S. Jarecki, H. Krawczyk, J. Xu, *OPAQUE: An Asymmetric PAKE Protocol Secure Against
  Pre-Computation Attacks*][JareckiKrawczykXu2018]: aPAKE background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.UC.PAKE Cslib.Crypto.Protocols.UC.APAKE
open Cslib.Crypto.Protocols.UC.GlobalPort Cslib.Crypto.Protocols.UC.ObservableRO
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.ForMathlib.List (upsertAssoc)
open scoped NNReal ENNReal

/-- Per-call cost on `pakeToApakeSim`'s oracle interface charging `1` for each ideal
`APAKEBackQ.offlineTestPwd` query and `0` for all other queries and private coin draws. -/
@[expose] def pakeToApakeOfflineTestCost :
    ℕ ⊕ RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)) → ℕ
  | .inr (.inr (.offlineTestPwd _ _)) => 1
  | _ => 0

/-- Concrete ideal-world acceptance bound `4 * qS / 2 ^ κ` for `stolenVerifierImpersonateEnv`
against a simulator of per-activation call budget `qS` at security parameter `κ`. -/
@[expose] noncomputable def pakeToApakeStolenVerifierIdealBound (qS κ : ℕ) : ℝ≥0 :=
  ((4 * qS : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ

/-- Concrete ideal-world acceptance bound `2 * qS / 2 ^ κ + 1 / 2 ^ bits` for
`globalOfflineCheckEnv` against a simulator of per-activation call budget `qS` and digest width
`bits` at security parameter `κ`. -/
@[expose] noncomputable def pakeToApakeGlobalOfflineIdealBound (qS κ bits : ℕ) : ℝ≥0 :=
  ((2 * qS : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + (1 : ℝ≥0) / (2 : ℝ≥0) ^ bits

private abbrev LocalRQ : Type := RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ
private abbrev LocalRR : Type := RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR
private abbrev GlobalRQ : Type := RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ
private abbrev GlobalRR : Type := RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR
private abbrev IdealRQ : Type := RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))
private abbrev IdealRR : Type := RoutedNetR (APAKEOutput (List Bool)) APAKEBackR

/-! ### 1. Exact call, external-query, and offline-test budgets -/

private theorem extQueryBounded_of_total {ι α : Type} {spec : ι → Type}
    {p : ProbOracleComp spec α} {n : ℕ} (h : OracleComp.IsQueryBounded p n) :
    ProbOracleComp.IsQueryBounded p n :=
  h.of_le fun q => by cases q <;> simp

private theorem isQueryBounded_query_bind {ι α : Type} {spec : ι → Type}
    {q : ι} {k : spec q → ProbOracleComp spec α} {n : ℕ}
    (hk : ∀ r, OracleComp.IsQueryBounded (k r) n) :
    OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (n + 1) := by
  rw [Nat.add_comm]
  exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)).bind hk

private theorem peel_query_bind {ι α : Type} {spec : ι → Type} {cost : ℕ ⊕ ι → ℕ}
    {q : ι} {k : spec q → ProbOracleComp spec α} {n : ℕ}
    (h : OracleComp.IsCostBounded cost (ProbOracleComp.query q >>= k) n) (r : spec q) :
    cost (.inr q) ≤ n ∧ OracleComp.IsCostBounded cost (k r) (n - cost (.inr q)) :=
  ⟨(OracleComp.IsCostBounded.liftBind_iff.mp h).1, (OracleComp.IsCostBounded.liftBind_iff.mp h).2 r⟩

private theorem peel_sample_uniformBits_bind {ι α : Type} {spec : ι → Type} {cost : ℕ ⊕ ι → ℕ}
    {m n : ℕ} {k : List Bool → ProbOracleComp spec α}
    (h : OracleComp.IsCostBounded cost
      (ProbOracleComp.sample (BitString.uniformBits m) >>= k) n) :
    cost (.inl (2 ^ m - 1)) ≤ n ∧
      OracleComp.IsCostBounded cost (k (BitString.lowBits m 0)) (n - cost (.inl (2 ^ m - 1))) := by
  simp only [BitString.uniformBits, ProbOracleComp.sample, ProbComp.unifFin, map_eq_bind_pure_comp,
    Function.comp_def] at h
  exact ⟨(OracleComp.IsCostBounded.liftBind_iff.mp h).1,
    (OracleComp.IsCostBounded.liftBind_iff.mp h).2 0⟩

private theorem isCostBounded_bind_le {ι α β : Type} {spec : OracleSpec ι} {cost : ι → ℕ}
    {m : OracleComp spec α} {f : α → OracleComp spec β} {a b : ℕ}
    (hm : OracleComp.IsCostBounded cost m a) (hab : a ≤ b)
    (hf : ∀ x, OracleComp.IsCostBounded cost (f x) (b - a)) :
    OracleComp.IsCostBounded cost (m >>= f) b :=
  (hm.bind hf).mono (by omega)

private theorem pakeToApakeSim_isBounded (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (pakeToApakeSim saltLen outLen keyLen kcLen κ C).IsBounded 7 := by
  simpa only [Polynomial.eval_C] using pakeToApakeSim_polyBounded saltLen outLen keyLen kcLen κ C

/-- When both parties are corrupted, `pakeToApakeCore` makes `0` calls in `init` and every
activation (covering the local, `gRO`, and `goroSetup` hybrids simultaneously). -/
theorem pakeToApakeCore_isBounded_zero_of_corruptBoth {ι : Type} {Spec : ι → Type}
    (allowEnvCompromise : Bool) (saltLen keyLen : ℕ → ℕ)
    (pakeCall : Fin 2 → PAKEInput → ProbOracleComp Spec (Option (PAKEOutput PAKEKeyBundle)))
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery → ProbOracleComp Spec (List Bool))
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) :
    (pakeToApakeCore allowEnvCompromise saltLen keyLen pakeCall roCall κ C).IsBounded 0 := by
  refine ⟨.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, _⟩ | nq
  · have hi : i ∈ C := by fin_cases i <;> assumption
    simp only [pakeToApakeCore, StateT.run, hi, ↓reduceIte]
    exact .pure _ 0
  · cases nq <;> simp only [pakeToApakeCore, StateT.run, h0, h1, ↓reduceIte] <;> repeat' split
    all_goals exact .pure _ 0

/-- Tightness of `pakeToApakeLocalHybrid`'s external-query budget `2` whenever client `1` is honest:
`deliverSalt` on an unsalted client session queries both `froBits` and `fpakeBundle`. -/
theorem not_isExtQueryBounded_one_pakeToApakeLocalHybrid (allowEnvCompromise : Bool)
    (saltLen keyLen : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) :
    ¬ (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen κ C).IsExtQueryBounded 1 := by
  intro h
  have hs := h (.inr (.deliverSalt ⟨[]⟩ []))
    { secParam := κ, serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := false,
      clientSessions := [(⟨[]⟩, { uid := ⟨[]⟩, pw := [] })] }
  simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h1, ↓reduceIte,
    PAKEtoAPAKEState.getClient, List.lookup_cons, beq_self_eq_true, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_def] at hs
  exact absurd (peel_query_bind (peel_query_bind hs none).2 none).1 (by simp)

/-- Tightness of `pakeToApakeLocalHybrid`'s total-call budget `2` whenever either party is honest
(`storePwdFile` draws a salt and queries `froBits` when `0 ∉ C`; `deliverSalt` makes `2` external
queries when `1 ∉ C`). -/
theorem not_isBounded_one_pakeToApakeLocalHybrid (allowEnvCompromise : Bool)
    (saltLen keyLen : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∉ C) :
    ¬ (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen κ C).IsBounded 1 := by
  intro h
  rcases hC with h0 | h1
  · have hs := h.2 (.inl (0, .storePwdFile ⟨[]⟩ []))
      { secParam := κ, serverCorrupt := false, clientCorrupt := decide ((1 : Fin 2) ∈ C) }
    simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h0, ↓reduceIte,
      PAKEtoAPAKEState.getFile, List.lookup_nil, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def] at hs
    exact absurd (peel_query_bind (peel_sample_uniformBits_bind hs).2 none).1 (by simp)
  · exact not_isExtQueryBounded_one_pakeToApakeLocalHybrid _ _ _ κ h1 h.isExtQueryBounded

section SimCost

@[local grind =] private def simExtCost (c cOff : ℕ) : IdealRQ → ℕ
  | .inr (.offlineTestPwd _ _) => cOff
  | _ => c

private def simCost (c cOff : ℕ) : ℕ ⊕ IdealRQ → ℕ := Sum.elim (fun _ => 0) (simExtCost c cOff)

@[local grind .] private theorem simCost_pure {c cOff : ℕ} {α : Type} (a : α) (n : ℕ) :
    OracleComp.IsCostBounded (simCost c cOff) (pure a : ProbOracleComp APAKEIdealNetSpec α) n :=
  .pure a n

private theorem simCost_sample (c cOff : ℕ) {α : Type} (p : ProbComp α) :
    OracleComp.IsCostBounded (simCost c cOff)
      (ProbOracleComp.sample (spec := APAKEIdealNetSpec) p) 0 :=
  ProbOracleComp.isCostBounded_sample (simExtCost c cOff) p

private theorem simCost_backdoor (c cOff : ℕ) (bq : APAKEBackQ (List Bool)) :
    OracleComp.IsCostBounded (simCost c cOff)
      (queryIdealBackdoor (fun q => ProbOracleComp.query q) bq) (simExtCost c cOff (.inr bq)) :=
  isCostBounded_bind_le (ProbOracleComp.isCostBounded_query (simExtCost c cOff) (.inr bq))
    le_rfl fun _ => .pure _ _

local grind_pattern isCostBounded_bind_le =>
  OracleComp.IsCostBounded cost (m >>= f) b, OracleComp.IsCostBounded cost m a
local grind_pattern simCost_sample =>
  simCost c cOff, ProbOracleComp.sample (spec := APAKEIdealNetSpec) p
local grind_pattern simCost_backdoor =>
  simCost c cOff, queryIdealBackdoor (fun q => ProbOracleComp.query q) bq

private theorem simEnsureFile_cost (c cOff : ℕ) (saltLen outLen : ℕ → ℕ)
    (uid : APAKEUserId) (s : PAKEtoAPAKESimState) :
    OracleComp.IsCostBounded (simCost c cOff)
      (simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) uid s) c := by
  unfold simEnsureFile
  grind (gen := 14)

local grind_pattern simEnsureFile_cost =>
  simCost c cOff, simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) uid s

private theorem simEnsureServer_cost (c cOff : ℕ) (saltLen outLen : ℕ → ℕ)
    (sid : PAKESessionId) (s : PAKEtoAPAKESimState) :
    OracleComp.IsCostBounded (simCost c cOff)
      (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s) (2 * c) := by
  unfold simEnsureServer
  grind (gen := 14)

local grind_pattern simEnsureServer_cost =>
  simCost c cOff, simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s

private theorem simHandleOuterNet_cost (c cOff : ℕ) (saltLen outLen : ℕ → ℕ)
    (nq : PAKEtoAPAKENetQ) (s : PAKEtoAPAKESimState) :
    OracleComp.IsCostBounded (simCost c cOff)
      (simHandleOuterNet saltLen outLen (fun q => ProbOracleComp.query q) nq s) (3 * c) := by
  cases nq <;> dsimp only [simHandleOuterNet] <;> grind (gen := 16)

private theorem simHandlePakeBackdoor_cost (c cOff : ℕ) (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (bq : PAKEBackQ PAKEKeyBundle) (s : PAKEtoAPAKESimState) :
    OracleComp.IsCostBounded (simCost c cOff)
      (simHandlePakeBackdoor saltLen outLen keyLen kcLen (fun q => ProbOracleComp.query q)
        (fun uid salt rw st => pure (findHashPreimage uid salt rw st.roCache)) bq s) (3 * c) := by
  cases bq <;> simp only [simHandlePakeBackdoor, simSyncServerOrder, bind_assoc, pure_bind] <;>
    grind (gen := 18)

private theorem simEvalLocalRO_cost (c cOff : ℕ) (saltLen outLen : ℕ → ℕ)
    (hq : PAKEtoAPAKEHashQuery) (s : PAKEtoAPAKESimState) :
    OracleComp.IsCostBounded (simCost c cOff) (simEvalLocalRO saltLen outLen hq s)
      (if s.serverCorrupt then c + cOff else 0) := by
  unfold simEvalLocalRO
  grind (gen := 16)

private theorem pakeToApakeSim_handle_cost (c cOff : ℕ) (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (q : LocalRQ) (s : PAKEtoAPAKESimState) :
    OracleComp.IsCostBounded (simCost c cOff)
      (((pakeToApakeSim saltLen outLen keyLen kcLen κ C).handle q).run s)
      (max (3 * c) (if s.serverCorrupt then c + cOff else 0)) := by
  rcases q with _ | (nq | ⟨j, sq⟩)
  · exact .pure _ _
  · exact isCostBounded_bind_le (simHandleOuterNet_cost c cOff saltLen outLen nq s)
      (le_max_left _ _) fun _ => .pure _ _
  · fin_cases j <;> rcases sq with ⟨_, x⟩ | bq <;> dsimp only [pakeToApakeSim, StateT.run]
    · exact .pure _ _
    · exact isCostBounded_bind_le
        (simHandlePakeBackdoor_cost c cOff saltLen outLen keyLen kcLen bq s)
        (le_max_left _ _) fun _ => .pure _ _
    · split
      · exact isCostBounded_bind_le (simEvalLocalRO_cost c cOff saltLen outLen x s)
          (le_max_right _ _) fun _ => .pure _ _
      · exact .pure _ _
    · exact isCostBounded_bind_le (simEvalLocalRO_cost c cOff saltLen outLen bq s)
        (le_max_right _ _) fun _ => .pure _ _

end SimCost

section SimBudgets

variable (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))

/-- `pakeToApakeSim` issues at most `3` external ideal-`fapake` queries per activation (sharpening
its `7`-call total budget by excluding private coin draws). -/
theorem pakeToApakeSim_isExtQueryBounded_three :
    (pakeToApakeSim saltLen outLen keyLen kcLen κ C).IsExtQueryBounded 3 := fun q s =>
  ((pakeToApakeSim_handle_cost 1 1 saltLen outLen keyLen kcLen κ C q s).of_le fun r => by
    rcases r with _ | (_ | bq) <;> try (cases bq <;> rfl)
    all_goals rfl).mono (by split <;> omega)

/-- Every activation of `pakeToApakeSim` issues at most `1` ideal `offlineTestPwd` query when
`s.serverCorrupt = true`, and `0` when `s.serverCorrupt = false`. -/
theorem pakeToApakeSim_offlineTestCost_le (q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (s : PAKEtoAPAKESimState) :
    OracleComp.IsCostBounded pakeToApakeOfflineTestCost
      (((pakeToApakeSim saltLen outLen keyLen kcLen κ C).handle q).run s)
      (if s.serverCorrupt then 1 else 0) :=
  ((pakeToApakeSim_handle_cost 0 1 saltLen outLen keyLen kcLen κ C q s).of_le fun r => by
    rcases r with _ | (_ | bq) <;> try (cases bq <;> rfl)
    all_goals rfl).mono (by split <;> omega)

/-- Tightness of `pakeToApakeSim_isExtQueryBounded_three`: `deliverServerConfirm` on a fresh client
session with a bundle and uncached honest server session issues `3` ideal queries. -/
theorem not_isExtQueryBounded_two_pakeToApakeSim :
    ¬ (pakeToApakeSim saltLen outLen keyLen kcLen κ C).IsExtQueryBounded 2 := by
  intro h
  let cr : SimClientRec :=
    { uid := ⟨[]⟩, salt := [], pakeStatus := .fresh,
      pakeBundle := some { key := [], kcS := [], kcC := [] } }
  have hs := h (.inr (.outer (.deliverServerConfirm ⟨[]⟩ [])))
    { secParam := κ, serverCorrupt := false, clientCorrupt := false,
      clientSessions := [(⟨[]⟩, cr)] }
  simp only [pakeToApakeSim, simHandleOuterNet, simEnsureServer, queryIdealBackdoor, StateT.run,
    PAKEtoAPAKESimState.getClient, PAKEtoAPAKESimState.getServer, PAKEtoAPAKESimState.setClient,
    cr, List.lookup_cons, List.lookup_nil, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    bind_assoc, pure_bind] at hs
  have h1 := (peel_query_bind hs (.inr (.sessionList [({ party := 0, sid := ⟨[]⟩ },
    { uid := ⟨[]⟩, status := .fresh, completed := false })]))).2
  simp only [simEnsureFile, queryIdealBackdoor, PAKEtoAPAKESimState.getFile,
    PAKEtoAPAKESimState.flushServerKeys, PAKEtoAPAKESimState.addPakeKey, List.foldl_cons,
    List.foldl_nil, List.lookup_cons, List.lookup_nil, List.not_mem_nil, beq_self_eq_true,
    ↓reduceIte, bind_assoc, pure_bind] at h1
  have h2 := (peel_query_bind h1 (.inr (.fileStatus none))).2
  simp only [pure_bind] at h2
  exact absurd (peel_query_bind h2 (.inr (.keyDelivered none))).1 (by simp)

/-- Tightness of `pakeToApakeSim_polyBounded`'s total-call budget `7`: `fpake.newKey` on an uncached
honest server session makes `2` ideal queries and `5` uniform draws. -/
theorem not_isBounded_six_pakeToApakeSim :
    ¬ (pakeToApakeSim saltLen outLen keyLen kcLen κ C).IsBounded 6 := by
  intro h
  have hs := h.2 (.inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0 none))))
    { secParam := κ, serverCorrupt := false, clientCorrupt := false }
  simp only [pakeToApakeSim, simHandlePakeBackdoor, simEnsureServer, queryIdealBackdoor, StateT.run,
    PAKEtoAPAKESimState.getServer, List.lookup_nil, Bool.false_eq_true, ↓reduceIte,
    bind_assoc, pure_bind] at hs
  have h1 := (peel_query_bind hs (.inr (.sessionList [({ party := 0, sid := ⟨[]⟩ },
    { uid := ⟨[]⟩, status := .fresh, completed := false })]))).2
  simp only [simEnsureFile, queryIdealBackdoor, PAKEtoAPAKESimState.getFile,
    PAKEtoAPAKESimState.flushServerKeys, PAKEtoAPAKESimState.addPakeKey, List.foldl_cons,
    List.foldl_nil, List.lookup_cons, List.lookup_nil, List.not_mem_nil, beq_self_eq_true,
    ↓reduceIte, bind_assoc, pure_bind] at h1
  have h2 := (peel_query_bind h1 (.inr (.fileStatus (some false)))).2
  simp only [bind_assoc, pure_bind] at h2
  have h4 := (peel_sample_uniformBits_bind (peel_sample_uniformBits_bind h2).2).2
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, sampleKeyBundle,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind] at h4
  have h7 := (peel_sample_uniformBits_bind (peel_sample_uniformBits_bind
    (peel_sample_uniformBits_bind h4).2).2).1
  exact absurd h7 (by simp)

/-- Tightness of `pakeToApakeSim_offlineTestCost_le` when `s.serverCorrupt = true`. -/
theorem not_offlineTestCost_zero_pakeToApakeSim :
    ∃ (q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ) (s : PAKEtoAPAKESimState),
      s.serverCorrupt = true ∧
      ¬ OracleComp.IsCostBounded pakeToApakeOfflineTestCost
          (((pakeToApakeSim saltLen outLen keyLen kcLen κ C).handle q).run s) 0 := by
  refine ⟨.inr (.sub 1 (.inr { uid := ⟨[]⟩, salt := [], pw := [] })),
    { secParam := κ, serverCorrupt := true, clientCorrupt := false,
      files := [(⟨[]⟩, { salt := [], rw := [] })] }, rfl, fun h => ?_⟩
  simp only [pakeToApakeSim, simEvalLocalRO, simEnsureFile, queryIdealBackdoor, StateT.run,
    PAKEtoAPAKESimState.getFile, List.lookup_cons, List.lookup_nil, beq_self_eq_true, ↓reduceIte,
    bind_assoc, pure_bind] at h
  exact absurd (peel_query_bind h (.inr (.testResult false))).1
    (by simp [pakeToApakeOfflineTestCost])

end SimBudgets

/-! ### 2. Concrete realization and `ConcreteEmulates` bounds -/

/-- `pakeToApakeLocalDummyError` is monotone in `qZ` and antitone in `saltLen κ`, `outLen κ`, and
`kcLen κ`. -/
theorem pakeToApakeLocalDummyError_mono {s₁ s₂ o₁ o₂ k₁ k₂ : ℕ → ℕ} {q₁ q₂ κ : ℕ}
    (hq : q₁ ≤ q₂) (hs : s₂ κ ≤ s₁ κ) (ho : o₂ κ ≤ o₁ κ) (hk : k₂ κ ≤ k₁ κ) :
    pakeToApakeLocalDummyError s₁ o₁ k₁ q₁ κ ≤ pakeToApakeLocalDummyError s₂ o₂ k₂ q₂ κ := by
  have hch := Nat.choose_le_choose 2 hq
  have hdiv : ∀ {a b m n : ℕ}, a ≤ b → n ≤ m →
      (a : ℝ≥0) / (2 : ℝ≥0) ^ m ≤ (b : ℝ≥0) / (2 : ℝ≥0) ^ n := fun hab hnm =>
    div_le_div₀ (by positivity) (by exact_mod_cast hab) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hnm)
  exact add_le_add (add_le_add (hdiv (by omega) hs) (hdiv (by omega) ho)) (hdiv (by omega) hk)

section Realize

variable (saltLen outLen keyLen kcLen : ℕ → ℕ)

/-- Concrete dummy-adversary `Game.IndistinguishableWithin` bound for `pakeToApakeStaticProtocol`
against `fapakeStaticUniform` under `ucWithinCalls`. -/
theorem pakeToApakeStatic_dummy_indistinguishableWithin :
    Game.IndistinguishableWithin
      (ucDummyGame (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen))
      (ucGame (fapakeStaticUniform keyLen).toProtocol (pakeToApakeSim saltLen outLen keyLen kcLen))
      ucWithinCalls (fun κ qZ => pakeToApakeLocalDummyError saltLen outLen kcLen qZ κ) :=
  fun κ _ test hZ => advantage_pakeToApakeStatic_dummy_le saltLen outLen keyLen kcLen
    test.corrupted test.env κ test.aux (extQueryBounded_of_total hZ)

/-- Tight external-query realization for `pakeToApakeStaticProtocol`: private coin draws of `A` and
`Z` are uncharged, `compSim` makes at most `qA κ * 3` external queries per activation, and the
absorbed environment query count is `max (qA κ) 1 * qZ`. -/
theorem pakeToApakeStatic_indistinguishableWithin_ext {AdvQ AdvR : Type}
    (A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsExtQueryBounded (qA κ)) :
    (∀ κ C, (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A κ C).IsExtQueryBounded
        (qA κ * 3)) ∧
      Game.IndistinguishableWithin
        (ucGame (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen) A)
        (ucGame (fapakeStaticUniform keyLen).toProtocol
          (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A))
        (fun κ qZ test => (test.env κ test.aux).IsQueryBounded qZ)
        (fun κ qZ => pakeToApakeLocalDummyError saltLen outLen kcLen (max (qA κ) 1 * qZ) κ) :=
  ⟨fun κ C => (hA κ C).comp (pakeToApakeSim_isExtQueryBounded_three _ _ _ _ κ C),
   compSim_indistinguishableWithin_of_transfer
    (WithinSub := fun κ q test => (test.env κ test.aux).IsQueryBounded q)
    (mapRes := fun κ qZ => max (qA κ) 1 * qZ) A
    (fun κ _ test hZ => Machine.isExtQueryBounded_link
      (Machine.isExtQueryBounded_liftRight _ (hA κ test.corrupted)) hZ)
    (fun κ _ test hZ => advantage_pakeToApakeStatic_dummy_le saltLen outLen keyLen kcLen
      test.corrupted test.env κ test.aux hZ)⟩

/-- Concrete total-call general-adversary realization for `pakeToApakeStaticProtocol` along an
arbitrary (non-polynomial) call schedule `qA : ℕ → ℕ`. -/
theorem pakeToApakeStatic_indistinguishableWithin {AdvQ AdvR : Type}
    (A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A κ C).IsBounded
        (ucCompSimBound 7 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen) A)
        (ucGame (fapakeStaticUniform keyLen).toProtocol
          (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A))
        ucWithinCalls
        (fun κ qZ =>
          pakeToApakeLocalDummyError saltLen outLen kcLen (ucAbsorbBound qZ (qA κ)) κ) :=
  compSim_indistinguishableWithin (pakeToApakeSim_isBounded saltLen outLen keyLen kcLen)
    (pakeToApakeStatic_dummy_indistinguishableWithin saltLen outLen keyLen kcLen) A hA

/-- `ConcreteEmulates` certificate for `pakeToApakeStaticProtocol` over `ucCallProfile`. -/
theorem pakeToApakeStatic_concreteEmulates (AdvQ AdvR : Type) (qA : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (ucCallProfile 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR qA)
      (ucCallProfile 2 APAKEInput (APAKEOutput (List Bool))
        (APAKEBackQ (List Bool)) APAKEBackR AdvQ AdvR (fun κ => ucCompSimBound 7 (qA κ)))
      (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
      (fapakeStaticUniform keyLen).toProtocol (fun _ qZ => qZ)
      (fun κ qZ => pakeToApakeLocalDummyError saltLen outLen kcLen (ucAbsorbBound qZ (qA κ)) κ) :=
  concreteEmulates_of_dummy_indistinguishableWithin
    (pakeToApakeSim_isBounded saltLen outLen keyLen kcLen)
    (pakeToApakeStatic_dummy_indistinguishableWithin saltLen outLen keyLen kcLen)

/-- Exact zero-error realization on `C = {0, 1}` for both `allowEnvCompromise = true`
(`pakeToApakeLocalProtocol` vs. `fapakeUniform`) and `false` (`pakeToApakeStaticProtocol` vs.
`fapakeStaticUniform`), against any adversary `A` without call budgets. -/
theorem pakeToApake_corruptBoth_indistinguishableWithin {AdvQ AdvR : Type}
    (allowEnvCompromise : Bool)
    (A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR) :
    Game.IndistinguishableWithin
      (ucGame (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen)) A)
      (ucGame (selectFapake allowEnvCompromise keyLen).toProtocol
        (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A))
      (fun _ (_ : Unit) test => test.corrupted = {0, 1}) (fun _ _ => 0) :=
  compSim_indistinguishableWithin_of_transfer
    (WithinSub := fun _ (_ : Unit) test => test.corrupted = {0, 1})
    (mapRes := fun _ r => r) A (fun _ _ _ h => h) fun κ _ test ht => by
      dsimp only [ucDummyGame, ucGame]
      rw [ht]
      cases allowEnvCompromise
      · exact (congrArg (Game.advantage · _)
          (eval_exec_pakeToApakeStatic_corruptBoth saltLen outLen keyLen kcLen test.env κ
            test.aux)).trans_le (Game.advantage_self _).le
      · exact (congrArg (Game.advantage · _)
          (eval_exec_pakeToApakeLocal_corruptBoth saltLen outLen keyLen kcLen test.env κ
            test.aux)).trans_le (Game.advantage_self _).le

/-- Exact zero-error `ConcreteEmulates` for `pakeToApakeLocalProtocol` against `fapakeUniform` at
`C = {0, 1}`. -/
theorem pakeToApakeLocal_corruptBoth_concreteEmulates (AdvQ AdvR : Type) (qA : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (ucFixedCorruptCallProfile 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR {0, 1} qA)
      (ucFixedCorruptCallProfile 2 APAKEInput (APAKEOutput (List Bool))
        (APAKEBackQ (List Bool)) APAKEBackR AdvQ AdvR {0, 1} (fun κ => ucCompSimBound 7 (qA κ)))
      (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (fapakeUniform keyLen).toProtocol (fun _ qZ => qZ) (fun _ _ => 0) :=
  concreteEmulates_fixedC_of_dummy_bound {0, 1}
    (pakeToApakeSim_isBounded saltLen outLen keyLen kcLen) fun κ _ Z z _ =>
      (advantage_pakeToApakeLocal_fapake_corruptBoth saltLen outLen keyLen kcLen Z κ z).le

private theorem advantage_pakeToApakeLocal_of_serverCorrupt {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) LocalRQ LocalRR)
    (κ : ℕ) (z : List Bool) {qZ : ℕ} (hq : (Z κ z).IsQueryBounded qZ) :
    advantage (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (fapakeUniform keyLen).toProtocol (dummyAdversary 2 _ _)
      (pakeToApakeSim saltLen outLen keyLen kcLen) C Z κ z ≤
      pakeToApakeLocalDummyError saltLen outLen kcLen qZ κ := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · have hC : C = {0, 1} := Finset.ext fun i => by fin_cases i <;> simp [h0, h1]
    rw [hC, show advantage _ _ _ _ {0, 1} Z κ z = 0 from
      advantage_pakeToApakeLocal_fapake_corruptBoth saltLen outLen keyLen kcLen Z κ z]
    exact zero_le
  · have hC : C = {0} := Finset.ext fun i => by fin_cases i <;> simp [h0, h1]
    rw [hC]
    exact advantage_pakeToApakeLocal_fapake_corruptServer saltLen outLen keyLen kcLen Z κ z hq

/-- Concrete general-adversary realization of unmodified `fapakeUniform` by
`pakeToApakeLocalProtocol` for every server-corrupted set `0 ∈ C` (both `{0}` and `{0, 1}`), along
an arbitrary (non-polynomial) external-query schedule `qA : ℕ → ℕ`. -/
theorem pakeToApakeLocal_serverCorrupt_indistinguishableWithin {AdvQ AdvR : Type}
    (A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (0 : Fin 2) ∈ C → (A κ C).IsExtQueryBounded (qA κ)) :
    Game.IndistinguishableWithin
      (ucGame (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen) A)
      (ucGame (fapakeUniform keyLen).toProtocol
        (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A))
      (fun κ qZ test => (0 : Fin 2) ∈ test.corrupted ∧ (test.env κ test.aux).IsQueryBounded qZ)
      (fun κ qZ => pakeToApakeLocalDummyError saltLen outLen kcLen (max (qA κ) 1 * qZ) κ) :=
  compSim_indistinguishableWithin_of_transfer
    (WithinSub := fun κ q test => (0 : Fin 2) ∈ test.corrupted ∧
      (test.env κ test.aux).IsQueryBounded q)
    (mapRes := fun κ qZ => max (qA κ) 1 * qZ) A
    (fun κ _ test ⟨h0, hq⟩ => ⟨h0, Machine.isExtQueryBounded_link
      (Machine.isExtQueryBounded_liftRight _ (hA κ test.corrupted h0)) hq⟩)
    (fun κ _ test ⟨h0, hq⟩ => advantage_pakeToApakeLocal_of_serverCorrupt
      saltLen outLen keyLen kcLen h0 test.env κ test.aux hq)

/-- `ConcreteEmulates` for `pakeToApakeLocalProtocol` against unmodified `fapakeUniform` at any
fixed server-corrupted set `C` (`0 ∈ C`). -/
theorem pakeToApakeLocal_serverCorrupt_concreteEmulates (AdvQ AdvR : Type) (qA : ℕ → ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) :
    Computational.ConcreteEmulates
      (ucFixedCorruptCallProfile 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR C qA)
      (ucFixedCorruptCallProfile 2 APAKEInput (APAKEOutput (List Bool))
        (APAKEBackQ (List Bool)) APAKEBackR AdvQ AdvR C (fun κ => ucCompSimBound 7 (qA κ)))
      (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (fapakeUniform keyLen).toProtocol (fun _ qZ => qZ)
      (fun κ qZ => pakeToApakeLocalDummyError saltLen outLen kcLen (ucAbsorbBound qZ (qA κ)) κ) :=
  concreteEmulates_fixedC_of_dummy_bound C
    (pakeToApakeSim_isBounded saltLen outLen keyLen kcLen) fun κ _ Z z hq =>
      advantage_pakeToApakeLocal_of_serverCorrupt saltLen outLen keyLen kcLen h0 Z κ z
        (extQueryBounded_of_total hq)

/-- Concrete dummy-adversary realization of unmodified `fapakeUniform` across all `C` for
`NoCompromiseLocalEnv` environments bounded by `qZ` external queries. -/
theorem pakeToApakeLocal_noCompromise_dummy_indistinguishableWithin :
    Game.IndistinguishableWithin
      (ucDummyGame (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen))
      (ucGame (fapakeUniform keyLen).toProtocol (pakeToApakeSim saltLen outLen keyLen kcLen))
      (fun κ qZ test => NoCompromiseLocalEnv test.env ∧ (test.env κ test.aux).IsQueryBounded qZ)
      (fun κ qZ => pakeToApakeLocalDummyError saltLen outLen kcLen qZ κ) :=
  fun κ _ test ⟨hnc, hq⟩ => advantage_pakeToApakeLocal_fapake_noCompromise
    saltLen outLen keyLen kcLen test.corrupted hnc κ test.aux hq

end Realize

/-! ### 3. Concrete stolen-verifier bounds and corrupt- vs. honest-server separations -/

private theorem stolenVerifier_withinCalls (keyLen : ℕ → ℕ) (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) : ucWithinCalls κ 9 ⟨C, stolenVerifierImpersonateEnv keyLen, z⟩ := by
  simpa only [ucWithinCalls, Polynomial.eval_ofNat] using
    stolenVerifierImpersonateEnv_polyBounded keyLen κ z

section StolenVerifier

variable (saltLen outLen keyLen kcLen : ℕ → ℕ)

/-- Exact real-world characterization of `stolenVerifierImpersonateEnv` across both compromise modes
and all four corruption sets `C`: it outputs `true` iff `allowEnvCompromise = true`
(`pakeToApakeLocalProtocol`, vs. `pakeToApakeStaticProtocol`) and server `0` is honest (`0 ∉ C`). -/
theorem eval_exec_pakeToApake_stolenVerifier (allowEnvCompromise : Bool) (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen))
      (dummyAdversary 2 _ _) C (stolenVerifierImpersonateEnv keyLen) κ z).eval =
      PMF.pure (allowEnvCompromise && decide ((0 : Fin 2) ∉ C)) := by
  rw [eval_exec_pakeToApakeLocal_eq_runWith]
  unfold stolenVerifierImpersonateEnv
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_uniformBits,
    PMF.map_bind]
  drop_uniform with pw
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp [ProbOracleComp.runWith_query, realLocalStep, realLocalStepParty, realLocalStepOuterNet,
      h0, realLocalInit, PAKEtoAPAKEState.getFile]
  · have hstore : realLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ C
        (.inl (0, .storePwdFile ⟨[]⟩ pw)) (realLocalInit κ C) =
        (BitString.uniformList (saltLen κ)).bind fun salt =>
          (BitString.uniformList (outLen κ)).map fun rw =>
            (none, ⟨(realLocalInit κ C).proto.setFile ⟨[]⟩ { salt, rw, compromised := false },
              (realLocalInit κ C).pake, [({ uid := ⟨[]⟩, salt, pw }, rw)]⟩) := by
      simp only [realLocalStep, realLocalStepParty, h0, ↓reduceIte, realLocalInit,
        PAKEtoAPAKEState.getFile, List.lookup_nil, memoize, decide_false,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
      rfl
    rw [ProbOracleComp.runWith_query, hstore, PMF.bind_bind]
    drop_uniform with salt
    drop_uniform with rw
    cases allowEnvCompromise <;>
      simp [ProbOracleComp.runWith_query, realLocalStep, realLocalStepParty, realLocalStepOuterNet,
        realLocalStepSub, h0, realLocalInit, fpakeOnInput, fpakeOnBackdoor, extractBundle,
        PAKEtoAPAKEState.getFile, PAKEtoAPAKEState.getServer, PAKEtoAPAKEState.setFile,
        PAKEtoAPAKEState.setServer, PAKEState.isCorrupt, PAKEState.getRecord, PAKEState.setRecord,
        upsertAssoc, ProbComp.eval_pure, List.length_replicate]

/-- Against `pakeToApakeSim`, `stolenVerifierImpersonateEnv` attains exact advantage `1` on every
honest-server corruption set `0 ∉ C` (both `∅` and `{1}`) and every `κ` (including `κ = 0`). -/
theorem advantage_pakeToApakeLocal_stolenVerifier_sim_eq_one {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    advantage (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (fapakeUniform keyLen).toProtocol (dummyAdversary 2 _ _)
      (pakeToApakeSim saltLen outLen keyLen kcLen) C
      (stolenVerifierImpersonateEnv keyLen) κ z = 1 := by
  have hreal : (exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) C (stolenVerifierImpersonateEnv keyLen) κ z).eval = PMF.pure true := by
    simpa [pakeToApakeLocalProtocol, h0] using
      eval_exec_pakeToApake_stolenVerifier saltLen outLen keyLen kcLen true C κ z
  have hideal : (exec (selectFapake true keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C
      (stolenVerifierImpersonateEnv keyLen) κ z).eval = PMF.pure false := by
    rw [eval_exec_fapake_sim_eq_runWith]
    unfold stolenVerifierImpersonateEnv
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      BitString.eval_uniformBits, PMF.map_bind]
    drop_uniform with pw
    simp [ProbOracleComp.runWith_query, idealLocalStep, idealLocalInit, pakeToApakeSim,
      simHandleOuterNet, StateT.run, h0]
  rw [advantage, hreal]
  exact (congrArg (Game.advantage _) hideal).trans
    (by simp [Game.advantage_pure_false, Game.succProbability])

variable (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
  (APAKEBackQ (List Bool)) APAKEBackR
  (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
  (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))

/-- Pointwise (non-polynomial) ideal-world stolen-verifier upper bound on `C = {1}` for any
simulator bounded by `qS` at `(κ, {1})`. -/
theorem eval_exec_fapake_stolenVerifier_le_of_isBounded {κ qS : ℕ}
    (hS : (S κ {1}).IsBounded qS) (z : List Bool) :
    Game.succProbability (exec (fapakeUniform keyLen).toProtocol S {1}
        (stolenVerifierImpersonateEnv keyLen) κ z).eval ≤
      pakeToApakeStolenVerifierIdealBound qS κ := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  have h := eval_exec_fapake_stolenVerifier_le keyLen (fun _ _ => S κ {1})
    (pS := Polynomial.C qS) (fun _ _ => by simpa only [Polynomial.eval_C] using hS) κ z
  rw [Polynomial.eval_C] at h
  exact h.trans_eq (by
    simp [pakeToApakeStolenVerifierIdealBound,
      ENNReal.coe_div (by positivity : (2 : ℝ≥0) ^ κ ≠ 0)])

/-- Pointwise stolen-verifier distinguishing-advantage lower bound on `C = {1}`. -/
theorem advantage_pakeToApakeLocal_stolenVerifier_ge_of_isBounded {κ qS : ℕ}
    (hS : (S κ {1}).IsBounded qS) (z : List Bool) :
    1 - pakeToApakeStolenVerifierIdealBound qS κ ≤
      advantage (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
        (fapakeUniform keyLen).toProtocol (dummyAdversary 2 _ _) S {1}
        (stolenVerifierImpersonateEnv keyLen) κ z := by
  have h := advantage_pakeToApakeLocal_stolenVerifier_ge saltLen outLen keyLen kcLen
    (fun _ _ => S κ {1}) (pS := Polynomial.C qS)
    (fun _ _ => by simpa only [Polynomial.eval_C] using hS) κ z
  rw [Polynomial.eval_C] at h
  exact tsub_le_iff_right.mpr h

/-- Concrete `Game.IndistinguishableWithin` refutation for `pakeToApakeLocalProtocol` against
unmodified `fapakeUniform` at any `qZ ≥ 9` and any simulator bounded by `qS` at `(κ, {1})`. -/
theorem not_indistinguishableWithin_pakeToApakeLocal_fapake {κ qS qZ : ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : (S κ {1}).IsBounded qS) (hq : 9 ≤ qZ)
    (hε : ε κ qZ < 1 - pakeToApakeStolenVerifierIdealBound qS κ) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen))
        (ucGame (fapakeUniform keyLen).toProtocol S) ucWithinCalls ε :=
  Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le
    (adversary := ⟨{1}, stolenVerifierImpersonateEnv keyLen, []⟩)
    (eval_exec_pakeToApakeLocal_stolenVerifier _ _ _ _ κ [])
    ((Game.coe_succProbability_ennreal _).symm.trans_le
      (ENNReal.coe_le_coe.mpr (eval_exec_fapake_stolenVerifier_le_of_isBounded keyLen S hS [])))
    ((stolenVerifier_withinCalls keyLen {1} κ []).mono hq) hε

/-- Fixed-`C = {1}` `ConcreteEmulates` refutation for `pakeToApakeLocalProtocol` against unmodified
`fapakeUniform`, contrasting with `pakeToApakeLocal_serverCorrupt_concreteEmulates` (`0 ∈ C`). -/
theorem not_concreteEmulates_fixedC_pakeToApakeLocal_fapake (qA qS : ℕ → ℕ)
    {Φ : ℕ → ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} {κ qZ : ℕ} (hqA : 1 ≤ qA κ) (hqZ : 9 ≤ qZ)
    (hε : ε κ qZ < 1 - pakeToApakeStolenVerifierIdealBound (qS κ) κ) :
    ¬ Computational.ConcreteEmulates
        (ucFixedCorruptCallProfile 2 APAKEInput (APAKEOutput (List Bool))
          PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) {1} qA)
        (ucFixedCorruptCallProfile 2 APAKEInput (APAKEOutput (List Bool))
          (APAKEBackQ (List Bool)) APAKEBackR
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) {1} qS)
        (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
        (fapakeUniform keyLen).toProtocol Φ ε := by
  intro hem
  let A₀ : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR LocalRQ LocalRR :=
    fun k C' => if k = κ then dummyAdversary 2 _ _ k C'
      else { State := Unit, init := pure (), handle := fun _ => pure (.inl none) }
  obtain ⟨S', w⟩ := hem A₀ fun k C' => by
    dsimp only [A₀]
    split_ifs with hk
    · subst hk
      exact (dummyAdversary_polyBounded 2 _ _ k C').mono
        (by simpa only [Polynomial.eval_one] using hqA)
    · exact ⟨.pure _ _, fun _ _ => .pure _ _⟩
  have hb := w.bound κ qZ {1} (stolenVerifierImpersonateEnv keyLen) (fun _ => pure [])
    ⟨rfl, fun z => (stolenVerifier_withinCalls keyLen {1} κ z).mono hqZ⟩
  have hA₀ : exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen) A₀ {1}
      (stolenVerifierImpersonateEnv keyLen) κ [] =
      exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen) (dummyAdversary 2 _ _) {1}
        (stolenVerifierImpersonateEnv keyLen) κ [] := by
    unfold exec execMachine
    rw [show A₀ κ {1} = dummyAdversary 2 _ _ κ {1} from ite_eq_left rfl]
  simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind, hA₀] at hb
  exact not_le_of_gt (hε.trans_le (advantage_pakeToApakeLocal_stolenVerifier_ge_of_isBounded
    saltLen outLen keyLen kcLen S' (w.eligible κ {1}) [])) hb

/-- Full `ucCallProfile` `ConcreteEmulates` refutation for `pakeToApakeLocalProtocol` against
unmodified `fapakeUniform`. -/
theorem not_concreteEmulates_pakeToApakeLocal_fapake (qA qS : ℕ → ℕ)
    {Φ : ℕ → ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} {κ qZ : ℕ} (hqA : 1 ≤ qA κ) (hqZ : 9 ≤ qZ)
    (hε : ε κ qZ < 1 - pakeToApakeStolenVerifierIdealBound (qS κ) κ) :
    ¬ Computational.ConcreteEmulates
        (ucCallProfile 2 APAKEInput (APAKEOutput (List Bool))
          PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) qA)
        (ucCallProfile 2 APAKEInput (APAKEOutput (List Bool))
          (APAKEBackQ (List Bool)) APAKEBackR
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) qS)
        (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
        (fapakeUniform keyLen).toProtocol Φ ε := fun hem =>
  not_concreteEmulates_fixedC_pakeToApakeLocal_fapake saltLen outLen keyLen kcLen qA qS
    hqA hqZ hε (Φ := Φ) fun A hA =>
      let ⟨S', w⟩ := hem A hA
      ⟨S', w.eligible, fun k r C' Z d ⟨hC, hZ⟩ => ⟨hC, w.carry k r C' Z d hZ⟩,
        fun k r C' Z d ⟨_, hZ⟩ => w.bound k r C' Z d hZ⟩

/-- Concrete single-`κ` `RealizesWithin` refutation for `pakeToApakeLocalProtocol` against
unmodified `fapakeUniform` (without assuming `Negligible`). -/
theorem not_realizesWithin_pakeToApakeLocal_fapake (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) {κ : ℕ}
    (hε : ε 1 9 κ < 1 - pakeToApakeStolenVerifierIdealBound (g.eval (κ + 1)) κ) :
    ¬ RealizesWithin (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
        (fapakeUniform keyLen) g ε := by
  intro hreal
  obtain ⟨S', _, hS, hsim, hadv⟩ := hreal _ _ (dummyAdversary 2 _ _) 1
    (dummyAdversary_polyBounded 2 _ _)
  exact not_le_of_gt (hε.trans_le (advantage_pakeToApakeLocal_stolenVerifier_ge_of_isBounded
      saltLen outLen keyLen kcLen S'
      ((hS κ {1}).mono (by simpa only [Polynomial.eval_one] using hsim κ)) []))
    (hadv {1} (stolenVerifierImpersonateEnv keyLen) 9
      (stolenVerifierImpersonateEnv_polyBounded keyLen) κ [])

end StolenVerifier

/-! ### 4. Concrete `gRO` and authenticated `goroSetup` impossibility bounds -/

private theorem coe_globalOfflineIdealBound (qS κ bits : ℕ) :
    (((2 * qS : ℕ) : ℝ≥0∞) / 2 ^ κ) + (1 : ℝ≥0∞) / 2 ^ bits =
      (pakeToApakeGlobalOfflineIdealBound qS κ bits : ℝ≥0∞) := by
  simp [pakeToApakeGlobalOfflineIdealBound, ENNReal.coe_div (by positivity : (2 : ℝ≥0) ^ κ ≠ 0)]

private theorem globalOffline_withinCalls {ιG : Type} {GSpec : ιG → Type}
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (κ : ℕ) : gWithinCalls κ 5 ⟨{0}, globalOfflineCheckEnv envHashQ toBits, []⟩ := by
  simpa only [gWithinCalls, Polynomial.eval_ofNat] using
    globalOfflineCheckEnv_polyBounded envHashQ toBits κ []

section GROImpossibility

variable (saltLen outLen keyLen kcLen : ℕ → ℕ)
variable (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
  (APAKEBackQ (List Bool)) APAKEBackR
  (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
  (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
  (netSpec (List Bool) (List Bool)))

/-- Pointwise (non-polynomial) ideal-world `gRO` offline-check upper bound at `(κ, {0})`. -/
theorem eval_globalExec_fapake_gro_offlineCheck_le_of_isBounded {κ qS : ℕ}
    (hS : (S κ {0}).IsBounded qS) (z : List Bool) :
    Game.succProbability (GlobalExec (gRO outLen) (fapakeUniform keyLen).toGlobalProtocol S {0}
        groOfflineCheckEnv κ z).eval ≤
      pakeToApakeGlobalOfflineIdealBound qS κ (outLen κ) := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ← coe_globalOfflineIdealBound]
  have h := eval_globalExec_fapake_gro_offlineCheck_le outLen keyLen
    (fun _ _ => S κ {0}) (pS := Polynomial.C qS)
    (fun _ _ => by simpa only [Polynomial.eval_C] using hS) κ z
  rw [Polynomial.eval_C] at h
  exact h

/-- Pointwise `gRO` distinguishing-advantage lower bound for `groOfflineCheckEnv`. -/
theorem gAdvantage_pakeToApakeGRO_offlineCheck_ge_of_isBounded {κ qS : ℕ}
    (hS : (S κ {0}).IsBounded qS) (z : List Bool) :
    1 - pakeToApakeGlobalOfflineIdealBound qS κ (outLen κ) ≤
      gAdvantage (gRO outLen) (pakeToApakeGROProtocol saltLen keyLen kcLen)
        (fapakeUniform keyLen).toGlobalProtocol (gDummyAdversary 2 _ _ _) S {0}
        groOfflineCheckEnv κ z := by
  have h := gAdvantage_pakeToApakeGRO_offlineCheck_ge saltLen outLen keyLen kcLen
    (fun _ _ => S κ {0}) (pS := Polynomial.C qS)
    (fun _ _ => by simpa only [Polynomial.eval_C] using hS) κ z
  rw [Polynomial.eval_C, add_assoc] at h
  exact tsub_le_iff_right.mpr h

/-- Concrete `gWithinCalls` refutation for `pakeToApakeGROProtocol` under `gRO` at `qZ ≥ 5`. -/
theorem not_gIndistinguishableWithin_pakeToApakeGRO {κ qS qZ : ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : (S κ {0}).IsBounded qS) (hq : 5 ≤ qZ)
    (hε : ε κ qZ < 1 - pakeToApakeGlobalOfflineIdealBound qS κ (outLen κ)) :
    ¬ Game.IndistinguishableWithin
        (gDummyGame (gRO outLen) (pakeToApakeGROProtocol saltLen keyLen kcLen))
        (gGame (gRO outLen) (fapakeUniform keyLen).toGlobalProtocol S) gWithinCalls ε :=
  Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le
    (adversary := ⟨{0}, groOfflineCheckEnv, []⟩)
    (eval_globalExec_pakeToApakeGRO_offlineCheck saltLen outLen keyLen kcLen κ [])
    ((Game.coe_succProbability_ennreal _).symm.trans_le (ENNReal.coe_le_coe.mpr
      (eval_globalExec_fapake_gro_offlineCheck_le_of_isBounded outLen keyLen S hS [])))
    ((globalOffline_withinCalls (GSpec := netSpec (List Bool) (List Bool))
      PAKEtoAPAKEHashQuery.encode (fun _ => id) κ).mono hq) hε

/-- Concrete single-`κ` `GRealizesWithin` refutation for `pakeToApakeGROProtocol` under `gRO`. -/
theorem not_gRealizesWithin_pakeToApakeGRO (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) {κ : ℕ}
    (hε : ε 1 5 κ < 1 - pakeToApakeGlobalOfflineIdealBound (g.eval (κ + 1)) κ (outLen κ)) :
    ¬ GRealizesWithin (gRO outLen) (pakeToApakeGROProtocol saltLen keyLen kcLen)
        (fapakeUniform keyLen) g ε := by
  intro hreal
  obtain ⟨S', _, hS, hsim, hadv⟩ := hreal _ _ (gDummyAdversary 2 _ _ _) 1
    (gDummyAdversary_polyBounded 2 _ _ _)
  exact not_le_of_gt (hε.trans_le (gAdvantage_pakeToApakeGRO_offlineCheck_ge_of_isBounded
      saltLen outLen keyLen kcLen S'
      ((hS κ {0}).mono (by simpa only [Polynomial.eval_one] using hsim κ)) []))
    (hadv {0} groOfflineCheckEnv 5 (globalOfflineCheckEnv_polyBounded _ _) κ [])

end GROImpossibility

section GOROImpossibility

variable (outBits : ℕ) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
variable (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
  (APAKEBackQ (List Bool)) APAKEBackR
  (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
  (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) (GOROSpec outBits))

/-- Pointwise (non-polynomial) ideal-world `goroSetup` offline-check upper bound at `(κ, {0})`,
holding even for arbitrary unstamped simulators on `GOROSpec outBits`. -/
theorem eval_globalExec_fapake_goro_offlineCheck_le_of_isBounded {κ qS : ℕ}
    (hS : (S κ {0}).IsBounded qS) (z : List Bool) :
    Game.succProbability (GlobalExec (goroSetup outBits) (fapakeUniform keyLen).toGlobalProtocol
        S {0} (goroOfflineCheckEnv outBits) κ z).eval ≤
      pakeToApakeGlobalOfflineIdealBound qS κ outBits := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ← coe_globalOfflineIdealBound]
  have h := eval_globalExec_fapake_goro_offlineCheck_le outBits keyLen
    (fun _ _ => S κ {0}) (pS := Polynomial.C qS)
    (fun _ _ => by simpa only [Polynomial.eval_C] using hS) κ z
  rw [Polynomial.eval_C] at h
  exact h

/-- Pointwise `goroSetup` distinguishing-advantage lower bound for `goroOfflineCheckEnv`. -/
theorem gAdvantage_pakeToApakeGORO_offlineCheck_ge_of_isBounded {κ qS : ℕ}
    (hS : (S κ {0}).IsBounded qS) (z : List Bool) :
    1 - pakeToApakeGlobalOfflineIdealBound qS κ outBits ≤
      gAdvantage (goroSetup outBits)
        (bindTarget (inside Set.univ)
          (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen))
        (fapakeUniform keyLen).toGlobalProtocol (gDummyAdversary 2 _ _ _) S {0}
        (goroOfflineCheckEnv outBits) κ z := by
  have h := gAdvantage_pakeToApakeGORO_offlineCheck_ge outBits allowEnvCompromise
    saltLen keyLen kcLen (fun _ _ => S κ {0}) (pS := Polynomial.C qS)
    (fun _ _ => by simpa only [Polynomial.eval_C] using hS) κ z
  rw [Polynomial.eval_C, add_assoc] at h
  exact tsub_le_iff_right.mpr h

/-- Concrete authenticated-origin `authWithinCalls` refutation for `pakeToApakeGOROProtocol` under
`goroSetup` (holding even against unstamped simulators bounded by `qS` at `(κ, {0})`). -/
theorem not_authIndistinguishableWithin_pakeToApakeGORO {κ qS qZ : ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : (S κ {0}).IsBounded qS) (hq : 5 ≤ qZ)
    (hε : ε κ qZ < 1 - pakeToApakeGlobalOfflineIdealBound qS κ outBits) :
    ¬ Game.IndistinguishableWithin
        (authDummyGame Position.party (goroSetup outBits)
          (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen))
        (authGame Position.party (goroSetup outBits) (fapakeUniform keyLen).toGlobalProtocol S)
        (authWithinCalls Position.party) ε := by
  intro hind
  have happ := authApplication_indistinguishableWithin hind κ qZ
    ⟨{0}, goroOfflineCheckEnvAuth outBits, []⟩
    ((globalOffline_withinCalls (GSpec := ObsReply Unit (GOROVal outBits))
      (fun q => .hash () q) (fun _ => List.ofFn) κ).mono hq)
  refine not_le_of_gt (hε.trans_le (gAdvantage_pakeToApakeGORO_offlineCheck_ge_of_isBounded
    outBits allowEnvCompromise saltLen keyLen kcLen S hS [])) (le_of_eq_of_le ?_ happ)
  dsimp only [gAdvantage, gGame, appTest, goroOfflineCheckEnv]
  congr 3
  exact (bindTarget_toGlobalProtocol (B := GOROSpec outBits) (inside Set.univ)
    (fapakeUniform keyLen)).symm

/-- Concrete single-`κ` `GlobalPort.AuthEmulatesWithin` refutation for `pakeToApakeGOROProtocol`
under `goroSetup` (no `Negligible` assumption; `1 ≤ outBits` follows from `hε`). -/
theorem not_authEmulatesWithin_pakeToApakeGORO_of_lt (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) {κ : ℕ}
    (hε : ε 1 5 κ < 1 - pakeToApakeGlobalOfflineIdealBound (g.eval (κ + 1)) κ outBits) :
    ¬ AuthEmulatesWithin (goroSetup outBits) Position.party
        (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen)
        (fapakeUniform keyLen).toGlobalProtocol g ε := by
  intro hauth
  obtain ⟨S', _, hS, hsim, hadv⟩ := hauth.application
    (fun k C => gDummyAdversary 2 _ _
      (Inside (access Set.univ Position.party C) (ObsReply Unit (GOROVal outBits))) k C)
    (fun k C => gDummyAdversary_polyBounded 2 _ _ _ k C)
  have ha := hadv {0} (goroOfflineCheckEnvAuth outBits) 5
    (globalOfflineCheckEnv_polyBounded _ _) κ []
  refine not_le_of_gt (hε.trans_le (gAdvantage_pakeToApakeGORO_offlineCheck_ge_of_isBounded
    outBits allowEnvCompromise saltLen keyLen kcLen (routeAccess S')
    ((routeAccess_polyBounded hS κ {0}).mono
      (by simpa only [Polynomial.eval_one] using hsim κ)) [])) (le_of_eq_of_le ?_ ha)
  congr 1
  exact (bindTarget_toGlobalProtocol (B := GOROSpec outBits) (inside Set.univ)
    (fapakeUniform keyLen)).symm

end GOROImpossibility

/-! ### 5. Offline query-budget and digest-width sharpness -/

private abbrev offlineStep (acc : Option (List Bool)) (w : List Bool) :
    ProbOracleComp APAKEIdealNetSpec (Option (List Bool)) := do
  let r ← ProbOracleComp.query (spec := APAKEIdealNetSpec) (.inr (.offlineTestPwd ⟨[]⟩ w))
  return if r = .inr (.testResult true) then some w else acc

private theorem uniformList_mem_candWords (κ k : ℕ) :
    ((BitString.uniformList κ).bind fun pw => PMF.pure (decide (pw ∈
      (List.range (min k (2 ^ κ))).map (BitString.binaryWord κ)))) true =
      ((min k (2 ^ κ) : ℕ) : ℝ≥0∞) / 2 ^ κ := by
  let cs := (List.range (min k (2 ^ κ))).map (BitString.binaryWord κ)
  have hnd : cs.Nodup := List.nodup_range.map_on fun _ _ _ _ h => by
    simpa only [BitString.binaryValue_binaryWord] using congrArg BitString.binaryValue h
  rw [PMF.bind_apply, tsum_eq_sum (s := cs.toFinset) fun w hw => by
      simp [show w ∉ cs from by simpa using hw, cs],
    Finset.sum_congr rfl (g := fun _ => ((2 : ℝ≥0∞) ^ κ)⁻¹) fun w hw => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      simp [cs, List.mem_toFinset.mp hw, BitString.uniformList_apply, BitString.length_binaryWord
        ((List.mem_range.mp ha).trans_le (min_le_right _ _))],
    Finset.sum_const, List.toFinset_card_of_nodup hnd,
    show cs.length = min k (2 ^ κ) by simp [cs], nsmul_eq_mul, div_eq_mul_inv]

private theorem runWith_foldlM_offline {σ : Type}
    (step : (q : IdealRQ) → σ → PMF (APAKEIdealNetSpec q × σ)) (pw : List Bool) (s : σ)
    (hask : ∀ w, step (.inr (.offlineTestPwd ⟨[]⟩ w)) s =
      PMF.pure (.inr (.testResult (w == pw)), s))
    (ws : List (List Bool)) (acc : Option (List Bool)) :
    ProbOracleComp.runWith step (ws.foldlM offlineStep acc) s =
      PMF.pure (if pw ∈ ws then some pw else acc, s) := by
  induction ws generalizing acc with
  | nil => simp [ProbOracleComp.runWith_pure]
  | cons w _ ih =>
    simp only [List.foldlM_cons, offlineStep, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hask w, PMF.pure_bind, ih]
    by_cases hw : w = pw
    · simp [hw]
    · simp [hw, Ne.symm hw]

/-- Dictionary-scanning ideal-world simulator for `stolenVerifierImpersonateEnv`: tests
`min qS (2 ^ κ)` distinct `κ`-bit passwords via `offlineTestPwd` during `readPwdFile`, then uses
`1` call each on `testPwd` and `newKey` to force `List.replicate (keyLen κ) false` if found. -/
@[expose] def stolenVerifierGuessSim (keyLen : ℕ → ℕ) (κ qS : ℕ) :
    ExecAdversary 2 APAKEInput (APAKEOutput (List Bool)) (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :=
  let cs := (List.range (min qS (2 ^ κ))).map (BitString.binaryWord κ)
  fun _ _ =>
    { State := Option (List Bool), init := pure none
      handle := fun q found => match q with
        | .inr (.outer (.readPwdFile _)) =>
          (.inr (.inl (.pwdFile (some ([], [])))), ·) <$> cs.foldlM (fun acc w => do
            let r ← ProbOracleComp.query (spec := APAKEIdealNetSpec) (.inr (.offlineTestPwd ⟨[]⟩ w))
            return if r = .inr (.testResult true) then some w else acc) found
        | .inr (.sub 0 (.inr (.testPwd _ _ _))) => match found with
          | some p => do
            let _ ← ProbOracleComp.query (spec := APAKEIdealNetSpec) (.inr (.testPwd ⟨[]⟩ 0 p))
            return (.inr (.inr ⟨0, .inr (.testResult true)⟩), some p)
          | none => pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), none)
        | .inr (.sub 0 (.inr (.newKey _ _ _))) => match found with
          | some p => do
            let _ ← ProbOracleComp.query (spec := APAKEIdealNetSpec)
              (.inr (.newKey ⟨[]⟩ 0 (some (List.replicate (keyLen κ) false))))
            return (.inr (.inr ⟨0, .inr (.keyDelivered none)⟩), some p)
          | none => pure (.inr (.inr ⟨0, .inr (.keyDelivered none)⟩), none)
        | _ => pure (.inr (.inl (.ack true)), found) }

/-- For every `qS ≥ 1`, `stolenVerifierGuessSim` makes at most `qS` calls per activation. -/
theorem stolenVerifierGuessSim_isBounded (keyLen : ℕ → ℕ) (κ : ℕ) {qS : ℕ} (hqS : 1 ≤ qS)
    (κ' : ℕ) (C' : Finset (Fin 2)) :
    (stolenVerifierGuessSim keyLen κ qS κ' C').IsBounded qS := by
  have hscan : ∀ (ws : List (List Bool)) f,
      OracleComp.IsQueryBounded (ws.foldlM offlineStep f) ws.length := fun ws => by
    induction ws with
    | nil => exact fun _ => .pure _ 0
    | cons _ _ ih =>
      intro _
      simp only [List.foldlM_cons, offlineStep, bind_assoc, pure_bind, List.length_cons]
      exact isQueryBounded_query_bind fun _ => ih _
  refine ⟨.pure _ qS, fun q f => ?_⟩
  dsimp only [stolenVerifierGuessSim, StateT.run]
  split
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((hscan _ f).mono (by simp))
  · cases f with
    | none => exact .pure _ qS
    | some _ => exact (isQueryBounded_query_bind fun _ => .pure _ 0).mono hqS
  · cases f with
    | none => exact .pure _ qS
    | some _ => exact (isQueryBounded_query_bind fun _ => .pure _ 0).mono hqS
  · exact .pure _ qS

/-- **Offline query-budget sharpness (within constant factor `4`):** for every `qS : ℕ`,
`stolenVerifierGuessSim` passes `stolenVerifierImpersonateEnv` on `C = {1}` with exact probability
`min qS (2 ^ κ) / 2 ^ κ` (and `1` whenever `2 ^ κ ≤ qS`; paired with
`stolenVerifierGuessSim_isBounded` for `qS ≥ 1`, and matching `0` at `qS = 0`). -/
theorem eval_exec_fapake_stolenVerifierGuessSim (keyLen : ℕ → ℕ) (κ qS : ℕ) (z : List Bool) :
    Game.succProbability (exec (fapakeUniform keyLen).toProtocol
        (stolenVerifierGuessSim keyLen κ qS) {1} (stolenVerifierImpersonateEnv keyLen) κ z).eval =
      ((min qS (2 ^ κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal,
    ENNReal.coe_div (by positivity), ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat]
  let cs := (List.range (min qS (2 ^ κ))).map (BitString.binaryWord κ)
  let M := execMachine (fapakeUniform keyLen).toProtocol (stolenVerifierGuessSim keyLen κ qS) κ {1}
  let mkM (f : Option (List Bool)) (sF : APAKEState (List Bool)) : M.State := (f, sF)
  let rstep : (q : IdealRQ) → APAKEState (List Bool) →
      PMF (APAKEIdealNetSpec q × APAKEState (List Bool)) := fun q sF => Machine.closeEval
    (((corruptRouter ({1} : Finset (Fin 2)) ((fapakeUniform keyLen).toProtocol κ {1})).handle
      (.inr q)).run sF)
  have hparty (x : APAKEInput) f sF : (M.handle (.inl (0, x))).run (mkM f sF) =
      pure ((fapakeOnInput 0 x sF).1, mkM f (fapakeOnInput 0 x sF).2) :=
    execMachine_ideal_handle_inl_of_pure (fapakeUniform keyLen) _ κ {1} (by decide) x (mkM f sF) rfl
  have hrunS (q : LocalRQ) f sF : Machine.closeEval ((M.handle (.inr q)).run (mkM f sF)) =
      (ProbOracleComp.runWith rstep (((stolenVerifierGuessSim keyLen κ qS κ {1}).handle q).run f)
        sF).map fun x => (x.1.1, mkM x.1.2 x.2) := by
    uc_norm! [M, mkM, execMachine_handle_inr, closeEval_runFrom_liftNet, rstep]
  have hback (bq : APAKEBackQ (List Bool)) sF : rstep (.inr bq) sF =
      (((fapakeUniform keyLen).onBackdoor bq).run sF).eval.map fun p => (.inr p.1, p.2) := by
    uc_norm! [rstep, corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol]
    exact congrArg _ (Machine.closeEval_sample _)
  have heval : (exec (fapakeUniform keyLen).toProtocol (stolenVerifierGuessSim keyLen κ qS) {1}
      (stolenVerifierImpersonateEnv keyLen) κ z).eval =
      (BitString.uniformList κ).bind fun pw => PMF.pure (decide (pw ∈ cs)) := by
    let sI : APAKEState (List Bool) :=
      { secParam := κ, serverCorrupt := false, clientCorrupt := true }
    rw [exec, Machine.eval_run_of_init_pure M _ (s₀ := mkM none sI) ((congrArg ProbComp.eval
      (execMachine_ideal_init_of_pure_pair (fapakeUniform keyLen) _ κ {1} rfl rfl)).trans
      (ProbComp.eval_pure _))]
    dsimp only [stolenVerifierImpersonateEnv]
    uc_norm! [BitString.eval_uniformBits]
    refine congrArg _ (funext fun pw => ?_)
    let s0 : APAKEState (List Bool) := { sI with files := [(⟨[]⟩, ⟨pw, true⟩)] }
    have hs0 : (fapakeOnInput 0 (.compromiseFile ⟨[]⟩)
        (fapakeOnInput 0 (.storePwdFile ⟨[]⟩ pw) sI).2).2 = s0 := by
      simp [fapakeOnInput, sI, s0, APAKEState.isCorrupt, APAKEState.getFile, APAKEState.setFile,
        upsertAssoc]
    have hread : Machine.closeEval ((M.handle (.inr (.inr (.outer (.readPwdFile ⟨[]⟩))))).run
        (mkM none s0)) = PMF.pure (.inr (.inl (.pwdFile (some ([], [])))),
          mkM (if pw ∈ cs then some pw else none) s0) := (hrunS _ none s0).trans (by
      change (ProbOracleComp.runWith rstep (((.inr (.inl (.pwdFile (some ([], [])))) : LocalRR), ·)
        <$> cs.foldlM offlineStep none) s0).map _ = _
      rw [map_eq_bind_pure_comp, ProbOracleComp.runWith_bind, runWith_foldlM_offline rstep pw s0
        (fun w => by simp [hback, fapakeUniform, fapake, fapakeOnBackdoor, StateT.run, s0,
          APAKEState.getFile])]
      simp only [PMF.pure_bind, Function.comp_def, ProbOracleComp.runWith_pure]
      exact PMF.pure_map _ _)
    uc_norm! [hparty, hs0, hread]
    dsimp only [StateT.run] at hrunS hparty
    by_cases hp : pw ∈ cs <;>
      simp [hp, hrunS, hparty, stolenVerifierGuessSim,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hback, fapakeUniform, fapake,
        fapakeOnBackdoor, fapakeOnInput, StateT.run, s0, sI, APAKEState.getRecord,
        APAKEState.setRecord, APAKEState.hasPartnerKey, APAKEState.sessionPassword,
        APAKEState.getFile, APAKEState.isCorrupt, partner, upsertAssoc, Machine.closeEval_pure]
  exact (congrArg (· true) heval).trans (uniformList_mem_candWords κ qS)

private def zeroCallGlobalSim {ιG : Type} {GSpec : ιG → Type} (bits : ℕ) :
    Machine (APAKEIdealNetSpec ⊕ₒ GSpec) (netSpec GlobalRQ GlobalRR) where
  State := Unit
  init := pure ()
  handle _ _ := pure (.inr (.inl (.pwdFile (some ([], List.replicate bits false)))), ())

private theorem eval_globalExec_zeroCallSim {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (keyLen : ℕ → ℕ) (envHashQ : PAKEtoAPAKEHashQuery → ιG)
    (envToBits : ∀ q, GSpec (envHashQ q) → List Bool) (bits κ : ℕ) (z : List Bool)
    (sG0 : (G κ).State) (hGinit : (G κ).init = pure sG0)
    (hMiss : ∀ q, ((Machine.closeEval (((G κ).handle (envHashQ q)).run sG0)).map fun y =>
      decide (envToBits q y.1 = List.replicate bits false)) true = (1 : ℝ≥0∞) / 2 ^ bits) :
    (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol
        (fun _ _ => zeroCallGlobalSim bits) {0}
        (globalOfflineCheckEnv envHashQ envToBits) κ z).eval true = (1 : ℝ≥0∞) / 2 ^ bits := by
  let S : Machine (APAKEIdealNetSpec ⊕ₒ GSpec) (netSpec GlobalRQ GlobalRR) := zeroCallGlobalSim bits
  let F := shareRight (routeCorrupt ({0} : Finset (Fin 2))
    ((fapakeUniform keyLen).toGlobalProtocol (GSpec := GSpec) κ {0}))
  let LAF := (gLiftAdversary (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool)) S).comp F
  let sFInit : F.State := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
  let mkM (sF : F.State) (g : (G κ).State) : (LAF.comp (G κ)).State := (((), sF), g)
  have hsim : ∀ q (sF : F.State), ((LAF.comp (G κ)).handle (.inl (.inr q))).run (mkM sF sG0) =
      pure (.inr (.inl (.pwdFile (some ([], List.replicate bits false)))), mkM sF sG0) :=
    fun _ _ => by
      change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (Equiv.prodAssoc _ _ _ <$> F.runFrom
        (liftNetWithG (pure _)) _) sG0 = _
      uc_norm
  have hGenv : ∀ gq (sF : F.State),
      Machine.closeEval (((LAF.comp (G κ)).handle (.inr gq)).run (mkM sF sG0)) =
        (Machine.closeEval (((G κ).handle gq).run sG0)).map fun x => (x.1, mkM sF x.2) :=
    fun gq sF => by
      rw [Machine.closeEval_comp_handle LAF (G κ) (.inr gq) ((), sF) sG0,
        show (LAF.handle (.inr gq)).run ((), sF) =
            (fun v => (v, ((), sF))) <$> ProbOracleComp.query gq by
          change Equiv.prodAssoc _ _ _ <$> F.runFrom
            ((StateT.lift (ProbOracleComp.query (.inr gq))).run ()) sF = _
          uc_norm]
      uc_norm
  have heval : (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol (fun _ _ => S) {0}
      (globalOfflineCheckEnv envHashQ envToBits) κ z).eval =
      (BitString.uniformList κ).bind fun pw =>
        (Machine.closeEval (((G κ).handle (envHashQ ⟨⟨[]⟩, [], pw⟩)).run sG0)).map fun y =>
          decide (envToBits ⟨⟨[]⟩, [], pw⟩ y.1 = List.replicate bits false) := by
    rw [GlobalExec, gExecMachine,
      Machine.eval_run_of_init_pure (LAF.comp (G κ)) _ (s₀ := mkM sFInit sG0) (by
        simp [LAF, F, S, mkM, sFInit, zeroCallGlobalSim, Machine.comp, gLiftAdversary, shareRight,
          routeCorrupt, IdealFunctionality.toGlobalProtocol, fapakeUniform, fapake, hGinit])]
    dsimp only [globalOfflineCheckEnv]
    uc_norm! [BitString.eval_uniformBits]
    refine congrArg _ (funext fun pw => ?_)
    let sF1 : F.State :=
      { sFInit with pendingRegs := [(⟨[]⟩, { password := pw, delivered := false })] }
    rw [show ((LAF.comp (G κ)).handle (.inl (.inl (1, .register ⟨[]⟩ pw)))).run (mkM sFInit sG0) =
        pure (none, mkM sF1 sG0) by
      change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (Equiv.prodAssoc _ _ _ <$> F.runFrom
        ((StateT.lift (ProbOracleComp.query (.inl (.inl (1, .register ⟨[]⟩ pw))))).run ())
          sFInit) sG0 = _
      uc_norm]
    uc_norm! [hsim, hGenv]
  rw [show (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol
      (fun _ _ => zeroCallGlobalSim bits) {0} (globalOfflineCheckEnv envHashQ envToBits) κ z).eval =
      _ from heval, PMF.bind_apply]
  simp only [hMiss, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Exact `qS = 0` digest-width sharpness for `gRO`:** a `0`-call simulator passes
`groOfflineCheckEnv` with exact probability `1 / 2 ^ outLen κ`, matching
`pakeToApakeGlobalOfflineIdealBound 0 κ (outLen κ)` with equality (and `1` when `outLen κ = 0`). -/
theorem exists_sim_gro_offlineCheck_zero_eval_eq (outLen keyLen : ℕ → ℕ) (κ : ℕ) :
    ∃ S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
        (APAKEBackQ (List Bool)) APAKEBackR
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
        (netSpec (List Bool) (List Bool)),
      (∀ κ' C', (S κ' C').IsBounded 0) ∧
      ∀ z : List Bool,
        Game.succProbability (GlobalExec (gRO outLen) (fapakeUniform keyLen).toGlobalProtocol S
            {0} groOfflineCheckEnv κ z).eval = (1 : ℝ≥0) / (2 : ℝ≥0) ^ outLen κ := by
  refine ⟨fun _ _ => zeroCallGlobalSim (outLen κ),
    fun _ _ => ⟨.pure _ 0, fun _ _ => .pure _ 0⟩, fun z => ?_⟩
  rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal,
    ENNReal.coe_div (by positivity), ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]
  refine eval_globalExec_zeroCallSim (gRO outLen) keyLen PAKEtoAPAKEHashQuery.encode
    (fun _ => id) (outLen κ) κ z ([] : List (List Bool × List Bool)) rfl fun q => ?_
  uc_norm! [closeEval_gRO_handle, memoize, List.lookup_nil]
  change ((BitString.uniformList (outLen κ)).map fun v =>
    decide (v = List.replicate (outLen κ) false)) true = _
  rw [PMF.map_decide_eq_apply_true, BitString.uniformList_apply,
    ite_eq_left List.length_replicate, one_div]

/-- **Exact `qS = 0` digest-width sharpness for authenticated `goroSetup`:** a `0`-call
authenticated `ScopedAdv` simulator passes `goroOfflineCheckEnv outBits` with exact probability
`1 / 2 ^ outBits`, matching `pakeToApakeGlobalOfflineIdealBound 0 κ outBits` with equality
(and showing `1 ≤ outBits` is necessary in `not_authEmulatesWithin_pakeToApakeGORO_of_lt`). -/
theorem exists_scopedSim_goro_offlineCheck_zero_eval_eq (outBits : ℕ) (keyLen : ℕ → ℕ) (κ : ℕ) :
    ∃ S : ScopedAdv (Set.univ : Set (Position Unit 2)) Position.party
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
        (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
        (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) (ObsReply Unit (GOROVal outBits)),
      (∀ κ' C', (S κ' C').IsBounded 0) ∧
      ∀ z : List Bool,
        Game.succProbability (GlobalExec (goroSetup outBits)
            (fapakeUniform keyLen).toGlobalProtocol (routeAccess S) {0}
            (goroOfflineCheckEnv outBits) κ z).eval = (1 : ℝ≥0) / (2 : ℝ≥0) ^ outBits := by
  let S : ScopedAdv (Set.univ : Set (Position Unit 2)) Position.party
      GlobalRQ GlobalRR IdealRQ IdealRR (ObsReply Unit (GOROVal outBits)) :=
    fun _ _ => zeroCallGlobalSim outBits
  refine ⟨S, fun _ _ => ⟨.pure _ 0, fun _ _ => .pure _ 0⟩, fun z => ?_⟩
  rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal,
    ENNReal.coe_div (by positivity), ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]
  have hroute : routeAccess S κ {0} = zeroCallGlobalSim (GSpec := GOROSpec outBits) outBits :=
    congrArg (Machine.mk _ _) (funext fun _ => funext fun _ => ProbOracleComp.simulate_pure _ _)
  have henv : goroOfflineCheckEnv outBits = globalOfflineCheckEnv (GSpec := GOROSpec outBits)
      (fun q => (.environment, .hash () q)) (fun _ => List.ofFn) := by
    funext _ _
    simp only [goroOfflineCheckEnv, goroOfflineCheckEnvAuth, bindEnv, rename, globalOfflineCheckEnv,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_query,
      onRight_inl]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun r => ?_))))
    rcases r with _ | (((_ | ⟨_, _⟩) | _ | _ | _) | _) <;>
      simp [ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, onRight_inr]
  change (GlobalExec (goroSetup outBits) (fapakeUniform keyLen).toGlobalProtocol
    (fun _ _ => routeAccess S κ {0}) {0} (goroOfflineCheckEnv outBits) κ z).eval true = _
  rw [hroute, henv]
  refine eval_globalExec_zeroCallSim (goroSetup outBits) keyLen _ _ outBits κ z
    (ObsState.empty : ObsState Unit (GOROVal outBits)) rfl fun q => ?_
  rw [show Machine.closeEval (((goroSetup outBits κ).handle (.environment, .hash () q)).run
      ObsState.empty) = (obsQuery (n := 2) (V := GOROVal outBits) crossSessionLog .environment () q
        ObsState.empty).eval from Machine.closeEval_sample _,
    obsQuery_miss (h := rfl), ProbComp.eval_map, ProbComp.eval_uniform]
  uc_norm
  change ((PMF.uniformOfFintype (Fin outBits → Bool)).map fun v =>
    decide (List.ofFn v = List.replicate outBits false)) true = _
  rw [show (fun v : Fin outBits → Bool => decide (List.ofFn v = List.replicate outBits false)) =
      fun v => decide (v = fun _ => false) from funext fun v => decide_eq_decide.mpr
        ⟨fun hv => List.ofFn_injective (by simpa using hv), fun hv => by simp [hv]⟩,
    PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply]
  simp [one_div]

/-! ### Inline boundary, non-vacuity, and negative-separation checks -/

/-- Non-vacuous error slack (`κ = 20, qZ = 14`) vs. `C = {1}` stolen-verifier refutation
(`κ = 10, qS = 7`), exact `3 / 16` offline-budget witness (`κ = 4, qS = 3`), and full acceptance
`1` once `2 ^ κ ≤ qS` (`κ = 2, qS = 4`). -/
private example :
    pakeToApakeLocalDummyError id id id 14 20 < 1 / 2 ∧
    ¬ Computational.ConcreteEmulates
        (ucFixedCorruptCallProfile 2 APAKEInput (APAKEOutput (List Bool))
          PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR LocalRQ LocalRR {1} (fun _ => 1))
        (ucFixedCorruptCallProfile 2 APAKEInput (APAKEOutput (List Bool))
          (APAKEBackQ (List Bool)) APAKEBackR LocalRQ LocalRR {1} (fun _ => 7))
        (pakeToApakeLocalProtocol id id id id) (fapakeUniform id).toProtocol
        (fun _ q => q) (fun _ _ => 1 / 2) ∧
    Game.succProbability (exec (fapakeUniform id).toProtocol (stolenVerifierGuessSim id 4 3) {1}
        (stolenVerifierImpersonateEnv id) 4 []).eval = 3 / 16 ∧
    Game.succProbability (exec (fapakeUniform id).toProtocol (stolenVerifierGuessSim id 2 4) {1}
        (stolenVerifierImpersonateEnv id) 2 []).eval = 1 := by
  refine ⟨by norm_num [pakeToApakeLocalDummyError, Nat.choose],
    not_concreteEmulates_fixedC_pakeToApakeLocal_fapake id id id id (fun _ => 1) (fun _ => 7)
      (κ := 10) (qZ := 9) le_rfl le_rfl
      (lt_tsub_iff_right.mpr (by norm_num [pakeToApakeStolenVerifierIdealBound])),
    by simpa [show (2 : ℝ≥0) ^ 4 = 16 by norm_num] using
      eval_exec_fapake_stolenVerifierGuessSim id 4 3 [],
    by simpa [show (2 : ℝ≥0) ^ 2 = 4 by norm_num] using
      eval_exec_fapake_stolenVerifierGuessSim id 2 4 []⟩

/-- Global-RO digest-width boundary: `outBits = 0` and `outLen = 0` admit `0`-call simulators
hitting acceptance `1` (authenticated `ScopedAdv` for `goroSetup`), whereas `outBits = 1, qS = 0`
refutes `AuthEmulatesWithin` at error `1 / 4`. -/
private example :
    (∃ S : ScopedAdv (Set.univ : Set (Position Unit 2)) Position.party
        GlobalRQ GlobalRR IdealRQ IdealRR (ObsReply Unit (GOROVal 0)),
      (∀ k C, (S k C).IsBounded 0) ∧
      Game.succProbability (GlobalExec (goroSetup 0) (fapakeUniform id).toGlobalProtocol
        (routeAccess S) {0} (goroOfflineCheckEnv 0) 10 []).eval = 1) ∧
    (∃ S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
        (APAKEBackQ (List Bool)) APAKEBackR GlobalRQ GlobalRR (netSpec (List Bool) (List Bool)),
      (∀ k C, (S k C).IsBounded 0) ∧
      Game.succProbability (GlobalExec (gRO (fun _ => 0)) (fapakeUniform id).toGlobalProtocol S {0}
        groOfflineCheckEnv 10 []).eval = 1) ∧
    ¬ AuthEmulatesWithin (goroSetup 1) Position.party
        (pakeToApakeGOROProtocol 1 false id id id) (fapakeUniform id).toGlobalProtocol
        0 (fun _ _ _ => 1 / 4) := by
  obtain ⟨S0, hS0, he0⟩ := exists_scopedSim_goro_offlineCheck_zero_eval_eq 0 id 10
  obtain ⟨S1, hS1, he1⟩ := exists_sim_gro_offlineCheck_zero_eval_eq (fun _ => 0) id 10
  exact ⟨⟨S0, hS0, by simpa using he0 []⟩, ⟨S1, hS1, by simpa using he1 []⟩,
    not_authEmulatesWithin_pakeToApakeGORO_of_lt 1 false id id id 0 _ (κ := 0)
      (lt_tsub_iff_right.mpr (by norm_num [pakeToApakeGlobalOfflineIdealBound]))⟩

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
