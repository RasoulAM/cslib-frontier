/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Push-Semantics (`UC.TypedPush`) Realization of UC Commitment in the CRS Model

Lifts the CRS-hybrid dual-mode DDH commitment `crsCommitProtocol F d` realizing `fcom`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/`: `Security.lean`,
`Realize.lean`, `ExecCut.lean`) into the statically typed pull-to-push bridge `ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`, `PullBridgeConcrete.lean`,
`Concrete.lean`). Original library infrastructure; no cited theorem.

The pull-model security proof and the bridge equivalence are reused, not reproved. New here are
the per-activation budgets of `crsCommitProtocol` and `crsCommitSim`, which determine explicit
sampling budgets and scheduler fuel, and a separation showing that the real-side fuel is exact.

## Main definitions

* `crsCommitPushError F d A C Z κ z`: concrete distinguishing error for a static corruption set `C`
  (`0` for `{0, 1}`, `q⁻¹ + 1 / 2 ^ κ` for `{0}`, and the DDH `Game.advantage` of the explicit
  distinguisher `fixedCRSRun` plus `7 / 2 ^ κ` for `∅` and `{1}`, where `q = F.order (d κ)`).
* `crsCommitDDHError F d A Within κ r`: largest DDH `Game.advantage` of `fixedCRSRun` over the
  admitted tests with an honest committer.
* `crsCommitProbeEnv`: one-query environment witnessing fuel sharpness.

## Main results

* **Budgets:** `crsCommitProtocol_isBounded`, `crsCommitSim_isBounded` (at most
  `3 * crsCommitExpCoins F d κ` calls per activation), `crsCommitSim_isExtQueryBounded` (at most
  two `fcom` queries per activation), `isQueryBounded_run_crsCommit_typedPush`,
  `isQueryBounded_run_fcom_typedPush`.
* **Completion:** `eval_run_fcom_typedPush_none_eq_zero` (real-side completion at
  `ucPullBridgeFuel bZ tA` follows directly from `eval_run_ucTypedPushSystem_none_eq_zero`).
* **Concrete security for every static corruption set:** `closeTo_run_crsCommit_typedPush`,
  `crsCommit_typedPush_indistinguishableWithin`,
  `crsCommit_typedPush_corrupt_indistinguishableWithin`.
* **Asymptotic and execution-capped security under DDH:** `crsCommit_typedPush_execCut_of_ddh`,
  `crsCommit_typedPush_dummy_execCut_of_ddh`.
* **Fuel sharpness:** `crsCommit_typedPush_fuel_sharpness`,
  `not_crsCommit_typedPush_indistinguishableWithin_four`.

## Scope and model boundary

All statements concern `ucTypedPushSystem`, the typed-push embedding of pull-model components
(`ucAdvComp`, `ucEnvComp`, `ucProtoComp`), not arbitrary native push adversaries or environments.
The setting is two-party, single-session, and static-corruption, over a local (non-global) `fcrs`
with an authenticated `0 → 1` channel and approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`). Scheduler fuel and external-query budgets are explicit
hypotheses: strict-PPT eligibility alone does not supply query bounds. The asymptotic DDH theorems
assume a deterministic polynomial-time group-description setup `d` (from the unary security
parameter), and `crsCommitSource` requires `Computational.AdversaryCap` on tests for general
adversaries (automatic for `dummyAdversary`). No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]:
  $\mathcal{F}_{\mathrm{crs}}$-hybrid UC commitment context.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: background for UC execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Per-activation budgets of the protocol and the simulator -/

section Budgets

variable (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)

private theorem crsCommitExpCoins_pos (κ : ℕ) : 0 < crsCommitExpCoins F d κ := by
  have h : (encNat (F.order (d κ))).length ≠ 0 := fun h0 => (F.prime_order (d κ)).ne_zero
    (encNat.injective ((List.length_eq_zero_iff.mp h0).trans (by rfl : [] = encNat 0)))
  exact Nat.add_pos_right κ (Nat.pos_of_ne_zero h)

/-- Charge `a` per private sample and `b` per external query. -/
private abbrev coinQueryCost {ι : Type} (a b : ℕ) : ℕ ⊕ ι → ℕ :=
  Sum.elim (fun _ => a) fun _ => b

private theorem isCostBounded_sampleExp {ι : Type} {I : ι → Type} (κ a b : ℕ) :
    OracleComp.IsCostBounded (coinQueryCost a b)
      (ProbOracleComp.sample (spec := I) (F.sampleExp κ (d κ))) (crsCommitExpCoins F d κ * a) := by
  rw [ProbOracleComp.sample, OracleComp.substitute_eq_interpret]
  exact .interpret (fun _ => .query _)
    ((F.sampleExp_isQueryBounded κ (d κ)).mul_of_le (cost' := fun _ => a) fun _ => by simp)

private theorem crsCommitHybrid_handle_isCostBounded (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ CRSCommitNetQ) (st : (crsCommitHybrid F d κ C).State) :
    OracleComp.IsCostBounded (coinQueryCost 1 0) (((crsCommitHybrid F d κ C).handle q).run st)
      (crsCommitExpCoins F d κ) := by
  have hq (x : Fin 2 × Unit) {α : Type}
      {k : Option CRSTriple → ProbOracleComp (partySpec 2 Unit CRSTriple) α} {n : ℕ}
      (hk : ∀ r, OracleComp.IsCostBounded (coinQueryCost 1 0) (k r) n) :
      OracleComp.IsCostBounded (coinQueryCost 1 0)
        (ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) x >>= k) n :=
    ((OracleComp.IsCostBounded.query _).bind hk).mono (Nat.zero_add n).le
  have hs := isCostBounded_sampleExp F d (I := partySpec 2 Unit CRSTriple) κ 1 0
  rw [Nat.mul_one] at hs
  rcases q with ⟨i, x⟩ | (_ | _ | c | o) <;>
    dsimp only [crsCommitHybrid, crsCommitHybridAt, StateT.run] <;>
    repeat' first
      | exact .pure _ _
      | exact hs.bind fun _ => .pure _ 0
      | refine hq _ fun _ => ?_
      | split

private theorem crsCommitHybridWrap_handle_isCostBounded (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ CRSCommitFullNetQ) (st : (crsCommitHybrid F d κ C).State) :
    OracleComp.IsCostBounded (coinQueryCost 1 0)
      (((hybridWrap (NQ := RoutedNetQ 2 Unit Unit) (NR := RoutedNetR CRSTriple CRSTriple)
        (crsCommitHybrid F d κ C)).handle q).run st) (crsCommitExpCoins F d κ) := by
  have hlift {α : Type} {program : ProbOracleComp (partySpec 2 Unit CRSTriple) α}
      (h : OracleComp.IsCostBounded (coinQueryCost 1 0) program (crsCommitExpCoins F d κ)) :
      OracleComp.IsCostBounded (coinQueryCost 1 0)
        (liftParty (NetQ := RoutedNetQ 2 Unit Unit) (NetR := RoutedNetR CRSTriple CRSTriple)
          program) (crsCommitExpCoins F d κ) :=
    .interpret (fun q => by cases q <;> exact .query _) h
  rcases q with p | q | q
  · exact hlift (crsCommitHybrid_handle_isCostBounded F d κ C (.inl p) st)
  · rw [hybridWrap_handle_inr_inl]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (hlift (crsCommitHybrid_handle_isCostBounded F d κ C (.inr q) st))
  · rw [hybridWrap_handle_inr_inr]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query _).mono (Nat.zero_le _))

/-- `crsCommitProtocol` draws at most `3 * crsCommitExpCoins F d κ` coins at initialization (the
three CRS exponents) and in every activation, for every static corruption set. -/
theorem crsCommitProtocol_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (crsCommitProtocol F d κ C).IsBounded (3 * crsCommitExpCoins F d κ) := by
  refine ⟨((crsSample_isQueryBounded F d κ).bind fun _ =>
    (OracleComp.IsCostBounded.pure _ 0).bind fun _ => .pure _ 0).mono (by omega), fun q s => ?_⟩
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.run_interpret (cost := coinQueryCost 1 0) (fun q' s' => ?_)
      (crsCommitHybridWrap_handle_isCostBounded F d κ C q s.1) s.2) (by omega))
  rcases q' with k | q'
  · change OracleComp.IsQueryBounded ((StateT.lift (ProbOracleComp.sample
      (ProbComp.unifFin k))).run s') _
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (Machine.isQueryBounded_sample (.query k))
  · change OracleComp.IsQueryBounded (((corruptRouter C
      ((fcrs 2 (crsSample F d)).toProtocol κ C)).handle q').run s') 0
    rcases q' with ⟨i, x⟩ | ⟨i, x⟩ | q' <;> dsimp only [corruptRouter, routeNet] <;>
      repeat' first
        | exact .pure _ _
        | split

/-- One activation of `crsCommitSim` costs at most one exponent sample and two `fcom` queries, at
any prices `a` per coin and `b` per query. -/
private theorem crsCommitSim_handle_isCostBounded (a b κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ) (st : (crsCommitSim F d κ C).State) :
    OracleComp.IsCostBounded (coinQueryCost a b) (((crsCommitSim F d κ C).handle q).run st)
      (crsCommitExpCoins F d κ * a + b * 2) := by
  have hq (x : RoutedNetQ 2 CommitmentInput CommitmentBackdoor) {α : Type}
      {k : RoutedNetR CommitmentOutput (Option CommitmentOutput) → ProbOracleComp
        (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
          (RoutedNetR CommitmentOutput (Option CommitmentOutput))) α} {n : ℕ}
      (hk : ∀ r, OracleComp.IsCostBounded (coinQueryCost a b) (k r) n) :
      OracleComp.IsCostBounded (coinQueryCost a b) (queryNet x >>= k) (n + b) :=
    ((OracleComp.IsCostBounded.query _).bind hk).mono (Nat.add_comm b n).le
  have hs := isCostBounded_sampleExp F d (I := netSpec
    (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (RoutedNetR CommitmentOutput (Option CommitmentOutput))) κ a b
  rw [show crsCommitExpCoins F d κ * a + b * 2 = crsCommitExpCoins F d κ * a + b + b by omega]
  rcases q with _ | (_ | _ | c | o) | (⟨i, x⟩ | x) <;>
    dsimp only [crsCommitSim, crsCommitSimWith, StateT.run] <;>
    repeat' first
      | exact .pure _ _
      | refine hs.bind fun _ => ?_
      | refine hq _ fun _ => ?_
      | refine ((hq _ fun _ => .pure _ 0).mono (Nat.zero_add b).le : _)
      | split

/-- `crsCommitSim` makes at most two external `fcom` queries per activation, independently of the
security parameter and for every static corruption set. -/
theorem crsCommitSim_isExtQueryBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (crsCommitSim F d κ C).IsExtQueryBounded 2 := fun q st => by
  simpa using crsCommitSim_handle_isCostBounded F d 0 1 κ C q st

/-- `crsCommitSim` makes at most `3 * crsCommitExpCoins F d κ` total calls (coins and `fcom`
queries) at initialization and in every activation, for every static corruption set. -/
theorem crsCommitSim_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (crsCommitSim F d κ C).IsBounded (3 * crsCommitExpCoins F d κ) := by
  have h : (F.sampleExp κ (d κ)).IsQueryBounded (crsCommitExpCoins F d κ) :=
    F.sampleExp_isQueryBounded κ (d κ)
  have hpos := crsCommitExpCoins_pos F d κ
  refine ⟨?_, fun q st => ?_⟩
  · dsimp only [crsCommitSim, crsCommitSimWith]
    split
    · exact (h.bind fun _ => h.bind fun _ => h.bind fun _ => .pure _ 0).mono
        (by omega)
    · exact (h.bind fun _ => h.bind fun _ => .pure _ 0).mono
        (by omega)
  · exact ((crsCommitSim_handle_isCostBounded F d 1 1 κ C q st).of_le
      fun q' => by cases q' <;> exact le_rfl).mono (by omega)

end Budgets

/-! ### Reachable-run sampling budgets and zero-timeout completion -/

section Runs

variable (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
  (A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
    AdvQ AdvR) (C : Finset (Fin 2))
  (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) (κ : ℕ) (z : List Bool)

/-- Sampling budget of every `fuel`-step push run of `crsCommitProtocol` with a `tA`-call adversary
and a `tZ`-call environment, for every static corruption set. -/
theorem isQueryBounded_run_crsCommit_typedPush {tA tZ : ℕ} (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (crsCommitProtocol F d) A C Z κ) z fuel).IsQueryBounded
      (tA + 3 * crsCommitExpCoins F d κ +
        fuel * max tZ (max tA (3 * crsCommitExpCoins F d κ))) :=
  isQueryBounded_run_ucTypedPushSystem (crsCommitProtocol_isBounded F d κ C) hA hZ fuel

/-- Sampling budget of every `fuel`-step push run of `fcom` with the composed simulator
`compSim (crsCommitSim F d) A`, for every static corruption set. -/
theorem isQueryBounded_run_fcom_typedPush {tA tZ : ℕ} (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem fcom.toProtocol (compSim (crsCommitSim F d) A) C Z κ)
        z fuel).IsQueryBounded
      (ucCompSimBound (3 * crsCommitExpCoins F d κ) tA +
        fuel * max tZ (ucCompSimBound (3 * crsCommitExpCoins F d κ) tA)) := by
  simpa only [Nat.add_zero, Nat.max_zero] using isQueryBounded_run_ucTypedPushSystem
    (fcom_isBounded κ C) (hA.comp (crsCommitSim_isBounded F d κ C)) hZ fuel

variable {A C Z κ z} {bZ tA fuel : ℕ}

/-- Push runs of `fcom` with `compSim (crsCommitSim F d) A` never time out at fuel
`ucPullBridgeFuel bZ (tA * 2)`, which does not depend on the simulator's coins. -/
theorem eval_run_fcom_typedPush_none_eq_zero
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ (tA * 2) ≤ fuel) :
    (run (ucTypedPushSystem fcom.toProtocol (compSim (crsCommitSim F d) A) C Z κ)
      z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
    (hA.comp (crsCommitSim_isExtQueryBounded F d κ C)) hfuel

end Runs

/-! ### Concrete security for every static corruption set -/

/-- Concrete distinguishing error of `crsCommitProtocol F d` against `fcom` at a static corruption
set `C`: `0` if both parties are corrupted, `q⁻¹ + 1 / 2 ^ κ` (with `q = F.order (d κ)`) if only
the committer is, and otherwise the DDH `Game.advantage` of the explicit distinguisher
`fixedCRSRun` running `Z` with `A` absorbed on auxiliary input `z`, plus `7 / 2 ^ κ`. -/
@[expose] noncomputable def crsCommitPushError (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) : ℝ≥0 :=
  if (0 : Fin 2) ∈ C then
    if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / 2 ^ κ
  else
    Game.advantage
      (F.ddhRealGame (fun n => PMF.pure (d n))
        (fixedCRSRun F C (absorbAdversary C A Z) fun _ => pure z) κ)
      (F.ddhRandomGame (fun n => PMF.pure (d n))
        (fixedCRSRun F C (absorbAdversary C A Z) fun _ => pure z) κ) + 7 / 2 ^ κ

section Concrete

variable (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
  (A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
    AdvQ AdvR)

private theorem advantage_exec_crsCommit_le (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    Game.advantage (UC.exec (crsCommitProtocol F d) A C Z κ z).eval
      (UC.exec fcom.toProtocol (compSim (crsCommitSim F d) A) C Z κ z).eval ≤
        crsCommitPushError F d A C Z κ z := by
  rw [exec_eq_exec_dummy (crsCommitProtocol F d) A,
    exec_compSim fcom.toProtocol (crsCommitSim F d) A]
  simpa only [crsCommitPushError, ProbComp.eval_pure, PMF.pure_bind] using
    advantage_crsCommit_dummy_le F d C (absorbAdversary C A Z) (fun _ => pure z) κ

/-- **Total-variation push realization.** For every static corruption set `C`, once both sides meet
their query-derived fuel, the environment's optional decision bit (timeouts included) is within
`crsCommitPushError` between `crsCommitProtocol` and `fcom` with the composed simulator. No
hardness assumption: the DDH advantage appears explicitly in the error. -/
theorem closeTo_run_crsCommit_typedPush (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * 2) ≤ fuel₂) :
    CloseTo (run (ucTypedPushSystem (crsCommitProtocol F d) A C Z κ) z fuel₁).eval
      (run (ucTypedPushSystem fcom.toProtocol (compSim (crsCommitSim F d) A) C Z κ) z fuel₂).eval
      (crsCommitPushError F d A C Z κ z) := by
  rw [eval_run_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem _ (compSim (crsCommitSim F d) A) C Z κ z hZ
      (hA.comp (crsCommitSim_isExtQueryBounded F d κ C)) hfuel₂]
  exact (Game.closeTo_iff_advantage_le.mpr (advantage_exec_crsCommit_le F d A C Z κ z)).map some

/-- Largest DDH `Game.advantage` of the explicit distinguisher `fixedCRSRun` (running `Z`, with `A`
absorbed, on auxiliary input `z` at static corruption set `C`) over the tests with an honest
committer that `Within` admits at resource `r` (`0` if there are none). -/
@[expose] noncomputable def crsCommitDDHError {Res : Type*}
    (Within : ℕ → Res → UCTest 2 CommitmentInput CommitmentOutput AdvQ AdvR → Prop)
    (κ : ℕ) (r : Res) : ℝ≥0 :=
  ⨆ test : {test // Within κ r test ∧ (0 : Fin 2) ∉ test.corrupted},
    Game.advantage
      (F.ddhRealGame (fun n => PMF.pure (d n))
        (fixedCRSRun F test.val.corrupted (absorbAdversary test.val.corrupted A test.val.env)
          fun _ => pure test.val.aux) κ)
      (F.ddhRandomGame (fun n => PMF.pure (d n))
        (fixedCRSRun F test.val.corrupted (absorbAdversary test.val.corrupted A test.val.env)
          fun _ => pure test.val.aux) κ)

variable {Res : Type*}
  {Within : ℕ → Res → UCTest 2 CommitmentInput CommitmentOutput AdvQ AdvR → Prop}
  {fuel₁ fuel₂ : ℕ → List Bool → ℕ}

private theorem crsCommit_typedPush_indistinguishableWithin_of_error {ε : ℕ → Res → ℝ≥0}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * 2) ≤ fuel₂ κ test.aux)
    (herr : ∀ κ r test, Within κ r test →
      crsCommitPushError F d A test.corrupted test.env κ test.aux ≤ ε κ r) :
    Game.IndistinguishableWithin (ucTypedPushGame (crsCommitProtocol F d) A fuel₁)
      (ucTypedPushGame fcom.toProtocol (compSim (crsCommitSim F d) A) fuel₂) Within ε :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test h => (advantage_exec_crsCommit_le F d A _ _ κ _).trans (herr κ r test h))
    (fun κ r test h =>
      let ⟨bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test h
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    fun κ r test h =>
      let ⟨bZ, tA, hZ, hA, _, hf₂⟩ := hsuff κ r test h
      ⟨bZ, tA * 2, hZ, hA.comp (crsCommitSim_isExtQueryBounded F d κ _), hf₂⟩

/-- **Concrete push realization across all static corruption sets.** For any admission predicate
`Within` that supplies per-test external-query bounds and fuel, `crsCommitProtocol` is
indistinguishable from `fcom` in `ucTypedPushSystem` with error
`max (q⁻¹ + 1 / 2 ^ κ) (crsCommitDDHError F d A Within κ r + 7 / 2 ^ κ)`, where
`q = F.order (d κ)`. The DDH term is the advantage of explicit distinguishers, so no hardness
assumption is used. -/
theorem crsCommit_typedPush_indistinguishableWithin
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * 2) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (crsCommitProtocol F d) A fuel₁)
      (ucTypedPushGame fcom.toProtocol (compSim (crsCommitSim F d) A) fuel₂) Within
      (fun κ r => max ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / 2 ^ κ)
        (crsCommitDDHError F d A Within κ r + 7 / 2 ^ κ)) := by
  refine crsCommit_typedPush_indistinguishableWithin_of_error F d A hsuff fun κ r test h => ?_
  unfold crsCommitPushError
  split_ifs with h0
  · exact zero_le
  · exact le_max_left _ _
  · refine (add_le_add_left ?_ _).trans (le_max_right _ _)
    unfold crsCommitDDHError
    refine le_ciSup_of_le ⟨1, ?_⟩ ⟨test, h, h0⟩ le_rfl
    rintro _ ⟨_, rfl⟩
    exact Game.advantage_le_one _ _

/-- **Unconditional push realization for a corrupt committer.** At a fixed static corruption set
`C ∋ 0`, with per-test external-query bounds and fuel on admitted tests, the error is `0` for
`C = {0, 1}` and `q⁻¹ + 1 / 2 ^ κ` for `C = {0}`, with no hardness assumption. -/
theorem crsCommit_typedPush_corrupt_indistinguishableWithin {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (hC : ∀ κ r test, Within κ r test → test.corrupted = C)
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * 2) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (crsCommitProtocol F d) A fuel₁)
      (ucTypedPushGame fcom.toProtocol (compSim (crsCommitSim F d) A) fuel₂) Within
      (fun κ _ => if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / 2 ^ κ) :=
  crsCommit_typedPush_indistinguishableWithin_of_error F d A hsuff fun κ r test h => by
    simp only [crsCommitPushError, hC κ r test h, h0, ↓reduceIte, le_refl]

end Concrete

/-! ### Asymptotic and execution-capped security under DDH -/

private theorem ucPullBridgeFuel_mono_right (bZ : ℕ) {t t' : ℕ} (h : t ≤ t') :
    ucPullBridgeFuel bZ t ≤ ucPullBridgeFuel bZ t' := by
  unfold ucPullBridgeFuel
  gcongr

section ExecCut

variable (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
  (hd : ComputableInPolyTime d encUnary F.encDesc)
  (hddh : F.DDH fun n => PMF.pure (d n))
include hd hddh

/-- **Execution-capped push realization under DDH.** For every strict-PPT adversary `A`,
`compSim (crsCommitSim F d) A` is eligible for the `Computational.Profile.execCut` target
`fcomExecCutTarget`, every `crsCommitSource` test at every static corruption set remains admitted
there, and the push executions are computationally close at any fuel meeting
`ucPullBridgeFuel (bZ κ z) (tA κ * 2)` for explicit external-query bounds `bZ` and `tA`. -/
theorem crsCommit_typedPush_execCut_of_ddh {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR} (hA : A.IsPPT crsCommitRealNetPort control) :
    (fcomExecCutTarget control).Eligible control (compSim (crsCommitSim F d) A) ∧
      ∀ C Z, (crsCommitSource control).Tests fcomPartyPort control A C Z →
        (fcomExecCutTarget control).Tests fcomPartyPort control
            (compSim (crsCommitSim F d) A) C Z ∧
          ∀ {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ fuel κ z) →
            UC.Computational.Close
              (fun κ z => exec (ucTypedPushSystem (crsCommitProtocol F d) A C Z κ) z (fuel κ z))
              (fun κ z => exec (ucTypedPushSystem fcom.toProtocol
                (compSim (crsCommitSim F d) A) C Z κ) z (fuel κ z)) := by
  have hw := crsCommit_execCut_witness_of_ddh F hd hddh control hA
  refine ⟨hw.eligible, fun C Z hT => ⟨hw.carry C Z hT, fun hZ hq hfuel => ?_⟩⟩
  exact typedPush_of_close (hw.close C Z hT) hZ hq
    (fun κ => (hq κ).comp (crsCommitSim_isExtQueryBounded F d κ C))
    (fun κ z => (ucPullBridgeFuel_mono_right _ (by omega)).trans (hfuel κ z)) hfuel

/-- **Dummy-adversary push realization under DDH.** Every strict-PPT environment with external-query
bound `bZ`, at every static corruption set, is admitted by `fcomExecCutTarget` against
`crsCommitSim F d` and has computationally close push executions at fuel
`ucPullBridgeFuel (bZ κ z) 2 = 6 * bZ κ z + 1`. -/
theorem crsCommit_typedPush_dummy_execCut_of_ddh (C : Finset (Fin 2))
    {Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR)}
    (hZ : Z.IsPPT fcomPartyPort crsCommitRealNetPort) {bZ fuel : ℕ → List Bool → ℕ}
    (hq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) 2 ≤ fuel κ z) :
    (fcomExecCutTarget crsCommitRealNetPort).Tests fcomPartyPort crsCommitRealNetPort
        (crsCommitSim F d) C Z ∧
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (crsCommitProtocol F d) (dummyAdversary 2 _ _) C Z κ)
          z (fuel κ z))
        (fun κ z => exec (ucTypedPushSystem fcom.toProtocol (crsCommitSim F d) C Z κ)
          z (fuel κ z)) := by
  have hw := crsCommit_execCut_dummy_witness_of_ddh F hd hddh
  have hT := crsCommitSource_tests_dummy C hZ
  exact ⟨hw.carry C Z hT, typedPush_of_close (hw.close C Z hT) hq
    (fun _ => Machine.isExtQueryBounded_id _) (fun κ => crsCommitSim_isExtQueryBounded F d κ C)
    (fun κ z => (ucPullBridgeFuel_mono_right _ (by omega)).trans (hfuel κ z)) hfuel⟩

end ExecCut

/-! ### Fuel sharpness -/

/-- Environment that asks the adversary once for the commitment on the channel and then decides
`true` regardless of the reply. -/
@[expose] def crsCommitProbeEnv :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR) :=
  fun _ _ => (fun _ => true) <$> ProbOracleComp.query (.inr (.inr (.inl .readCommit)))

/-- `crsCommitProbeEnv` makes at most one call. -/
theorem crsCommitProbeEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (crsCommitProbeEnv κ z) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

private theorem crsCommitProbeEnv_isExtQueryBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (crsCommitProbeEnv κ z) 1 :=
  (crsCommitProbeEnv_isQueryBounded κ z).of_le fun q => by cases q <;> simp

private theorem eval_exec_crsCommitProbeEnv {NetQ NetR : Type}
    (π : Protocol 2 CommitmentInput CommitmentOutput NetQ NetR)
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput NetQ NetR _ _) (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) : (UC.exec π A C crsCommitProbeEnv κ z).eval = PMF.pure true := by
  rw [UC.exec, crsCommitProbeEnv, Machine.run, Machine.link]
  simp only [Machine.runFrom_map, Functor.map_map, Prod.map_fst]
  rw [← map_bind, Machine.closeProgram_map, ProbComp.eval_map]
  exact PMF.map_const _ _

/-- With the dummy adversary, the one-query probe has not received its reply after four scheduler
steps, for any protocol. -/
private theorem eval_run_dummy_probe_four
    (π : Protocol 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR)
    (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem π (dummyAdversary 2 _ _) C crsCommitProbeEnv κ) z 4).eval =
      PMF.pure none := by
  let S := ucTypedPushSystem π (dummyAdversary 2 _ _) C crsCommitProbeEnv κ
  let q : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ := .inr (.inl .readCommit)
  rw [eval_run]
  refine (PMF.bind_congr_on_support _ _ _ fun st hst => ?_).trans (PMF.bind_const _ (PMF.pure none))
  obtain ⟨sP, rfl⟩ : ∃ sP : (S.comp .proto).State,
      st = ⟨none, fun i => PushRole.casesOn i (UCAdvState.idle PUnit.unit) sP⟩ := by
    rw [eval_init_ucTypedPushSystem] at hst
    supp_cases hst with ⟨_, _, sP, _, rfl⟩
    exact ⟨sP, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, S.env.handle (.start z) none = pure (.emit .advQuery q, e) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, (S.comp .adv).handle ⟨.advQuery, q⟩ (.idle PUnit.unit) =
      pure (.emit .netQuery q, a) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ProbComp (RoutedNetR CommitmentOutput CRSCommitFullNetR × _),
      (S.comp .proto).handle ⟨.netQuery, q⟩ sP = p >>= fun y => pure (.emit .netReply y.1, y.2) :=
    ⟨_, rfl⟩
  rw [runFrom_succ_env S 3 (d := .start z) rfl rfl]
  dsimp only
  rw [he, pure_bind, runFrom_succ_node S 2 (i := .adv) (input := ⟨.advQuery, q⟩) rfl rfl
    (Finset.notMem_empty _)]
  dsimp only
  rw [ha, pure_bind, runFrom_succ_node S 1 (i := .proto) (input := ⟨.netQuery, q⟩) rfl rfl
    (Finset.notMem_empty _)]
  change PMF.map _ (ProbComp.eval ((S.comp .proto).handle ⟨.netQuery, q⟩ sP >>= _)) = _
  rw [hp, bind_assoc, ProbComp.eval_bind, PMF.map_bind]
  drop_uniform with y
  rw [pure_bind, runFrom_succ_node S 0 (i := .adv) (input := ⟨.netReply, y.1⟩) rfl rfl
    (Finset.notMem_empty _)]
  simp only [runFrom_zero, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  drop_uniform with o
  cases o.1 <;> rfl

/-- **Real-side fuel is exact.** For every group family, static corruption set, and auxiliary
input, the one-query probe with the dummy adversary times out with probability `1` at fuel
`4 = ucPullBridgeFuel 1 1 - 1` and with probability `0` at fuel `5 = ucPullBridgeFuel 1 1`. At
fuel `4` the real side is distinguished with advantage `1` from `fcom` with `crsCommitSim F d` at
any sufficient ideal fuel. -/
theorem crsCommit_typedPush_fuel_sharpness (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) {fuel₂ : ℕ}
    (hfuel₂ : ucPullBridgeFuel 1 2 ≤ fuel₂) :
    (run (ucTypedPushSystem (crsCommitProtocol F d) (dummyAdversary 2 _ _) C
        crsCommitProbeEnv κ) z 4).eval none = 1 ∧
      (run (ucTypedPushSystem (crsCommitProtocol F d) (dummyAdversary 2 _ _) C
        crsCommitProbeEnv κ) z 5).eval none = 0 ∧
      Game.advantage
        (exec (ucTypedPushSystem (crsCommitProtocol F d) (dummyAdversary 2 _ _) C
          crsCommitProbeEnv κ) z 4).eval
        (exec (ucTypedPushSystem fcom.toProtocol (crsCommitSim F d) C
          crsCommitProbeEnv κ) z fuel₂).eval = 1 := by
  have hZ := crsCommitProbeEnv_isExtQueryBounded κ z
  have h4 := eval_run_dummy_probe_four (crsCommitProtocol F d) C κ z
  refine ⟨by simp [h4], eval_run_ucTypedPushSystem_none_eq_zero _ _ C _ κ z hZ
    (Machine.isExtQueryBounded_id _) (by decide), ?_⟩
  rw [eval_exec, h4, eval_exec_ucTypedPushSystem _ _ C _ κ z hZ
    (crsCommitSim_isExtQueryBounded F d κ C) hfuel₂, eval_exec_crsCommitProbeEnv, PMF.pure_map]
  simp [Game.advantage, Game.succProbability]

/-- Lowering the real-side fuel by one step below `ucPullBridgeFuel 1 1` refutes every
one-call push security bound `ε κ 1 < 1`, whatever the hardness of DDH. -/
theorem not_crsCommit_typedPush_indistinguishableWithin_four (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {fuel₂ : ℕ} (hfuel₂ : ucPullBridgeFuel 1 2 ≤ fuel₂) {ε : ℕ → ℕ → ℝ≥0} {κ : ℕ}
    (hε : ε κ 1 < 1) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (crsCommitProtocol F d) (dummyAdversary 2 _ _) fun _ _ => 4)
      (ucTypedPushGame fcom.toProtocol (crsCommitSim F d) fun _ _ => fuel₂) ucWithinCalls ε := by
  intro h
  have hle := h κ 1 ⟨∅, crsCommitProbeEnv, []⟩ (crsCommitProbeEnv_isQueryBounded κ [])
  simp only [ucTypedPushGame, typedPushGame] at hle
  obtain ⟨_, _, hsep⟩ := crsCommit_typedPush_fuel_sharpness F d ∅ κ [] hfuel₂
  rw [hsep] at hle
  exact hε.not_ge hle

/-! ### Non-vacuity witnesses -/

-- With both parties corrupted, the probe's push runs at the sufficient fuels `5` and `7` have
-- total-variation distance `0`, for every group family.
private example (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) (z : List Bool) :
    CloseTo
      (run (ucTypedPushSystem (crsCommitProtocol F d) (dummyAdversary 2 _ _) Finset.univ
        crsCommitProbeEnv κ) z 5).eval
      (run (ucTypedPushSystem fcom.toProtocol (compSim (crsCommitSim F d) (dummyAdversary 2 _ _))
        Finset.univ crsCommitProbeEnv κ) z 7).eval 0 := by
  simpa [crsCommitPushError] using closeTo_run_crsCommit_typedPush F d (dummyAdversary 2 _ _)
    Finset.univ crsCommitProbeEnv κ z (crsCommitProbeEnv_isExtQueryBounded κ z)
    (Machine.isExtQueryBounded_id _) (fuel₁ := 5) (fuel₂ := 7) (by decide) (by decide)

-- At real fuel `4`, even the bound `1 / 2` fails for one-call environments.
private example (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (crsCommitProtocol F d) (dummyAdversary 2 _ _) fun _ _ => 4)
      (ucTypedPushGame fcom.toProtocol (crsCommitSim F d) fun _ _ => 7) ucWithinCalls
      fun _ _ => 1 / 2 :=
  not_crsCommit_typedPush_indistinguishableWithin_four F d (κ := 0) (by decide)
    (by norm_num)

-- Interacting, input-reading strict-PPT witness at every static corruption set: commits
-- `z.headD false` via party `0`, reads the channel commitment, and compares its encoding to
-- `z.tail` at fuel `13 = ucPullBridgeFuel 2 2`.
private example (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) (hddh : F.DDH fun n => PMF.pure (d n))
    (C : Finset (Fin 2)) :
    let Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR) := fun _ z => do
      let _ ← ProbOracleComp.query (Sum.inl (0, .commit (z.headD false)))
      let r ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl PlainNetQ.readCommit)))
      pure (decide (crsCommitRealNetPort.reply r = z.tail))
    UC.Computational.Close
      (fun κ z => exec (ucTypedPushSystem (crsCommitProtocol F d) (dummyAdversary 2 _ _) C Z κ)
        z 13)
      (fun κ z => exec (ucTypedPushSystem fcom.toProtocol (crsCommitSim F d) C Z κ) z 13) := by
  intro Z
  let iE := WordInterface.exec fcomPartyPort crsCommitRealNetPort
  have haux : ComputableInPolyTime EnvParam.aux encEnvParam encBits := by fun_prop
  have hq (q) := iE.isOraclePPTOn_lowerWith_query (input := encEnvParam) (query := fun _ => q)
    (limit := EnvParam.replyBound) (.const _) (.const _) (by fun_prop)
  have h1 := IsOraclePPTOn.cond ((ComputableInPolyTime.headD false).comp haux)
    (hq (.inl (0, .commit true))) (hq (.inl (0, .commit false)))
  have h2 := (hq (.inr (.inr (.inl .readCommit)))).map_with
    (f := fun e w => decide (w = e.aux.tail)) ((ComputableInPolyTime.snd _ _).decide_eq'
      (ComputableInPolyTime.bitsTail.comp (haux.comp (.fst _ _))))
  have h12 {g} (hg : IsOraclePPTOn encEnvParam encBool g) :=
    h1.bind_with (second := fun e _ => g e) (hg.preprocess (.fst _ _))
  have hZ : Z.IsPPT fcomPartyPort crsCommitRealNetPort := (h12 h2).congr fun e _ o s =>
    congrArg (fun p => ProbOracleComp.runWith o p s) <| by
      rcases e with ⟨_, _, _ | ⟨_ | _, _⟩⟩ <;>
        simp only [Z, Function.comp_apply, List.headD, ↓reduceIte, Bool.false_eq_true,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, ProbOracleComp.lowerWith_bind,
          ProbOracleComp.lowerWith_pure] <;> rfl
  exact (crsCommit_typedPush_dummy_execCut_of_ddh F hd hddh C hZ (bZ := fun _ _ => 2)
    (fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0) fun _ _ => by decide).2

end Cslib.Crypto.Protocols.UC.TypedPush
