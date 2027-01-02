/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Mathlib.Data.Finset.Card
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform

/-!
# Verifiable Distributed Aggregation Functions (VDAF)

Intermediate formalization of the abstract syntax, execution semantics, and information-theoretic
security definitions for Verifiable Distributed Aggregation Functions (VDAFs), motivated by the
IRTF CFRG Internet-Draft `draft-irtf-cfrg-vdaf` (background context only; locator not verified;
tracking issue `#18077`):

* `Cslib.Crypto.Protocols.VDAF`: an `s`-aggregator VDAF parameterized by its protocol data types,
  verification-key sampler `sampleVerifyKey`, probabilistic client sharding algorithm `shard`,
  preparation lifecycle (`prepInit`, `prepSharesToPrep`, `prepNext`, `prepRounds`), per-aggregator
  `aggregate`, and collector `unshard`.
* Execution semantics: `sequenceFin` (with `O(s)` materialized `@[csimp]` backend
  `sequenceFinImpl`), `runPrepSteps`, `runPrep`, `runHonestBatch`, `realBatchView`, and
  `realMixedBatchView` execute preparation, full honest batch aggregation, and the joint view
  observed by a static semi-honest coalition `I : Finset (Fin s)` together with all aggregators'
  final aggregate shares (both on honest-client-only batches and on mixed batches combining honest
  reports with arbitrary adversary-supplied `ClientSubmission`s).
* Security notions:
  - `VDAF.IsCorrect`: honest sharding, preparation, aggregation, and unsharding of valid reports
    recovers the target aggregate function `aggFn` with exact probability `1`.
  - `VDAF.IsSingleReportPrepRobust`: single-report non-adaptive preparation-only robustness against
    arbitrary malformed client submissions, bounding aggregator disagreement (`disagreementGame`)
    and acceptance of submissions violating a nonce-aware `validReport` (`invalidAcceptGame`) by
    `ε : ℝ≥0`. This component predicate omits correctness, aggregation refinement, and multi-report
    shared-key adaptive soundness (`#18077`).
  - `VDAF.HasBatchRefinement`: one-shot per-`AggParam` aggregation-integrity / refinement property
    tying every accepted batch of `validReport`-satisfying `ClientSubmission`s under a single
    `aggParam` through `aggregate` and `unshard` to `some (aggFn aggParam ...)` on valid refined
    measurements (with `refine` parameterized by `AggParam`, enforcing no cross-`AggParam`
    consistency).
  - `VDAF.IsSingleReportRobust`: combines `IsCorrect`, `IsSingleReportPrepRobust`, and
    `HasBatchRefinement` for single-report fresh-`vk` non-adaptive submissions (ruling out
    reject-all schemes, while still falling short of multi-report shared-`vk` adaptive soundness).
  - `VDAF.IsAdaptiveRobust`: one-shot single-`AggParam`-per-nonce multi-report adaptive shared-`vk`
    VDAF robustness for up to `Q` oracle queries (`PrepOracleQuery.prep` and
    `PrepOracleQuery.aggregate`) to `adaptivePrepOracle` (`adaptivePrepRobustGame`), combining
    `IsCorrect`, nonce-space capacity for `Q` distinct nonces, the adaptive `Q`-query preparation
    and collector-`AggShare` bound, and `HasBatchRefinement` (ruling out reject-all schemes as well
    as `vk`-leaking schemes that leak `vk` either in preparation transcripts or through `AggShare`).
  - `VDAF.IsStaticSemiHonestHonestClientTPrivate`: one-shot single-batch static semi-honest
    `t`-privacy (view simulatability alone) over honestly sharded batches (`realBatchView`) for any
    coalition `I` of at most `t` corrupted aggregators together with all aggregators' final
    aggregate shares and full preparation transcripts (including shares emitted prior to partial
    aborts). This intermediate predicate assumes honest clients only (excluding malicious-client
    mixed batches) and semi-honest aggregators (excluding malicious aggregators injecting crafted
    preparation shares/messages), and does not assert `IsCorrect`.
  - `VDAF.IsStaticSemiHonestMixedBatchTPrivate`: one-shot single-batch static semi-honest
    `t`-privacy over mixed batches (`realMixedBatchView`) combining honest client `Report`s and
    arbitrary adversary-supplied `ClientSubmission`s, ruling out malicious-client share-dump
    attacks while still targeting static semi-honest (not malicious) aggregators and single-batch
    single-`AggParam` execution. Implies `IsStaticSemiHonestHonestClientTPrivate`.
  - `VDAF.IsStaticSemiHonestSecure`: combined static semi-honest VDAF security bundling
    `IsAdaptiveRobust` (including `IsCorrect` and `HasBatchRefinement`) with
    `IsStaticSemiHonestMixedBatchTPrivate`.

## Scope

This module is an intermediate interface and information-theoretic security layer (`#18077`); no
primary-source draft revision, section/page locators, or `CslibFrontierResults/` entries are
claimed, and `draft-irtf-cfrg-vdaf` is cited only as background context (locator not verified).
Two explicit scope boundaries apply across all predicates in this file:

* **Static semi-honest aggregator corruption model for privacy:** both
  `IsStaticSemiHonestHonestClientTPrivate` and `IsStaticSemiHonestMixedBatchTPrivate` (and
  `IsStaticSemiHonestSecure`) execute `prepInit`, `prepSharesToPrep`, `prepNext`, and `aggregate`
  honestly under a statically chosen coalition `I`; malicious-aggregator interactive privacy (where
  corrupted aggregators inject crafted `PrepShare` or `PrepMessage` values) remains open under
  `#18077` (separated by a witness below).
* **One-shot single-`AggParam`-per-report/nonce and single-batch semantics:** `HasBatchRefinement`
  passes `AggParam` to `refine` (enforcing no cross-`AggParam` consistency on a single submission),
  `adaptivePrepOracle` deduplicates `usedNonces` globally by `Nonce` (permitting at most one
  `AggParam` per nonce, matching `IsAdaptiveRobust.of_perNonceUniform`'s `Nonce → K` key model),
  and both privacy predicates evaluate a single `AggParam` per fresh `v.shard` call (multi-batch
  shared-`vk` privacy and multi-`AggParam` VDAFs such as `Poplar1` remain open under `#18077`;
  cross-`AggParam` equivocation and leakage under `AggParam = Bool` are witnessed below).

Computational PPT/XOF reductions and full CFRG `Prio3` / `Poplar1` instantiations remain open under
`#18077`.

## Main definitions

* `Cslib.Crypto.Protocols.VDAF.sequenceFin`, `Cslib.Crypto.Protocols.VDAF.sequenceFinImpl`:
  finite-tuple option sequencing and its `O(s)` `Vector`-backed compiler backend.
* `Cslib.Crypto.Protocols.VDAF.ShardOutput`, `Cslib.Crypto.Protocols.VDAF.PrepInitOutput`,
  `Cslib.Crypto.Protocols.VDAF.PrepStep`, `Cslib.Crypto.Protocols.VDAF.PrepRound`,
  `Cslib.Crypto.Protocols.VDAF.PrepTranscript`, `Cslib.Crypto.Protocols.VDAF.Report`,
  `Cslib.Crypto.Protocols.VDAF.ClientSubmission`,
  `Cslib.Crypto.Protocols.VDAF.PrepOracleQuery`,
  `Cslib.Crypto.Protocols.VDAF.PrepOracleResponse`,
  `Cslib.Crypto.Protocols.VDAF.PrepOracleState`,
  `Cslib.Crypto.Protocols.VDAF.PrepOracleSpec`,
  `Cslib.Crypto.Protocols.VDAF.ReportCoalitionView`,
  `Cslib.Crypto.Protocols.VDAF.BatchCoalitionView`: structured VDAF protocol records.
* `Cslib.Crypto.Protocols.VDAF`: abstract `s`-aggregator VDAF interface (`shard`, `prepInit`,
  `prepSharesToPrep`, `prepNext`, `aggregate`, `unshard`).
* `Cslib.Crypto.Protocols.VDAF.runPrep`, `Cslib.Crypto.Protocols.VDAF.runSubmissionsOutShares`,
  `Cslib.Crypto.Protocols.VDAF.runHonestBatch`, `Cslib.Crypto.Protocols.VDAF.runMixedBatchPrep`,
  `Cslib.Crypto.Protocols.VDAF.realBatchView`, `Cslib.Crypto.Protocols.VDAF.realMixedBatchView`,
  `Cslib.Crypto.Protocols.VDAF.prepQueryBad`, `Cslib.Crypto.Protocols.VDAF.adaptivePrepOracle`:
  preparation, batch submission output collection, end-to-end honest batch execution, honest and
  mixed coalition view experiments, per-query bad-event indicator, and the adaptive shared-key
  preparation-and-aggregation oracle.
* `Cslib.Crypto.Protocols.VDAF.disagreementGame`,
  `Cslib.Crypto.Protocols.VDAF.invalidAcceptGame`,
  `Cslib.Crypto.Protocols.VDAF.adaptivePrepRobustGame`: single-report and adaptive multi-report
  robustness games.
* `Cslib.Crypto.Protocols.VDAF.IsCorrect`, `Cslib.Crypto.Protocols.VDAF.IsSingleReportPrepRobust`,
  `Cslib.Crypto.Protocols.VDAF.HasBatchRefinement`,
  `Cslib.Crypto.Protocols.VDAF.IsSingleReportRobust`,
  `Cslib.Crypto.Protocols.VDAF.IsAdaptiveRobust`,
  `Cslib.Crypto.Protocols.VDAF.IsStaticSemiHonestHonestClientTPrivate`,
  `Cslib.Crypto.Protocols.VDAF.IsStaticSemiHonestMixedBatchTPrivate`,
  `Cslib.Crypto.Protocols.VDAF.IsStaticSemiHonestSecure`: VDAF correctness, robustness, static
  semi-honest `t`-privacy (honest-client and mixed-batch), and combined static semi-honest security
  predicates.

## Main results

* `Cslib.Crypto.Protocols.VDAF.sequenceFin_eq_some_iff`,
  `Cslib.Crypto.Protocols.VDAF.sequenceFin_eq_sequenceFinImpl`: characterization of option
  sequencing over `Fin s` and `@[csimp]` equivalence with its linear-time `Vector`-backed backend.
* `Cslib.Crypto.Protocols.VDAF.prepQueryBad_succProbability_le`: union bound on the single-query
  bad-event probability from disagreement and invalid-acceptance bounds.
* `Cslib.Crypto.Protocols.VDAF.IsAdaptiveRobust.toSingleReportRobust`: adaptive multi-report
  robustness for `Q ≥ 1` queries implies single-report robustness with the same error.
* `Cslib.Crypto.Protocols.VDAF.IsAdaptiveRobust.of_perNonceUniform`: any correct, batch-refining
  VDAF with uniform per-nonce independent verification keys `Nonce → K` whose preparation depends
  only on `vk nonce` lifts single-report error bounds `(εd, εi)` to `Q`-query adaptive multi-report
  robustness (with both preparation and `AggShare` oracle access) with error `Q * (εd + εi)`.
* `Cslib.Crypto.Protocols.VDAF.IsStaticSemiHonestMixedBatchTPrivate.toHonestClient`: mixed-batch
  static semi-honest `t`-privacy implies honest-client-only static semi-honest `t`-privacy.
* `Cslib.Crypto.Protocols.VDAF.IsStaticSemiHonestHonestClientTPrivate.exists_sim_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.VDAF.IsStaticSemiHonestMixedBatchTPrivate.exists_sim_advantage_eq_zero`:
  exact static semi-honest `t`-privacy implies zero distinguishing advantage against the simulator
  for every Boolean distinguisher.

## References

* R. Barnes, D. Cook, C. Patton, P. Schoppmann,
  *Verifiable Distributed Aggregation Functions* (`draft-irtf-cfrg-vdaf`, background context;
  locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols

open Cslib.Crypto Cslib.Probability
open scoped NNReal

namespace VDAF

/-- Sequence a finite tuple of optional values into an optional tuple, returning `none` if any
coordinate is `none`. -/
@[expose] def sequenceFin {α : Type} : {s : ℕ} → (Fin s → Option α) → Option (Fin s → α)
  | 0, _ => some Fin.elim0
  | _ + 1, f => do
      let a ← f 0
      let rest ← sequenceFin (fun i => f i.succ)
      pure (Fin.cons a rest)

/-- `sequenceFin f = some g` holds if and only if every coordinate `f i` equals `some (g i)`. -/
theorem sequenceFin_eq_some_iff {α : Type} :
    ∀ {s : ℕ} (f : Fin s → Option α) (g : Fin s → α),
      sequenceFin f = some g ↔ ∀ i : Fin s, f i = some (g i)
  | 0, _, _ => by
      simp only [sequenceFin, Option.some.injEq]
      exact ⟨fun _ i => Fin.elim0 i, fun _ => funext fun i => Fin.elim0 i⟩
  | s + 1, f, g => by
      constructor
      · intro h
        simp only [sequenceFin, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at h
        rcases h with ⟨a, ha, rest, hrest, rfl⟩
        have htail := (sequenceFin_eq_some_iff (fun i => f i.succ) rest).mp hrest
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa only [Fin.cons_zero] using ha
        · intro j
          simpa only [Fin.cons_succ] using htail j
      · intro h
        have h0 : f 0 = some (g 0) := h 0
        have htail : sequenceFin (fun i => f i.succ) = some (fun i => g i.succ) :=
          (sequenceFin_eq_some_iff (fun i => f i.succ) (fun i => g i.succ)).mpr
            (fun i => h i.succ)
        simp only [sequenceFin, Option.bind_eq_bind, h0, Option.bind_some, htail,
          Option.pure_def, Option.some.injEq]
        funext i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]
        · intro j
          simp only [Fin.cons_succ]

/-- Applying `sequenceFin` to a tuple of `some` values returns the underlying function. -/
@[simp] theorem sequenceFin_some {α : Type} {s : ℕ} (g : Fin s → α) :
    sequenceFin (fun i => some (g i)) = some g :=
  (sequenceFin_eq_some_iff _ _).mpr fun _ => rfl

private def sequenceFinLoop {α : Type} {s : ℕ} (f : Fin s → Option α) :
    (rem off : ℕ) → off + rem = s → Array α → Option (Array α)
  | 0, _, _, acc => some acc
  | rem + 1, off, h, acc =>
      match f ⟨off, by omega⟩ with
      | none => none
      | some a => sequenceFinLoop f rem (off + 1) (by omega) (acc.push a)

private theorem sequenceFinLoop_spec {α : Type} {s : ℕ} (f : Fin s → Option α) :
    ∀ (rem off : ℕ) (h : off + rem = s) (acc : Array α),
      match sequenceFinLoop f rem off h acc with
      | none => sequenceFin (fun j : Fin rem => f ⟨off + j.val, by omega⟩) = none
      | some arr =>
          arr.size = acc.size + rem ∧
          (∀ k < acc.size, arr[k]? = acc[k]?) ∧
          ∃ g : Fin rem → α,
            sequenceFin (fun j : Fin rem => f ⟨off + j.val, by omega⟩) = some g ∧
            ∀ j : Fin rem, arr[acc.size + j.val]? = some (g j)
  | 0, _, _, acc =>
      ⟨Nat.add_zero _, fun _ _ => rfl, Fin.elim0, rfl, fun j => j.elim0⟩
  | rem + 1, off, h, acc => by
      have h0 : (⟨off + (0 : Fin (rem + 1)).val, by omega⟩ : Fin s) = ⟨off, by omega⟩ :=
        Fin.ext (Nat.add_zero off)
      cases hf : f ⟨off, by omega⟩ with
      | none =>
          dsimp only [sequenceFinLoop]
          rw [hf]
          dsimp only [sequenceFin]
          rw [h0, hf]
          rfl
      | some a =>
          have htail : (fun j : Fin rem => f ⟨off + 1 + j.val, by omega⟩) =
              fun j : Fin rem => f ⟨off + j.succ.val, by omega⟩ :=
            funext fun j => congrArg f (Fin.ext (by dsimp only [Fin.val_succ]; omega))
          have ih := sequenceFinLoop_spec f rem (off + 1) (by omega) (acc.push a)
          dsimp only [sequenceFinLoop]
          rw [hf]
          dsimp only
          cases hloop : sequenceFinLoop f rem (off + 1) (by omega) (acc.push a) with
          | none =>
              rw [hloop, htail] at ih
              dsimp only [sequenceFin]
              rw [h0, hf]
              change (sequenceFin fun j : Fin rem =>
                f ⟨off + j.succ.val, by omega⟩).bind _ = none
              rw [ih]
              rfl
          | some arr =>
              rw [hloop, htail] at ih
              rcases ih with ⟨hsz, hpre, g, hg, hsuf⟩
              refine ⟨?_, fun k hk => ?_, Fin.cons a g, ?_, ?_⟩
              · rw [hsz, Array.size_push]
                omega
              · have hkp : k < (acc.push a).size := by
                  rw [Array.size_push]
                  omega
                rw [hpre k hkp]
                simp only [Array.getElem?_push, Nat.ne_of_lt hk, ↓reduceIte]
              · dsimp only [sequenceFin]
                rw [h0, hf]
                change (sequenceFin fun j : Fin rem =>
                  f ⟨off + j.succ.val, by omega⟩).bind _ = _
                rw [hg]
                rfl
              · intro j
                refine Fin.cases ?_ (fun j' => ?_) j
                · dsimp only [Fin.val_zero, Nat.add_zero]
                  have hlt : acc.size < (acc.push a).size := by
                    rw [Array.size_push]
                    omega
                  rw [hpre acc.size hlt]
                  simp only [Array.getElem?_push, ↓reduceIte, Fin.cons_zero]
                · have hidx : acc.size + j'.succ.val = (acc.push a).size + j'.val := by
                    rw [Array.size_push, Fin.val_succ]
                    omega
                  rw [hidx, hsuf j', Fin.cons_succ]

/-- Materialized `Vector`-backed compiler implementation of `sequenceFin`, collecting all `s`
optional coordinates in `O(s)` steps with `O(1)` lookup per coordinate. -/
def sequenceFinImpl {α : Type} {s : ℕ} (f : Fin s → Option α) : Option (Fin s → α) :=
  match h : sequenceFinLoop f s 0 (Nat.zero_add s) (Array.emptyWithCapacity s) with
  | none => none
  | some arr =>
      have hsz : arr.size = s := by
        have hspec := sequenceFinLoop_spec f s 0 (Nat.zero_add s) (Array.emptyWithCapacity s)
        have hemp : (Array.emptyWithCapacity s : Array α).size = 0 := rfl
        rw [h] at hspec
        have h1 := hspec.1
        rw [hemp, Nat.zero_add] at h1
        exact h1
      some (Vector.mk arr hsz).get

/-- Compiled code replaces `sequenceFin` with `sequenceFinImpl`, avoiding exponential `Fin.cons`
lookup traversal. -/
@[csimp] theorem sequenceFin_eq_sequenceFinImpl : @sequenceFin = @sequenceFinImpl := by
  funext α s f
  dsimp only [sequenceFinImpl]
  have hspec := sequenceFinLoop_spec f s 0 (Nat.zero_add s) (Array.emptyWithCapacity s)
  have hf : (fun j : Fin s => f ⟨0 + j.val, by omega⟩) = f :=
    funext fun j => congrArg f (Fin.ext (Nat.zero_add j.val))
  rw [hf] at hspec
  split
  · rename_i hnone
    rw [hnone] at hspec
    exact hspec
  · rename_i arr hsome
    rw [hsome] at hspec
    rcases hspec with ⟨hsz, _, g, hg, hget⟩
    rw [hg, Option.some.injEq]
    funext i
    have hemp : (Array.emptyWithCapacity s : Array α).size = 0 := rfl
    have hsz' : arr.size = s := by
      rw [hemp, Nat.zero_add] at hsz
      exact hsz
    have hi := hget i
    rw [hemp, Nat.zero_add, Array.getElem?_eq_getElem (hsz'.symm ▸ i.isLt)] at hi
    exact (Option.some.inj hi).symm

/-- Output of a client's `shard` invocation: a broadcast public share and one private input share
per aggregator. -/
structure ShardOutput (PublicShare InputShare : Type) (s : ℕ) where
  /-- Public share broadcast to all aggregators. -/
  publicShare : PublicShare
  /-- Private input shares, one per aggregator. -/
  inputShares : Fin s → InputShare

/-- Output of a single aggregator's `prepInit` call: its initial preparation state and first
preparation share. -/
structure PrepInitOutput (PrepState PrepShare : Type) where
  /-- Local preparation state retained for `prepNext`. -/
  state : PrepState
  /-- Preparation share broadcast to peer aggregators. -/
  share : PrepShare

/-- Transition returned by an aggregator's `prepNext` call. -/
inductive PrepStep (PrepState PrepShare OutShare : Type) where
  /-- Continue preparation for another round with updated state and broadcast share. -/
  | continue (state : PrepState) (share : PrepShare)
  /-- Finish preparation and emit the aggregator's output share. -/
  | finish (outShare : OutShare)
  /-- Reject the report as invalid. -/
  | reject

/-- Extract the continuation state and share from a `PrepStep`, or `none` if finished/rejected. -/
@[expose] def PrepStep.toContinue? {PrepState PrepShare OutShare : Type} :
    PrepStep PrepState PrepShare OutShare → Option (PrepInitOutput PrepState PrepShare)
  | .continue st sh => some ⟨st, sh⟩
  | .finish _ => none
  | .reject => none

/-- Extract the output share from a `PrepStep`, or `none` if continuing/rejected. -/
@[expose] def PrepStep.toFinish? {PrepState PrepShare OutShare : Type} :
    PrepStep PrepState PrepShare OutShare → Option OutShare
  | .finish out => some out
  | .continue _ _ => none
  | .reject => none

/-- Broadcast transcript of one preparation round: each aggregator's optional `PrepShare` (`none`
if that aggregator aborted before emitting a share in this round) together with the combined
`PrepMessage` produced by `prepSharesToPrep` (if all aggregators emitted shares and
`prepSharesToPrep` succeeded). -/
structure PrepRound (PrepShare PrepMessage : Type) (s : ℕ) where
  /-- Per-aggregator preparation shares emitted in this round (`none` if that aggregator did not
  emit a share). -/
  shares : Fin s → Option PrepShare
  /-- Combined preparation message returned by `prepSharesToPrep`, or `none` on failure or partial
  abort. -/
  message : Option PrepMessage

/-- Trailing preparation round recording any `.continue` shares emitted by aggregators when
preparation terminates (at the round limit or because another aggregator finished or rejected), or
`[]` if no aggregator returned `.continue`. -/
@[expose] def trailingContinueRounds {PrepState PrepShare PrepMessage OutShare : Type} {s : ℕ}
    (steps : Fin s → PrepStep PrepState PrepShare OutShare) :
    List (PrepRound PrepShare PrepMessage s) :=
  if ∃ j : Fin s, (steps j).toContinue?.isSome then
    [⟨fun j => (steps j).toContinue?.map PrepInitOutput.share, none⟩]
  else
    []

/-- Full outcome of running preparation on a single report across all `s` aggregators: the list of
round transcripts and each aggregator's optional output share (`none` on rejection). -/
structure PrepTranscript (PrepShare PrepMessage OutShare : Type) (s : ℕ) where
  /-- Broadcast round transcripts in execution order. -/
  rounds : List (PrepRound PrepShare PrepMessage s)
  /-- Per-aggregator preparation output (`some out` on acceptance, `none` on rejection). -/
  outShares : Fin s → Option OutShare

/-- `true` iff every aggregator accepted and produced an output share. -/
@[expose] def PrepTranscript.allAccepted {PrepShare PrepMessage OutShare : Type} {s : ℕ}
    (tr : PrepTranscript PrepShare PrepMessage OutShare s) : Bool :=
  decide (∀ j : Fin s, (tr.outShares j).isSome)

/-- `true` iff at least one aggregator accepted and produced an output share. -/
@[expose] def PrepTranscript.anyAccepted {PrepShare PrepMessage OutShare : Type} {s : ℕ}
    (tr : PrepTranscript PrepShare PrepMessage OutShare s) : Bool :=
  decide (∃ j : Fin s, (tr.outShares j).isSome)

/-- `true` iff all aggregators agree on acceptance versus rejection. -/
@[expose] def PrepTranscript.consistent {PrepShare PrepMessage OutShare : Type} {s : ℕ}
    (tr : PrepTranscript PrepShare PrepMessage OutShare s) : Bool :=
  tr.allAccepted || !tr.anyAccepted

/-- A single client report input consisting of a measurement and its per-report nonce. -/
structure Report (Measurement Nonce : Type) where
  /-- The client's private measurement. -/
  measurement : Measurement
  /-- Public per-report nonce. -/
  nonce : Nonce

/-- A single (possibly malformed) client submission to preparation: a nonce, a broadcast public
share, and one input share per aggregator. -/
structure ClientSubmission (Nonce PublicShare InputShare : Type) (s : ℕ) where
  /-- Public per-report nonce. -/
  nonce : Nonce
  /-- Broadcast public share. -/
  publicShare : PublicShare
  /-- Input shares delivered to the `s` aggregators. -/
  inputShares : Fin s → InputShare

/-- A single query submitted to the adaptive multi-report VDAF robustness oracle: either a
preparation query for a (possibly malformed) client submission under `aggParam`, or a collector
aggregation query requesting all `s` aggregators' `AggShare`s over previously accepted reports
matching `(aggParam, nonce)` for each `nonce ∈ nonces`. -/
inductive PrepOracleQuery (AggParam Nonce PublicShare InputShare : Type) (s : ℕ) where
  /-- Prepare a single (possibly malformed) client submission under the task verification key. -/
  | prep (aggParam : AggParam) (submission : ClientSubmission Nonce PublicShare InputShare s)
  /-- Request each aggregator's `AggShare` (`v.aggregate aggParam`) over previously accepted output
  shares for `(nonce, aggParam)` along `nonces` (requiring distinct nonces). -/
  | aggregate (aggParam : AggParam) (nonces : List Nonce)

/-- Public response returned by the adaptive VDAF preparation oracle on a fresh-nonce preparation
query: the broadcast preparation round transcripts and each aggregator's acceptance bit (without
exposing raw private output shares). -/
structure PrepOracleResponse (PrepShare PrepMessage : Type) (s : ℕ) where
  /-- Broadcast preparation round transcripts emitted during preparation. -/
  rounds : List (PrepRound PrepShare PrepMessage s)
  /-- Per-aggregator acceptance indicator (`true` iff aggregator `j` produced an output share). -/
  accepted : Fin s → Bool

/-- State maintained by the adaptive multi-report VDAF preparation-and-aggregation oracle under a
fixed verification key: previously prepared nonces (enforcing one-shot single-`AggParam`
distinct-nonce queries), accepted per-aggregator output shares indexed by `(nonce, aggParam)` for
collector aggregation queries, and whether any fresh-nonce preparation query has already caused
aggregator disagreement or accepted an invalid submission. -/
structure PrepOracleState (AggParam Nonce OutShare : Type) (s : ℕ) where
  /-- Nonces already submitted to the preparation oracle. -/
  usedNonces : List Nonce
  /-- Accepted per-aggregator output shares recorded for fresh-nonce preparation queries where all
  `s` aggregators accepted, keyed by `(nonce, aggParam)`. -/
  acceptedOutShares : List ((Nonce × AggParam) × (Fin s → OutShare))
  /-- `true` once any fresh-nonce preparation query triggers disagreement or invalid acceptance. -/
  won : Bool

/-- Oracle specification for adaptive multi-report VDAF preparation and collector aggregation
queries: `.prep` returns `none` on duplicate nonces and `some` broadcast transcript plus acceptance
bits on fresh nonces; `.aggregate` returns `some` per-aggregator `AggShare`s when `nonces` are
pairwise distinct and every `(nonce, aggParam)` was previously accepted by all aggregators, and
`none` otherwise. -/
abbrev PrepOracleSpec
    (AggParam Nonce PublicShare InputShare PrepShare PrepMessage AggShare : Type)
    (s : ℕ) : PrepOracleQuery AggParam Nonce PublicShare InputShare s → Type
  | .prep _ _ => Option (PrepOracleResponse PrepShare PrepMessage s)
  | .aggregate _ _ => Option (Fin s → AggShare)

/-- View of a single report observed by a static coalition `I : Finset (Fin s)` of aggregators: the
public share, the coalition's input shares, and the broadcast preparation round transcripts. -/
structure ReportCoalitionView (PublicShare InputShare PrepShare PrepMessage : Type)
    (s : ℕ) (I : Finset (Fin s)) where
  /-- Broadcast public share of the report. -/
  publicShare : PublicShare
  /-- Private input shares received by the corrupted aggregators in `I`. -/
  inputShares : (j : I) → InputShare
  /-- Broadcast preparation shares and messages exchanged during preparation. -/
  prepRounds : List (PrepRound PrepShare PrepMessage s)

/-- Joint batch view observed by a static coalition `I : Finset (Fin s)` of aggregators together
with all aggregators' final aggregate shares (modeling collusion with the collector). -/
structure BatchCoalitionView
    (VerifyKey PublicShare InputShare PrepShare PrepMessage AggShare : Type)
    (s : ℕ) (I : Finset (Fin s)) where
  /-- Shared verification key sampled for the aggregation task. -/
  verifyKey : VerifyKey
  /-- Per-report views observed during sharding and preparation. -/
  reportViews : List (ReportCoalitionView PublicShare InputShare PrepShare PrepMessage s I)
  /-- Final aggregate shares submitted by all `s` aggregators to the collector. -/
  aggShares : Fin s → AggShare

/-- Result of sharding and preparing a batch of honest client reports for a fixed verification key:
the per-report coalition views together with each aggregator's list of accepted output shares. -/
structure BatchPrepTrace
    (PublicShare InputShare PrepShare PrepMessage OutShare : Type)
    (s : ℕ) (I : Finset (Fin s)) where
  /-- Per-report coalition views in report order. -/
  reportViews : List (ReportCoalitionView PublicShare InputShare PrepShare PrepMessage s I)
  /-- Output shares collected by each aggregator (appended whenever that aggregator accepts). -/
  outShares : Fin s → List OutShare
  /-- `true` iff every report in the batch was accepted by all `s` aggregators. -/
  allReportsAccepted : Bool

end VDAF

/-- Abstract `s`-aggregator Verifiable Distributed Aggregation Function (motivated by
`draft-irtf-cfrg-vdaf`, locator not verified) parameterized by its protocol data types. -/
structure VDAF (s : ℕ)
    (Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate : Type) where
  /-- Maximum number of preparation rounds (`1` for `Prio3`). -/
  prepRounds : ℕ
  /-- Sampler for the shared verification key. -/
  sampleVerifyKey : ProbComp VerifyKey
  /-- Probabilistic client sharding algorithm. -/
  shard : Measurement → Nonce → ProbComp (VDAF.ShardOutput PublicShare InputShare s)
  /-- Per-aggregator preparation initialization. -/
  prepInit : VerifyKey → Fin s → AggParam → Nonce → PublicShare → InputShare →
    Option (VDAF.PrepInitOutput PrepState PrepShare)
  /-- Combine all `s` preparation shares into a preparation message. -/
  prepSharesToPrep : AggParam → (Fin s → PrepShare) → Option PrepMessage
  /-- Per-aggregator preparation transition function. -/
  prepNext : PrepState → PrepMessage → VDAF.PrepStep PrepState PrepShare OutShare
  /-- Per-aggregator accumulation of output shares into an aggregate share. -/
  aggregate : AggParam → List OutShare → AggShare
  /-- Collector reconstruction of the final aggregate from all `s` aggregate shares and report
  count. -/
  unshard : AggParam → (Fin s → AggShare) → ℕ → Option Aggregate

namespace VDAF

variable {s : ℕ}
variable {Measurement AggParam VerifyKey Nonce PublicShare InputShare
  PrepState PrepShare PrepMessage OutShare AggShare Aggregate : Type}

/-- Execute up to `fuel` rounds of `prepSharesToPrep` and `prepNext` from initial per-aggregator
states and preparation shares, preserving every broadcast `PrepShare` emitted before termination or
partial abort. -/
@[expose] def runPrepSteps
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate) :
    ℕ → AggParam → (Fin s → PrepState) → (Fin s → PrepShare) →
      PrepTranscript PrepShare PrepMessage OutShare s
  | 0, _, _, shares => ⟨[⟨fun j => some (shares j), none⟩], fun _ => none⟩
  | 1, aggParam, states, shares =>
      let msg? := v.prepSharesToPrep aggParam shares
      let rd : PrepRound PrepShare PrepMessage s := ⟨fun j => some (shares j), msg?⟩
      match msg? with
      | none => ⟨[rd], fun _ => none⟩
      | some msg =>
          let steps := fun j => v.prepNext (states j) msg
          ⟨rd :: trailingContinueRounds steps, fun j => (steps j).toFinish?⟩
  | k + 2, aggParam, states, shares =>
      let msg? := v.prepSharesToPrep aggParam shares
      let rd : PrepRound PrepShare PrepMessage s := ⟨fun j => some (shares j), msg?⟩
      match msg? with
      | none => ⟨[rd], fun _ => none⟩
      | some msg =>
          let steps := fun j => v.prepNext (states j) msg
          match sequenceFin (fun j => (steps j).toContinue?) with
          | some nexts =>
              let tail := v.runPrepSteps (k + 1) aggParam
                (fun j => (nexts j).state) (fun j => (nexts j).share)
              ⟨rd :: tail.rounds, tail.outShares⟩
          | none =>
              ⟨rd :: trailingContinueRounds steps, fun j => (steps j).toFinish?⟩

/-- Run full preparation across all `s` aggregators on a report `(pubShare, inShares)`, retaining
any `PrepShare`s emitted by non-failing aggregators even when another aggregator aborts in
`prepInit` or `prepNext`. -/
@[expose] def runPrep
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (vk : VerifyKey) (aggParam : AggParam) (nonce : Nonce)
    (pubShare : PublicShare) (inShares : Fin s → InputShare) :
    PrepTranscript PrepShare PrepMessage OutShare s :=
  let inits? := fun j => v.prepInit vk j aggParam nonce pubShare (inShares j)
  match sequenceFin inits? with
  | none => ⟨[⟨fun j => (inits? j).map PrepInitOutput.share, none⟩], fun _ => none⟩
  | some inits =>
      v.runPrepSteps v.prepRounds aggParam (fun j => (inits j).state) (fun j => (inits j).share)

/-- Run preparation on a batch of client submissions under `(vk, aggParam)` and collect each
aggregator's accepted output shares in submission order, returning `none` if any aggregator rejects
any submission. -/
@[expose] def runSubmissionsOutShares
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (vk : VerifyKey) (aggParam : AggParam) :
    List (ClientSubmission Nonce PublicShare InputShare s) → Option (Fin s → List OutShare)
  | [] => some (fun _ => [])
  | sub :: rest => do
      let outs ← sequenceFin
        (v.runPrep vk aggParam sub.nonce sub.publicShare sub.inputShares).outShares
      let tail ← v.runSubmissionsOutShares vk aggParam rest
      pure (fun j => outs j :: tail j)

/-- Shard and prepare a list of honest client reports under a fixed verification key `vk`,
recording both the coalition `I`'s report views and each aggregator's accepted output shares. -/
@[expose] def runBatchPrep
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin s)) (vk : VerifyKey) (aggParam : AggParam) :
    List (Report Measurement Nonce) →
      ProbComp (BatchPrepTrace PublicShare InputShare PrepShare PrepMessage OutShare s I)
  | [] => pure ⟨[], fun _ => [], true⟩
  | rep :: rest => do
      let sh ← v.shard rep.measurement rep.nonce
      let tr := v.runPrep vk aggParam rep.nonce sh.publicShare sh.inputShares
      let tail ← v.runBatchPrep I vk aggParam rest
      let rv : ReportCoalitionView PublicShare InputShare PrepShare PrepMessage s I :=
        ⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩
      let outs : Fin s → List OutShare := fun j =>
        match tr.outShares j with
        | some out => out :: tail.outShares j
        | none => tail.outShares j
      pure ⟨rv :: tail.reportViews, outs, tr.allAccepted && tail.allReportsAccepted⟩

/-- Shard honest client reports and prepare a mixed batch of honest `Report`s and arbitrary
adversary-supplied `ClientSubmission`s under a fixed verification key `vk` and single `aggParam`,
recording both the coalition `I`'s report views and each aggregator's accepted output shares. -/
@[expose] def runMixedBatchPrep
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin s)) (vk : VerifyKey) (aggParam : AggParam) :
    List (Report Measurement Nonce ⊕ ClientSubmission Nonce PublicShare InputShare s) →
      ProbComp (BatchPrepTrace PublicShare InputShare PrepShare PrepMessage OutShare s I)
  | [] => pure ⟨[], fun _ => [], true⟩
  | .inl rep :: rest => do
      let sh ← v.shard rep.measurement rep.nonce
      let tr := v.runPrep vk aggParam rep.nonce sh.publicShare sh.inputShares
      let tail ← v.runMixedBatchPrep I vk aggParam rest
      let rv : ReportCoalitionView PublicShare InputShare PrepShare PrepMessage s I :=
        ⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩
      let outs : Fin s → List OutShare := fun j =>
        match tr.outShares j with
        | some out => out :: tail.outShares j
        | none => tail.outShares j
      pure ⟨rv :: tail.reportViews, outs, tr.allAccepted && tail.allReportsAccepted⟩
  | .inr sub :: rest => do
      let tr := v.runPrep vk aggParam sub.nonce sub.publicShare sub.inputShares
      let tail ← v.runMixedBatchPrep I vk aggParam rest
      let rv : ReportCoalitionView PublicShare InputShare PrepShare PrepMessage s I :=
        ⟨sub.publicShare, I.restrict sub.inputShares, tr.rounds⟩
      let outs : Fin s → List OutShare := fun j =>
        match tr.outShares j with
        | some out => out :: tail.outShares j
        | none => tail.outShares j
      pure ⟨rv :: tail.reportViews, outs, tr.allAccepted && tail.allReportsAccepted⟩

/-- Full honest end-to-end VDAF execution on a batch of client reports: sample `vk`, shard and
prepare each report, accumulate each aggregator's output shares via `aggregate`, and combine via
`unshard` (returning `none` if any report failed preparation). -/
@[expose] def runHonestBatch
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (aggParam : AggParam) (reports : List (Report Measurement Nonce)) :
    ProbComp (Option Aggregate) := do
  let vk ← v.sampleVerifyKey
  let trace ← v.runBatchPrep ∅ vk aggParam reports
  if trace.allReportsAccepted then
    pure (v.unshard aggParam (fun j => v.aggregate aggParam (trace.outShares j)) reports.length)
  else
    pure none

/-- Exact VDAF correctness: on any batch of valid reports, honest sharding, preparation,
aggregation, and unsharding recovers `aggFn` with probability `1`. -/
@[expose] def IsCorrect
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate) : Prop :=
  ∀ (aggParam : AggParam) (reports : List (Report Measurement Nonce)),
    (∀ r ∈ reports, valid aggParam r.measurement) →
    ProbComp.eval (v.runHonestBatch aggParam reports) =
      PMF.pure (some (aggFn aggParam (reports.map Report.measurement)))

/-- Boolean game testing whether a client submission causes honest aggregators to disagree on
acceptance versus rejection during preparation. -/
@[expose] noncomputable def disagreementGame
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (aggParam : AggParam) (nonce : Nonce)
    (pubShare : PublicShare) (inShares : Fin s → InputShare) : Game :=
  ProbComp.eval do
    let vk ← v.sampleVerifyKey
    pure !(v.runPrep vk aggParam nonce pubShare inShares).consistent

/-- Boolean game testing whether a client submission is accepted by at least one honest aggregator
during preparation. -/
@[expose] noncomputable def invalidAcceptGame
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (aggParam : AggParam) (nonce : Nonce)
    (pubShare : PublicShare) (inShares : Fin s → InputShare) : Game :=
  ProbComp.eval do
    let vk ← v.sampleVerifyKey
    pure (v.runPrep vk aggParam nonce pubShare inShares).anyAccepted

/-- Intermediate single-report non-adaptive preparation-only robustness predicate (`#18077`),
falling short of full VDAF robustness (`draft-irtf-cfrg-vdaf`, locator not verified) in three ways:
it does not require `IsCorrect` (so an abort-all scheme passes vacuously), it does not constrain
how accepted output shares aggregate/unshard to `aggFn` on valid measurements (see
`HasBatchRefinement` and `IsSingleReportRobust`), and its games draw a fresh `sampleVerifyKey` per
single non-adaptive submission rather than modeling multi-report adaptive batches under a shared
verification key (see `IsAdaptiveRobust`).

Against any client submission `(aggParam, nonce, pubShare, inShares)`:
1. Honest aggregators disagree on acceptance with probability at most `ε`.
2. Any submission violating `validReport aggParam nonce pubShare inShares` is accepted by at least
   one honest aggregator with probability at most `ε`. -/
structure IsSingleReportPrepRobust
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (ε : ℝ≥0) : Prop where
  /-- Probability that honest aggregators disagree on acceptance is at most `ε`. -/
  disagreement_le : ∀ aggParam nonce pubShare inShares,
    Game.succProbability (v.disagreementGame aggParam nonce pubShare inShares) ≤ ε
  /-- Probability that any honest aggregator accepts an invalid submission is at most `ε`. -/
  invalidAccept_le : ∀ aggParam nonce pubShare inShares,
    ¬ validReport aggParam nonce pubShare inShares →
    Game.succProbability (v.invalidAcceptGame aggParam nonce pubShare inShares) ≤ ε

/-- One-shot single-`AggParam` batch aggregation-integrity / refinement property for a VDAF relative
to `validReport` and a per-`AggParam`, per-submission refinement map `refine`:
1. Every submission satisfying `validReport` refines to a `valid` measurement.
2. Under every verification key `vk` in the support of `v.sampleVerifyKey`, whenever every
   submission in a batch `subs` satisfies `validReport` and all aggregators accept every submission
   in `subs` (collecting output shares `outLists`), aggregating and unsharding `outLists` recovers
   `some (aggFn aggParam ...)` applied to the refined measurements.

Scope note: because `refine` takes `aggParam` as an argument, this predicate captures one-shot
single-`AggParam` batches and enforces no cross-`AggParam` consistency on a single submission
(multi-`AggParam` consistency for VDAFs such as `Poplar1` remains open under `#18077`). -/
structure HasBatchRefinement
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement) : Prop where
  /-- Every submission satisfying `validReport` refines to a `valid` measurement. -/
  refine_valid : ∀ aggParam nonce pubShare inShares,
    validReport aggParam nonce pubShare inShares →
    valid aggParam (refine aggParam nonce pubShare inShares)
  /-- Aggregating and unsharding any accepted batch of `validReport`-satisfying submissions
  recovers `some (aggFn aggParam ...)` on the refined measurements. -/
  unshard_eq : ∀ vk ∈ (ProbComp.eval v.sampleVerifyKey).support,
    ∀ aggParam (subs : List (ClientSubmission Nonce PublicShare InputShare s))
      (outLists : Fin s → List OutShare),
      (∀ sub ∈ subs, validReport aggParam sub.nonce sub.publicShare sub.inputShares) →
      v.runSubmissionsOutShares vk aggParam subs = some outLists →
      v.unshard aggParam (fun j => v.aggregate aggParam (outLists j)) subs.length =
        some (aggFn aggParam
          (subs.map fun sub => refine aggParam sub.nonce sub.publicShare sub.inputShares))

/-- Intermediate single-report non-adaptive VDAF robustness with correctness and aggregation
refinement (`#18077`): combines `IsCorrect` (excluding reject-all schemes),
`IsSingleReportPrepRobust`, and `HasBatchRefinement`, tying accepted output shares through
`aggregate` and `unshard` to `aggFn` on valid refined measurements. This predicate still falls
short of full multi-report adaptive VDAF robustness (`IsAdaptiveRobust`) because
`disagreementGame` and `invalidAcceptGame` evaluate a single non-adaptive submission under a fresh
`sampleVerifyKey` draw rather than an adaptive multi-report batch under a shared verification
key. -/
structure IsSingleReportRobust
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement)
    (ε : ℝ≥0) : Prop where
  /-- Honest batches of valid measurements are accepted and unshard to `aggFn` with probability `1`
  (ruling out reject-all schemes). -/
  correct : v.IsCorrect valid aggFn
  /-- Single-report preparation agreement and invalid-submission rejection bound. -/
  prepRobust : v.IsSingleReportPrepRobust validReport ε
  /-- Accepted valid submissions refine to valid measurements and unshard to `aggFn`. -/
  refinement : v.HasBatchRefinement valid aggFn validReport refine

/-- Boolean failure indicator for a single preparation oracle query `(aggParam, sub)` under
verification key `vk`: `true` iff honest aggregators disagree or any aggregator accepts a
submission violating `validReport`. -/
@[expose] noncomputable def prepQueryBad
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (vk : VerifyKey) (aggParam : AggParam)
    (sub : ClientSubmission Nonce PublicShare InputShare s) : Bool :=
  let tr := v.runPrep vk aggParam sub.nonce sub.publicShare sub.inputShares
  !tr.consistent ||
    (open Classical in
      decide (¬ validReport aggParam sub.nonce sub.publicShare sub.inputShares) && tr.anyAccepted)

/-- Stateful preparation-and-aggregation oracle for one-shot single-`AggParam`-per-nonce adaptive
multi-report VDAF robustness under a fixed shared verification key `vk`.
* `.prep aggParam sub`: duplicate nonces (deduplicated globally across all `AggParam`s, modeling
  one-shot single-`AggParam`-per-nonce execution) return `none` without updating `st`; fresh nonces
  run `v.runPrep`, record `((sub.nonce, aggParam), outs)` in `acceptedOutShares` whenever all `s`
  aggregators accept (`sequenceFin tr.outShares = some outs`), return the full broadcast transcript
  and per-aggregator acceptance bits, and latch `won := true` if `prepQueryBad` triggers.
* `.aggregate aggParam nonces`: when `nonces.Nodup` and every `(n, aggParam)` for `n ∈ nonces` has
  a recorded accepted output-share tuple in `st.acceptedOutShares`, returns
  `some (fun j => v.aggregate aggParam (selected j))` without modifying `st` or reading `vk`;
  otherwise returns `none`. -/
@[expose] noncomputable def adaptivePrepOracle
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (vk : VerifyKey) :
    (q : PrepOracleQuery AggParam Nonce PublicShare InputShare s) →
    PrepOracleState AggParam Nonce OutShare s →
    PMF (PrepOracleSpec AggParam Nonce PublicShare InputShare PrepShare PrepMessage AggShare s q ×
      PrepOracleState AggParam Nonce OutShare s)
  | .prep aggParam sub, st =>
      open Classical in
      if sub.nonce ∈ st.usedNonces then
        PMF.pure (none, st)
      else
        let tr := v.runPrep vk aggParam sub.nonce sub.publicShare sub.inputShares
        let acc' :=
          match sequenceFin tr.outShares with
          | some outs => ((sub.nonce, aggParam), outs) :: st.acceptedOutShares
          | none => st.acceptedOutShares
        PMF.pure
          (some ⟨tr.rounds, fun j => (tr.outShares j).isSome⟩,
            ⟨sub.nonce :: st.usedNonces, acc',
              st.won || v.prepQueryBad validReport vk aggParam sub⟩)
  | .aggregate aggParam nonces, st =>
      open Classical in
      let selected? : Option (List (Fin s → OutShare)) :=
        if nonces.Nodup then
          nonces.mapM fun n =>
            (st.acceptedOutShares.find? fun entry =>
              @decide (entry.1 = (n, aggParam)) (Classical.propDecidable _)).map Prod.snd
        else
          none
      let resp : Option (Fin s → AggShare) :=
        selected?.map fun outsList =>
          fun j => v.aggregate aggParam (outsList.map fun outs => outs j)
      PMF.pure (resp, st)

/-- Boolean game for one-shot adaptive multi-report shared-key VDAF preparation-and-aggregation
robustness: sample a single verification key `vk ← v.sampleVerifyKey`, run the adaptive adversary
`A` against `v.adaptivePrepOracle validReport vk` (with both `.prep` and `.aggregate` oracle
channels), and return whether any fresh-nonce preparation query triggered aggregator disagreement
or accepted a submission violating `validReport`. -/
@[expose] noncomputable def adaptivePrepRobustGame
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (A : ProbOracleComp
      (PrepOracleSpec AggParam Nonce PublicShare InputShare PrepShare PrepMessage AggShare s)
      Unit) :
    Game :=
  (ProbComp.eval v.sampleVerifyKey).bind fun vk =>
    (ProbOracleComp.runWith (v.adaptivePrepOracle validReport vk) A ⟨[], [], false⟩).map
      fun res => res.2.won

/-- One-shot single-`AggParam`-per-nonce multi-report adaptive shared-key VDAF robustness for up to
`Q` total oracle queries (preparation `.prep` and collector `.aggregate`) with failure probability
at most `ε : ℝ≥0` (novel to this library; motivated as background context by `draft-irtf-cfrg-vdaf`
under `#18077`, with computationally unbounded query-bounded `ProbOracleComp` adversaries and
abstract per-`AggParam` `(validReport, refine)` in place of PPT/XOF adversaries; implies
`IsSingleReportRobust` for `1 ≤ Q` via `IsAdaptiveRobust.toSingleReportRobust`):
1. `correct`: honest valid batches succeed and recover `aggFn` with exact probability `1`
   (excluding reject-all schemes).
2. `distinctNonces`: the nonce type supports at least `Q` distinct nonces (excluding `Nonce = Unit`
   collapse of the distinct-nonce preparation oracle).
3. `adaptivePrepRobust`: every adaptive `Q`-query adversary observing broadcast `PrepRound`
   transcripts, acceptance bits, and collector `AggShare` outputs under a single shared
   `vk ← v.sampleVerifyKey` triggers disagreement or invalid acceptance with probability at most
   `ε`.
4. `refinement`: every accepted batch of `validReport`-satisfying submissions refines to valid
   measurements and unshards to `aggFn`.

Scope note: `adaptivePrepOracle` deduplicates `usedNonces` globally by `Nonce` (at most one
`AggParam` per nonce) and `HasBatchRefinement` uses a per-`AggParam` `refine`, so multi-`AggParam`
re-preparation of the same report (e.g. `Poplar1`) lies outside this one-shot predicate. -/
structure IsAdaptiveRobust
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement)
    (Q : ℕ) (ε : ℝ≥0) : Prop where
  /-- Honest valid batches are accepted and unshard to `aggFn` with probability `1`. -/
  correct : v.IsCorrect valid aggFn
  /-- The nonce space supports at least `Q` distinct report nonces. -/
  distinctNonces : ∃ nonces : Fin Q → Nonce, Function.Injective nonces
  /-- Every `Q`-query adaptive adversary against the shared-`vk` preparation-and-aggregation oracle
  wins with probability at most `ε`. -/
  adaptivePrepRobust :
    ∀ (A : ProbOracleComp
        (PrepOracleSpec AggParam Nonce PublicShare InputShare PrepShare PrepMessage AggShare s)
        Unit),
      A.IsQueryBounded Q →
      Game.succProbability (v.adaptivePrepRobustGame validReport A) ≤ ε
  /-- Accepted valid submissions refine to valid measurements and unshard to `aggFn`. -/
  refinement : v.HasBatchRefinement valid aggFn validReport refine

/-- Shrinking the query budget preserves `IsAdaptiveRobust`. -/
theorem IsAdaptiveRobust.mono_queries
    {v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    {validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop}
    {refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement}
    {Q₁ Q₂ : ℕ} {ε : ℝ≥0} (hQ : Q₁ ≤ Q₂)
    (h : v.IsAdaptiveRobust valid aggFn validReport refine Q₂ ε) :
    v.IsAdaptiveRobust valid aggFn validReport refine Q₁ ε where
  correct := h.correct
  distinctNonces :=
    let ⟨f, hf⟩ := h.distinctNonces
    ⟨fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hQ⟩, fun _ _ heq =>
      Fin.ext (congrArg (Fin.val : Fin Q₂ → ℕ) (hf heq))⟩
  adaptivePrepRobust A hA := h.adaptivePrepRobust A (hA.mono hQ)
  refinement := h.refinement

/-- Weakening the error bound preserves `IsAdaptiveRobust`. -/
theorem IsAdaptiveRobust.mono_err
    {v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    {validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop}
    {refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement}
    {Q : ℕ} {ε₁ ε₂ : ℝ≥0} (hε : ε₁ ≤ ε₂)
    (h : v.IsAdaptiveRobust valid aggFn validReport refine Q ε₁) :
    v.IsAdaptiveRobust valid aggFn validReport refine Q ε₂ where
  correct := h.correct
  distinctNonces := h.distinctNonces
  adaptivePrepRobust A hA := (h.adaptivePrepRobust A hA).trans hε
  refinement := h.refinement

/-- Adaptive multi-report robustness for `Q ≥ 1` queries implies single-report robustness with the
same soundness error `ε`. -/
theorem IsAdaptiveRobust.toSingleReportRobust
    {v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    {validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop}
    {refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement}
    {Q : ℕ} {ε : ℝ≥0} (hQ : 1 ≤ Q)
    (h : v.IsAdaptiveRobust valid aggFn validReport refine Q ε) :
    v.IsSingleReportRobust valid aggFn validReport refine ε where
  correct := h.correct
  refinement := h.refinement
  prepRobust :=
    let mkAdv (aggParam : AggParam) (nonce : Nonce) (pubShare : PublicShare)
        (inShares : Fin s → InputShare) :
        ProbOracleComp
          (PrepOracleSpec AggParam Nonce PublicShare InputShare PrepShare PrepMessage AggShare s)
          Unit := do
      let _ ← ProbOracleComp.query (.prep aggParam ⟨nonce, pubShare, inShares⟩)
      pure ()
    have hBound (aggParam : AggParam) (nonce : Nonce) (pubShare : PublicShare)
        (inShares : Fin s → InputShare) :
        (mkAdv aggParam nonce pubShare inShares).IsQueryBounded Q :=
      ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure () 0).mono hQ
    have hGame (aggParam : AggParam) (nonce : Nonce) (pubShare : PublicShare)
        (inShares : Fin s → InputShare) :
        v.adaptivePrepRobustGame validReport (mkAdv aggParam nonce pubShare inShares) =
          (ProbComp.eval v.sampleVerifyKey).bind fun vk =>
            PMF.pure (v.prepQueryBad validReport vk aggParam ⟨nonce, pubShare, inShares⟩) := by
      simp only [adaptivePrepRobustGame, mkAdv, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, adaptivePrepOracle,
        List.not_mem_nil, ↓reduceIte, Bool.false_or, PMF.pure_bind, PMF.pure_map]
    { disagreement_le := fun aggParam nonce pubShare inShares => by
        rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
        have hle : v.disagreementGame aggParam nonce pubShare inShares true ≤
            v.adaptivePrepRobustGame validReport (mkAdv aggParam nonce pubShare inShares) true := by
          rw [hGame, disagreementGame, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
          refine tsum_le_tsum fun vk => mul_le_mul_right ?_ _
          simp only [ProbComp.eval_pure, PMF.pure_apply, prepQueryBad]
          cases !(v.runPrep vk aggParam nonce pubShare inShares).consistent <;> simp
        exact hle.trans (by
          rw [← Game.coe_succProbability_ennreal, ENNReal.coe_le_coe]
          exact h.adaptivePrepRobust _ (hBound aggParam nonce pubShare inShares))
      invalidAccept_le := fun aggParam nonce pubShare inShares hinv => by
        rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
        have hle : v.invalidAcceptGame aggParam nonce pubShare inShares true ≤
            v.adaptivePrepRobustGame validReport (mkAdv aggParam nonce pubShare inShares) true := by
          rw [hGame, invalidAcceptGame, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
          refine tsum_le_tsum fun vk => mul_le_mul_right ?_ _
          have hd : (open Classical in
              decide (¬ validReport aggParam nonce pubShare inShares)) = true := by
            classical exact decide_eq_true hinv
          simp only [ProbComp.eval_pure, PMF.pure_apply, prepQueryBad, hd, Bool.true_and]
          cases (v.runPrep vk aggParam nonce pubShare inShares).anyAccepted <;> simp
        exact hle.trans (by
          rw [← Game.coe_succProbability_ennreal, ENNReal.coe_le_coe]
          exact h.adaptivePrepRobust _ (hBound aggParam nonce pubShare inShares)) }

/-! ### Per-Nonce Uniform Verification Key Lifting -/

/-- For any VDAF and any single preparation query `(aggParam, sub)`, the probability over
`sampleVerifyKey` that `prepQueryBad` triggers is at most the sum of the single-report disagreement
bound `εd` and invalid-acceptance bound `εi` at `(aggParam, sub)`. -/
theorem prepQueryBad_succProbability_le
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    {εd εi : ℝ≥0} (aggParam : AggParam) (sub : ClientSubmission Nonce PublicShare InputShare s)
    (hdis : Game.succProbability (v.disagreementGame aggParam sub.nonce sub.publicShare
      sub.inputShares) ≤ εd)
    (hinv : ¬ validReport aggParam sub.nonce sub.publicShare sub.inputShares →
      Game.succProbability (v.invalidAcceptGame aggParam sub.nonce sub.publicShare
        sub.inputShares) ≤ εi) :
    Game.succProbability
      ((ProbComp.eval v.sampleVerifyKey).map fun vk => v.prepQueryBad validReport vk aggParam sub) ≤
      εd + εi := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  have hdis' : ((ProbComp.eval v.sampleVerifyKey).map fun vk => !(v.runPrep vk aggParam
        sub.nonce sub.publicShare sub.inputShares).consistent) true ≤ εd := by
    simpa only [disagreementGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_def, ← Game.coe_succProbability_ennreal, ENNReal.coe_le_coe] using hdis
  by_cases hvr : validReport aggParam sub.nonce sub.publicShare sub.inputShares
  · have hd : (open Classical in decide (¬ validReport aggParam sub.nonce
        sub.publicShare sub.inputShares)) = false := by
      classical exact decide_eq_false (not_not.mpr hvr)
    simp only [prepQueryBad, hd, Bool.false_and, Bool.or_false]
    exact hdis'.trans (ENNReal.coe_le_coe.mpr le_self_add)
  · have hinv' : ((ProbComp.eval v.sampleVerifyKey).map fun vk => (v.runPrep vk aggParam
          sub.nonce sub.publicShare sub.inputShares).anyAccepted) true ≤ εi := by
      simpa only [invalidAcceptGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
        Function.comp_def, ← Game.coe_succProbability_ennreal, ENNReal.coe_le_coe] using hinv hvr
    have hd : (open Classical in decide (¬ validReport aggParam sub.nonce
        sub.publicShare sub.inputShares)) = true := by
      classical exact decide_eq_true hvr
    simp only [prepQueryBad, hd, Bool.true_and, ENNReal.coe_add, PMF.map_apply]
    rw [PMF.map_apply] at hdis' hinv'
    refine (tsum_le_tsum fun vk => ?_).trans ((Summable.tsum_add CompleteLattice.summable
      CompleteLattice.summable).trans_le (add_le_add hdis' hinv'))
    cases !(v.runPrep vk aggParam sub.nonce sub.publicShare sub.inputShares).consistent <;>
    cases (v.runPrep vk aggParam sub.nonce sub.publicShare sub.inputShares).anyAccepted <;> simp

open Cslib.Probability.PMF in
/-- Generic per-nonce uniform lifting theorem (one-shot single-`AggParam`-per-nonce semantics): if
a correct, batch-refining VDAF samples an independent uniform key `Nonce → K` (`Fintype Nonce`,
`DecidableEq Nonce`, `Fintype K`, `Nonempty K`), preparation on a submission with nonce `n` depends
on `vk` only through `vk n`, and single-report disagreement and invalid-acceptance probabilities
are bounded by `εd` and `εi`, then the VDAF achieves `Q`-query adaptive multi-report shared-key
robustness (including collector `AggShare` oracle access) with error `Q * (εd + εi)`. -/
theorem IsAdaptiveRobust.of_perNonceUniform
    {K : Type} [Fintype Nonce] [DecidableEq Nonce] [Fintype K] [Nonempty K]
    {v : VDAF s Measurement AggParam (Nonce → K) Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    {validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop}
    {refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement}
    {Q : ℕ} {εd εi : ℝ≥0}
    (hcorr : v.IsCorrect valid aggFn)
    (href : v.HasBatchRefinement valid aggFn validReport refine)
    (hnonces : ∃ nonces : Fin Q → Nonce, Function.Injective nonces)
    (hsample : ProbComp.eval v.sampleVerifyKey = PMF.uniformOfFintype (Nonce → K))
    (hlocal : ∀ vk₁ vk₂ aggParam nonce pubShare inShares,
      vk₁ nonce = vk₂ nonce →
      v.runPrep vk₁ aggParam nonce pubShare inShares =
        v.runPrep vk₂ aggParam nonce pubShare inShares)
    (hdis : ∀ aggParam nonce pubShare inShares,
      Game.succProbability (v.disagreementGame aggParam nonce pubShare inShares) ≤ εd)
    (hinv : ∀ aggParam nonce pubShare inShares,
      ¬ validReport aggParam nonce pubShare inShares →
      Game.succProbability (v.invalidAcceptGame aggParam nonce pubShare inShares) ≤ εi) :
    v.IsAdaptiveRobust valid aggFn validReport refine Q (Q * (εd + εi)) := by
  refine ⟨hcorr, hnonces, fun A hA => ?_, href⟩
  let ε : ENNReal := ((εd + εi : ℝ≥0) : ENNReal)
  let run (tab : Nonce → Option K) (used : List Nonce) acc (B : ProbOracleComp _ Unit) :=
    ((PMF.uniformOfFintype (Nonce → K)).bind fun vk₀ =>
      (ProbOracleComp.runWith (v.adaptivePrepOracle validReport fun x => (tab x).getD (vk₀ x))
        B ⟨used, acc, false⟩).map (·.2.won)) true
  have hmain {n : ℕ} {B} (hB : B.IsQueryBounded n) : ∀ tab used acc,
      (∀ x, x ∈ used ↔ (tab x).isSome) → run tab used acc B ≤ (n : ENNReal) * ε := by
    induction hB with
    | pure _ _ => exact fun _ _ _ _ => by simp only [run, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    | liftBind q cont m _ ih =>
      intro tab used acc htab
      rcases q with k | q
      · simp only [run, ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
          OracleComp.sumHandler, PMF.map_bind, PMF.bind_map, Sum.elim_inl, add_zero]
        rw [PMF.bind_comm, PMF.bind_apply]
        exact (tsum_le_tsum fun i => mul_le_mul_right (ih i tab used acc htab) _).trans_eq
          (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
      · simp only [run, ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
          OracleComp.sumHandler, Sum.elim_inr]
        rcases q with ⟨ap, ⟨nq, pub, ins⟩⟩ | ⟨ap, ns⟩
        · by_cases hmem : nq ∈ used
          · simpa only [run, ProbOracleComp.runWith, adaptivePrepOracle, hmem, ↓reduceIte,
              PMF.pure_bind] using
              (ih none tab used acc htab).trans (mul_le_mul_left (Nat.cast_le.mpr m.le_succ) _)
          have hnone := Option.not_isSome_iff_eq_none.mp fun h => hmem ((htab _).mpr h)
          rw [← uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => nq) (fun _ _ => rfl),
            PMF.bind_comm, PMF.bind_apply]
          let bad (k : K) := v.prepQueryBad validReport (fun _ => k) ap ⟨nq, pub, ins⟩
          refine (tsum_le_tsum fun k => mul_le_mul_right (?_ : _ ≤
              PMF.pure (bad k) true + (m : ENNReal) * ε) _).trans ?_
          · cases hb : bad k
            · let t' := Function.update tab nq (some k)
              have hupd (vk₀ : Nonce → K) := funext fun x =>
                show (tab x).getD (Function.update vk₀ nq k x) = (t' x).getD (vk₀ x) by
                  by_cases hx : x = nq <;> simp [t', hx, hnone]
              have hrun (vk₀ : Nonce → K) := hlocal (fun x => (t' x).getD (vk₀ x)) (fun _ => k)
                ap nq pub ins (by simp [t'])
              simp only [bad, prepQueryBad] at hb
              simp only [hupd, adaptivePrepOracle, hmem, ↓reduceIte, Bool.false_or, prepQueryBad,
                hrun, hb, PMF.pure_bind, PMF.pure_apply, Bool.true_eq_false, zero_add]
              exact ih _ t' (nq :: used) _ fun x => by by_cases h : x = nq <;> simp [t', h, htab x]
            · exact (PMF.coe_le_one _ _).trans (by simp only [PMF.pure_apply_self, le_self_add])
          simp only [mul_add, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
            ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Nat.cast_add, Nat.cast_one, add_mul]
          refine (add_le_add ?_ le_rfl).trans_eq (add_comm _ _)
          rw [← PMF.bind_apply, show ((PMF.uniformOfFintype K).bind fun k => PMF.pure (bad k)) =
              (ProbComp.eval v.sampleVerifyKey).map (v.prepQueryBad validReport · ap ⟨nq, pub, ins⟩)
            by rw [hsample, ← uniformOfFintype_pi_map_eval (π := fun _ => K) nq, PMF.bind_map]
               exact congrArg _ (funext fun k => by simp only [Function.comp_def, bad, prepQueryBad,
                 hlocal k (fun _ => k nq) ap nq pub ins rfl]), ← Game.coe_succProbability_ennreal]
          exact ENNReal.coe_le_coe.mpr (v.prepQueryBad_succProbability_le validReport _ _
            (hdis _ _ _ _) (hinv _ _ _ _))
        · simpa only [run, ProbOracleComp.runWith, adaptivePrepOracle, PMF.pure_bind] using
            (ih _ tab used acc htab).trans (mul_le_mul_left (Nat.cast_le.mpr m.le_succ) _)
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_mul,
    ENNReal.coe_natCast, adaptivePrepRobustGame, hsample]
  simpa only [run, Option.getD_none] using hmain hA (fun _ => none) [] [] (by simp)

/-- Real single-batch honest-client view observed by a static semi-honest coalition
`I : Finset (Fin s)` of corrupted aggregators together with all aggregators' final aggregate
shares under a single `aggParam` (every report in `reports` is generated by honest `v.shard`). -/
@[expose] def realBatchView
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin s)) (aggParam : AggParam)
    (reports : List (Report Measurement Nonce)) :
    ProbComp (BatchCoalitionView VerifyKey PublicShare InputShare
      PrepShare PrepMessage AggShare s I) := do
  let vk ← v.sampleVerifyKey
  let trace ← v.runBatchPrep I vk aggParam reports
  pure ⟨vk, trace.reportViews, fun j => v.aggregate aggParam (trace.outShares j)⟩

/-- Real single-batch mixed view observed by a static semi-honest coalition `I : Finset (Fin s)` of
corrupted aggregators together with all aggregators' final aggregate shares on a batch mixing
honestly sharded client `Report`s and arbitrary adversary-supplied `ClientSubmission`s under a
single `aggParam`. -/
@[expose] def realMixedBatchView
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin s)) (aggParam : AggParam)
    (entries : List (Report Measurement Nonce ⊕ ClientSubmission Nonce PublicShare InputShare s)) :
    ProbComp (BatchCoalitionView VerifyKey PublicShare InputShare
      PrepShare PrepMessage AggShare s I) := do
  let vk ← v.sampleVerifyKey
  let trace ← v.runMixedBatchPrep I vk aggParam entries
  pure ⟨vk, trace.reportViews, fun j => v.aggregate aggParam (trace.outShares j)⟩

/-- Information-theoretic one-shot single-batch honest-client-only static semi-honest `t`-privacy
(view simulatability alone): for every static semi-honest coalition `I` of at most `t` corrupted
aggregators, there exists a simulator reproducing the exact joint distribution of `vk`, all
per-report coalition views (including full preparation transcripts), and all aggregators' final
aggregate shares on honestly sharded batches (`realBatchView`) from `aggParam`, the report nonces,
and the aggregate output alone.

Scope limitations: (1) honest-clients-only (excludes adversary-supplied `ClientSubmission`s mixed
into the batch; see `IsStaticSemiHonestMixedBatchTPrivate`); (2) static semi-honest aggregators
only (falls short of malicious-aggregator VDAF privacy where corrupted aggregators inject crafted
`PrepShare`/`PrepMessage` values, tracked in `#18077`); (3) one-shot single-`AggParam` single-batch
execution (fresh `v.shard` per report and single `aggParam`, excluding multi-`AggParam`
re-preparation); and (4) standalone view simulatability does not assert `IsCorrect`. -/
@[expose] def IsStaticSemiHonestHonestClientTPrivate
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (t : ℕ) (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate) : Prop :=
  ∀ (I : Finset (Fin s)), I.card ≤ t →
    ∃ sim : AggParam → List Nonce → Aggregate →
        ProbComp (BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare s I),
      ∀ (aggParam : AggParam) (reports : List (Report Measurement Nonce)),
        (∀ r ∈ reports, valid aggParam r.measurement) →
        ProbComp.eval (v.realBatchView I aggParam reports) =
          ProbComp.eval (sim aggParam (reports.map Report.nonce)
            (aggFn aggParam (reports.map Report.measurement)))

/-- Information-theoretic one-shot single-batch mixed-batch static semi-honest `t`-privacy (view
simulatability alone): for every static semi-honest coalition `I` of at most `t` corrupted
aggregators, there exists a simulator reproducing the exact joint distribution of `vk`, all
per-entry coalition views, and all aggregators' final aggregate shares on any mixed batch
`entries : List (Report ... ⊕ ClientSubmission ...)` from `aggParam`, the public batch layout
(honest-report positions/nonces and adversary-supplied `ClientSubmission`s), and the aggregate of
the honest sub-batch alone.

This strengthens `IsStaticSemiHonestHonestClientTPrivate` by closing client-triggered share-dump
attacks via malicious `ClientSubmission`s, while still targeting static semi-honest (not malicious)
aggregators and one-shot single-`AggParam` single-batch execution (`#18077`). Pair with `IsCorrect`
and `IsAdaptiveRobust` via `IsStaticSemiHonestSecure`. -/
@[expose] def IsStaticSemiHonestMixedBatchTPrivate
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (t : ℕ) (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate) : Prop :=
  ∀ (I : Finset (Fin s)), I.card ≤ t →
    ∃ sim : AggParam →
        List (Nonce ⊕ ClientSubmission Nonce PublicShare InputShare s) → Aggregate →
        ProbComp (BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare s I),
      ∀ (aggParam : AggParam)
        (entries : List
          (Report Measurement Nonce ⊕ ClientSubmission Nonce PublicShare InputShare s)),
        (∀ r, Sum.inl r ∈ entries → valid aggParam r.measurement) →
        ProbComp.eval (v.realMixedBatchView I aggParam entries) =
          ProbComp.eval (sim aggParam (entries.map (Sum.map Report.nonce id))
            (aggFn aggParam
              ((entries.filterMap (Sum.elim some fun _ => none)).map Report.measurement)))

private theorem runMixedBatchPrep_map_inl
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin s)) (vk : VerifyKey) (aggParam : AggParam)
    (rs : List (Report Measurement Nonce)) :
    v.runMixedBatchPrep I vk aggParam (rs.map Sum.inl) = v.runBatchPrep I vk aggParam rs := by
  induction rs with
  | nil => rfl
  | cons r rest ih => simp only [List.map_cons, runMixedBatchPrep, runBatchPrep, ih]

/-- Mixed-batch static semi-honest `t`-privacy implies honest-client-only static semi-honest
`t`-privacy by restricting `entries` to honestly sharded `Report`s (`reports.map Sum.inl`). -/
theorem IsStaticSemiHonestMixedBatchTPrivate.toHonestClient
    {v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {t : ℕ} {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    (hpriv : v.IsStaticSemiHonestMixedBatchTPrivate t valid aggFn) :
    v.IsStaticSemiHonestHonestClientTPrivate t valid aggFn := by
  intro I hI
  obtain ⟨sim, hsim⟩ := hpriv I hI
  refine ⟨fun aggParam nonces agg => sim aggParam (nonces.map Sum.inl) agg,
    fun aggParam reports hvalid => ?_⟩
  have hview :
      v.realMixedBatchView I aggParam (reports.map Sum.inl) =
        v.realBatchView I aggParam reports := by
    simp only [realMixedBatchView, realBatchView, runMixedBatchPrep_map_inl]
  have hmap : (reports.map Sum.inl).map
      (Sum.map Report.nonce (id : ClientSubmission Nonce PublicShare InputShare s → _)) =
      (reports.map Report.nonce).map Sum.inl := by
    simp only [List.map_map, Function.comp_def, Sum.map_inl]
  have hfilt (rs : List (Report Measurement Nonce)) : (rs.map Sum.inl).filterMap
      (Sum.elim some (fun _ : ClientSubmission Nonce PublicShare InputShare s => none)) =
      rs := by
    induction rs with
    | nil => rfl
    | cons r rest ih => simp only [List.map_cons, List.filterMap_cons, Sum.elim_inl, ih]
  have hval' : ∀ r,
      Sum.inl (β := ClientSubmission Nonce PublicShare InputShare s) r ∈ reports.map Sum.inl →
      valid aggParam r.measurement := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨r', hr', heq⟩
    exact Sum.inl.inj heq ▸ hvalid r' hr'
  simpa only [hview, hmap, hfilt] using hsim aggParam (reports.map Sum.inl) hval'

/-- Combined one-shot static semi-honest VDAF security bundling `Q`-query adaptive multi-report
shared-key robustness (with both preparation and `AggShare` oracle access, `IsCorrect`, and
`HasBatchRefinement`) with mixed-batch static semi-honest `t`-privacy.

Scope limitations: privacy targets static semi-honest (not malicious) aggregators, and both
robustness and privacy cover one-shot single-`AggParam`-per-nonce / single-batch execution
(malicious-aggregator privacy and multi-`AggParam` VDAFs remain open under `#18077`). -/
structure IsStaticSemiHonestSecure
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (t Q : ℕ)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement)
    (ε : ℝ≥0) : Prop where
  /-- One-shot adaptive multi-report shared-key robustness (including `IsCorrect`, `AggShare`
  oracle access, and `HasBatchRefinement`). -/
  robust : v.IsAdaptiveRobust valid aggFn validReport refine Q ε
  /-- Mixed-batch static semi-honest `t`-privacy of the joint coalition batch view. -/
  tPrivate : v.IsStaticSemiHonestMixedBatchTPrivate t valid aggFn

/-- Any honest-client-only static semi-honest `t`-private VDAF gives zero distinguishing advantage
against the simulator for every coalition `I` of size at most `t` and every Boolean distinguisher
`D`. -/
theorem IsStaticSemiHonestHonestClientTPrivate.exists_sim_advantage_eq_zero
    {v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {t : ℕ} {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    (hpriv : v.IsStaticSemiHonestHonestClientTPrivate t valid aggFn)
    {I : Finset (Fin s)} (hI : I.card ≤ t) :
    ∃ sim : AggParam → List Nonce → Aggregate →
        ProbComp (BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare s I),
      ∀ (aggParam : AggParam) (reports : List (Report Measurement Nonce))
        (D : BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare s I → ProbComp Bool),
        (∀ r ∈ reports, valid aggParam r.measurement) →
        Game.advantage
          (ProbComp.eval (v.realBatchView I aggParam reports >>= D))
          (ProbComp.eval (sim aggParam (reports.map Report.nonce)
            (aggFn aggParam (reports.map Report.measurement)) >>= D)) = 0 := by
  obtain ⟨sim, hsim⟩ := hpriv I hI
  refine ⟨sim, fun aggParam reports D hvalid => ?_⟩
  simp only [pmf_norm, hsim aggParam reports hvalid]
  exact Game.advantage_self _

/-- Any mixed-batch static semi-honest `t`-private VDAF gives zero distinguishing advantage against
the simulator for every coalition `I` of size at most `t` and every Boolean distinguisher `D`. -/
theorem IsStaticSemiHonestMixedBatchTPrivate.exists_sim_advantage_eq_zero
    {v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {t : ℕ} {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    (hpriv : v.IsStaticSemiHonestMixedBatchTPrivate t valid aggFn)
    {I : Finset (Fin s)} (hI : I.card ≤ t) :
    ∃ sim : AggParam →
        List (Nonce ⊕ ClientSubmission Nonce PublicShare InputShare s) → Aggregate →
        ProbComp (BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare s I),
      ∀ (aggParam : AggParam)
        (entries : List
          (Report Measurement Nonce ⊕ ClientSubmission Nonce PublicShare InputShare s))
        (D : BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare s I → ProbComp Bool),
        (∀ r, Sum.inl r ∈ entries → valid aggParam r.measurement) →
        Game.advantage
          (ProbComp.eval (v.realMixedBatchView I aggParam entries >>= D))
          (ProbComp.eval (sim aggParam (entries.map (Sum.map Report.nonce id))
            (aggFn aggParam
              ((entries.filterMap (Sum.elim some fun _ => none)).map Report.measurement)) >>= D)) =
          0 := by
  obtain ⟨sim, hsim⟩ := hpriv I hI
  refine ⟨sim, fun aggParam entries D hvalid => ?_⟩
  simp only [pmf_norm, hsim aggParam entries hvalid]
  exact Game.advantage_self _

/-! ### Partial-Abort Transcript Retention Negative Witnesses -/

/-- Negative witness for partial-abort preparation transcripts: an `s = 2` VDAF where aggregator `0`
aborts in `prepInit` while aggregator `1` broadcasts its raw secret share `xor m r` retains
aggregator `1`'s share in `runPrep.rounds`, allowing coalition `I = {0}` to recover `m` and
refuting `IsStaticSemiHonestHonestClientTPrivate 1` (and `IsStaticSemiHonestMixedBatchTPrivate 1`).
-/
private example :
    let vAbort : VDAF 2 Bool Unit Unit Unit Unit Bool Unit Bool Unit Unit Unit Unit :=
      { prepRounds := 1
        sampleVerifyKey := pure ()
        shard := fun m _ => do
          let r ← ProbComp.uniform Bool
          pure ⟨(), fun j => if j = 0 then r else xor m r⟩
        prepInit := fun _ j _ _ _ sh => if j = 0 then none else some ⟨(), sh⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun _ _ => .reject
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    (∀ m r : Bool,
      ((vAbort.runPrep () () () () (fun j => if j = 0 then r else xor m r)).rounds.head?.bind
        (fun rd => rd.shares 1)) = some (xor m r)) ∧
    ¬ vAbort.IsStaticSemiHonestHonestClientTPrivate 1 (fun _ _ => True) (fun _ _ => ()) ∧
    ¬ vAbort.IsStaticSemiHonestMixedBatchTPrivate 1 (fun _ _ => True) (fun _ _ => ()) := by
  intro vAbort
  have hnotHC :
      ¬ vAbort.IsStaticSemiHonestHonestClientTPrivate 1 (fun _ _ => True) (fun _ _ => ()) := by
    intro hPriv
    obtain ⟨sim, hSim⟩ := hPriv {0} (by simp only [Finset.card_singleton, le_refl])
    let extract : VDAF.BatchCoalitionView Unit Unit Bool Bool Unit Unit 2 {0} → Bool :=
      fun bv =>
        match bv.reportViews with
        | rv :: _ =>
            xor (rv.inputShares ⟨0, Finset.mem_singleton_self 0⟩)
              ((rv.prepRounds.head?.bind (fun rd => rd.shares 1)).getD false)
        | [] => false
    have hReal (m : Bool) :
        (ProbComp.eval (vAbort.realBatchView {0} () [⟨m, ()⟩])).map extract = PMF.pure m := by
      have hpt (r : Bool) :
          extract ⟨(), [⟨(),
            ({0} : Finset (Fin 2)).restrict (fun j => if j = 0 then r else xor m r),
            (vAbort.runPrep () () () () (fun j => if j = 0 then r else xor m r)).rounds⟩],
            fun _ => ()⟩ = m := by
        cases m <;> cases r <;> rfl
      simp only [VDAF.realBatchView, VDAF.runBatchPrep, vAbort, pmf_norm, PMF.map, hpt,
        PMF.bind_const]
    have hEq : PMF.pure false = PMF.pure true := by
      rw [← hReal false, ← hReal true,
        hSim () [⟨false, ()⟩] (fun _ _ => trivial),
        hSim () [⟨true, ()⟩] (fun _ _ => trivial)]
      rfl
    have hFalse : (PMF.pure false : PMF Bool) false = (PMF.pure true : PMF Bool) false :=
      congrArg (fun p => p false) hEq
    simp only [PMF.pure_apply, ↓reduceIte, Bool.false_eq_true, one_ne_zero] at hFalse
  exact ⟨fun m r => by cases m <;> cases r <;> rfl, hnotHC, fun h => hnotHC h.toHonestClient⟩

/-- Boundary witness checking that `runPrepSteps` also retains emitted preparation shares in the
`prepRounds = 0`, `prepRounds = 1` (`.continue`), and `prepRounds = 2` (mixed `.reject`/`.continue`)
branches. -/
private example (sh : Bool) :
    let v0 : VDAF 2 Bool Unit Unit Unit Unit Bool Unit Bool Unit Unit Unit Unit :=
      { prepRounds := 0
        sampleVerifyKey := pure ()
        shard := fun m _ => pure ⟨(), fun _ => m⟩
        prepInit := fun _ _ _ _ _ s => some ⟨(), s⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun _ _ => .reject
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    let v1 : VDAF 2 Bool Unit Unit Unit Unit Bool Bool Bool Unit Unit Unit Unit :=
      { prepRounds := 1
        sampleVerifyKey := pure ()
        shard := fun m _ => pure ⟨(), fun _ => m⟩
        prepInit := fun _ _ _ _ _ s => some ⟨s, false⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun st _ => .continue st st
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    let v2 : VDAF 2 Bool Unit Unit Unit Unit Bool (Fin 2 × Bool) Bool Unit Unit Unit Unit :=
      { prepRounds := 2
        sampleVerifyKey := pure ()
        shard := fun m _ => pure ⟨(), fun _ => m⟩
        prepInit := fun _ j _ _ _ s => some ⟨(j, s), false⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun st _ => if st.1 = 0 then .reject else .continue st st.2
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    ((v0.runPrep () () () () (fun _ => sh)).rounds.head?.bind (fun rd => rd.shares 1)) = some sh ∧
    ((v1.runPrep () () () () (fun _ => sh)).rounds.getLast?.bind (fun rd => rd.shares 1)) =
      some sh ∧
    ((v2.runPrep () () () () (fun _ => sh)).rounds.getLast?.bind (fun rd => rd.shares 1)) =
      some sh := by
  cases sh <;> exact ⟨rfl, rfl, rfl⟩

/-! ### Positive and Negative Witnesses for Correctness, Adaptive Robustness, and Privacy -/

private noncomputable def perNonceZeroCheckCore (leakOnOne : Bool) :
    VDAF 2 (ZMod 5 × ZMod 5) Unit (Bool → ZMod 5) Bool Unit (ZMod 5 × ZMod 5)
      (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) where
  prepRounds := 1
  sampleVerifyKey := ProbComp.uniform (Bool → ZMod 5)
  shard p _ := do
    let r ← ProbComp.uniform (ZMod 5 × ZMod 5)
    pure ⟨(), fun j => if j = 0 then r else p - r⟩
  prepInit vk _ _ n _ sh := some ⟨sh.1, vk n * sh.2⟩
  prepSharesToPrep _ ps := some (ps 0 + ps 1)
  prepNext st msg :=
    if msg = 0 then .finish st
    else if leakOnOne && decide (msg = 1) then .continue st st
    else .reject
  aggregate _ outs := outs.sum
  unshard _ aggs _ := some (aggs 0 + aggs 1)

private noncomputable def perNonceZeroCheckVDAF := perNonceZeroCheckCore false

private theorem perNonceZeroCheckCore_runPrep (leakOnOne : Bool) (vk : Bool → ZMod 5) (n : Bool)
    (ins : Fin 2 → ZMod 5 × ZMod 5) :
    let m := vk n * ((ins 0).2 + (ins 1).2)
    (perNonceZeroCheckCore leakOnOne).runPrep vk () n () ins =
      ⟨⟨fun j => some (vk n * (ins j).2), some m⟩ ::
          (if leakOnOne = true ∧ m = 1 then
            [⟨fun j => some (ins j).1, none⟩]
          else []),
        fun j => if m = 0 then some (ins j).1 else none⟩ := by
  dsimp only
  have hmul : vk n * (ins 0).2 + vk n * (ins 1).2 = vk n * ((ins 0).2 + (ins 1).2) := by ring
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  simp only [VDAF.runPrep, VDAF.runPrepSteps, perNonceZeroCheckCore, sequenceFin_some, hmul]
  by_cases h0 : vk n * ((ins 0).2 + (ins 1).2) = 0
  · simp only [trailingContinueRounds, h0, ↓reduceIte, PrepStep.toContinue?, Option.isSome_none,
      Bool.false_eq_true, exists_false, PrepStep.toFinish?, h10.symm, and_false]
  · cases leakOnOne
    · simp only [trailingContinueRounds, h0, ↓reduceIte, Bool.false_and, Bool.false_eq_true,
        PrepStep.toContinue?, Option.isSome_none, exists_false, PrepStep.toFinish?, false_and]
    · by_cases h1 : vk n * ((ins 0).2 + (ins 1).2) = 1
      · simp only [trailingContinueRounds, h1, h10, ↓reduceIte, Bool.true_and, decide_true,
          PrepStep.toContinue?, Option.isSome_some, exists_const, Option.map_some,
          PrepStep.toFinish?, and_self]
      · simp only [trailingContinueRounds, h0, h1, ↓reduceIte, Bool.true_and, decide_false,
          Bool.false_eq_true, PrepStep.toContinue?, Option.isSome_none, exists_false,
          PrepStep.toFinish?, and_false]

private theorem perNonceZeroCheckCore_mixedBatch_support (leakOnOne : Bool) (I : Finset (Fin 2))
    (vk : Bool → ZMod 5)
    (entries : List (Report (ZMod 5 × ZMod 5) Bool ⊕
      ClientSubmission Bool Unit (ZMod 5 × ZMod 5) 2))
    (hval : ∀ r, Sum.inl r ∈ entries → r.measurement.2 = 0)
    (tr : BatchPrepTrace Unit (ZMod 5 × ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) 2 I)
    (htr : tr ∈ (ProbComp.eval
      ((perNonceZeroCheckCore leakOnOne).runMixedBatchPrep I vk () entries)).support) :
    ((∀ e ∈ entries, e.isLeft = true) → tr.allReportsAccepted = true) ∧
      (tr.outShares 0).sum + (tr.outShares 1).sum =
        ((entries.filterMap (Sum.elim some fun _ => none)).map fun r => r.measurement.1).sum +
        (entries.filterMap (Sum.elim (fun _ => none) fun sub =>
          some (((perNonceZeroCheckCore leakOnOne).runPrep vk () sub.nonce sub.publicShare
            sub.inputShares).outShares 0 |>.getD 0))).sum +
        (entries.filterMap (Sum.elim (fun _ => none) fun sub =>
          some (((perNonceZeroCheckCore leakOnOne).runPrep vk () sub.nonce sub.publicShare
            sub.inputShares).outShares 1 |>.getD 0))).sum := by
  have hsh (p : ZMod 5 × ZMod 5) (n : Bool) : (perNonceZeroCheckCore leakOnOne).shard p n = (do
      let r ← ProbComp.uniform (ZMod 5 × ZMod 5)
      pure ⟨(), fun j => if j = 0 then r else p - r⟩) := rfl
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  induction entries generalizing tr with
  | nil =>
    simp only [runMixedBatchPrep, pmf_norm, PMF.mem_support_pure_iff] at htr
    subst htr
    simp only [List.sum_nil, add_zero, List.filterMap_nil, List.map_nil, implies_true, and_self]
  | cons e rest ih =>
    have hrest : ∀ r, Sum.inl r ∈ rest → r.measurement.2 = 0 :=
      fun r hr => hval r (List.mem_cons_of_mem _ hr)
    cases e with
    | inl r =>
      simp only [runMixedBatchPrep, hsh, pmf_norm, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at htr
      rcases htr with ⟨x, _, tail, htail, rfl⟩
      have ⟨hacc, hih⟩ := ih hrest tail htail
      have hz : x.2 + (r.measurement - x).2 = 0 := by
        rw [Prod.snd_sub, hval r List.mem_cons_self, zero_sub, add_neg_cancel]
      rw [perNonceZeroCheckCore_runPrep]
      refine ⟨fun hall => ?_, ?_⟩
      · simp only [h10, ↓reduceIte, hz, mul_zero, PrepTranscript.allAccepted, Option.isSome_some,
          implies_true, decide_true, hacc fun e' he' => hall e' (List.mem_cons_of_mem _ he'),
          Bool.and_self]
      · simp only [h10, ↓reduceIte, hz, mul_zero, List.sum_cons, List.filterMap_cons,
          Sum.elim_inl, List.map_cons, Prod.fst_sub]
        linear_combination hih
    | inr sub =>
      simp only [runMixedBatchPrep, pmf_norm, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at htr
      rcases htr with ⟨tail, htail, rfl⟩
      have hih := (ih hrest tail htail).2
      refine ⟨fun hall => False.elim (Bool.false_ne_true (hall _ List.mem_cons_self)), ?_⟩
      simp only [List.filterMap_cons, Sum.elim_inr, List.sum_cons]
      cases ((perNonceZeroCheckCore leakOnOne).runPrep vk () sub.nonce sub.publicShare
        sub.inputShares).outShares 0 <;>
      cases ((perNonceZeroCheckCore leakOnOne).runPrep vk () sub.nonce sub.publicShare
        sub.inputShares).outShares 1 <;>
      simp only [Option.getD_none, Option.getD_some, List.sum_cons] <;>
      linear_combination hih

private theorem perNonceZeroCheckCore_isCorrect (leakOnOne : Bool) :
    (perNonceZeroCheckCore leakOnOne).IsCorrect (fun _ p => p.2 = 0)
      (fun _ ms => (ms.map Prod.fst).sum) := by
  intro ⟨⟩ reports hvalid
  simp only [runHonestBatch, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun vk _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun tr htr => ?_
  rw [← runMixedBatchPrep_map_inl] at htr
  have hval' : ∀ r, Sum.inl (β := ClientSubmission Bool Unit (ZMod 5 × ZMod 5) 2) r ∈
      reports.map Sum.inl → r.measurement.2 = 0 := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨r', hr', heq⟩
    exact Sum.inl.inj heq ▸ hvalid r' hr'
  have ⟨hacc, hsum⟩ :=
    perNonceZeroCheckCore_mixedBatch_support leakOnOne ∅ vk (reports.map Sum.inl) hval' tr htr
  have hleft : ∀ e ∈ reports.map
      (Sum.inl : Report (ZMod 5 × ZMod 5) Bool →
        _ ⊕ ClientSubmission Bool Unit (ZMod 5 × ZMod 5) 2),
      e.isLeft = true := by
    intro e he
    rcases List.mem_map.mp he with ⟨_, _, rfl⟩
    rfl
  have hfiltL (rs : List (Report (ZMod 5 × ZMod 5) Bool)) :
      (rs.map (Sum.inl (β := ClientSubmission Bool Unit (ZMod 5 × ZMod 5) 2))).filterMap
        (Sum.elim some fun _ => none) = rs := by
    induction rs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.filterMap_cons, Sum.elim_inl, ih]
  have hfiltR (j : Fin 2) (rs : List (Report (ZMod 5 × ZMod 5) Bool)) :
      (rs.map (Sum.inl (β := ClientSubmission Bool Unit (ZMod 5 × ZMod 5) 2))).filterMap
        (Sum.elim (fun _ => none) fun sub => some (((perNonceZeroCheckCore leakOnOne).runPrep vk ()
          sub.nonce sub.publicShare sub.inputShares).outShares j |>.getD 0)) = [] := by
    induction rs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.filterMap_cons, Sum.elim_inl, ih]
  simp only [hfiltL, hfiltR, List.sum_nil, add_zero] at hsum
  simp only [hacc hleft, ↓reduceIte, perNonceZeroCheckCore, hsum, List.map_map, Function.comp_def,
    ProbComp.eval_pure]

private theorem perNonceZeroCheckCore_isAdaptiveRobust (leakOnOne : Bool) :
    (perNonceZeroCheckCore leakOnOne).IsAdaptiveRobust (fun _ p => p.2 = 0)
      (fun _ ms => (ms.map Prod.fst).sum)
      (fun _ _ _ ins => (ins 0).2 + (ins 1).2 = 0)
      (fun _ _ _ ins => ((ins 0).1 + (ins 1).1, (ins 0).2 + (ins 1).2))
      2 (2 * (0 + (5 : ℝ≥0)⁻¹)) := by
  refine IsAdaptiveRobust.of_perNonceUniform (perNonceZeroCheckCore_isCorrect leakOnOne)
    ⟨fun _ _ _ _ h => h, ?_⟩ ⟨fun i : Fin 2 => decide (i = 1), by decide⟩
    (ProbComp.eval_uniform _)
    (fun _ _ _ _ _ _ h => by
      rw [perNonceZeroCheckCore_runPrep, perNonceZeroCheckCore_runPrep, h]) ?_ ?_
  · intro vk _ _ subs outLists hval hout
    induction subs generalizing outLists with
    | nil =>
      simp only [runSubmissionsOutShares, Option.some.injEq] at hout
      subst hout
      simp only [perNonceZeroCheckCore, List.sum_nil, add_zero, List.map_nil]
    | cons sub rest ih =>
      have hsub : (sub.inputShares 0).2 + (sub.inputShares 1).2 = 0 := hval sub List.mem_cons_self
      rw [runSubmissionsOutShares, perNonceZeroCheckCore_runPrep] at hout
      simp only [hsub, mul_zero, ↓reduceIte, sequenceFin_some, Option.bind_eq_bind,
        Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hout
      rcases hout with ⟨tail, htail, rfl⟩
      have hih := ih tail (fun s hs => hval s (List.mem_cons_of_mem _ hs)) htail
      simp only [perNonceZeroCheckCore, List.sum_cons, List.map_cons, Option.some.injEq] at hih ⊢
      linear_combination hih
  · intro _ n _ ins
    have hconst (vk : Bool → ZMod 5) :
        ((perNonceZeroCheckCore leakOnOne).runPrep vk () n () ins).consistent = true := by
      rw [perNonceZeroCheckCore_runPrep]
      by_cases h0 : vk n * ((ins 0).2 + (ins 1).2) = 0
      · simp only [PrepTranscript.consistent, PrepTranscript.allAccepted, h0, ↓reduceIte,
          Option.isSome_some, implies_true, decide_true, Bool.true_or]
      · simp only [PrepTranscript.consistent, PrepTranscript.anyAccepted, h0, ↓reduceIte,
          Option.isSome_none, Bool.false_eq_true, exists_false, decide_false, Bool.not_false,
          Bool.or_true]
    simp only [disagreementGame, pmf_norm, hconst, Bool.not_true, PMF.bind_const,
      Game.succProbability_pure_false, le_refl]
  · intro _ n _ ins hinv
    have hmul : ∀ y k : ZMod 5, y ≠ 0 → (k * y = 0 ↔ k = 0) := by decide
    have hpt (vk : Bool → ZMod 5) :
        ((perNonceZeroCheckCore leakOnOne).runPrep vk () n () ins).anyAccepted =
          decide (vk n = 0) := by
      rw [perNonceZeroCheckCore_runPrep]
      by_cases h0 : vk n = 0
      · simp only [h0, zero_mul, ↓reduceIte, PrepTranscript.anyAccepted, Option.isSome_some,
          exists_const, decide_true]
      · have hnz : vk n * ((ins 0).2 + (ins 1).2) ≠ 0 := mt (hmul _ (vk n) hinv).mp h0
        simp only [hnz, ↓reduceIte, PrepTranscript.anyAccepted, Option.isSome_none,
          Bool.false_eq_true, exists_false, decide_false, h0]
    have heval : (PMF.uniformOfFintype (Bool → ZMod 5)).map (fun vk => vk n) =
        PMF.uniformOfFintype (ZMod 5) := Cslib.Probability.PMF.uniformOfFintype_pi_map_eval n
    have hgame : (perNonceZeroCheckCore leakOnOne).invalidAcceptGame () n () ins =
        (PMF.uniformOfFintype (ZMod 5)).map (fun k => decide (k = 0)) := by
      have hsvk : ProbComp.eval (perNonceZeroCheckCore leakOnOne).sampleVerifyKey =
          PMF.uniformOfFintype (Bool → ZMod 5) := ProbComp.eval_uniform _
      rw [invalidAcceptGame, ProbComp.eval_bind, hsvk, ← heval, PMF.map_comp]
      simp only [ProbComp.eval_pure, hpt, PMF.map, Function.comp_def]
    rw [hgame, ← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, PMF.map_apply,
      tsum_eq_single (0 : ZMod 5)]
    · simp only [decide_true, ↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat,
        ENNReal.coe_inv (by norm_num : (5 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, le_refl]
    · intro a ha
      simp only [decide_eq_false ha, Bool.true_eq_false, ↓reduceIte]

private theorem perNonceZeroCheckVDAF_isAdaptiveRobust :
    perNonceZeroCheckVDAF.IsAdaptiveRobust (fun _ p => p.2 = 0) (fun _ ms => (ms.map Prod.fst).sum)
      (fun _ _ _ ins => (ins 0).2 + (ins 1).2 = 0)
      (fun _ _ _ ins => ((ins 0).1 + (ins 1).1, (ins 0).2 + (ins 1).2))
      2 (2 * (0 + (5 : ℝ≥0)⁻¹)) :=
  perNonceZeroCheckCore_isAdaptiveRobust false

private noncomputable def perNonceSimMixed (leakOnOne : Bool) (I : Finset (Fin 2)) (j₀ : Fin 2)
    (vk : Bool → ZMod 5) :
    List (Bool ⊕ ClientSubmission Bool Unit (ZMod 5 × ZMod 5) 2) →
    ProbComp (List (ReportCoalitionView Unit (ZMod 5 × ZMod 5) (ZMod 5) (ZMod 5) 2 I) ×
      (ZMod 5 × (Fin 2 → ZMod 5)))
  | [] => pure ([], (0, fun _ => 0))
  | .inl n :: rest => do
    let u ← ProbComp.uniform (ZMod 5 × ZMod 5)
    let tail ← perNonceSimMixed leakOnOne I j₀ vk rest
    pure (⟨(), fun _ => u, [⟨fun j => some (if j = j₀ then -(vk n * u.2) else vk n * u.2),
      some 0⟩]⟩ :: tail.1, (u.1 + tail.2.1, tail.2.2))
  | .inr sub :: rest => do
    let tr := (perNonceZeroCheckCore leakOnOne).runPrep vk () sub.nonce sub.publicShare
      sub.inputShares
    let tail ← perNonceSimMixed leakOnOne I j₀ vk rest
    pure (⟨sub.publicShare, I.restrict sub.inputShares, tr.rounds⟩ :: tail.1,
      (tail.2.1, fun j => (tr.outShares j).getD 0 + tail.2.2 j))

private theorem perNonceZeroCheckCore_simMixed_eq (leakOnOne : Bool) (I : Finset (Fin 2))
    (j₀ : Fin 2) (hj₀ : j₀ ∉ I) (vk : Bool → ZMod 5)
    (entries : List (Report (ZMod 5 × ZMod 5) Bool ⊕
      ClientSubmission Bool Unit (ZMod 5 × ZMod 5) 2))
    (hval : ∀ r, Sum.inl r ∈ entries → r.measurement.2 = 0) :
    let malSum (j : Fin 2) : ZMod 5 :=
      (entries.filterMap (Sum.elim (fun _ => none) fun sub =>
        some (((perNonceZeroCheckCore leakOnOne).runPrep vk () sub.nonce sub.publicShare
          sub.inputShares).outShares j |>.getD 0))).sum
    (ProbComp.eval ((perNonceZeroCheckCore leakOnOne).runMixedBatchPrep I vk () entries)).map
      (fun tr => (tr.reportViews, ((tr.outShares (1 - j₀)).sum - malSum (1 - j₀), malSum))) =
    ProbComp.eval (perNonceSimMixed leakOnOne I j₀ vk (entries.map (Sum.map Report.nonce id))) := by
  have hsh p n : (perNonceZeroCheckCore leakOnOne).shard p n = (ProbComp.uniform (ZMod 5 × ZMod 5)
      >>= fun r => pure ⟨(), fun j => if j = 0 then r else p - r⟩) := rfl
  have hneJ : (1 - j₀ : Fin 2) ≠ j₀ := by fin_cases j₀ <;> decide
  induction entries with
  | nil => simp only [runMixedBatchPrep, perNonceSimMixed, List.map_nil, List.filterMap_nil,
      List.sum_nil, sub_zero, pmf_norm]
  | cons e rest ih =>
    have hih := ih (fun r hr => hval r (List.mem_cons_of_mem _ hr))
    cases e with
    | inl r =>
      let eEq := if j₀ = 0 then Equiv.subLeft r.measurement else Equiv.refl _
      have hr : r.measurement.2 = 0 := hval r List.mem_cons_self
      simp only [runMixedBatchPrep, perNonceSimMixed, List.map_cons, Sum.map_inl, hsh, pmf_norm,
        ProbComp.eval_uniform, ← hih]
      rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv eEq]
      refine congrArg _ (funext fun u => congrArg _ (funext fun tr => ?_))
      set ins : Fin 2 → ZMod 5 × ZMod 5 := fun j => if j = 0 then eEq u else r.measurement - eEq u
      have hstep : (perNonceZeroCheckCore leakOnOne).runPrep vk () r.nonce () ins =
          ⟨[⟨fun j => some (if j = j₀ then -(vk r.nonce * u.2) else vk r.nonce * u.2), some 0⟩],
            fun j => some (if j = j₀ then r.measurement.1 - u.1 else u.1)⟩ := by
        rw [perNonceZeroCheckCore_runPrep]
        simp only [ins, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Prod.snd_sub, hr, zero_sub,
          add_neg_cancel, mul_zero, show (0 : ZMod 5) ≠ 1 by decide, and_false]
        refine PrepTranscript.mk.injEq .. |>.mpr ⟨congrArg (· :: []) (PrepRound.mk.injEq .. |>.mpr
          ⟨funext fun j => by fin_cases j₀ <;> fin_cases j <;> simp [eEq, hr], rfl⟩),
          funext fun j => by fin_cases j₀ <;> fin_cases j <;> simp [eEq]⟩
      have hres : I.restrict ins = fun _ => u := funext fun ⟨j, hj⟩ => by
        have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
        fin_cases j₀ <;> fin_cases j <;> simp_all [ins, eEq, Finset.restrict]
      simp only [hstep, hres, hneJ, ↓reduceIte, List.sum_cons, List.filterMap_cons, Sum.elim_inl,
        add_sub_assoc]
    | inr sub =>
      simp only [runMixedBatchPrep, perNonceSimMixed, List.map_cons, Sum.map_inr, id_eq, pmf_norm,
        ← hih, List.filterMap_cons, Sum.elim_inr, List.sum_cons]
      refine congrArg _ (funext fun tr => ?_)
      cases ((perNonceZeroCheckCore leakOnOne).runPrep vk () sub.nonce sub.publicShare
        sub.inputShares).outShares (1 - j₀) <;>
      simp only [Option.getD_none, Option.getD_some, List.sum_cons, zero_add,
        add_sub_add_left_eq_sub]

private theorem perNonceZeroCheckCore_isMixedBatchTPrivate (leakOnOne : Bool) :
    (perNonceZeroCheckCore leakOnOne).IsStaticSemiHonestMixedBatchTPrivate 1
      (fun _ p => p.2 = 0) (fun _ ms => (ms.map Prod.fst).sum) := by
  intro I hI
  obtain ⟨j₀, hj₀⟩ := (by decide : ∀ S : Finset (Fin 2), S.card ≤ 1 → ∃ j, j ∉ S) I hI
  refine ⟨fun _ layout agg => do
    let vk ← ProbComp.uniform (Bool → ZMod 5)
    let res ← perNonceSimMixed leakOnOne I j₀ vk layout
    pure ⟨vk, res.1, fun j => if j = j₀ then (agg - res.2.1) + res.2.2 j₀ else res.2.1 + res.2.2 j⟩,
    fun ⟨⟩ entries hvalid => ?_⟩
  simp only [realMixedBatchView, pmf_norm, show ProbComp.eval (perNonceZeroCheckCore
      leakOnOne).sampleVerifyKey = PMF.uniformOfFintype _ from ProbComp.eval_uniform _,
    ProbComp.eval_uniform]
  refine congrArg _ (funext fun vk => ?_)
  rw [← perNonceZeroCheckCore_simMixed_eq leakOnOne I j₀ hj₀ vk entries hvalid, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun tr htr => congrArg PMF.pure ?_
  have hsum := (perNonceZeroCheckCore_mixedBatch_support leakOnOne I vk entries hvalid tr htr).2
  have hagg outs : (perNonceZeroCheckCore leakOnOne).aggregate () outs = outs.sum := rfl
  simp only [hagg, List.map_map, Function.comp_def, BatchCoalitionView.mk.injEq, true_and]
  funext j
  fin_cases j₀ <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.zero_ne_one,
      show (1 : Fin 2) ≠ 0 by decide, sub_zero, sub_self, sub_add_cancel] <;>
    linear_combination hsum

/-- Positive witness: `perNonceZeroCheckVDAF` over `ZMod 5` (`s = 2`, `Nonce = Bool`, non-trivial
valid and invalid measurements) simultaneously satisfies `IsCorrect`, `IsAdaptiveRobust` for
`Q = 2` queries (with both `.prep` and `.aggregate` oracle channels) with error `2 / 5 < 1`,
`IsStaticSemiHonestMixedBatchTPrivate 1`, `IsStaticSemiHonestHonestClientTPrivate 1`, and
`IsStaticSemiHonestSecure 1 2`. -/
private example :
    let valid : Unit → ZMod 5 × ZMod 5 → Prop := fun _ p => p.2 = 0
    let aggFn : Unit → List (ZMod 5 × ZMod 5) → ZMod 5 := fun _ ms => (ms.map Prod.fst).sum
    let validReport : Unit → Bool → Unit → (Fin 2 → ZMod 5 × ZMod 5) → Prop :=
      fun _ _ _ ins => (ins 0).2 + (ins 1).2 = 0
    let refine : Unit → Bool → Unit → (Fin 2 → ZMod 5 × ZMod 5) → ZMod 5 × ZMod 5 :=
      fun _ _ _ ins => ((ins 0).1 + (ins 1).1, (ins 0).2 + (ins 1).2)
    let ε : ℝ≥0 := 2 * (0 + (5 : ℝ≥0)⁻¹)
    valid () (1, 0) ∧ ¬ valid () (1, 1) ∧ (ε : ℝ) < 1 ∧
    perNonceZeroCheckVDAF.IsCorrect valid aggFn ∧
    perNonceZeroCheckVDAF.IsAdaptiveRobust valid aggFn validReport refine 2 ε ∧
    perNonceZeroCheckVDAF.IsStaticSemiHonestMixedBatchTPrivate 1 valid aggFn ∧
    perNonceZeroCheckVDAF.IsStaticSemiHonestHonestClientTPrivate 1 valid aggFn ∧
    perNonceZeroCheckVDAF.IsStaticSemiHonestSecure 1 2 valid aggFn validReport refine ε := by
  have hPriv := perNonceZeroCheckCore_isMixedBatchTPrivate false
  exact ⟨rfl, by decide, by norm_num, perNonceZeroCheckCore_isCorrect false,
    perNonceZeroCheckVDAF_isAdaptiveRobust, hPriv, hPriv.toHonestClient,
    ⟨perNonceZeroCheckVDAF_isAdaptiveRobust, hPriv⟩⟩

/-- Separation witness (malicious-aggregator vs static semi-honest privacy): modifying `prepNext` in
`perNonceZeroCheckCore true` to emit `.continue st st` when `msg = 1` preserves
`IsStaticSemiHonestSecure 1 2` at `2 / 5 < 1`, yet on a 2-report honest batch a single malicious
aggregator `0` forcing `msg = 1` on report 1 causes honest aggregator `1` to emit its raw share
`m₁ - r₁` in `trailingContinueRounds`, recovering `m₁` directly. -/
private example (m₁ r₁ : ZMod 5) :
    let vMal := perNonceZeroCheckCore true
    let valid : Unit → ZMod 5 × ZMod 5 → Prop := fun _ p => p.2 = 0
    let aggFn : Unit → List (ZMod 5 × ZMod 5) → ZMod 5 := fun _ ms => (ms.map Prod.fst).sum
    let validReport : Unit → Bool → Unit → (Fin 2 → ZMod 5 × ZMod 5) → Prop :=
      fun _ _ _ ins => (ins 0).2 + (ins 1).2 = 0
    let refine : Unit → Bool → Unit → (Fin 2 → ZMod 5 × ZMod 5) → ZMod 5 × ZMod 5 :=
      fun _ _ _ ins => ((ins 0).1 + (ins 1).1, (ins 0).2 + (ins 1).2)
    let ε : ℝ≥0 := 2 * (0 + (5 : ℝ≥0)⁻¹)
    let steps : Fin 2 → PrepStep (ZMod 5) (ZMod 5) (ZMod 5) :=
      fun j => vMal.prepNext (if j = 0 then r₁ else m₁ - r₁) 1
    let leakedShare := ((trailingContinueRounds (PrepMessage := ZMod 5) steps).head?.bind
      fun rd => rd.shares 1).getD 0
    vMal.IsStaticSemiHonestSecure 1 2 valid aggFn validReport refine ε ∧
    r₁ + leakedShare = m₁ := by
  refine ⟨⟨perNonceZeroCheckCore_isAdaptiveRobust true,
    perNonceZeroCheckCore_isMixedBatchTPrivate true⟩, ?_⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hne : (1 : ZMod 5) ≠ 0 := by decide
  dsimp only [perNonceZeroCheckCore, trailingContinueRounds]
  simp only [hne, ↓reduceIte, Bool.true_and, decide_true, PrepStep.toContinue?,
    Option.isSome_some, exists_const, List.head?_cons, Option.bind_some, Option.map_some,
    Option.getD_some, h10]
  ring

/-- Negative witness (`rejectAllVDAF`): a VDAF that always aborts in `prepInit` satisfies
standalone `IsSingleReportPrepRobust _ 0`, yet fails `IsCorrect`, `IsSingleReportRobust`,
`IsAdaptiveRobust`, and `IsStaticSemiHonestSecure` for every choice of `validReport`, `refine`,
`Q`, `t`, and `ε`. -/
private example :
    let vRej : VDAF 2 Bool Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Bool :=
      { prepRounds := 1, sampleVerifyKey := pure (), shard := fun _ _ => pure ⟨(), fun _ => ()⟩
        prepInit := fun _ _ _ _ _ _ => none, prepSharesToPrep := fun _ _ => none
        prepNext := fun _ _ => .reject, aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some false }
    vRej.IsSingleReportPrepRobust (fun _ _ _ _ => True) 0 ∧
    ¬ vRej.IsCorrect (fun _ _ => True) (fun _ _ => false) ∧
    (∀ validReport refine ε,
      ¬ vRej.IsSingleReportRobust (fun _ _ => True) (fun _ _ => false) validReport refine ε) ∧
    (∀ validReport refine Q ε,
      ¬ vRej.IsAdaptiveRobust (fun _ _ => True) (fun _ _ => false) validReport refine Q ε) ∧
    (∀ t Q validReport refine ε,
      ¬ vRej.IsStaticSemiHonestSecure t Q (fun _ _ => True) (fun _ _ => false)
        validReport refine ε) := by
  intro vRej
  have hprep (ap n pub : Unit) (ins : Fin 2 → Unit) :
      vRej.runPrep () ap n pub ins = ⟨[⟨fun _ => none, none⟩], fun _ => none⟩ := by
    simp only [VDAF.runPrep, vRej, sequenceFin, Option.bind_eq_bind, Option.bind_none,
      Option.map_none]
  have hnotCorr : ¬ vRej.IsCorrect (fun _ _ => True) (fun _ _ => false) := by
    intro hcorr
    have hsvk : vRej.sampleVerifyKey = pure () := rfl
    have hsh : vRej.shard true () = pure ⟨(), fun _ => ()⟩ := rfl
    have hnone : ¬ ∀ j : Fin 2, (none : Option Unit).isSome = true := fun h => by
      have h0 := h 0
      simp only [Option.isSome_none, Bool.false_eq_true] at h0
    have h1 := hcorr () [⟨true, ()⟩] (fun _ _ => trivial)
    simp only [runHonestBatch, runBatchPrep, hsvk, hsh, pmf_norm, hprep,
      PrepTranscript.allAccepted, hnone, decide_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] at h1
    have h2 := congrArg (fun p => p none) h1
    simp only [PMF.pure_apply, ↓reduceIte, reduceCtorEq, one_ne_zero] at h2
  refine ⟨⟨fun ap n pub ins => ?_, fun _ _ _ _ h => absurd trivial h⟩,
    hnotCorr, fun _ _ _ h => hnotCorr h.correct, fun _ _ _ _ h => hnotCorr h.correct,
    fun _ _ _ _ _ h => hnotCorr h.robust.correct⟩
  have hsvk : vRej.sampleVerifyKey = pure () := rfl
  simp only [disagreementGame, hsvk, pmf_norm, hprep, PrepTranscript.consistent,
    PrepTranscript.anyAccepted, Option.isSome_none, Bool.false_eq_true, exists_false,
    decide_false, Bool.not_false, Bool.or_true, Bool.not_true, Game.succProbability_pure_false,
    le_refl]

private noncomputable def backdooredVDAF (Nonce : Type) :
    VDAF 2 (ZMod 5) Unit (ZMod 5) Nonce (Option (ZMod 5)) (ZMod 5)
      (ZMod 5 × Option (ZMod 5) × ZMod 5) (ZMod 5 × ZMod 5) (ZMod 5 × ZMod 5)
      (ZMod 5) (ZMod 5) (ZMod 5) where
  prepRounds := 1
  sampleVerifyKey := ProbComp.uniform (ZMod 5)
  shard m _ := do
    let r ← ProbComp.uniform (ZMod 5)
    pure ⟨none, fun j => if j = 0 then r else m - r⟩
  prepInit vk _ _ _ pub sh := some ⟨(vk, pub, sh), (vk, sh)⟩
  prepSharesToPrep _ ps := some ((ps 0).1, (ps 0).2 + (ps 1).2)
  prepNext st msg := if msg.2 = 0 ∨ st.2.1 = some st.1 then .finish st.2.2 else .reject
  aggregate _ outs := outs.sum
  unshard _ aggs _ := some (aggs 0 + aggs 1)

private theorem backdooredVDAF_runPrep {Nonce : Type} (vk : ZMod 5) (n : Nonce)
    (pub : Option (ZMod 5)) (ins : Fin 2 → ZMod 5) :
    (backdooredVDAF Nonce).runPrep vk () n pub ins =
      ⟨[⟨fun j => some (vk, ins j), some (vk, ins 0 + ins 1)⟩],
        fun j => if ins 0 + ins 1 = 0 ∨ pub = some vk then some (ins j) else none⟩ := by
  simp only [VDAF.runPrep, VDAF.runPrepSteps, backdooredVDAF, sequenceFin_some]
  by_cases h : ins 0 + ins 1 = 0 ∨ pub = some vk <;>
    simp only [trailingContinueRounds, h, ↓reduceIte, PrepStep.toContinue?, Option.isSome_none,
      Bool.false_eq_true, exists_false, PrepStep.toFinish?]

private theorem backdooredVDAF_isCorrect (Nonce : Type) :
    (backdooredVDAF Nonce).IsCorrect (fun _ m => m = 0) (fun _ ms => ms.sum) := by
  have hsh (m : ZMod 5) (n : Nonce) : (backdooredVDAF Nonce).shard m n = (do
      let r ← ProbComp.uniform (ZMod 5); pure ⟨none, fun j => if j = 0 then r else m - r⟩) := rfl
  have hsupp (vk : ZMod 5) (rs : List (Report (ZMod 5) Nonce))
      (hrs : ∀ r ∈ rs, r.measurement = 0)
      (tr : BatchPrepTrace (Option (ZMod 5)) (ZMod 5) (ZMod 5 × ZMod 5) (ZMod 5 × ZMod 5)
        (ZMod 5) 2 ∅)
      (htr : tr ∈ (ProbComp.eval ((backdooredVDAF Nonce).runBatchPrep ∅ vk () rs)).support) :
      tr.allReportsAccepted = true ∧
        (tr.outShares 0).sum + (tr.outShares 1).sum = (rs.map Report.measurement).sum := by
    induction rs generalizing tr with
    | nil =>
      simp only [runBatchPrep, pmf_norm, PMF.mem_support_pure_iff] at htr; subst htr
      simp only [List.sum_nil, add_zero, List.map_nil, and_self]
    | cons r rest ih =>
      simp only [runBatchPrep, hsh, pmf_norm, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at htr
      rcases htr with ⟨x, _, tail, htail, rfl⟩
      have hr : r.measurement = 0 := hrs r List.mem_cons_self
      have ⟨hacc, hsum⟩ := ih (fun r' h => hrs r' (List.mem_cons_of_mem _ h)) tail htail
      rw [backdooredVDAF_runPrep]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hr, zero_sub, add_neg_cancel, true_or,
        PrepTranscript.allAccepted, Option.isSome_some, implies_true, decide_true, hacc,
        Bool.and_self, List.sum_cons, List.map_cons, true_and]
      linear_combination hsum
  intro ⟨⟩ reports hvalid
  simp only [runHonestBatch, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun vk _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun tr htr => ?_
  have ⟨hacc, hsum⟩ := hsupp vk reports hvalid tr htr
  simp only [hacc, ↓reduceIte, backdooredVDAF, hsum, ProbComp.eval_pure]

private theorem backdooredVDAF_singleReportRobust (Nonce : Type) :
    (backdooredVDAF Nonce).IsSingleReportRobust (fun _ m => m = 0) (fun _ ms => ms.sum)
      (fun _ _ _ ins => ins 0 + ins 1 = 0) (fun _ _ _ ins => ins 0 + ins 1) (5 : ℝ≥0)⁻¹ := by
  have hsvk : (backdooredVDAF Nonce).sampleVerifyKey = ProbComp.uniform (ZMod 5) := rfl
  refine ⟨backdooredVDAF_isCorrect Nonce, ⟨?_, ?_⟩, ⟨fun _ _ _ _ h => h, ?_⟩⟩
  · intro _ n pub ins
    have hconst (vk : ZMod 5) :
        ((backdooredVDAF Nonce).runPrep vk () n pub ins).consistent = true := by
      rw [backdooredVDAF_runPrep]
      by_cases h : ins 0 + ins 1 = 0 ∨ pub = some vk
      · simp only [PrepTranscript.consistent, PrepTranscript.allAccepted, h, ↓reduceIte,
          Option.isSome_some, implies_true, decide_true, Bool.true_or]
      · simp only [PrepTranscript.consistent, PrepTranscript.anyAccepted, h, ↓reduceIte,
          Option.isSome_none, Bool.false_eq_true, exists_false, decide_false, Bool.not_false,
          Bool.or_true]
    simp only [disagreementGame, pmf_norm, hconst, Bool.not_true, PMF.bind_const,
      Game.succProbability_pure_false, zero_le]
  · intro _ n pub ins hinv
    have hany (vk : ZMod 5) :
        ((backdooredVDAF Nonce).runPrep vk () n pub ins).anyAccepted = decide (pub = some vk) := by
      rw [backdooredVDAF_runPrep]
      by_cases hp : pub = some vk
      · simp only [hp, or_true, ↓reduceIte, PrepTranscript.anyAccepted, Option.isSome_some,
          exists_const, decide_true]
      · simp only [PrepTranscript.anyAccepted, hinv, hp, or_self, ↓reduceIte, Option.isSome_none,
          Bool.false_eq_true, exists_false, decide_false]
    cases pub with
    | none =>
      simp only [invalidAcceptGame, pmf_norm, hany, reduceCtorEq, decide_false, PMF.bind_const,
        Game.succProbability_pure_false, zero_le]
    | some v =>
      rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
      simp only [invalidAcceptGame, hsvk, pmf_norm, ProbComp.eval_uniform, hany, Option.some.injEq,
        PMF.bind_apply, PMF.pure_apply]
      rw [tsum_eq_single v]
      · simp only [decide_true, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply, ZMod.card,
          Nat.cast_ofNat, ENNReal.coe_inv (by norm_num : (5 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat,
          le_refl]
      · intro a ha
        simp only [decide_eq_false (Ne.symm ha), Bool.true_eq_false, ↓reduceIte, mul_zero]
  · intro vk _ _ subs outLists hval hout
    induction subs generalizing outLists with
    | nil =>
      simp only [runSubmissionsOutShares, Option.some.injEq] at hout; subst hout
      simp only [backdooredVDAF, List.sum_nil, add_zero, List.map_nil]
    | cons sub rest ih =>
      have hsub : sub.inputShares 0 + sub.inputShares 1 = 0 := hval sub List.mem_cons_self
      rw [runSubmissionsOutShares, backdooredVDAF_runPrep] at hout
      simp only [hsub, true_or, ↓reduceIte, sequenceFin_some, Option.bind_eq_bind,
        Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hout
      rcases hout with ⟨tail, htail, rfl⟩
      have hih := ih tail (fun s hs => hval s (List.mem_cons_of_mem _ hs)) htail
      simp only [backdooredVDAF, List.sum_cons, List.map_cons, Option.some.injEq] at hih ⊢
      linear_combination hih

private def backdoorForgeAdv :
    ProbOracleComp
      (PrepOracleSpec Unit Bool (Option (ZMod 5)) (ZMod 5) (ZMod 5 × ZMod 5)
        (ZMod 5 × ZMod 5) (ZMod 5) 2)
      Unit := do
  let r1 ← ProbOracleComp.query (.prep () ⟨false, none, fun _ => 0⟩)
  let leakedVk := (r1.bind fun resp =>
    (resp.rounds.head?.bind fun rd => rd.shares 0).map Prod.fst).getD 0
  let _ ← ProbOracleComp.query (.prep () ⟨true, some leakedVk, fun j => if j = 0 then 1 else 0⟩)
  pure ()

private theorem backdoorForgeAdv_isQueryBounded : backdoorForgeAdv.IsQueryBounded 2 :=
  ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure () 0)

private theorem backdoorForgeAdv_succ_one
    (validReport : Unit → Bool → Option (ZMod 5) → (Fin 2 → ZMod 5) → Prop)
    (hnotVR : ∀ vk : ZMod 5, ¬ validReport () true (some vk) (fun j => if j = 0 then 1 else 0)) :
    Game.succProbability
      ((backdooredVDAF Bool).adaptivePrepRobustGame validReport backdoorForgeAdv) = 1 := by
  have hwin (vk : ZMod 5) :
      (ProbOracleComp.runWith ((backdooredVDAF Bool).adaptivePrepOracle validReport vk)
          backdoorForgeAdv ⟨[], [], false⟩).map (fun res => res.2.won) = PMF.pure true := by
    have hq1 : (backdooredVDAF Bool).adaptivePrepOracle validReport vk
        (.prep () ⟨false, none, fun _ => 0⟩) ⟨[], [], false⟩ =
        PMF.pure
          (some ⟨[⟨fun _ => some (vk, 0), some (vk, 0 + 0)⟩], fun _ => true⟩,
            ⟨[false], [((false, ()), fun _ => 0)], (backdooredVDAF Bool).prepQueryBad validReport vk
              () ⟨false, none, fun _ => 0⟩⟩) := by
      simp only [adaptivePrepOracle, backdooredVDAF_runPrep, List.not_mem_nil, ↓reduceIte,
        add_zero, true_or, sequenceFin_some, Option.isSome_some, Bool.false_or]
    have hbad2 : (backdooredVDAF Bool).prepQueryBad validReport vk
        () ⟨true, some vk, fun j => if j = 0 then 1 else 0⟩ = true := by
      have hd : (open Classical in
          decide (¬ validReport () true (some vk) (fun j => if j = 0 then 1 else 0))) = true := by
        classical exact decide_eq_true (hnotVR vk)
      simp only [prepQueryBad, backdooredVDAF_runPrep, or_true, ↓reduceIte,
        PrepTranscript.anyAccepted, Option.isSome_some, exists_const, decide_true, hd,
        Bool.true_and, Bool.or_true]
    rw [backdoorForgeAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq1,
      PMF.pure_bind]
    simp only [Option.bind_some, List.head?_cons, Option.map_some, Option.getD_some,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      adaptivePrepOracle, List.mem_singleton, Bool.true_eq_false, ↓reduceIte, hbad2,
      Bool.or_true, PMF.pure_bind, PMF.pure_map]
  simp only [adaptivePrepRobustGame, hwin, PMF.bind_const, Game.succProbability_pure_true]

/-- Boundary + negative witness (`backdooredVDAF Unit`): broadcasting `vk` in round-1 `PrepShare`
still passes `IsCorrect` and single-report `IsSingleReportRobust` at `1 / 5 < 1`, yet fails
`IsAdaptiveRobust` for `Q = 2` because `Nonce = Unit` cannot supply two distinct nonces. -/
private example :
    (backdooredVDAF Unit).IsCorrect (fun _ m => m = 0) (fun _ ms => ms.sum) ∧
    (backdooredVDAF Unit).IsSingleReportRobust (fun _ m => m = 0) (fun _ ms => ms.sum)
      (fun _ _ _ ins => ins 0 + ins 1 = 0) (fun _ _ _ ins => ins 0 + ins 1) (5 : ℝ≥0)⁻¹ ∧
    ∀ validReport refine ε,
      ¬ (backdooredVDAF Unit).IsAdaptiveRobust (fun _ m => m = 0) (fun _ ms => ms.sum)
        validReport refine 2 ε := by
  refine ⟨backdooredVDAF_isCorrect Unit, backdooredVDAF_singleReportRobust Unit, fun _ _ _ h => ?_⟩
  rcases h.distinctNonces with ⟨f, hf⟩
  have h01 : (0 : Fin 2) = 1 := hf (Subsingleton.elim _ _)
  exact absurd h01 (by decide)

/-- Checked attack witness on `adaptivePrepRobustGame`: the 2-query adaptive adversary
`backdoorForgeAdv` reads `vk` from report 1's broadcast `PrepShare` (`nonce = false`) and forges
an invalid measurement `1 ≠ 0` on report 2 (`nonce = true`), winning `adaptivePrepRobustGame` with
exact probability `1`. -/
private example :
    Game.succProbability ((backdooredVDAF Bool).adaptivePrepRobustGame
      (fun _ _ _ ins => ins 0 + ins 1 = 0) backdoorForgeAdv) = 1 :=
  backdoorForgeAdv_succ_one _ fun _ => by decide

/-- Negative witness (`backdooredVDAF Bool`): even with multi-report nonces (`Bool`) and passing
`IsSingleReportRobust` at `1 / 5 < 1`, `backdooredVDAF Bool` fails `IsAdaptiveRobust` for `Q = 2`
under EVERY `validReport`, `refine`, and `(ε : ℝ) < 1`. -/
private example :
    (backdooredVDAF Bool).IsSingleReportRobust (fun _ m => m = 0) (fun _ ms => ms.sum)
      (fun _ _ _ ins => ins 0 + ins 1 = 0) (fun _ _ _ ins => ins 0 + ins 1) (5 : ℝ≥0)⁻¹ ∧
    ∀ validReport refine (ε : ℝ≥0), (ε : ℝ) < 1 →
      ¬ (backdooredVDAF Bool).IsAdaptiveRobust (fun _ m => m = 0) (fun _ ms => ms.sum)
        validReport refine 2 ε := by
  refine ⟨backdooredVDAF_singleReportRobust Bool, fun validReport refine ε hε hRob => ?_⟩
  let insBad : Fin 2 → ZMod 5 := fun j => if j = 0 then 1 else 0
  have hnotVR (vk : ZMod 5) : ¬ validReport () true (some vk) insBad := by
    intro hvr
    have hsupp : vk ∈ (ProbComp.eval (backdooredVDAF Bool).sampleVerifyKey).support := by
      simp only [backdooredVDAF, ProbComp.eval_uniform]
      exact Cslib.Probability.PMF.mem_support_uniformOfFintype vk
    have hrun : (backdooredVDAF Bool).runSubmissionsOutShares vk () [⟨true, some vk, insBad⟩] =
        some (fun j => [insBad j]) := by
      simp only [runSubmissionsOutShares, backdooredVDAF_runPrep, or_true, ↓reduceIte,
        sequenceFin_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have hun := hRob.refinement.unshard_eq vk hsupp () [⟨true, some vk, insBad⟩]
      (fun j => [insBad j]) (fun s hs => (List.mem_singleton.mp hs) ▸ hvr) hrun
    have href : refine () true (some vk) insBad = 0 :=
      hRob.refinement.refine_valid () true (some vk) insBad hvr
    simp only [backdooredVDAF, insBad, List.sum_cons, List.sum_nil, add_zero, List.map_cons,
      List.map_nil, href, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Option.some.injEq] at hun
    exact absurd hun (by decide)
  have hone := backdoorForgeAdv_succ_one validReport hnotVR
  have hle : (1 : ℝ) ≤ (ε : ℝ) := by
    exact_mod_cast hone ▸ hRob.adaptivePrepRobust backdoorForgeAdv backdoorForgeAdv_isQueryBounded
  linarith

/-! ### `AggShare` Oracle, Mixed-Batch Privacy, and Single-`AggParam` Boundary Witnesses -/

private noncomputable def aggShareBackdoorVDAF :
    VDAF 2 (ZMod 5 × ZMod 5) Unit (ZMod 5) (Fin 3) (Option (ZMod 5)) (ZMod 5 × ZMod 5)
      (ZMod 5 × Option (ZMod 5) × (ZMod 5 × ZMod 5)) (ZMod 5) (ZMod 5)
      (ZMod 5 × (ZMod 5 × ZMod 5)) (Option (ZMod 5) × (ZMod 5 × ZMod 5)) (ZMod 5 × ZMod 5) where
  prepRounds := 1
  sampleVerifyKey := ProbComp.uniform (ZMod 5)
  shard m _ := do
    let r ← ProbComp.uniform (ZMod 5 × ZMod 5)
    pure ⟨none, fun j => if j = 0 then r else m - r⟩
  prepInit vk _ _ _ pub sh := some ⟨(vk, pub, sh), sh.2⟩
  prepSharesToPrep _ ps := some (ps 0 + ps 1)
  prepNext st msg := if msg = 0 ∨ st.2.1 = some st.1 then .finish (st.1, st.2.2) else .reject
  aggregate _ outs := (outs.head?.map Prod.fst, (outs.map Prod.snd).sum)
  unshard _ aggs _ := some ((aggs 0).2 + (aggs 1).2)

private theorem aggShareBackdoorVDAF_runPrep (vk : ZMod 5) (n : Fin 3) (pub : Option (ZMod 5))
    (ins : Fin 2 → ZMod 5 × ZMod 5) :
    aggShareBackdoorVDAF.runPrep vk () n pub ins =
      ⟨[⟨fun j => some (ins j).2, some ((ins 0).2 + (ins 1).2)⟩],
        fun j => if (ins 0).2 + (ins 1).2 = 0 ∨ pub = some vk then some (vk, ins j) else none⟩ := by
  simp only [VDAF.runPrep, VDAF.runPrepSteps, aggShareBackdoorVDAF, sequenceFin_some]
  by_cases h : (ins 0).2 + (ins 1).2 = 0 ∨ pub = some vk <;>
    simp only [trailingContinueRounds, h, ↓reduceIte, PrepStep.toContinue?, Option.isSome_none,
      Bool.false_eq_true, exists_false, PrepStep.toFinish?]

private def aggShareForgeAdv :
    ProbOracleComp
      (PrepOracleSpec Unit (Fin 3) (Option (ZMod 5)) (ZMod 5 × ZMod 5) (ZMod 5) (ZMod 5)
        (Option (ZMod 5) × (ZMod 5 × ZMod 5)) 2)
      Unit := do
  let _ ← ProbOracleComp.query (.prep () ⟨0, none, fun _ => (0, 0)⟩)
  let agg? ← ProbOracleComp.query (.aggregate () [0])
  let leakedVk := (agg?.bind fun aggs => (aggs 0).1).getD 0
  let _ ← ProbOracleComp.query
    (.prep () ⟨1, some leakedVk, fun j => if j = 0 then (0, 1) else (0, 0)⟩)
  pure ()

private theorem aggShareForgeAdv_succ_one
    (validReport : Unit → Fin 3 → Option (ZMod 5) → (Fin 2 → ZMod 5 × ZMod 5) → Prop)
    (hnotVR : ∀ vk : ZMod 5,
      ¬ validReport () 1 (some vk) (fun j => if j = 0 then (0, 1) else (0, 0))) :
    Game.succProbability
      (aggShareBackdoorVDAF.adaptivePrepRobustGame validReport aggShareForgeAdv) = 1 := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have hwin (vk : ZMod 5) :
      (ProbOracleComp.runWith (aggShareBackdoorVDAF.adaptivePrepOracle validReport vk)
          aggShareForgeAdv ⟨[], [], false⟩).map (fun res => res.2.won) = PMF.pure true := by
    have hq1 : aggShareBackdoorVDAF.adaptivePrepOracle validReport vk
        (.prep () ⟨0, none, fun _ => (0, 0)⟩) ⟨[], [], false⟩ =
        PMF.pure
          (some ⟨[⟨fun _ => some 0, some (0 + 0)⟩], fun _ => true⟩,
            ⟨[0], [((0, ()), fun _ => (vk, (0, 0)))],
              aggShareBackdoorVDAF.prepQueryBad validReport vk ()
                ⟨0, none, fun _ => (0, 0)⟩⟩) := by
      simp only [adaptivePrepOracle, aggShareBackdoorVDAF_runPrep, List.not_mem_nil, ↓reduceIte,
        add_zero, true_or, sequenceFin_some, Option.isSome_some, Bool.false_or]
    have hq2 (w : Bool) : aggShareBackdoorVDAF.adaptivePrepOracle validReport vk
        (.aggregate () [0]) ⟨[0], [((0, ()), fun _ => (vk, (0, 0)))], w⟩ =
        PMF.pure (some (fun _ => (some vk, (0, 0))),
          ⟨[0], [((0, ()), fun _ => (vk, (0, 0)))], w⟩) := by
      simp only [adaptivePrepOracle, List.nodup_singleton, ↓reduceIte, List.mapM_cons,
        List.mapM_nil, List.find?_cons, decide_eq_true trivial, Option.map_some,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, aggShareBackdoorVDAF,
        List.map_cons, List.map_nil, List.head?_cons, List.sum_cons, List.sum_nil, add_zero]
    have hbad3 : aggShareBackdoorVDAF.prepQueryBad validReport vk ()
        ⟨1, some vk, fun j => if j = 0 then (0, 1) else (0, 0)⟩ = true := by
      have hd : (open Classical in
          decide (¬ validReport () 1 (some vk)
            (fun j => if j = 0 then (0, 1) else (0, 0)))) = true := by
        classical exact decide_eq_true (hnotVR vk)
      simp only [prepQueryBad, aggShareBackdoorVDAF_runPrep, or_true, ↓reduceIte,
        PrepTranscript.anyAccepted, Option.isSome_some, exists_const, decide_true, hd,
        Bool.true_and, Bool.or_true]
    rw [aggShareForgeAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq1,
      PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq2, PMF.pure_bind]
    simp only [Option.bind_some, Option.getD_some, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, adaptivePrepOracle,
      List.mem_singleton, h10, ↓reduceIte, hbad3, Bool.or_true, PMF.pure_bind, PMF.pure_map]
  simp only [adaptivePrepRobustGame, hwin, PMF.bind_const, Game.succProbability_pure_true]

/-- Negative witness (`aggShareBackdoorVDAF`): copying `vk` into `OutShare` and emitting it in
`AggShare` (ignored by `unshard`) is caught by the `.aggregate` oracle channel: the 3-query
adversary `aggShareForgeAdv` wins `adaptivePrepRobustGame` with exact probability `1`, refuting
`IsAdaptiveRobust` for `Q = 3` under EVERY `validReport`, `refine`, and `(ε : ℝ) < 1`. -/
private example :
    aggShareForgeAdv.IsQueryBounded 3 ∧
    Game.succProbability (aggShareBackdoorVDAF.adaptivePrepRobustGame
      (fun _ _ _ ins => (ins 0).2 + (ins 1).2 = 0) aggShareForgeAdv) = 1 ∧
    ∀ validReport refine (ε : ℝ≥0), (ε : ℝ) < 1 →
      ¬ aggShareBackdoorVDAF.IsAdaptiveRobust (fun _ m => m.2 = 0) (fun _ ms => ms.sum)
        validReport refine 3 ε := by
  have hBound : aggShareForgeAdv.IsQueryBounded 3 :=
    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure () 0)
  refine ⟨hBound, aggShareForgeAdv_succ_one _ fun _ => by decide,
    fun validReport refine ε hε hRob => ?_⟩
  let insBad : Fin 2 → ZMod 5 × ZMod 5 := fun j => if j = 0 then (0, 1) else (0, 0)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hnotVR (vk : ZMod 5) : ¬ validReport () 1 (some vk) insBad := by
    intro hvr
    have hsupp : vk ∈ (ProbComp.eval aggShareBackdoorVDAF.sampleVerifyKey).support := by
      simp only [aggShareBackdoorVDAF, ProbComp.eval_uniform]
      exact Cslib.Probability.PMF.mem_support_uniformOfFintype vk
    have hrun : aggShareBackdoorVDAF.runSubmissionsOutShares vk () [⟨1, some vk, insBad⟩] =
        some (fun j => [(vk, insBad j)]) := by
      simp only [runSubmissionsOutShares, aggShareBackdoorVDAF_runPrep, or_true, ↓reduceIte,
        sequenceFin_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have hun := hRob.refinement.unshard_eq vk hsupp () [⟨1, some vk, insBad⟩]
      (fun j => [(vk, insBad j)]) (fun s hs => (List.mem_singleton.mp hs) ▸ hvr) hrun
    have href : (refine () 1 (some vk) insBad).2 = 0 :=
      hRob.refinement.refine_valid () 1 (some vk) insBad hvr
    simp only [aggShareBackdoorVDAF, insBad, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, ↓reduceIte, h10, Option.some.injEq] at hun
    have hsnd := congrArg Prod.snd hun
    rw [href] at hsnd
    simp only [Prod.snd_add, add_zero] at hsnd
    exact absurd hsnd (by decide)
  have hone := aggShareForgeAdv_succ_one validReport hnotVR
  have hle : (1 : ℝ) ≤ (ε : ℝ) := by
    exact_mod_cast hone ▸ hRob.adaptivePrepRobust aggShareForgeAdv hBound
  linarith

/-- Negative witness (`shareDumpVDAF`): branching in `aggregate` on a client-controlled `Bool`
`PublicShare` flag never set by honest `shard` leaks individual honest measurements in a mixed
batch with zero corrupted aggregators (`I = ∅`), refuting `IsStaticSemiHonestMixedBatchTPrivate 0`
and `IsStaticSemiHonestSecure`. -/
private example :
    let vDump : VDAF 2 (ZMod 5) Unit Unit (Fin 3) Bool (ZMod 5)
        (Bool × ZMod 5) Unit Unit (Bool × ZMod 5) (List (ZMod 5) ⊕ ZMod 5) (ZMod 5) :=
      { prepRounds := 1
        sampleVerifyKey := pure ()
        shard := fun m _ => do
          let r ← ProbComp.uniform (ZMod 5)
          pure ⟨false, fun j => if j = 0 then r else m - r⟩
        prepInit := fun _ _ _ _ pub sh => some ⟨(pub, sh), ()⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun st _ => .finish st
        aggregate := fun _ outs =>
          if outs.any Prod.fst then .inl (outs.map Prod.snd) else .inr (outs.map Prod.snd).sum
        unshard := fun _ aggs _ =>
          some (Sum.elim List.sum id (aggs 0) + Sum.elim List.sum id (aggs 1)) }
    ¬ vDump.IsStaticSemiHonestMixedBatchTPrivate 0 (fun _ _ => True) (fun _ ms => ms.sum) ∧
    ∀ t Q validReport refine ε,
      ¬ vDump.IsStaticSemiHonestSecure t Q (fun _ _ => True) (fun _ ms => ms.sum)
        validReport refine ε := by
  intro vDump
  have hnotPriv :
      ¬ vDump.IsStaticSemiHonestMixedBatchTPrivate 0 (fun _ _ => True) (fun _ ms => ms.sum) := by
    intro hPriv
    obtain ⟨sim, hSim⟩ := hPriv ∅ (by simp only [Finset.card_empty, le_refl])
    let mal : ClientSubmission (Fin 3) Bool (ZMod 5) 2 := ⟨2, true, fun _ => 0⟩
    let b₁ : List (Report (ZMod 5) (Fin 3) ⊕ ClientSubmission (Fin 3) Bool (ZMod 5) 2) :=
      [.inl ⟨1, 0⟩, .inl ⟨2, 1⟩, .inr mal]
    let b₂ : List (Report (ZMod 5) (Fin 3) ⊕ ClientSubmission (Fin 3) Bool (ZMod 5) 2) :=
      [.inl ⟨0, 0⟩, .inl ⟨3, 1⟩, .inr mal]
    let extract : BatchCoalitionView Unit Bool (ZMod 5) Unit Unit
        (List (ZMod 5) ⊕ ZMod 5) 2 ∅ → ZMod 5 := fun bv =>
      match bv.aggShares 0, bv.aggShares 1 with
      | .inl (a :: _), .inl (b :: _) => a + b
      | _, _ => 0
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hprep (n : Fin 3) (pub : Bool) (ins : Fin 2 → ZMod 5) :
        vDump.runPrep () () n pub ins =
          ⟨[⟨fun _ => some (), some ()⟩], fun j => some (pub, ins j)⟩ := by
      simp only [VDAF.runPrep, VDAF.runPrepSteps, vDump, sequenceFin_some, trailingContinueRounds,
        PrepStep.toContinue?, Option.isSome_none, Bool.false_eq_true, exists_false, ↓reduceIte,
        PrepStep.toFinish?]
    have hReal (m₁ m₂ : ZMod 5) :
        (ProbComp.eval (vDump.realMixedBatchView ∅ ()
            [.inl ⟨m₁, 0⟩, .inl ⟨m₂, 1⟩, .inr mal])).map extract = PMF.pure m₁ := by
      have hsvk : vDump.sampleVerifyKey = pure () := rfl
      have hsh (m : ZMod 5) (n : Fin 3) : vDump.shard m n = (do
          let r ← ProbComp.uniform (ZMod 5)
          pure ⟨false, fun j => if j = 0 then r else m - r⟩) := rfl
      simp only [realMixedBatchView, runMixedBatchPrep, hsvk, hsh, hprep, pmf_norm]
      refine PMF.bind_eq_pure_of_forall_mem_support fun r₁ _ => ?_
      refine PMF.bind_eq_pure_of_forall_mem_support fun r₂ _ => ?_
      simp only [extract, vDump, mal, List.any_cons, Bool.false_or, Bool.true_or, ↓reduceIte,
        List.map_cons, h10, add_sub_cancel]
    have hEq : PMF.pure (1 : ZMod 5) = PMF.pure 0 := by
      rw [← hReal 1 2, ← hReal 0 3,
        hSim () b₁ (fun _ _ => trivial), hSim () b₂ (fun _ _ => trivial)]
      have hagg : (1 : ZMod 5) + 2 = 0 + 3 := by decide
      simp only [b₁, b₂, List.map_cons, List.map_nil, Sum.map_inl, Sum.map_inr,
        List.filterMap_cons, List.filterMap_nil, Sum.elim_inl, Sum.elim_inr, List.sum_cons,
        List.sum_nil, add_zero, hagg]
    have hFalse : (PMF.pure (1 : ZMod 5) : PMF (ZMod 5)) 1 = (PMF.pure 0 : PMF (ZMod 5)) 1 :=
      congrArg (fun p => p 1) hEq
    simp only [PMF.pure_apply, ↓reduceIte, show (1 : ZMod 5) ≠ 0 by decide, one_ne_zero] at hFalse
  refine ⟨hnotPriv, fun t Q validReport refine ε hSec => hnotPriv ?_⟩
  intro I hI
  exact hSec.tPrivate I (Nat.le_trans hI (Nat.zero_le t))

/-- One-shot single-`AggParam` boundary witness (`AggParam = Bool`):
1. **Cross-`AggParam` equivocation under `HasBatchRefinement`:** with per-`AggParam` `refine`, a
   single submission `sub` is accepted under both `aggParam = false` and `aggParam = true` and
   unshards to distinct aggregates `some 1` vs `some 2`.
2. **Cross-`AggParam` privacy leak on a reused sharded report:** preparing one sharded output of
   measurement `m` under both `aggParam = false` and `aggParam = true` exposes `msg_true -
   msg_false = m` in the clear with `I = ∅`. -/
private example (m r k₀ k₁ : ZMod 5) :
    let vEq : VDAF 2 (ZMod 5) Bool Unit (Fin 2) Unit (ZMod 5 × ZMod 5)
        (ZMod 5) Unit Unit (ZMod 5) (ZMod 5) (ZMod 5) :=
      { prepRounds := 1, sampleVerifyKey := pure ()
        shard := fun x _ => do
          let a ← ProbComp.uniform (ZMod 5)
          let b ← ProbComp.uniform (ZMod 5)
          pure ⟨(), fun j => if j = 0 then (a, b) else (x - a, x - b)⟩
        prepInit := fun _ _ ap _ _ sh => some ⟨if ap then sh.2 else sh.1, ()⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun st _ => .finish st
        aggregate := fun _ outs => outs.sum
        unshard := fun _ aggs _ => some (aggs 0 + aggs 1) }
    let refEq : Bool → Fin 2 → Unit → (Fin 2 → ZMod 5 × ZMod 5) → ZMod 5 :=
      fun ap _ _ ins => if ap then (ins 0).2 + (ins 1).2 else (ins 0).1 + (ins 1).1
    let sub : ClientSubmission (Fin 2) Unit (ZMod 5 × ZMod 5) 2 :=
      ⟨0, (), fun j => if j = 0 then (1, 2) else (0, 0)⟩
    let vLeak : VDAF 2 (ZMod 5) Bool Unit (Fin 2) Unit (ZMod 5 × ZMod 5)
        (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) :=
      { prepRounds := 1, sampleVerifyKey := pure ()
        shard := fun x _ => do
          let a ← ProbComp.uniform (ZMod 5)
          let b₀ ← ProbComp.uniform (ZMod 5)
          let b₁ ← ProbComp.uniform (ZMod 5)
          pure ⟨(), fun j => if j = 0 then (a, b₀) else (x - a, b₁)⟩
        prepInit := fun _ _ ap _ _ sh => some ⟨sh.1, if ap then sh.2 + sh.1 else sh.2⟩
        prepSharesToPrep := fun _ ps => some (ps 0 + ps 1)
        prepNext := fun st _ => .finish st
        aggregate := fun _ outs => outs.sum
        unshard := fun _ aggs _ => some (aggs 0 + aggs 1) }
    let sh : Fin 2 → ZMod 5 × ZMod 5 := fun j => if j = 0 then (r, k₀) else (m - r, k₁)
    let msgF := ((vLeak.runPrep () false 0 () sh).rounds.head?.bind PrepRound.message).getD 0
    let msgT := ((vLeak.runPrep () true 0 () sh).rounds.head?.bind PrepRound.message).getD 0
    vEq.HasBatchRefinement (fun _ _ => True) (fun _ ms => ms.sum) (fun _ _ _ _ => True) refEq ∧
    ((vEq.runSubmissionsOutShares () false [sub]).bind fun outs =>
      vEq.unshard false (fun j => vEq.aggregate false (outs j)) 1) = some 1 ∧
    ((vEq.runSubmissionsOutShares () true [sub]).bind fun outs =>
      vEq.unshard true (fun j => vEq.aggregate true (outs j)) 1) = some 2 ∧
    msgT - msgF = m := by
  intro vEq refEq sub vLeak sh msgF msgT
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hprepEq (ap : Bool) (n : Fin 2) (ins : Fin 2 → ZMod 5 × ZMod 5) :
      vEq.runPrep () ap n () ins =
        ⟨[⟨fun _ => some (), some ()⟩], fun j => some (if ap then (ins j).2 else (ins j).1)⟩ := by
    simp only [VDAF.runPrep, VDAF.runPrepSteps, vEq, sequenceFin_some, trailingContinueRounds,
      PrepStep.toContinue?, Option.isSome_none, Bool.false_eq_true, exists_false, ↓reduceIte,
      PrepStep.toFinish?]
  have href : vEq.HasBatchRefinement (fun _ _ => True) (fun _ ms => ms.sum)
      (fun _ _ _ _ => True) refEq := by
    refine ⟨fun _ _ _ _ _ => trivial, fun _ _ ap subs outLists _ hout => ?_⟩
    induction subs generalizing outLists with
    | nil =>
      simp only [runSubmissionsOutShares, Option.some.injEq] at hout
      subst hout
      simp only [vEq, List.sum_nil, add_zero, List.map_nil]
    | cons s rest ih =>
      rw [runSubmissionsOutShares, hprepEq] at hout
      simp only [sequenceFin_some, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hout
      rcases hout with ⟨tail, htail, rfl⟩
      have hih := ih tail (fun _ _ => trivial) htail
      simp only [vEq, refEq, List.sum_cons, List.map_cons, Option.some.injEq] at hih ⊢
      cases ap <;> simp only [Bool.false_eq_true, ↓reduceIte] at hih ⊢ <;> linear_combination hih
  have heqF : ((vEq.runSubmissionsOutShares () false [sub]).bind fun outs =>
      vEq.unshard false (fun j => vEq.aggregate false (outs j)) 1) = some 1 := by
    simp only [runSubmissionsOutShares, hprepEq, sequenceFin_some, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, vEq, sub, Bool.false_eq_true, ↓reduceIte, h10,
      List.sum_cons, List.sum_nil, add_zero]
  have heqT : ((vEq.runSubmissionsOutShares () true [sub]).bind fun outs =>
      vEq.unshard true (fun j => vEq.aggregate true (outs j)) 1) = some 2 := by
    simp only [runSubmissionsOutShares, hprepEq, sequenceFin_some, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, vEq, sub, ↓reduceIte, h10, List.sum_cons, List.sum_nil,
      add_zero]
  have hleak : msgT - msgF = m := by
    simp only [msgT, msgF, VDAF.runPrep, VDAF.runPrepSteps, vLeak, sh, sequenceFin_some,
      Bool.false_eq_true, ↓reduceIte, h10, List.head?_cons, Option.bind_some, Option.getD_some]
    ring
  exact ⟨href, heqF, heqT, hleak⟩

end VDAF

end Cslib.Crypto.Protocols
