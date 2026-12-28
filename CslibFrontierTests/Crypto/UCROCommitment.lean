/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.ExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for UC Bit Commitment in the Local Random-Oracle Hybrid Model

This test suite exercises `fro`, `froDyadic`, `roCommitProtocol`, `roCommitSim`,
honest completeness, protocol edge cases, the UC security bounds for a corrupted and for an
honest committer, the ideal execution with the simulator, and the realization theorems:

* **`F_ro` non-vacuity, edge cases, and consistency**: `dyadicSample id 0` is `PMF.pure 0`, and
  `onInput` followed by `onBackdoor` returns identical values with probability `1`.
* **Honest end-to-end completeness (`C = ∅`)**: an 8-query environment `honestCommitOpenEnv b`
  runs `.commit b → readCommit → deliverCommit → query 1 → openCom → readOpen → deliverOpen →
  query 1` against `roCommitProtocol id (2 * ·)` and accepts with probability `1` for every
  `b : Bool` and `κ : ℕ` (including `κ = 0`).
* **Protocol edge cases**: early `openCom` and second `.commit` are ignored; forged
  `deliverCommit` is rejected under `C = ∅`; under `C = {0}`, an invalid `deliverOpen` preserves
  `some .receipt` on receiver `1` (matching `fcom` without retracting to `none`),
  and a subsequent valid `deliverOpen` still opens cleanly.
* **Corrupted committer, concrete bound**: `C = {0}` (`6 / 2 ^ (2 * κ)`).
* **Ideal execution, corrupted committer (`C = {0}`)**: against `fcom` and `roCommitSim`, a
  digest obtained from the oracle at `(b, 0)` and then opened to `(b, 0)` makes the ideal receiver
  report `some (.opened b)` with probability `1`, for both bits; a digest delivered before any
  oracle lookup is never opened, whatever opening is proposed.
* **Honest committer, concrete bound**: `C = {1}` (`2 / 2 ^ κ`).
* **Ideal execution, corrupted receiver (`C = {1}`)**: before the opening, a receiver that reads
  the digest and probes the oracle at two points has the same view for both committed bits; after
  the opening, the simulator's oracle maps the revealed opening to the digest that the simulator
  published before it knew the bit, with probability `1`.
* **The salt guess at `κ = 1` (`C = {1}`)**: the corrupted receiver's guess `(true, 0)` of the
  opening is accepted with probability `5 / 8` in the real execution (the salt is `0` with
  probability `1 / 2`, and a fresh digest equals the committed one with probability `1 / 4`) and
  with probability `1 / 4` in the ideal execution.
* **Realization theorems in use**: every protocol that realizes the random oracle may replace it
  inside the commitment protocol (`RealizesWithin.compose_trans` with `realizesWithin_roCommit`).
-/

public section

namespace CslibFrontierTests.Crypto.UCROCommitment

open Polynomial
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

/-! ### Random oracle functionality: non-vacuity and consistency -/

theorem dyadicSample_id_zero : (dyadicSample id 0).eval = PMF.pure 0 := by
  ext y
  rw [eval_dyadicSample_apply, PMF.pure_apply]
  cases y with
  | zero => simp
  | succ k => simp

private theorem froDyadic_input_backdoor_consistent (κ : ℕ) (q : ROCommitQuery) :
    (do
      let s₀ ← (froDyadic 2 ROCommitQuery (2 * ·)).init κ ∅
      let (v₁, s₁) ← ((froDyadic 2 ROCommitQuery (2 * ·)).onInput 0 q).run s₀
      let (v₂, _) ← ((froDyadic 2 ROCommitQuery (2 * ·)).onBackdoor q).run s₁
      return decide (v₁ = some v₂)).eval = PMF.pure true := by
  have hrep := congrArg ProbComp.eval (evalRandomOracle_repeat
    (sample := fun κ _ => dyadicSample (2 * ·) κ) (q := q) { secParam := κ, cache := [] })
  have hprog : (do
      let s₀ ← (froDyadic 2 ROCommitQuery (2 * ·)).init κ ∅
      let (v₁, s₁) ← ((froDyadic 2 ROCommitQuery (2 * ·)).onInput 0 q).run s₀
      let (v₂, _) ← ((froDyadic 2 ROCommitQuery (2 * ·)).onBackdoor q).run s₁
      return decide (v₁ = some v₂)).eval =
    (do
      let (v₁, s₁) ← (evalRandomOracle (fun κ _ => dyadicSample (2 * ·) κ) q).run
        { secParam := κ, cache := [] }
      let (v₂, s₂) ← (evalRandomOracle (fun κ _ => dyadicSample (2 * ·) κ) q).run s₁
      return ((v₁, v₂), s₂)).eval.map fun (p : (ℕ × ℕ) × RandomOracleState ROCommitQuery ℕ) =>
        decide (some p.1.1 = some p.1.2) := by
    simp only [froDyadic, fro, StateT.run_bind, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map]
  rw [hprog, hrep]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
    PMF.bind_const, decide_true]

/-! ### Honest end-to-end completeness (`C = ∅`) -/

private abbrev ROEnv : Type :=
  Environment 2 CommitmentInput CommitmentOutput
    (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (RoutedNetR CommitmentOutput ROCommitFullNetR)

private abbrev ROProg : Type → Type := ProbOracleComp ROExecSpec

private def qParty (i : Fin 2) (x : CommitmentInput) : ROProg (Option CommitmentOutput) :=
  ProbOracleComp.query (spec := ROExecSpec) (.inl (i, x))

private def qPlain (q : ROCommitNetQ) :
    ROProg (RoutedNetR CommitmentOutput ROCommitFullNetR) :=
  ProbOracleComp.query (spec := ROExecSpec) (.inr (.inr (.inl q)))

private def qROParty (i : Fin 2) (q : ROCommitQuery) :
    ROProg (RoutedNetR CommitmentOutput ROCommitFullNetR) :=
  ProbOracleComp.query (spec := ROExecSpec) (.inr (.inr (.inr (.inl (i, q)))))

private def qROBack (q : ROCommitQuery) :
    ROProg (RoutedNetR CommitmentOutput ROCommitFullNetR) :=
  ProbOracleComp.query (spec := ROExecSpec) (.inr (.inr (.inr (.inr q))))

private theorem isQueryBounded_q (q : (Fin 2 × CommitmentInput) ⊕
    RoutedNetQ 2 CommitmentInput ROCommitFullNetQ) :
    OracleComp.IsQueryBounded (ProbOracleComp.query (spec := ROExecSpec) q) 1 :=
  OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)

/-- The honest schedule after the commit input: read and deliver the digest, poll the receiver,
open, read and deliver the opening, and poll again. Accepts when the first poll shows the
receipt and the second shows the bit `b`. -/
private def deliverAndOpen (b : Bool) : ROProg Bool := do
  match ← qPlain .readCommit with
  | .inr (.inl (.commitMsg (some h))) =>
      let _ ← qPlain (.deliverCommit h)
      let r₁ ← qParty 1 .query
      let _ ← qParty 0 .openCom
      match ← qPlain .readOpen with
      | .inr (.inl (.openMsg (some o))) =>
          let _ ← qPlain (.deliverOpen o)
          let r₂ ← qParty 1 .query
          return decide (r₁ = some .receipt ∧ r₂ = some (.opened b))
      | _ => return false
  | _ => return false

private def honestCommitOpenEnv (b : Bool) : ROEnv := fun _ _ => do
  let _ ← qParty 0 (.commit b)
  deliverAndOpen b

private abbrev RealState : Type :=
  (CommitterState ℕ ROCommitQuery × ROReceiverState) × RandomOracleState ROCommitQuery ℕ

/-- Output law of a program run against a step function from a given state. -/
private noncomputable def runOut {ι σ α : Type} {spec : ι → Type}
    (step : (q : ι) → σ → PMF (spec q × σ)) (prog : ProbOracleComp spec α) (st : σ) : PMF α :=
  (ProbOracleComp.runWith step prog st).map Prod.fst

private theorem runOut_pure {ι σ α : Type} {spec : ι → Type}
    (step : (q : ι) → σ → PMF (spec q × σ)) (a : α) (st : σ) :
    runOut step (pure a : ProbOracleComp spec α) st = PMF.pure a := by
  simp [runOut, ProbOracleComp.runWith_pure]

/-- A query followed by a continuation: the law of the step, then the run of the continuation
from the state that the step reached. Every port of the real and of the ideal execution uses
this one calculation. -/
private theorem runOut_query {ι σ α : Type} {spec : ι → Type}
    {step : (q : ι) → σ → PMF (spec q × σ)} {q : ι} {k : spec q → ProbOracleComp spec α}
    {st : σ} {d : PMF (spec q × σ)} (hd : step q st = d) :
    runOut step (ProbOracleComp.query (spec := spec) q >>= k) st =
      d.bind fun p => runOut step (k p.1) p.2 := by
  subst hd
  unfold runOut
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]

/-- One activation of the real execution with the dummy adversary. -/
private noncomputable def realStep (C : Finset (Fin 2)) (κ : ℕ)
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : RealState) : PMF (ROExecSpec q × RealState) :=
  Machine.closeEval (((corruptRouter C (roCommitProtocol id (2 * ·) κ C)).handle q).run s)

private noncomputable def realRun (C : Finset (Fin 2)) (κ : ℕ) {α : Type}
    (prog : ROProg α) (st : RealState) : PMF α :=
  runOut (realStep C κ) prog st

private theorem eval_exec_real_eq (C : Finset (Fin 2)) (Z : ROEnv) (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) C Z κ z).eval =
      realRun C κ (Z κ z) ((.idle, .waiting), { secParam := κ, cache := [] }) := by
  rw [exec_dummyAdversary]
  exact Protocols.SSP.eval_run_eq_runWith_of_pure_init
    (M := corruptRouter C (roCommitProtocol id (2 * ·) κ C)) _
    (closeEval_real_init id (2 * ·) κ C) (Z κ z)

private theorem bind_memoize_none {α β γ : Type} [BEq α] (d : PMF β) (q : α)
    (cache : List (α × β)) (h : cache.lookup q = none) (f : β × List (α × β) → PMF γ) :
    (memoize (fun _ => d) q cache).bind f = d.bind fun v => f (v, (q, v) :: cache) := by
  rw [memoize_of_none _ _ _ h]
  change (d.bind fun v => PMF.pure (v, (q, v) :: cache)).bind f = _
  simp only [PMF.bind_bind, PMF.pure_bind]

private theorem bind_memoize_some {α β γ : Type} [BEq α] (d : PMF β) (q : α)
    (cache : List (α × β)) (v : β) (h : cache.lookup q = some v) (f : β × List (α × β) → PMF γ) :
    (memoize (fun _ => d) q cache).bind f = f (v, cache) := by
  rw [memoize_of_some _ _ _ _ h]
  exact PMF.pure_bind _ _

private theorem realRun_pure (C : Finset (Fin 2)) (κ : ℕ) {α : Type} (a : α) (st : RealState) :
    realRun C κ (pure a) st = PMF.pure a :=
  runOut_pure _ a st

private theorem realRun_party {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    {i : Fin 2} {x : CommitmentInput} {k : Option CommitmentOutput → ROProg α}
    {st : CommitterState ℕ ROCommitQuery × ROReceiverState}
    {ro : RandomOracleState ROCommitQuery ℕ}
    {d : PMF (Option CommitmentOutput × RealState)}
    (hd : Machine.closeEval (((corruptRouter C (roCommitProtocol id (2 * ·) κ C)).handle
        (.inl (i, x))).run (st, ro)) = d) :
    realRun C κ (do let r ← qParty i x; k r) (st, ro) =
      d.bind fun p => realRun C κ (k p.1) p.2 :=
  runOut_query (step := realStep C κ) (q := .inl (i, x)) hd

private theorem realRun_plain {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    {q : ROCommitNetQ} {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α}
    {st : CommitterState ℕ ROCommitQuery × ROReceiverState}
    {ro : RandomOracleState ROCommitQuery ℕ}
    {d : PMF (RoutedNetR CommitmentOutput ROCommitFullNetR × RealState)}
    (hd : Machine.closeEval (((corruptRouter C (roCommitProtocol id (2 * ·) κ C)).handle
        (.inr (.inr (.inl q)))).run (st, ro)) = d) :
    realRun C κ (do let r ← qPlain q; k r) (st, ro) =
      d.bind fun p => realRun C κ (k p.1) p.2 :=
  runOut_query (step := realStep C κ) (q := .inr (.inr (.inl q))) hd

private theorem realRun_commit {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    (h0 : (0 : Fin 2) ∉ C) (b : Bool) (rState : ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) (hsec : ro.secParam = κ)
    {k : Option CommitmentOutput → ROProg α} :
    realRun C κ (do let r ← qParty 0 (.commit b); k r) ((.idle, rState), ro) =
      (dyadicSample id κ).eval.bind fun r =>
        (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) (b, r) ro.cache).bind fun (h, cache') =>
          realRun C κ (k none) ((.committed h (b, r), rState), { ro with cache := cache' }) := by
  rw [realRun_party (closeEval_real_inl_commit id (2 * ·) κ C h0 b rState ro hsec)]
  erw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  erw [PMF.bind_map]
  rfl

private theorem realRun_deliverOpen {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    (h1 : (1 : Fin 2) ∉ C) (comm : CommitterState ℕ ROCommitQuery) (h : ℕ) (o : ROCommitQuery)
    (ro : RandomOracleState ROCommitQuery ℕ) (hsec : ro.secParam = κ)
    (hcond : (0 : Fin 2) ∈ C ∨ ∃ h', comm = .opened h' o)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    realRun C κ (do let r ← qPlain (.deliverOpen o); k r) ((comm, .committed h), ro) =
      (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) o ro.cache).bind fun (v, cache') =>
        realRun C κ (k (.inr (.inl .ack)))
          ((comm, if v = h then .opened o.1 else .committed h), { ro with cache := cache' }) := by
  rw [realRun_plain (closeEval_real_deliverOpen_query id (2 * ·) κ C h1 comm h o ro hsec hcond)]
  erw [PMF.bind_map]
  rfl

private theorem realRun_roBack_memo {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    (q : ROCommitQuery) (st : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    realRun C κ (do let r ← qROBack q; k r) (st, ro) =
      (memoize (fun _ => (dyadicSample (2 * ·) ro.secParam).eval) q ro.cache).bind
        fun (v, cache') =>
          realRun C κ (k (.inr (.inr (.inr v)))) (st, { ro with cache := cache' }) := by
  refine (runOut_query (step := realStep C κ) (q := .inr (.inr (.inr (.inr q))))
    (closeEval_real_roBackdoor id (2 * ·) κ C q st ro)).trans ?_
  erw [PMF.bind_map]
  rfl

/-- From the state reached by an honest commitment to `b` with salt `r` and digest `h`, the rest
of the honest schedule accepts with probability one. -/
private theorem realRun_deliverAndOpen (b : Bool) (κ r h : ℕ) :
    realRun ∅ κ (deliverAndOpen b)
        ((.committed h (b, r), .waiting), { secParam := κ, cache := [((b, r), h)] }) =
      PMF.pure true := by
  unfold deliverAndOpen
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ ∅ .readCommit _ _ _
    (.commitMsg (some h)) (by simp [roCommitHybrid, StateT.run]; rfl)), PMF.pure_bind]
  rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ ∅ (.deliverCommit h) _
    (.committed h (b, r), .committed h) _ .ack
    (by simp [roCommitHybrid, h0, h1, StateT.run])), PMF.pure_bind]
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ ∅ h1 .query _ _ _ (some .receipt)
    (by simp [roCommitHybrid, h1, StateT.run]; rfl)), PMF.pure_bind]
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ ∅ h0 .openCom _
    (.opened h (b, r), .committed h) _ none
    (by simp [roCommitHybrid, h0, StateT.run])), PMF.pure_bind]
  rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ ∅ .readOpen _ _ _
    (.openMsg (some (b, r))) (by simp [roCommitHybrid, StateT.run]; rfl)), PMF.pure_bind]
  rw [realRun_deliverOpen h1 (.opened h (b, r)) h (b, r)
    { secParam := κ, cache := [((b, r), h)] } rfl (Or.inr ⟨h, rfl⟩)]
  have hhit : ([((b, r), h)] : List (ROCommitQuery × ℕ)).lookup (b, r) = some h := by simp
  rw [bind_memoize_some _ _ _ _ hhit]
  dsimp only
  simp only [↓reduceIte]
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ ∅ h1 .query _ _ _ (some (.opened b))
    (by simp [roCommitHybrid, h1, StateT.run]; rfl)), PMF.pure_bind, realRun_pure]
  simp

private theorem eval_exec_honestCommitOpenEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) ∅
      (honestCommitOpenEnv b) κ z).eval = PMF.pure true := by
  rw [eval_exec_real_eq]
  unfold honestCommitOpenEnv
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  rw [realRun_commit h0 b .waiting { secParam := κ, cache := [] } rfl]
  refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_const _ _)
  rw [bind_memoize_none _ _ _ rfl]
  refine (congrArg (PMF.bind _) (funext fun h => ?_)).trans (PMF.bind_const _ _)
  exact realRun_deliverAndOpen b κ r h

/-! ### Protocol edge cases -/

/-- Early `openCom` before committing and a second `.commit false` after `.commit true` are both
ignored by honest committer `0`: the honest schedule then opens to `true`. -/
private def earlyOpenAndRecommitEnv : ROEnv := fun _ _ => do
  let _ ← qParty 0 .openCom
  let _ ← qParty 0 (.commit true)
  let _ ← qParty 0 (.commit false)
  deliverAndOpen true

private theorem eval_exec_earlyOpenAndRecommitEnv (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) ∅
      earlyOpenAndRecommitEnv κ z).eval = PMF.pure true := by
  rw [eval_exec_real_eq]
  unfold earlyOpenAndRecommitEnv
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ ∅ h0 .openCom _ _ _ none
    (by simp [roCommitHybrid, h0, StateT.run]; rfl)), PMF.pure_bind]
  rw [realRun_commit h0 true .waiting { secParam := κ, cache := [] } rfl]
  refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_const _ _)
  rw [bind_memoize_none _ _ _ rfl]
  refine (congrArg (PMF.bind _) (funext fun h => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ ∅ h0 (.commit false) _ _ _ none
    (by simp [roCommitHybrid, h0, StateT.run]; rfl)), PMF.pure_bind]
  exact realRun_deliverAndOpen true κ r h

/-- Under `C = ∅`, a forged `deliverCommit` before committer `0` commits is rejected by honest
receiver `1`. -/
private def forgedDeliverCommitEnv : ROEnv := fun _ _ => do
  let _ ← qPlain (.deliverCommit 42)
  let r ← qParty 1 .query
  return decide (r = none)

private theorem eval_exec_forgedDeliverCommitEnv (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) ∅
      forgedDeliverCommitEnv κ z).eval = PMF.pure true := by
  rw [eval_exec_real_eq]
  unfold forgedDeliverCommitEnv
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ ∅ (.deliverCommit 42) _ _ _ .ack
    (by simp [roCommitHybrid, h0, h1, StateT.run]; rfl)), PMF.pure_bind]
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ ∅ h1 .query _ _ _ none
    (by simp [roCommitHybrid, h1, StateT.run]; rfl)), PMF.pure_bind, realRun_pure]
  simp

/-- Under `C = {0}`, an invalid `deliverOpen` (whose hash cannot match `2 ^ (2 * κ)`) preserves
`some .receipt` on receiver `1` rather than transitioning to `none`. -/
private def invalidOpenPreservesReceiptEnv : ROEnv := fun κ _ => do
  let _ ← qPlain (.deliverCommit (2 ^ (2 * κ)))
  let r₁ ← qParty 1 .query
  let _ ← qPlain (.deliverOpen (true, 0))
  let r₂ ← qParty 1 .query
  return decide (r₁ = some .receipt ∧ r₂ = some .receipt)

private theorem eval_exec_invalidOpenPreservesReceiptEnv (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) {0}
      invalidOpenPreservesReceiptEnv κ z).eval = PMF.pure true := by
  rw [eval_exec_real_eq]
  unfold invalidOpenPreservesReceiptEnv
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ {0} (.deliverCommit (2 ^ (2 * κ))) _
    (.idle, .committed (2 ^ (2 * κ))) _ .ack
    (by simp [roCommitHybrid, h0, h1, StateT.run])), PMF.pure_bind]
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ {0} h1 .query _
    (.idle, .committed (2 ^ (2 * κ))) _ (some .receipt)
    (by simp [roCommitHybrid, h1, StateT.run])), PMF.pure_bind]
  rw [realRun_deliverOpen h1 .idle (2 ^ (2 * κ)) (true, 0)
    { secParam := κ, cache := [] } rfl (Or.inl h0)]
  rw [bind_memoize_none _ _ _ rfl]
  have hsupp : ∀ v ∈ (dyadicSample (2 * ·) κ).eval.support, v ≠ 2 ^ (2 * κ) := by
    intro v hv heq
    rw [PMF.mem_support_iff, eval_dyadicSample_apply, heq] at hv
    simp at hv
  have hcongr : (dyadicSample (2 * ·) κ).eval.bind (fun v =>
      realRun {0} κ (do
        let r₂ ← qParty 1 .query
        return decide (some (.receipt : CommitmentOutput) = some .receipt ∧ r₂ = some .receipt))
        ((CommitterState.idle, if v = 2 ^ (2 * κ) then ROReceiverState.opened true
            else ROReceiverState.committed (2 ^ (2 * κ))),
          { secParam := κ, cache := [((true, 0), v)] })) =
      (dyadicSample (2 * ·) κ).eval.bind (fun _ => PMF.pure true) := by
    ext a
    simp only [PMF.bind_apply]
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ (dyadicSample (2 * ·) κ).eval.support
    · have hne := hsupp v hv
      simp only [hne, ↓reduceIte]
      rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ {0} h1 .query _ _ _ (some .receipt)
        (by simp [roCommitHybrid, h1, StateT.run]; rfl)), PMF.pure_bind, realRun_pure]
      simp
    · simp only [PMF.mem_support_iff, not_not] at hv
      rw [hv, zero_mul, zero_mul]
  simpa only [PMF.pure_bind, PMF.bind_const] using hcongr

/-- Under `C = {0}`, delivering an invalid opening (`(!b, 0)` with distinct digest `h' ≠ h`) keeps
receiver `1` in `some .receipt`, and a subsequent valid opening `(b, 0)` still opens to
`some (.opened b)`. -/
private def invalidThenValidOpenEnv (b : Bool) : ROEnv := fun _ _ => do
  match ← qROBack (b, 0) with
  | .inr (.inr (.inr h)) =>
      match ← qROBack (!b, 0) with
      | .inr (.inr (.inr h')) =>
          if h' = h then return true
          else
            let _ ← qPlain (.deliverCommit h)
            let _ ← qPlain (.deliverOpen (!b, 0))
            let r₁ ← qParty 1 .query
            let _ ← qPlain (.deliverOpen (b, 0))
            let r₂ ← qParty 1 .query
            return decide (r₁ = some .receipt ∧ r₂ = some (.opened b))
      | _ => return false
  | _ => return false

private theorem eval_exec_invalidThenValidOpenEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) {0}
      (invalidThenValidOpenEnv b) κ z).eval = PMF.pure true := by
  rw [eval_exec_real_eq]
  unfold invalidThenValidOpenEnv
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  rw [realRun_roBack_memo (b, 0) (.idle, .waiting) { secParam := κ, cache := [] }]
  rw [bind_memoize_none _ _ _ rfl]
  refine (congrArg (PMF.bind _) (funext fun h => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  rw [realRun_roBack_memo (!b, 0) (.idle, .waiting) { secParam := κ, cache := [((b, 0), h)] }]
  have hmiss : ([((b, 0), h)] : List (ROCommitQuery × ℕ)).lookup (!b, 0) = none := by
    cases b <;> simp
  rw [bind_memoize_none _ _ _ hmiss]
  refine (congrArg (PMF.bind _) (funext fun h' => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  by_cases heq : h' = h
  · simp only [heq, ↓reduceIte, realRun_pure]
  · simp only [heq, ↓reduceIte]
    rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ {0} (.deliverCommit h) _
      (.idle, .committed h) _ .ack
      (by simp [roCommitHybrid, h0, h1, StateT.run])), PMF.pure_bind]
    rw [realRun_deliverOpen h1 .idle h (!b, 0)
      { secParam := κ, cache := [((!b, 0), h'), ((b, 0), h)] } rfl (Or.inl h0)]
    have hhit1 : ([((!b, 0), h'), ((b, 0), h)] : List (ROCommitQuery × ℕ)).lookup (!b, 0) =
        some h' := by simp
    rw [bind_memoize_some _ _ _ _ hhit1]
    dsimp only
    simp only [heq, ↓reduceIte]
    rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ {0} h1 .query _ _ _ (some .receipt)
      (by simp [roCommitHybrid, h1, StateT.run]; rfl)), PMF.pure_bind]
    rw [realRun_deliverOpen h1 .idle h (b, 0)
      { secParam := κ, cache := [((!b, 0), h'), ((b, 0), h)] } rfl (Or.inl h0)]
    have hhit2 : ([((!b, 0), h'), ((b, 0), h)] : List (ROCommitQuery × ℕ)).lookup (b, 0) =
        some h := by cases b <;> rfl
    rw [bind_memoize_some _ _ _ _ hhit2]
    dsimp only
    simp only [↓reduceIte]
    rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ {0} h1 .query _ _ _ (some (.opened b))
      (by simp [roCommitHybrid, h1, StateT.run]; rfl)), PMF.pure_bind, realRun_pure]
    simp

/-! ### Corrupted committer: concrete bound for `C = {0}` -/

/-- Concrete `C = {0}` environment making `4` queries: queries the `F_ro` backdoor at `(b, 0)`,
delivers the digest and the opening `(b, 0)` to honest receiver `1`, and reads receiver `1`'s
output. -/
private def corruptCommitterProbeEnv (b : Bool) : ROEnv := fun _ _ => do
  match ← qROBack (b, 0) with
  | .inr (.inr (.inr h)) =>
      let _ ← qPlain (.deliverCommit h)
      let _ ← qPlain (.deliverOpen (b, 0))
      let r ← qParty 1 .query
      return decide (r = some (.opened b))
  | _ => return false

private theorem corruptCommitterProbeEnv_polyBounded (b : Bool) :
    (corruptCommitterProbeEnv b).PolyBounded 4 := by
  intro κ z
  rw [Polynomial.eval_ofNat]
  refine ((isQueryBounded_q _).bind (m := 3) fun r => ?_).mono (by omega)
  rcases r with _ | (_ | (_ | h)) <;> try exact OracleComp.IsCostBounded.pure _ 3
  refine ((isQueryBounded_q _).bind (m := 2) fun _ => ?_).mono (by omega)
  refine ((isQueryBounded_q _).bind (m := 1) fun _ => ?_).mono (by omega)
  exact ((isQueryBounded_q _).bind (m := 0) fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem advantage_corruptCommitterProbeEnv_le (b : Bool) (κ : ℕ) (z : List Bool) :
    advantage (roCommitProtocol id (2 * ·)) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim id (2 * ·)) {0}
      (corruptCommitterProbeEnv b) κ z ≤ (6 : ℝ≥0) / (2 : ℝ≥0) ^ (2 * κ) := by
  have h := advantage_roCommit_corruptCommitter id (2 * ·)
    (corruptCommitterProbeEnv_polyBounded b) κ z
  have h4 : (4 : ℕ).choose 2 = 6 := by decide
  simpa [Polynomial.eval_ofNat, h4] using h

/-! ### Ideal execution with a corrupted committer (`C = {0}`) -/

private abbrev IdealState : Type := ROCommitSimState × CommitmentState

/-- One activation of the ideal execution of `fcom` with the simulator `roCommitSim id (2 * ·)`. -/
private noncomputable def idealStep (C : Finset (Fin 2)) (κ : ℕ)
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : IdealState) : PMF (ROExecSpec q × IdealState) :=
  Machine.closeEval
    (((execMachine fcom.toProtocol (roCommitSim id (2 * ·)) κ C).handle q).run s)

private noncomputable def idealRun (C : Finset (Fin 2)) (κ : ℕ) {α : Type}
    (prog : ROProg α) (st : IdealState) : PMF α :=
  runOut (idealStep C κ) prog st

private theorem eval_exec_ideal_eq (C : Finset (Fin 2)) (Z : ROEnv) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) C Z κ z).eval =
      idealRun C κ (Z κ z) ({}, .idle) := by
  rw [exec]
  exact Protocols.SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_ideal_init id (2 * ·) κ C)
    (Z κ z)

private theorem idealRun_pure (C : Finset (Fin 2)) (κ : ℕ) {α : Type} (a : α) (st : IdealState) :
    idealRun C κ (pure a) st = PMF.pure a :=
  runOut_pure _ a st

/-- An honest party's input in the ideal execution, when the functionality answers `r` and moves
to `sF'`: the simulator is not involved. -/
private theorem idealRun_party {C : Finset (Fin 2)} {κ : ℕ} {α : Type} {i : Fin 2} (hi : i ∉ C)
    (x : CommitmentInput) (s : ROCommitSimState) (sF sF' : CommitmentState)
    (r : Option CommitmentOutput) (hF : (fcom.onInput i x).run sF = pure (r, sF'))
    {k : Option CommitmentOutput → ROProg α} :
    idealRun C κ (do let y ← qParty i x; k y) (s, sF) = idealRun C κ (k r) (s, sF') := by
  have hF' : ((fcom.onInput i x).run sF).eval = PMF.pure (r, sF') :=
    (congrArg ProbComp.eval hF).trans (ProbComp.eval_pure ..)
  refine (runOut_query (step := idealStep C κ) (q := .inl (i, x))
    (closeEval_execMachine_ideal_inl_of_notMem fcom (roCommitSim id (2 * ·)) κ hi x
      (s, sF))).trans ?_
  dsimp only
  rw [hF']
  erw [PMF.pure_map, PMF.pure_bind]
  rfl

/-- A query on the oracle's backdoor port in the ideal execution is answered from the simulator's
cache. -/
private theorem idealRun_roBack {C : Finset (Fin 2)} {κ : ℕ} {α : Type} (q : ROCommitQuery)
    (s : ROCommitSimState) (sF : CommitmentState)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun C κ (do let y ← qROBack q; k y) (s, sF) =
      (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) q s.cache).bind fun (v, cache') =>
        idealRun C κ (k (.inr (.inr (.inr v)))) ({ s with cache := cache' }, sF) := by
  refine (runOut_query (step := idealStep C κ) (q := .inr (.inr (.inr (.inr q))))
    (closeEval_ideal_roBackdoor id (2 * ·) κ C q s sF)).trans ?_
  erw [PMF.bind_map]
  rfl

/-- `C = {0}`: on the first delivered digest `c`, the simulator looks for a preimage of `c` in
its oracle cache, commits the bit it finds (`false` if there is none) to the functionality, and
delivers the receipt. -/
private theorem idealRun_deliverCommit_c0 {κ : ℕ} {α : Type} (c : ℕ) (s : ROCommitSimState)
    (hs : s.recState = .waiting)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun {0} κ (do let y ← qPlain (.deliverCommit c); k y) (s, .idle) =
      idealRun {0} κ (k (.inr (.inl .ack)))
        ({ s with recState := .committed c, extracted := findPreimageBit s.cache c },
          .active ((findPreimageBit s.cache c).getD false)
            { opened := false, recDelivered := true, openDelivered := false }) := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  have hstep : idealStep {0} κ (.inr (.inr (.inl (.deliverCommit c)))) (s, .idle) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR CommitmentOutput ROCommitFullNetR),
        ({ s with recState := .committed c, extracted := findPreimageBit s.cache c },
          .active ((findPreimageBit s.cache c).getD false)
            { opened := false, recDelivered := true, openDelivered := false })) := by
    unfold idealStep
    erw [Machine.closeEval_comp_handle]
    simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, hs, ↓reduceIte, StateT.run,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_pure]
    erw [Machine.runFrom_bind, Machine.closeEval_bind,
      closeEval_ideal_queryNet_inl fcom κ {0} 0 _ .idle]
    simp only [h0, ↓reduceIte, fcom, fcomVal, ValComState.stepInput, StateT.run, eq_self,
      ProbComp.eval_pure, PMF.pure_map]
    erw [PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
      closeEval_ideal_queryNet_inr fcom κ {0} .deliverCommit]
    simp only [fcom, fcomVal, ValComState.stepBackdoor, ValComState.applyDeliverCommit,
      ValComState.committed, StateT.run, ProbComp.eval_pure, PMF.pure_map]
    erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  refine (runOut_query (step := idealStep {0} κ) hstep).trans ?_
  rw [PMF.pure_bind]
  rfl

/-- `C = {0}`: an opening whose oracle value is already cached and equals the delivered digest,
and whose bit is the extracted one, is forwarded to the functionality and delivered. -/
private theorem idealRun_deliverOpen_c0_accept {κ : ℕ} {α : Type} (b' : Bool) (r' c : ℕ)
    (s : ROCommitSimState) (hs : s.recState = .committed c) (hext : s.extracted = some b')
    (hhit : s.cache.lookup (b', r') = some c) (b : Bool)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun {0} κ (do let y ← qPlain (.deliverOpen (b', r')); k y)
        (s, .active b { opened := false, recDelivered := true, openDelivered := false }) =
      idealRun {0} κ (k (.inr (.inl .ack)))
        ({ s with recState := .opened },
          .active b { opened := true, recDelivered := true, openDelivered := true }) := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  have hstep : idealStep {0} κ (.inr (.inr (.inl (.deliverOpen (b', r')))))
      (s, .active b { opened := false, recDelivered := true, openDelivered := false }) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR CommitmentOutput ROCommitFullNetR),
        ({ s with recState := .opened },
          .active b { opened := true, recDelivered := true, openDelivered := true })) := by
    unfold idealStep
    erw [Machine.closeEval_comp_handle]
    simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, hs, ↓reduceIte, StateT.run,
      Machine.liftRightProgram_bind]
    erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_simROEval]
    erw [PMF.bind_map, bind_memoize_some _ _ _ _ hhit]
    simp only [Function.comp_apply, hext, and_self, ↓reduceIte,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_pure]
    erw [Machine.runFrom_bind, Machine.closeEval_bind,
      closeEval_ideal_queryNet_inl fcom κ {0} 0 .openCom]
    simp only [h0, ↓reduceIte, fcom, fcomVal, ValComState.stepInput, ValComState.applyOpen,
      StateT.run, eq_self, ProbComp.eval_pure, PMF.pure_map]
    erw [PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
      closeEval_ideal_queryNet_inr fcom κ {0} .deliverOpen]
    simp only [fcom, fcomVal, ValComState.stepBackdoor, ValComState.applyDeliverOpen, StateT.run,
      Bool.true_and, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
    erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  refine (runOut_query (step := idealStep {0} κ) hstep).trans ?_
  rw [PMF.pure_bind]
  rfl

/-- `C = {0}`: with no extracted bit the simulator accepts no opening. It evaluates its oracle at
the proposed opening and leaves the functionality untouched, whatever the oracle returns. -/
private theorem idealRun_deliverOpen_c0_unextracted {κ : ℕ} {α : Type} (b' : Bool) (r' c : ℕ)
    (s : ROCommitSimState) (hs : s.recState = .committed c) (hext : s.extracted = none)
    (sF : CommitmentState) {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun {0} κ (do let y ← qPlain (.deliverOpen (b', r')); k y) (s, sF) =
      (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) (b', r') s.cache).bind fun (_, cache') =>
        idealRun {0} κ (k (.inr (.inl .ack))) ({ s with cache := cache' }, sF) := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  have hstep : idealStep {0} κ (.inr (.inr (.inl (.deliverOpen (b', r'))))) (s, sF) =
      (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) (b', r') s.cache).map fun (_, cache') =>
        ((.inr (.inl .ack) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          ({ s with cache := cache' }, sF)) := by
    unfold idealStep
    erw [Machine.closeEval_comp_handle]
    simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, hs, hext, ↓reduceIte,
      StateT.run, reduceCtorEq, and_false, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_pure]
    erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_simROEval]
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.bind_map, PMF.map_bind,
      Function.comp_apply, PMF.pure_map, hs, hext]
    rfl
  refine (runOut_query (step := idealStep {0} κ) hstep).trans ?_
  erw [PMF.bind_map]
  rfl

/-- Ideal execution, `C = {0}`: a digest obtained from the oracle at `(b, 0)` and then opened to
`(b, 0)` makes the ideal receiver report `some (.opened b)` with probability `1`, for both bits:
the simulator extracts `b` from its cache when the digest is delivered. -/
private theorem eval_exec_ideal_corruptCommitterProbeEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) {0} (corruptCommitterProbeEnv b) κ z).eval =
      PMF.pure true := by
  rw [eval_exec_ideal_eq]
  unfold corruptCommitterProbeEnv
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  rw [idealRun_roBack (b, 0) {} .idle, bind_memoize_none _ _ _ rfl]
  refine (congrArg (PMF.bind _) (funext fun h => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  have hfind : findPreimageBit [((b, 0), h)] h = some b := by simp [findPreimageBit]
  rw [idealRun_deliverCommit_c0 h { cache := [((b, 0), h)] } rfl, hfind]
  rw [idealRun_deliverOpen_c0_accept b 0 h
    { cache := [((b, 0), h)], recState := .committed h, extracted := some b } rfl rfl (by simp)]
  rw [idealRun_party h1 .query _ _ _ (some (.opened b)) (by rfl), idealRun_pure]
  simp

/-- Under `C = {0}`: deliver a digest `c` before any oracle lookup, poll receiver `1`, propose
the opening `(b', r')`, and poll again. Accepts when both polls show the receipt. -/
private def unmatchedDigestEnv (c : ℕ) (b' : Bool) (r' : ℕ) : ROEnv := fun _ _ => do
  let _ ← qPlain (.deliverCommit c)
  let r₁ ← qParty 1 .query
  let _ ← qPlain (.deliverOpen (b', r'))
  let r₂ ← qParty 1 .query
  return decide (r₁ = some .receipt ∧ r₂ = some .receipt)

/-- Ideal execution, `C = {0}`, control: a digest delivered before any oracle lookup matches no
cached preimage, so the simulator extracts nothing and the ideal receiver stays at
`some .receipt` after any proposed opening, with probability `1`. -/
private theorem eval_exec_ideal_unmatchedDigestEnv (c : ℕ) (b' : Bool) (r' κ : ℕ)
    (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) {0} (unmatchedDigestEnv c b' r') κ z).eval =
      PMF.pure true := by
  rw [eval_exec_ideal_eq]
  unfold unmatchedDigestEnv
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  rw [idealRun_deliverCommit_c0 c {} rfl]
  rw [idealRun_party h1 .query _ _ _ (some .receipt) (by rfl)]
  rw [idealRun_deliverOpen_c0_unextracted b' r' c _ (by rfl) (by rfl)]
  refine (congrArg (PMF.bind _) (funext fun ⟨v, cache'⟩ => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  rw [idealRun_party h1 .query _ _ _ (some .receipt) (by rfl), idealRun_pure]
  simp

/-! ### Honest committer, corrupted receiver: concrete bound (`C = {1}`) -/

/-- Concrete `C = {1}` environment making `3` queries: honest `0` commits to `true`, the
environment reads the digest, and corrupted receiver `1` guesses the salt `0`: it queries the
oracle at `(true, 0)` through its party port. Accepts when the oracle returns the digest. -/
private def saltGuessEnv : ROEnv := fun _ _ => do
  let _ ← qParty 0 (.commit true)
  match ← qPlain .readCommit with
  | .inr (.inl (.commitMsg (some h))) =>
      match ← qROParty 1 (true, 0) with
      | .inr (.inr (.inl (some v))) => return decide (v = h)
      | _ => return false
  | _ => return false

/-- `saltGuessEnv` makes at most `3` queries. -/
private theorem saltGuessEnv_polyBounded : saltGuessEnv.PolyBounded 3 := by
  intro κ z
  rw [Polynomial.eval_ofNat]
  refine ((isQueryBounded_q _).bind (m := 2) fun _ => ?_).mono (by omega)
  refine ((isQueryBounded_q _).bind (m := 1) fun r => ?_).mono (by omega)
  rcases r with _ | (⟨(_ | h) | _ | _⟩ | _) <;> try exact OracleComp.IsCostBounded.pure _ 1
  refine ((isQueryBounded_q _).bind (m := 0) fun r' => ?_).mono (by omega)
  rcases r' with _ | (_ | ((_ | v) | _)) <;> exact OracleComp.IsCostBounded.pure _ 0

/-- The honest-committer bound at `saltGuessEnv`: the budget is `3` and salts have `κ` bits, so
the advantage is at most `2 / 2 ^ κ`. -/
private theorem advantage_saltGuessEnv_le (κ : ℕ) (z : List Bool) :
    advantage (roCommitProtocol id (2 * ·)) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim id (2 * ·)) {1}
      saltGuessEnv κ z ≤ (2 : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  have h := advantage_roCommit_honestCommitter id (2 * ·) (C := {1}) (by decide)
    saltGuessEnv_polyBounded κ z
  simpa [Polynomial.eval_ofNat] using h

/-! ### Ideal execution with a corrupted receiver (`C = {1}`) -/

/-- A query on a corrupted party's oracle port in the ideal execution is answered from the
simulator's cache. -/
private theorem idealRun_roParty {C : Finset (Fin 2)} {κ : ℕ} {α : Type} {i : Fin 2}
    (hi : i ∈ C) (q : ROCommitQuery) (s : ROCommitSimState) (sF : CommitmentState)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun C κ (do let y ← qROParty i q; k y) (s, sF) =
      (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) q s.cache).bind fun (v, cache') =>
        idealRun C κ (k (.inr (.inr (.inl (some v))))) ({ s with cache := cache' }, sF) := by
  refine (runOut_query (step := idealStep C κ) (q := .inr (.inr (.inr (.inl (i, q)))))
    (closeEval_ideal_roParty id (2 * ·) κ C i q s sF)).trans ?_
  simp only [hi, ↓reduceIte]
  erw [PMF.bind_map]
  rfl

/-- A simulator activation that draws one sample and returns without asking the
functionality: the sample is drawn, and the state of the functionality stays as it is. -/
private theorem closeEval_ideal_sample_pure {σA α β : Type} {κ : ℕ} {C : Finset (Fin 2)}
    (d : ProbComp β) (f : β → α × σA) (sF : CommitmentState) :
    (Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
        (R := netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
          (RoutedNetR CommitmentOutput (Option CommitmentOutput)))
        (ProbOracleComp.sample d >>= fun v => pure (f v))) sF)).map
      (Equiv.prodAssoc _ _ _) = d.eval.map fun v => ((f v).1, ((f v).2, sF)) := by
  rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
  erw [Machine.runFrom_bind, Machine.runFrom_sample]
  simp only [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_bind,
    Machine.closeEval_map, Machine.closeEval_sample, Machine.closeEval_pure, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_apply]; rfl

/-- With an honest committer, the simulator answers the first `readCommit` after a commitment
with a fresh uniform digest, whatever the committed bit and the phase. -/
private theorem idealRun_readCommit_fresh {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    (h0 : (0 : Fin 2) ∉ C) (s : ROCommitSimState) (hsc : s.simCommit = none) (b : Bool)
    (ph : CommitmentPhase) {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun C κ (do let y ← qPlain .readCommit; k y) (s, .active b ph) =
      (dyadicSample (2 * ·) κ).eval.bind fun h =>
        idealRun C κ (k (.inr (.inl (.commitMsg (some h)))))
          ({ s with simCommit := some h }, .active b ph) := by
  have hstep : idealStep C κ (.inr (.inr (.inl .readCommit))) (s, .active b ph) =
      (dyadicSample (2 * ·) κ).eval.map fun h =>
        ((.inr (.inl (.commitMsg (some h))) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          ({ s with simCommit := some h }, .active b ph)) := by
    unfold idealStep
    erw [Machine.closeEval_comp_handle]
    simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, hsc, ↓reduceIte, StateT.run,
      Machine.liftRightProgram_bind]
    erw [Machine.runFrom_bind, Machine.closeEval_bind,
      closeEval_ideal_queryNet_inr fcom κ C .query]
    cases hop : ph.opened <;> (
      simp only [fcom, fcomVal, ValComState.stepBackdoor, ValComState.backdoorView, hop,
        Bool.false_eq_true, ↓reduceIte, StateT.run, ProbComp.eval_pure, PMF.pure_map]
      erw [PMF.pure_bind, closeEval_ideal_sample_pure])
  refine (runOut_query (step := idealStep C κ) hstep).trans ?_
  erw [PMF.bind_map]
  rfl

/-- With an honest committer who has opened, the simulator answers the first `readOpen` with the
committed bit and a fresh uniform salt, and programs its oracle to map this opening to the
digest it published. -/
private theorem idealRun_readOpen_fresh {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    (h0 : (0 : Fin 2) ∉ C) (s : ROCommitSimState) (hso : s.simOpen = none) (h : ℕ)
    (hsc : s.simCommit = some h) (b : Bool) (ph : CommitmentPhase) (hop : ph.opened = true)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun C κ (do let y ← qPlain .readOpen; k y) (s, .active b ph) =
      (dyadicSample id κ).eval.bind fun r =>
        idealRun C κ (k (.inr (.inl (.openMsg (some (b, r))))))
          ({ s with
              cache := ((b, r), h) :: s.cache
              simCommit := some h
              simOpen := some (b, r) }, .active b ph) := by
  have hstep : idealStep C κ (.inr (.inr (.inl .readOpen))) (s, .active b ph) =
      (dyadicSample id κ).eval.map fun r =>
        ((.inr (.inl (.openMsg (some (b, r)))) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          ({ s with
              cache := ((b, r), h) :: s.cache
              simCommit := some h
              simOpen := some (b, r) }, .active b ph)) := by
    unfold idealStep
    erw [Machine.closeEval_comp_handle]
    simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, hso, ↓reduceIte, StateT.run,
      Machine.liftRightProgram_bind]
    erw [Machine.runFrom_bind, Machine.closeEval_bind,
      closeEval_ideal_queryNet_inr fcom κ C .query]
    simp only [fcom, fcomVal, ValComState.stepBackdoor, ValComState.backdoorView, hop,
      ↓reduceIte, StateT.run, ProbComp.eval_pure, PMF.pure_map]
    erw [PMF.pure_bind]
    simp only [hsc, pure_bind]
    erw [closeEval_ideal_sample_pure]
  refine (runOut_query (step := idealStep C κ) hstep).trans ?_
  erw [PMF.bind_map]
  rfl

/-- `C = {1}`: honest `0` commits to `b` and opens; the environment reads the digest and the
opening, and corrupted receiver `1` queries the oracle at the revealed opening. Accepts when the
oracle returns the published digest and the opening carries the bit `b`. -/
private def openThenProbeEnv (b : Bool) : ROEnv := fun _ _ => do
  let _ ← qParty 0 (.commit b)
  match ← qPlain .readCommit with
  | .inr (.inl (.commitMsg (some h))) =>
      let _ ← qParty 0 .openCom
      match ← qPlain .readOpen with
      | .inr (.inl (.openMsg (some o))) =>
          match ← qROParty 1 o with
          | .inr (.inr (.inl (some v))) => return decide (v = h ∧ o.1 = b)
          | _ => return false
      | _ => return false
  | _ => return false

/-- Ideal execution, `C = {1}`, after the opening: the simulator's oracle, queried at the
revealed opening `(b, r)`, returns the digest that the simulator published before it knew `b`,
with probability `1`. -/
private theorem eval_exec_ideal_openThenProbeEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) {1} (openThenProbeEnv b) κ z).eval =
      PMF.pure true := by
  rw [eval_exec_ideal_eq]
  unfold openThenProbeEnv
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by simp
  rw [idealRun_party h0 (.commit b) _ _ (.active b {}) none (by rfl)]
  rw [idealRun_readCommit_fresh h0 _ (by rfl)]
  refine (congrArg (PMF.bind _) (funext fun h => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  rw [idealRun_party h0 .openCom _ _
    (.active b { opened := true, recDelivered := false, openDelivered := false }) none (by rfl)]
  rw [idealRun_readOpen_fresh h0 _ (by rfl) h (by rfl) _ _ (by rfl)]
  refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  have hhit : ([((b, r), h)] : List (ROCommitQuery × ℕ)).lookup (b, r) = some h := by simp
  rw [idealRun_roParty h1 (b, r) _ _, bind_memoize_some _ _ _ _ hhit]
  dsimp only
  rw [idealRun_pure]
  simp

/-- `C = {1}`: honest `0` commits to `b`; the environment reads the digest, corrupted receiver
`1` queries the oracle at the two fixed points `q₁` and `q₂`, and the environment outputs
`D h v₁ v₂` for the digest `h` and the two oracle values `v₁`, `v₂`. -/
private def preOpenViewEnv (q₁ q₂ : ROCommitQuery) (D : ℕ → ℕ → ℕ → Bool) (b : Bool) : ROEnv :=
  fun _ _ => do
    let _ ← qParty 0 (.commit b)
    match ← qPlain .readCommit with
    | .inr (.inl (.commitMsg (some h))) =>
        match ← qROParty 1 q₁ with
        | .inr (.inr (.inl (some v₁))) =>
            match ← qROParty 1 q₂ with
            | .inr (.inr (.inl (some v₂))) => return D h v₁ v₂
            | _ => return false
        | _ => return false
    | _ => return false

/-- Ideal execution, `C = {1}`, before the opening: the output law of `preOpenViewEnv` is a
uniform digest and two oracle values drawn independently of it, and does not mention the
committed bit `b`. -/
private theorem eval_exec_ideal_preOpenViewEnv (q₁ q₂ : ROCommitQuery) (D : ℕ → ℕ → ℕ → Bool)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) {1} (preOpenViewEnv q₁ q₂ D b) κ z).eval =
      (dyadicSample (2 * ·) κ).eval.bind fun h =>
        (dyadicSample (2 * ·) κ).eval.bind fun v₁ =>
          (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) q₂ [(q₁, v₁)]).bind fun p =>
            PMF.pure (D h v₁ p.1) := by
  rw [eval_exec_ideal_eq]
  unfold preOpenViewEnv
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by simp
  rw [idealRun_party h0 (.commit b) _ _ (.active b {}) none (by rfl)]
  rw [idealRun_readCommit_fresh h0 _ (by rfl)]
  refine congrArg (PMF.bind _) (funext fun h => ?_)
  dsimp only
  rw [idealRun_roParty h1 q₁ _ _, bind_memoize_none _ _ _ (by rfl)]
  refine congrArg (PMF.bind _) (funext fun v₁ => ?_)
  dsimp only
  rw [idealRun_roParty h1 q₂ _ _]
  refine congrArg (PMF.bind _) (funext fun ⟨v₂, cache'⟩ => ?_)
  dsimp only
  rw [idealRun_pure]

/-- Ideal execution, `C = {1}`, before the opening: a receiver that reads the digest and probes
the oracle at two fixed points has the same view for a commitment to `true` and for a commitment
to `false`. The statement holds for every decision function `D` of the view. -/
private theorem eval_exec_ideal_preOpenViewEnv_true_eq_false (q₁ q₂ : ROCommitQuery)
    (D : ℕ → ℕ → ℕ → Bool) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) {1}
        (preOpenViewEnv q₁ q₂ D true) κ z).eval =
      (exec fcom.toProtocol (roCommitSim id (2 * ·)) {1}
        (preOpenViewEnv q₁ q₂ D false) κ z).eval :=
  (eval_exec_ideal_preOpenViewEnv q₁ q₂ D true κ z).trans
    (eval_exec_ideal_preOpenViewEnv q₁ q₂ D false κ z).symm

/-! ### The salt guess at `κ = 1`: exact acceptance probabilities (`C = {1}`) -/

/-- A corrupted party's query on its oracle port in the real execution runs the oracle. -/
private theorem realRun_roParty_memo {C : Finset (Fin 2)} {κ : ℕ} {α : Type} {i : Fin 2}
    (hi : i ∈ C) (q : ROCommitQuery) (st : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    realRun C κ (do let r ← qROParty i q; k r) (st, ro) =
      (memoize (fun _ => (dyadicSample (2 * ·) ro.secParam).eval) q ro.cache).bind
        fun (v, cache') =>
          realRun C κ (k (.inr (.inr (.inl (some v))))) (st, { ro with cache := cache' }) := by
  refine (runOut_query (step := realStep C κ) (q := .inr (.inr (.inr (.inl (i, q)))))
    (closeEval_real_roParty id (2 * ·) κ C i q st ro)).trans ?_
  simp only [hi, ↓reduceIte]
  erw [PMF.bind_map]
  rfl

/-- Real execution, `C = {1}`: the committer draws a salt `r` and a digest. If `r = 0`, the
receiver's guess finds the digest in the oracle; otherwise the oracle answers the guess with a
fresh digest, which is compared with the committed one. -/
private theorem eval_exec_real_saltGuessEnv (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) {1} saltGuessEnv κ z).eval =
      (dyadicSample id κ).eval.bind fun r =>
        if r = 0 then PMF.pure true
        else (dyadicSample (2 * ·) κ).eval.bind fun h =>
          (dyadicSample (2 * ·) κ).eval.bind fun v => PMF.pure (decide (v = h)) := by
  rw [eval_exec_real_eq]
  unfold saltGuessEnv
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by simp
  rw [realRun_commit h0 true .waiting { secParam := κ, cache := [] } rfl]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [bind_memoize_none _ _ _ rfl]
  calc _ = (dyadicSample (2 * ·) κ).eval.bind fun h =>
          if r = 0 then PMF.pure true
          else (dyadicSample (2 * ·) κ).eval.bind fun v => PMF.pure (decide (v = h)) := by
        refine congrArg (PMF.bind _) (funext fun h => ?_)
        dsimp only
        rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ {1} .readCommit
          (.committed h (true, r), .waiting) (.committed h (true, r), .waiting) _
          (.commitMsg (some h)) (by simp [roCommitHybrid, StateT.run])), PMF.pure_bind,
          realRun_roParty_memo h1]
        by_cases hr : r = 0
        · subst hr
          have hhit : ([((true, 0), h)] : List (ROCommitQuery × ℕ)).lookup (true, 0) = some h := by
            simp
          rw [bind_memoize_some _ _ _ _ hhit, ite_eq_left rfl]
          dsimp only
          rw [realRun_pure]
          simp
        · have hne : ((true, 0) == ((true, r) : ROCommitQuery)) = false :=
            beq_false_of_ne fun heq => hr (Prod.mk.inj heq).2.symm
          have hmiss : ([((true, r), h)] : List (ROCommitQuery × ℕ)).lookup (true, 0) = none := by
            simp only [List.lookup, hne]
          rw [bind_memoize_none _ _ _ hmiss, ite_eq_right hr]
          refine congrArg (PMF.bind _) (funext fun v => ?_)
          dsimp only
          rw [realRun_pure]
    _ = _ := by by_cases hr : r = 0 <;> simp [hr]

/-- Ideal execution, `C = {1}`: the digest that the simulator returns and the answer of its
oracle to the guess are two independent uniform digests. -/
private theorem eval_exec_ideal_saltGuessEnv (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) {1} saltGuessEnv κ z).eval =
      (dyadicSample (2 * ·) κ).eval.bind fun h =>
        (dyadicSample (2 * ·) κ).eval.bind fun v => PMF.pure (decide (v = h)) := by
  rw [eval_exec_ideal_eq]
  unfold saltGuessEnv
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by simp
  rw [idealRun_party h0 (.commit true) _ _ (.active true {}) none (by rfl)]
  rw [idealRun_readCommit_fresh h0 _ (by rfl)]
  refine congrArg (PMF.bind _) (funext fun h => ?_)
  dsimp only
  rw [idealRun_roParty h1 (true, 0) _ _, bind_memoize_none _ _ _ (by rfl)]
  refine congrArg (PMF.bind _) (funext fun v => ?_)
  dsimp only
  rw [idealRun_pure]

/-- A fresh sample equals a given value `h` with the mass of `h`. -/
private theorem bind_pure_decide_eq_apply (d : PMF ℕ) (h : ℕ) :
    (d.bind fun v => PMF.pure (decide (v = h))) true = d h := by
  rw [PMF.bind_apply]
  refine (tsum_eq_single h fun v hv => ?_).trans ?_
  · simp [hv]
  · simp

/-- Two independent draws of `dyadicSample bits κ` coincide with probability
`(2 ^ bits κ)⁻¹`. -/
private theorem dyadicSample_coincide (bits : ℕ → ℕ) (κ : ℕ) :
    ((dyadicSample bits κ).eval.bind fun h =>
      (dyadicSample bits κ).eval.bind fun v => PMF.pure (decide (v = h))) true =
      ((2 : ENNReal) ^ bits κ)⁻¹ := by
  have hmass : ∀ h ∈ (dyadicSample bits κ).eval.support,
      ((dyadicSample bits κ).eval.bind fun v => PMF.pure (decide (v = h))) true =
        ((2 : ENNReal) ^ bits κ)⁻¹ := by
    intro h hh
    rw [bind_pure_decide_eq_apply, eval_dyadicSample_apply, ite_eq_left]
    by_contra hn
    exact (PMF.mem_support_iff _ _).mp hh (by rw [eval_dyadicSample_apply, ite_eq_right hn])
  rw [PMF.bind_apply, PMF.tsum_mul_eq_const_of_support _ hmass]

/-- The mass of `true` after a one-bit salt: the salts `0` and `1` have mass `1 / 2` each. -/
private theorem bind_dyadicSample_id_one_apply (f : ℕ → PMF Bool) :
    ((dyadicSample id 1).eval.bind f) true = 2⁻¹ * f 0 true + 2⁻¹ * f 1 true := by
  rw [PMF.bind_apply]
  refine (tsum_eq_sum (s := Finset.range 2) fun r hr => ?_).trans ?_
  · have hr' : ¬ r < 2 ^ id 1 := by simpa using hr
    rw [eval_dyadicSample_apply, ite_eq_right hr', zero_mul]
  · simp [Finset.sum_range_succ, eval_dyadicSample_apply]

/-- At `κ = 1`, with one-bit salts and two-bit digests, the corrupted receiver's guess is
accepted in the real execution with probability `5 / 8`: the salt is `0` with probability
`1 / 2`, and otherwise a fresh digest equals the committed one with probability `1 / 4`. -/
private theorem eval_exec_real_saltGuessEnv_true (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) {1} saltGuessEnv 1 z).eval true =
      5 / 8 := by
  rw [eval_exec_real_saltGuessEnv, bind_dyadicSample_id_one_apply, ite_eq_left rfl,
    ite_eq_right Nat.one_ne_zero, dyadicSample_coincide, PMF.pure_apply, ite_eq_left rfl]
  have h2 : (2 : ENNReal)⁻¹ = 4 / 8 := by
    rw [ENNReal.eq_div_iff (by norm_num) (by norm_num), show (8 : ENNReal) = 4 * 2 by norm_num,
      mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  have h8 : (2 : ENNReal)⁻¹ * ((2 : ENNReal) ^ (2 * 1))⁻¹ = 1 / 8 := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_div]
    norm_num
  rw [mul_one, h8, h2, ENNReal.div_add_div_same]
  norm_num

/-- At `κ = 1` the same guess is accepted in the ideal execution with probability `1 / 4`: the
simulator's digest is independent of its oracle. The gap `3 / 8` to the real execution is within
the bound `2 / 2 ^ 1` of `advantage_saltGuessEnv_le`. -/
private theorem eval_exec_ideal_saltGuessEnv_true (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) {1} saltGuessEnv 1 z).eval true = 1 / 4 := by
  rw [eval_exec_ideal_saltGuessEnv, dyadicSample_coincide]
  norm_num

/-! ### Realization theorems in use -/

/-- The random oracle inside the commitment protocol may be replaced by any protocol that
realizes it. If `π` realizes `froDyadic 2 ROCommitQuery outBits` with overhead `g` and error `ε`,
then `roCommitHybrid saltBits` over `π` realizes `fcom`, with the overhead and the error that
`RealizesWithin.compose_trans` computes from `realizesWithin_roCommit`. -/
private theorem realizesWithin_roCommitHybrid_compose (saltBits outBits : ℕ → ℕ) {NQ NR : Type}
    {π : Protocol 2 ROCommitQuery ℕ NQ NR} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hπ : RealizesWithin π (froDyadic 2 ROCommitQuery outBits) g ε) :
    RealizesWithin (compose (roCommitHybrid saltBits) π) fcom
      ((compSimPoly 3).comp (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ =>
        ε 1 (absorbPoly (absorbPoly pZ pA) 2) κ +
          roCommitError saltBits outBits
            ((compSimPoly (g.comp (Polynomial.X + 1) + 1)).comp (Polynomial.X + pA)) pZ κ) :=
  hπ.compose_trans (roCommitHybrid_polyBounded saltBits) (realizesWithin_roCommit saltBits outBits)

/-! ### `Profile.execCut` target hardening and separation (`#10521`) -/

section ExecCutTests

open Turing.MultiTapeTM

/-- Raw-bit word port used for control separation tests. -/
def roBitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

/-- Scaling auxiliary-input sampler emitting `1^κ` for `roCommitExecCutSource` tests. -/
def roExecCutDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem roExecCutDraw_isPPT : IsPPTOn encUnary encBits roExecCutDraw :=
  (ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn

private theorem computable_roCommitROBack_query {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime
      (fun x => roCommitRealNetPort.query (.inr (.inr (.inr (false, 2 ^ f x)))))
      encIn encBits := by
  have _ := ComputableInPolyTime.binary_two_pow.comp hf
  realize_ppt [roCommitRealNetPort, roCommitFullNetPort]

/-- Interactive input-reading environment for `roCommitExecCutSource`: commits `z.headD false`,
queries the random oracle backdoor at `(false, 2 ^ (κ + z.length))`, reads public commit/open
messages, opens party `0`, and checks receiver `1`. -/
def roExecCutEnv :
    Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR := fun κ z => do
  let _ ← qParty 0 (.commit (z.headD false))
  let _ ← qROBack (false, 2 ^ (κ + z.length))
  let _ ← qPlain .readCommit
  let _ ← qParty 0 .openCom
  let _ ← qPlain .readOpen
  let r ← qParty 1 .query
  return decide (r = some (.opened (z.headD false)))

private theorem roExecCutEnv_isPPT : roExecCutEnv.IsPPT fcomPartyPort roCommitRealNetPort := by
  let iE := WordInterface.exec fcomPartyPort roCommitRealNetPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by realize_ppt
  have hq1C : ComputableInPolyTime
      (fun e : EnvParam => fcomPartyPort.query (0, .commit (e.aux.headD false)))
      encEnvParam encBits :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      fun b => fcomPartyPort.query (0, .commit b)).comp hb
  have hq1 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hq1C hlim
  have hs : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length)
      encEnvParam encUnary := by realize_ppt
  have hq2 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (computable_roCommitROBack_query hs) hlim
  have hconst (c : iE.Channel) (w : List Bool) :
      IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits
        (fun e => List.take e.replyBound <$> ProbOracleComp.query
          (spec := fun _ : iE.Channel × List Bool => List Bool) (c, w)) :=
    IsOraclePPTOn.query_take (Operation := iE.Channel) c (.const w) hlim
  have hq3 := hconst (.inr ()) (roCommitRealNetPort.query (.inr (.inl .readCommit)))
  have hq4 := hconst (.inl ()) (fcomPartyPort.query (0, .openCom))
  have hq5 := hconst (.inr ()) (roCommitRealNetPort.query (.inr (.inl .readOpen)))
  have hq6 := hconst (.inl ()) (fcomPartyPort.query (1, .query))
  let fin (e : EnvParam) (w : List Bool) : Bool :=
    decide (fcomPartyPort.replyDecoder.decode w = some (.opened (e.aux.headD false)))
  have _ := fcomPartyPort.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool => fin p.1 p.2)
      (encProd encEnvParam encBits) encBool := by realize_ppt [fin]
  have htail : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool
      (fun e => (List.take e.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (.inl (), fcomPartyPort.query (1, .query))) >>= fun w => pure (fin e w)) :=
    hq6.bind_with (second := fun e w => pure (fin e w)) hfin.isOraclePPTOn
  refine (hq1.seq (hq2.seq (hq3.seq (hq4.seq (hq5.seq htail))))).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [roExecCutEnv, qParty, qROBack, qPlain, fin, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
    WordInterface.lowerQuery, bind_map_left, iE, WordInterface.exec, WordInterface.sum,
    WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
  rfl

private theorem roExecCutEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec fcomPartyPort roCommitRealNetPort).requestCost
        (roExecCutEnv κ z) (B (κ, z)) := by
  let c3 := (roCommitRealNetPort.query (.inr (.inl .readCommit))).length + 1
  let c4 := (fcomPartyPort.query (0, .openCom)).length + 1
  let c5 := (roCommitRealNetPort.query (.inr (.inl .readOpen))).length + 1
  let c6 := (fcomPartyPort.query (1, .query)).length + 1
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have _ : ComputableInPolyTime
      (fun p : ℕ × List Bool => fcomPartyPort.query (0, .commit (p.2.headD false)))
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      fun b => fcomPartyPort.query (0, .commit b)).comp hb
  have hs : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + p.2.length)
      (encProd encUnary encBits) encUnary := by realize_ppt
  have _ := computable_roCommitROBack_query hs
  let B (p : ℕ × List Bool) : ℕ :=
    (fcomPartyPort.query (0, .commit (p.2.headD false))).length + 1 +
      ((roCommitRealNetPort.query (.inr (.inr (.inr (false, 2 ^ (p.1 + p.2.length)))))).length +
        1) +
      c3 + c4 + c5 + c6
  have hB : ComputableInPolyTime B (encProd encUnary encBits) encUnary := by realize_ppt [B]
  refine ⟨B, hB, fun κ z => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [B, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [B, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [B, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [B, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [B, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => .pure _ _⟩
  simp only [B, WordInterface.exec, WordInterface.sum, WordInterface.net,
    WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
  omega

private theorem roExecCutEnv_noConst :
    ¬ ∃ B0 : ℕ, ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec fcomPartyPort roCommitRealNetPort).requestCost
      (roExecCutEnv κ z) B0 := by
  rintro ⟨B0, hB0⟩
  obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hB0 (B0 + 1) [])
  obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hcont none)
  have hpow := length_encNat_two_pow (B0 + 1)
  have hqlen := length_encNat_le_roCommitRealNetPort_roBack (false, 2 ^ (B0 + 1))
  dsimp only at hqlen
  simp only [List.length_nil, add_zero] at hle
  change (roCommitRealNetPort.query
    (.inr (.inr (.inr (false, 2 ^ (B0 + 1)))))).length + 1 ≤
      B0 - ((fcomPartyPort.query (0, .commit (List.headD [] false))).length + 1) at hle
  omega

/-- Ideal-network companion test environment exercising `fcomIdealNetPort` backdoors. -/
def roExecCutIdealEnv :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput)) := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _
    (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (RoutedNetR CommitmentOutput (Option CommitmentOutput))) (.inl (0, .commit true))
  let _ ← ProbOracleComp.query (.inr (.inr .deliverCommit))
  let _ ← ProbOracleComp.query (.inl (0, .openCom))
  let _ ← ProbOracleComp.query (.inr (.inr .deliverOpen))
  let r ← ProbOracleComp.query (.inl (1, .query))
  return decide (r = some (.opened true))

private theorem roExecCutIdealEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec fcomPartyPort fcomIdealNetPort).requestCost
        (roExecCutIdealEnv κ z) (B (κ, z)) := by
  let c1 := (fcomPartyPort.query (0, .commit true)).length + 1
  let c2 := (fcomIdealNetPort.query (.inr .deliverCommit)).length + 1
  let c3 := (fcomPartyPort.query (0, .openCom)).length + 1
  let c4 := (fcomIdealNetPort.query (.inr .deliverOpen)).length + 1
  let c5 := (fcomPartyPort.query (1, .query)).length + 1
  refine ⟨fun _ => c1 + c2 + c3 + c4 + c5, .const _, fun _ _ => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => .pure _ _⟩
  simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
    WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
  omega

/-- Positive non-vacuity (`#10521`): instantiates every `ExecCap` theorem, `Profile.execCut`
witness, `EmulatesOn` law, `tests_roCommitExecCutTarget_iff`, and closed `IsPPT` output law
against the genuinely `(κ, z)`-scaling `roExecCutEnv` and scaling sampler `roExecCutDraw`. -/
theorem roExecCut_positive_nonvacuity (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR
    let D_ideal := dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))
    IsPPTOn encUnary encBits roExecCutDraw ∧
    (¬ ∃ B0 : ℕ, ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec fcomPartyPort roCommitRealNetPort).requestCost
      (roExecCutEnv κ z) B0) ∧
    (roCommitExecCutSource roCommitRealNetPort).Eligible roCommitRealNetPort D ∧
    (roCommitExecCutSource roCommitRealNetPort).Tests fcomPartyPort roCommitRealNetPort
      D C roExecCutEnv ∧
    fcom.IsPPT fcomPartyPort fcomBackPort ∧
    AdversaryRequestCostBounded fcomIdealNetPort roCommitRealNetPort (roCommitSim id id) ∧
    Computational.ExecCap fcomPartyPort fcomBackPort fcomIdealNetPort
      fcom.toProtocol D_ideal C roExecCutIdealEnv ∧
    Computational.ExecCap fcomPartyPort fcomBackPort roCommitRealNetPort
      fcom.toProtocol (roCommitSim id id) C roExecCutEnv ∧
    Computational.ExecCap fcomPartyPort fcomBackPort roCommitRealNetPort
      fcom.toProtocol (compSim (roCommitSim id id) D) C roExecCutEnv ∧
    Computational.ExecCap fcomPartyPort roCommitFullNetPort roCommitRealNetPort
      (roCommitProtocol id id) D C roExecCutEnv ∧
    IsPPT encBool (fun κ z => exec fcom.toProtocol (compSim (roCommitSim id id) D)
      C roExecCutEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (roCommitProtocol id id) D C roExecCutEnv κ z) ∧
    (∃ Sim, (roCommitExecCutTarget roCommitRealNetPort).Eligible roCommitRealNetPort Sim ∧
      (roCommitExecCutTarget roCommitRealNetPort).Tests fcomPartyPort roCommitRealNetPort
        Sim C roExecCutEnv ∧
      Computational.Close (exec (roCommitProtocol id id) D C roExecCutEnv)
        (exec fcom.toProtocol Sim C roExecCutEnv) ∧ Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (roCommitProtocol id id) D C roExecCutEnv) roExecCutDraw κ)
        (Computational.sampled (exec fcom.toProtocol Sim C roExecCutEnv) roExecCutDraw κ)) ∧
      IsPPT encBool (fun κ z => exec fcom.toProtocol Sim C roExecCutEnv κ z)) := by
  intro D D_ideal
  let hp : ROCommitParamsEfficient id id := ⟨.id', .id'⟩
  have hSalt : ∀ᶠ κ : ℕ in Filter.atTop, κ ≤ id κ := Filter.Eventually.of_forall fun _ => le_rfl
  have hD : (roCommitExecCutSource roCommitRealNetPort).Eligible roCommitRealNetPort D :=
    roCommitExecCutSource_eligible_dummy
  have htest : (roCommitExecCutSource roCommitRealNetPort).Tests fcomPartyPort
      roCommitRealNetPort D C roExecCutEnv := ⟨roExecCutEnv_isPPT, roExecCutEnv_cost⟩
  have hSimCost := adversaryRequestCostBounded_roCommitSim id id
  have hw := roCommit_execCut_admissible_witness hp hSalt hSalt roCommitRealNetPort hD
  have hd := roCommit_execCut_dummy_witness hp hSalt hSalt
  obtain ⟨Sim, w⟩ :=
    roCommit_emulatesOn_execCut_admissible hp hSalt hSalt roCommitRealNetPort D hD
  have hclose := w.close C roExecCutEnv htest
  have hT := w.carry C roExecCutEnv htest
  refine ⟨roExecCutDraw_isPPT, roExecCutEnv_noConst, hD, htest, fcom_isPPT, hSimCost,
    execCap_fcom_of_cost (Adversary.isPPT_dummyAdversary 2 fcomIdealNetPort) C
      roExecCutIdealEnv roExecCutIdealEnv_cost,
    execCap_fcom_of_cost (isPPT_roCommitSim hp) C roExecCutEnv roExecCutEnv_cost,
    execCap_fcom_of_cost (isPPT_compSim_roCommitSim hp hD.2) C roExecCutEnv roExecCutEnv_cost,
    execCap_roCommitProtocol_of_cost hp hD.1 hD.2.requestCostBounded C roExecCutEnv
      roExecCutEnv_cost, isPPT_ideal_exec_roCommit_execCut hp roCommitRealNetPort hD C htest,
    isPPT_real_exec_roCommit_execCut hp roCommitRealNetPort hD C htest,
    Sim, w.eligible, hT, hclose, hclose roExecCutDraw roExecCutDraw_isPPT, ?_⟩
  have hSimCap : (roCommitExecCutTarget roCommitRealNetPort).Tests fcomPartyPort roCommitRealNetPort
      Sim C roExecCutEnv →
      Computational.ExecCap fcomPartyPort fcomBackPort roCommitRealNetPort fcom.toProtocol Sim C
        roExecCutEnv := fun h =>
    ⟨((tests_roCommitExecCutTarget_iff roCommitRealNetPort Sim C roExecCutEnv).mp h).2,
      protocolCap_fcom Sim C roExecCutEnv⟩
  exact w.isPPT_ideal_exec rfl hSimCap
    (WordPort.computable_partyIndex (valComInputPort Decoder.bool))
    fcom_isPPT.toProtocol htest

/-- Concrete `RuntimeBudget` non-vacuity and strict `< 1` distinguishing bound for
`roCommitExecCutRuntimeSource` via `roCommit_execCut_dummy_concreteWitness`. -/
theorem roExecCut_concreteRuntime_positive (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, (roCommitExecCutRuntimeSource id id roCommitRealNetPort).tester κ (budget κ)
        D C roExecCutEnv roExecCutDraw) ∧
      (∀ κ, Game.advantage
        (Computational.sampled (exec (roCommitProtocol id id) D C roExecCutEnv) roExecCutDraw κ)
        (Computational.sampled (exec fcom.toProtocol (roCommitSim id id) C roExecCutEnv)
          roExecCutDraw κ) ≤ roCommitConcreteDummyError id id κ (2 * (budget κ).env.steps)) ∧
      (∀ᶠ κ in Filter.atTop,
        roCommitConcreteDummyError id id κ (2 * (budget κ).env.steps) < 1) := by
  intro D
  let hp : ROCommitParamsEfficient id id := ⟨.id', .id'⟩
  have hSalt : ∀ᶠ κ : ℕ in Filter.atTop, κ ≤ id κ := Filter.Eventually.of_forall fun _ => le_rfl
  have hrcap : PolynomiallyBounded (roCommitReplyCap id id) :=
    (PolynomiallyBounded.id.add (.const 10)).mono
      (Filter.Eventually.of_forall fun κ => by simp [roCommitReplyCap])
  obtain ⟨budget, hpoly, hminCap, hrun⟩ := Computational.exists_polyRuntimeSchedule
    roExecCutEnv_isPPT roExecCutDraw_isPPT (roCommitReplyCap id id) hrcap
  have hwc := roCommit_execCut_dummy_concreteWitness hp
  have htest : ∀ κ, (roCommitExecCutRuntimeSource id id roCommitRealNetPort).tester κ (budget κ)
      D C roExecCutEnv roExecCutDraw := fun κ => ⟨roExecCutEnv_cost, hminCap κ, hrun κ⟩
  obtain ⟨d, hle⟩ := (PolynomiallyBounded.const 2).mul hpoly.env_poly.steps_poly
  have hneg : Negligible (fun κ =>
      roCommitConcreteDummyError id id κ (2 * (budget κ).env.steps)) := by
    refine negligible_of_eventually_le (negligible_roCommitDummyError hSalt hSalt (X ^ d)) ?_
    filter_upwards [hle] with κ hκ
    have hq : 2 * (budget κ).env.steps ≤ (X ^ d : Polynomial ℕ).eval κ := by
      simpa only [eval_pow, eval_X] using hκ
    exact max_le_max
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hq 1)) (by positivity))
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hq)) (by positivity))
  obtain ⟨κ₀, hlt⟩ := (negligible_iff _).mp hneg 0 1 zero_lt_one
  refine ⟨budget, hpoly, htest, fun κ => hwc.bound κ (budget κ) C roExecCutEnv roExecCutDraw
    (htest κ), Filter.eventually_atTop.mpr ⟨κ₀, fun κ hκ => by
      simpa only [pow_zero, one_mul] using hlt κ hκ⟩⟩

/-! ### Minimal-hypothesis `AdversaryRequestCostBounded` witness (`¬ SteadyAdversaryAdmissible`) -/

/-- Adversary that answers any control query with its stored state word and stashes the encoded
reply of one fixed `readCommit` query. It is `IsPPT` and `AdversaryRequestCostBounded`, yet fails
`SteadyAdversaryAdmissible`. -/
def roStashAdv :
    ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s =>
      (fun r => (s, roCommitRealNetPort.reply r)) <$>
        queryNet (.inr (.inl .readCommit) : ROCommitRoutedQ) }

private theorem roStashAdv_isPPT : roStashAdv.IsPPT roCommitRealNetPort roBitsPort := by
  let netI := WordInterface.net roCommitRealNetPort
  let EArg := encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net roBitsPort).Channel)
    encBits
  have hnorm : ComputableInPolyTime
      (fun w : List Bool =>
        roCommitRealNetPort.reply (roCommitRealNetPort.replyDecoder.decode w))
      encBits encBits :=
    netI.computable_replyNormalize.comp ((ComputableInPolyTime.const ()).prod .id')
  obtain ⟨c, d, hrn⟩ := hnorm.polyBounded_length.exists_le
  have hlim : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      let (p, _, _) := x
      p.replyBound) EArg encUnary := by
    realize_ppt [EArg, encHandlerCall]
  have hqry := IsOraclePPTOn.query_take (Operation := netI.Channel) ()
    (ComputableInPolyTime.const (netI.request (.inr (.inl .readCommit)))) hlim
  let fin (x : PPTParam 2 × (Unit × List Bool) × List Bool) (w : List Bool) :
      List Bool × List Bool := let (_, _, s) := x
    (s, roCommitRealNetPort.reply (roCommitRealNetPort.replyDecoder.decode w))
  have _ := roCommitRealNetPort.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : (PPTParam 2 × (Unit × List Bool) × List Bool) ×
      List Bool => fin p.1 p.2) (encProd EArg encBits) (encProd encBits encBits) := by
    realize_ppt [fin, EArg, encHandlerCall]
  have hq := hqry.bind_with (second := fun x w => pure (fin x w)) hfin.isOraclePPTOn
  have hgC : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => c * (x.1.replyBound + 1) ^ d)
      (encProd (encPPTParam 2) encBits) encUnary := by
    realize_ppt
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hq.congr fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      rcases x with ⟨p, ⟨⟨⟩, req⟩, s⟩
      dsimp only [fin, wordHandle, roStashAdv, queryNet, StateT.run, WordCodec.ofDecoder,
        Decoder.bits, encBits, WordPort.reply, WordInterface.lowerQuery, WordInterface.net,
        netI, roBitsPort, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, Function.comp_def, map_map, bind_map_left,
        map_eq_pure_bind, bind_assoc, pure_bind]
      rfl)
    normalize := ComputableInPolyTime.snd (encPPTParam 2) encBits
    growth := fun p _ => c * (p.replyBound + 1) ^ d
    growth_poly := by
      simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
        hgC.polyBounded_length
    preserve := fun p _ _ _ hx => by
      simp only [wordHandle, roStashAdv, queryNet, StateT.run, Decoder.bits, encBits,
        WordInterface.lowerQuery, WordInterface.net, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_map, ProbOracleComp.simulate_query] at hx
      obtain ⟨⟨_, s₁⟩, hx₁, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      obtain ⟨r, hx₂, hs₁⟩ := OracleComp.mem_supportWith_map_iff.mp hx₁
      have hsr : s₁ = roCommitRealNetPort.reply r := (Prod.mk.inj hs₁).2.symm
      obtain ⟨u, hx₃, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx₂
      obtain ⟨w₀, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx₃
      rw [hsr]
      have h1 := hrn (List.take p.replyBound w₀)
      have h2 := Nat.pow_le_pow_left (Nat.succ_le_succ (List.length_take_le p.replyBound w₀)) d
      exact (h1.trans (Nat.mul_le_mul_left c h2)).trans (Nat.le_add_left _ _) }⟩

private theorem roStashAdv_cost :
    AdversaryRequestCostBounded roCommitRealNetPort roBitsPort roStashAdv := by
  let c := (roCommitRealNetPort.query (.inr (.inl .readCommit))).length + 1
  refine ⟨fun _ _ => c, .const c, fun _ _ _ => ?_⟩
  refine ((OracleComp.IsCostBounded.query
    (cost := (WordInterface.net roCommitRealNetPort).requestCost)
    (Sum.inr (.inr (.inl .readCommit) : ROCommitRoutedQ))).bind fun _ => .pure _ 0).mono ?_
  change c + 0 ≤ c
  omega

private def boolListsLe : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => insert [] ((boolListsLe n).image (false :: ·) ∪ (boolListsLe n).image (true :: ·))

private theorem mem_boolListsLe {l : List Bool} {n : ℕ} (hl : l.length ≤ n) :
    l ∈ boolListsLe n := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => simp [boolListsLe]
    | succ _ => exact Finset.mem_insert_self _ _
  | cons b t ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      apply Finset.mem_insert_of_mem
      have hmem := ih (Nat.succ_le_succ_iff.mp hl)
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem)

private theorem card_boolListsLe_add_one_le (n : ℕ) : (boolListsLe n).card + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp [boolListsLe]
  | succ n ih =>
    have h1 : (boolListsLe (n + 1)).card ≤
        1 + ((boolListsLe n).image (false :: ·) ∪ (boolListsLe n).image (true :: ·)).card := by
      rw [boolListsLe]
      exact (Finset.card_insert_le _ _).trans_eq (Nat.add_comm _ 1)
    have h2 : ((boolListsLe n).image (false :: ·) ∪ (boolListsLe n).image (true :: ·)).card ≤
        (boolListsLe n).card + (boolListsLe n).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    rw [pow_succ']
    omega

private theorem roStashAdv_not_steady :
    ¬ SteadyAdversaryAdmissible roCommitRealNetPort roBitsPort roStashAdv := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let g := cert.growth ⟨0, 0, ∅⟩ []
  let M := ((cert.codec 0 ∅).enc []).length + g
  let P := (roCommitRealNetPort.reply (.inr (.inr (.inr 0)))).length
  let b := P + M + 2
  let p : PPTParam 2 := ⟨0, b, ∅⟩
  have hgrow : cert.growth p [] ≤ g := hsteady ⟨0, 0, ∅⟩ b []
  let f : ℕ → List Bool := fun k =>
    (cert.codec 0 ∅).enc (roCommitRealNetPort.reply (.inr (.inr (.inr k))))
  have hmaps : ∀ k ∈ Finset.range (2 ^ (M + 1)), f k ∈ boolListsLe M := by
    intro k hk
    have hklt : k < 2 ^ (M + 1) := Finset.mem_range.mp hk
    have hnat := length_encNat_le_of_lt_two_pow hklt
    have hrlen : (roCommitRealNetPort.reply (.inr (.inr (.inr k)))).length ≤ b := by
      have hcons : (roCommitRealNetPort.reply (.inr (.inr (.inr k)))).length ≤
          P + (encNat k).length := by
        change (true :: true :: true :: encNat k).length ≤ _
        have h0' : P = (true :: true :: true :: encNat 0).length := rfl
        have hr0 : encNat 0 = [] := rfl
        rw [h0', hr0]
        simp only [List.length_cons, List.length_nil]
        omega
      omega
    have hres : ([], f k) ∈ OracleComp.support
        (wordHandle roStashAdv (WordInterface.net roCommitRealNetPort)
          (WordInterface.net roBitsPort) cert.codec p ((), [])
          ((cert.codec p.secParam p.corrupted).enc ([] : List Bool))) := by
      simp only [wordHandle, roStashAdv, queryNet, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
        WordInterface.net, p, roBitsPort, encBits]
      refine OracleComp.mem_supportWith_map_iff.mpr
        ⟨([], roCommitRealNetPort.reply (.inr (.inr (.inr k)))), ?_, rfl⟩
      refine OracleComp.mem_supportWith_map_iff.mpr
        ⟨(.inr (.inr (.inr k)) : ROCommitRoutedR), ?_,
          congrArg (fun u => (u, roCommitRealNetPort.reply (.inr (.inr (.inr k)))))
            ((cert.codec 0 ∅).decode_enc [])⟩
      refine OracleComp.mem_supportWith_map_iff.mpr
        ⟨roCommitRealNetPort.reply (.inr (.inr (.inr k))), ?_,
          roCommitRealNetPort.replyDecoder.decode_enc _⟩
      exact OracleComp.mem_supportWith_map_iff.mpr
        ⟨roCommitRealNetPort.reply (.inr (.inr (.inr k))), by simp, List.take_of_length_le hrlen⟩
    have hlen := cert.preserve p ((), []) ([] : List Bool) ([], f k) hres
    dsimp only [p] at hlen hgrow
    exact mem_boolListsLe (hlen.trans (by
      dsimp only [M]
      omega))
  have hcard : (boolListsLe M).card < (Finset.range (2 ^ (M + 1))).card := by
    rw [Finset.card_range]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (card_boolListsLe_add_one_le M)
  obtain ⟨k₁, _, k₂, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hinj1 : roCommitRealNetPort.reply (.inr (.inr (.inr k₁))) =
      roCommitRealNetPort.reply (.inr (.inr (.inr k₂))) := (cert.codec 0 ∅).enc.injective heq
  have hinj2 := congrArg roCommitRealNetPort.replyDecoder.decode hinj1
  rw [roCommitRealNetPort.replyDecoder.decode_enc, roCommitRealNetPort.replyDecoder.decode_enc]
    at hinj2
  exact hne (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hinj2)))

/-- `(κ, z)`-scaling environment over `roBitsPort` paired with `roStashAdv`. -/
def roBitsEnv :
    Environment 2 CommitmentInput CommitmentOutput (List Bool) (List Bool) := fun κ z => do
  let _ ← ProbOracleComp.query
    (spec := execSpec 2 CommitmentInput CommitmentOutput (List Bool) (List Bool))
    (.inl (0, .commit (z.headD false)))
  let _ ← ProbOracleComp.query (.inr (List.replicate κ false ++ z))
  let r ← ProbOracleComp.query (.inl (1, .query))
  return decide (r = some (.opened (z.headD false)))

private theorem roBitsEnv_isPPT : roBitsEnv.IsPPT fcomPartyPort roBitsPort := by
  let iE := WordInterface.exec fcomPartyPort roBitsPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by realize_ppt
  have hq1C : ComputableInPolyTime
      (fun e : EnvParam => fcomPartyPort.query (0, .commit (e.aux.headD false)))
      encEnvParam encBits :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      fun b => fcomPartyPort.query (0, .commit b)).comp hb
  have hq1 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hq1C hlim
  have hq2C : ComputableInPolyTime
      (fun e : EnvParam => roBitsPort.query (List.replicate e.secParam false ++ e.aux))
      encEnvParam encBits := by realize_ppt [roBitsPort]
  have hq2 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) hq2C hlim
  have hq3 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (ComputableInPolyTime.const (fcomPartyPort.query (1, .query))) hlim
  let fin (e : EnvParam) (w : List Bool) : Bool :=
    decide (fcomPartyPort.replyDecoder.decode w = some (.opened (e.aux.headD false)))
  have _ := fcomPartyPort.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool => fin p.1 p.2)
      (encProd encEnvParam encBits) encBool := by realize_ppt [fin]
  have htail := hq3.bind_with (second := fun e w => pure (fin e w)) hfin.isOraclePPTOn
  refine (hq1.seq (hq2.seq htail)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [roBitsEnv, fin, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
    Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
  rfl

private theorem roBitsEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec fcomPartyPort roBitsPort).requestCost (roBitsEnv κ z) (B (κ, z)) := by
  let c3 := (fcomPartyPort.query (1, .query)).length + 1
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have _ : ComputableInPolyTime
      (fun p : ℕ × List Bool => fcomPartyPort.query (0, .commit (p.2.headD false)))
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      fun b => fcomPartyPort.query (0, .commit b)).comp hb
  have hq2C : ComputableInPolyTime
      (fun p : ℕ × List Bool => roBitsPort.query (List.replicate p.1 false ++ p.2))
      (encProd encUnary encBits) encBits := by realize_ppt [roBitsPort]
  let B (p : ℕ × List Bool) : ℕ :=
    (fcomPartyPort.query (0, .commit (p.2.headD false))).length + 1 +
      ((roBitsPort.query (List.replicate p.1 false ++ p.2)).length + 1) + c3
  have hB : ComputableInPolyTime B (encProd encUnary encBits) encUnary := by realize_ppt [B]
  refine ⟨B, hB, fun κ z => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [B, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [B, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => .pure _ _⟩
  simp only [B, WordInterface.exec, WordInterface.sum, WordInterface.net,
    WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
  omega

/-- Minimal-hypothesis instantiation (`#10521`, `#5293`): `roStashAdv` satisfies `IsPPT` and
`AdversaryRequestCostBounded`, yet fails `SteadyAdversaryAdmissible`, while
`execCap_roCommitProtocol_of_cost` and closed `IsPPT` laws hold against `roBitsEnv`. -/
theorem roStashAdv_minimal_hypotheses_execCap (C : Finset (Fin 2)) :
    roStashAdv.IsPPT roCommitRealNetPort roBitsPort ∧
    AdversaryRequestCostBounded roCommitRealNetPort roBitsPort roStashAdv ∧
    ¬ SteadyAdversaryAdmissible roCommitRealNetPort roBitsPort roStashAdv ∧
    Computational.ExecCap fcomPartyPort roCommitFullNetPort roBitsPort
      (roCommitProtocol id id) roStashAdv C roBitsEnv ∧
    IsPPT encBool (fun κ z => exec fcom.toProtocol (compSim (roCommitSim id id) roStashAdv)
      C roBitsEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (roCommitProtocol id id) roStashAdv C roBitsEnv κ z) := by
  let hp : ROCommitParamsEfficient id id := ⟨.id', .id'⟩
  refine ⟨roStashAdv_isPPT, roStashAdv_cost, roStashAdv_not_steady,
    execCap_roCommitProtocol_of_cost hp roStashAdv_isPPT roStashAdv_cost C roBitsEnv
      roBitsEnv_cost,
    isPPT_ideal_exec_roCommit_of_cost hp roStashAdv_isPPT roStashAdv_cost C roBitsEnv_isPPT
      roBitsEnv_cost,
    isPPT_real_exec_roCommit_of_cost hp roStashAdv_isPPT roStashAdv_cost C roBitsEnv_isPPT
      roBitsEnv_cost⟩

/-! ### Forged / negative protocol refutation -/

/-- Forged protocol whose honest receiver `1` prematurely outputs `some (.opened true)` upon
`.query` without any prior commitment, refuting UC emulation of `fcom`. -/
def forgedRoCommitProtocol :
    Protocol 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR := fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle := fun q s =>
        match q with
        | .inl (1, .query) => pure (some (.opened true), s)
        | .inl _ => pure (none, s)
        | .inr (.inl _) => pure (.inl .ack, s)
        | .inr (.inr _) => pure (.inr (.inl none), s) }

/-- Probe environment reading party `1` once and outputting whether `some (.opened true)` is
returned prematurely. -/
def forgedProbeEnv {AdvQ AdvR : Type} :
    Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR := fun _ _ => do
  let r ← ProbOracleComp.query (.inl (1, .query))
  return decide (r = some (.opened true))

private theorem forgedProbeEnv_isPPT {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    (forgedProbeEnv : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR).IsPPT
      fcomPartyPort control := by
  let iE := WordInterface.exec fcomPartyPort control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (ComputableInPolyTime.const (fcomPartyPort.query (1, .query))) hlim
  have _ := fcomPartyPort.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime
      (fun w : List Bool => decide (fcomPartyPort.replyDecoder.decode w = some (.opened true)))
      encBits encBool := by realize_ppt
  refine (hq.map hfin).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [forgedProbeEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
    Sum.map_inl, Sum.elim_inl, map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

private theorem forgedProbeEnv_cost {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost
        ((forgedProbeEnv : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) κ z)
        (B (κ, z)) := by
  let c := (fcomPartyPort.query (1, .query)).length + 1
  refine ⟨fun _ => c, .const c, fun _ _ => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => .pure _ _⟩
  simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
    WordInterface.requestCost, Sum.elim_inl, Sum.elim_inr]
  omega

private theorem eval_exec_forgedRoCommitProtocol (κ : ℕ) (z : List Bool) :
    (exec forgedRoCommitProtocol (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR)
      ∅ forgedProbeEnv κ z).eval = PMF.pure true := by
  let s₀ : (corruptRouter ∅ (forgedRoCommitProtocol κ ∅)).State := PUnit.unit
  rw [exec_dummyAdversary,
    Cslib.Crypto.Protocols.SSP.eval_run_eq_runWith_of_pure_init _ s₀ rfl, forgedProbeEnv]
  have hstep : Machine.closeEval
      (((corruptRouter ∅ (forgedRoCommitProtocol κ ∅)).handle (.inl (1, .query))).run s₀) =
      PMF.pure (some (.opened true), s₀) :=
    (closeEval_corruptRouter_inl ∅ (forgedRoCommitProtocol κ ∅) 1 .query PUnit.unit).trans
      ((ite_eq_right (Finset.notMem_empty 1)).trans (Machine.closeEval_pure _))
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind,
    ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

private theorem eval_exec_fcom_forgedProbeEnv
    (Sim : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) ROCommitRoutedQ ROCommitRoutedR)
    (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol Sim ∅ forgedProbeEnv κ z).eval = PMF.pure false := by
  rw [exec, Cslib.Crypto.Protocols.SSP.eval_run_eq_runWith]
  have hconst : ∀ st ∈ (execMachine fcom.toProtocol Sim κ ∅).init.eval.support,
      (ProbOracleComp.runWith
        (fun q s => Machine.closeEval (((execMachine fcom.toProtocol Sim κ ∅).handle q).run s))
        (forgedProbeEnv κ z) st).map Prod.fst = PMF.pure false := by
    intro st hst
    have hs2 : st.2 = .idle := by
      have hp := (mem_support_execMachine_init hst).2
      change st.2 ∈ (PMF.pure .idle : PMF CommitmentState).support at hp
      exact (PMF.mem_support_pure_iff _ _).mp hp
    rcases st with ⟨sA, sP⟩
    dsimp only at hs2
    subst hs2
    let s₀ : (execMachine fcom.toProtocol Sim κ ∅).State := (sA, ValComState.idle)
    have hstep : Machine.closeEval
        (((execMachine fcom.toProtocol Sim κ ∅).handle (.inl (1, .query))).run s₀) =
        PMF.pure (none, s₀) :=
      (closeEval_execMachine_ideal_inl_of_notMem fcom Sim κ (Finset.notMem_empty 1) .query
        (sA, .idle)).trans (PMF.pure_map _ (none, ValComState.idle))
    rw [forgedProbeEnv]
    change PMF.map Prod.fst (ProbOracleComp.runWith _ _ s₀) = PMF.pure false
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  exact (Cslib.Probability.PMF.bind_congr_on_support _ _ _ hconst).trans (PMF.bind_const _ _)

/-- Forged-protocol refutation (`#10521`): `forgedRoCommitProtocol` fails `Computational.EmulatesOn`
into both `roCommitExecCutTarget` (from `roCommitExecCutSource`) and uncapped `roCommitTarget`
(from `roCommitSource`). -/
theorem forgedRoCommitProtocol_refutes_emulatesOn :
    ¬ Computational.EmulatesOn fcomPartyPort roCommitRealNetPort
        (roCommitExecCutSource roCommitRealNetPort) (roCommitExecCutTarget roCommitRealNetPort)
        forgedRoCommitProtocol fcom.toProtocol ∧
    ¬ Computational.EmulatesOn fcomPartyPort roCommitRealNetPort
        (roCommitSource roCommitRealNetPort) (roCommitTarget ROCommitRoutedQ ROCommitRoutedR)
        forgedRoCommitProtocol fcom.toProtocol := by
  let D := dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR
  have hnot : ¬ Negligible (fun _ : ℕ => (1 : ℝ≥0)) := fun h => by
    obtain ⟨m, hm⟩ := (negligible_iff _).mp h 0 1 zero_lt_one
    have hm' := hm m le_rfl
    simp only [pow_zero, one_mul, lt_self_iff_false] at hm'
  have adv_one : ∀ (Sim : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) ROCommitRoutedQ ROCommitRoutedR),
      (fun κ => Game.advantage
        (Computational.sampled (exec forgedRoCommitProtocol D ∅ forgedProbeEnv) roExecCutDraw κ)
        (Computational.sampled (exec fcom.toProtocol Sim ∅ forgedProbeEnv) roExecCutDraw κ)) =
      fun _ => (1 : ℝ≥0) := fun Sim => funext fun κ => by
    have hreal : Computational.sampled (exec forgedRoCommitProtocol D ∅ forgedProbeEnv)
        roExecCutDraw κ = PMF.pure true := by
      simp only [Computational.sampled, roExecCutDraw, ProbComp.eval_pure, PMF.pure_bind]
      exact eval_exec_forgedRoCommitProtocol κ (encUnary κ)
    have hideal : Computational.sampled (exec fcom.toProtocol Sim ∅ forgedProbeEnv)
        roExecCutDraw κ = PMF.pure false := by
      simp only [Computational.sampled, roExecCutDraw, ProbComp.eval_pure, PMF.pure_bind]
      exact eval_exec_fcom_forgedProbeEnv Sim κ (encUnary κ)
    simp only [Game.advantage, Game.succProbability, hreal, hideal, PMF.pure_apply]
    norm_num
  have h1 : ¬ Computational.EmulatesOn fcomPartyPort roCommitRealNetPort
      (roCommitExecCutSource roCommitRealNetPort) (roCommitExecCutTarget roCommitRealNetPort)
      forgedRoCommitProtocol fcom.toProtocol := by
    intro hEm
    obtain ⟨Sim, w⟩ := hEm D roCommitExecCutSource_eligible_dummy
    have hneg := (w.close ∅ forgedProbeEnv
      ⟨forgedProbeEnv_isPPT roCommitRealNetPort, forgedProbeEnv_cost roCommitRealNetPort⟩)
      roExecCutDraw roExecCutDraw_isPPT
    exact hnot (adv_one Sim ▸ hneg)
  have h2 : ¬ Computational.EmulatesOn fcomPartyPort roCommitRealNetPort
      (roCommitSource roCommitRealNetPort) (roCommitTarget ROCommitRoutedQ ROCommitRoutedR)
      forgedRoCommitProtocol fcom.toProtocol := by
    intro hEm
    obtain ⟨Sim, w⟩ := hEm D roCommitSource_eligible_dummy
    have hneg := (w.close ∅ forgedProbeEnv (roCommitSource_tests_dummy ∅
      (forgedProbeEnv_isPPT roCommitRealNetPort))) roExecCutDraw roExecCutDraw_isPPT
    exact hnot (adv_one Sim ▸ hneg)
  exact ⟨h1, h2⟩

/-! ### Echo-doubling `feedbackEnv` separation (`#10521`) -/

/-- Stateless adversary issuing zero network queries and echoing every control word `w` as
`w ++ w`. -/
def roDoublingAdv :
    ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun w _ => pure (w ++ w, PUnit.unit) }

private def roDoublingAdv_cert :
    PPTCertificate roDoublingAdv (WordInterface.net roCommitRealNetPort)
      (WordInterface.net roBitsPort) where
  codec := fun _ _ => punitWordCodec
  init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  handle := by
    let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    have hdbl : ComputableInPolyTime
        (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
          let (_, (_, w), _) := x
          (w ++ w, ([] : List Bool)))
        EArg (encProd encBits encBits) := by
      realize_ppt [EArg, encHandlerCall]
    exact hdbl.isOraclePPTOn.congr
      fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
  normalize := ComputableInPolyTime.const []
  growth := fun _ _ => 0
  growth_poly := PolyBounded.const 0
  preserve := fun _ _ _ _ hx => by
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    exact le_rfl

private theorem roDoublingAdv_isPPT :
    roDoublingAdv.IsPPT roCommitRealNetPort roBitsPort := ⟨roDoublingAdv_cert⟩

private theorem roDoublingAdv_steady :
    SteadyAdversaryAdmissible roCommitRealNetPort roBitsPort roDoublingAdv where
  steady := ⟨roDoublingAdv_cert, fun _ _ _ => le_rfl⟩
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Feedback environment echoing each control reply as the next control query `κ + 1` times. -/
def roFeedbackEnv :
    Environment 2 CommitmentInput CommitmentOutput (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput (List Bool) (List Bool)) (.inr w))
    [true]
  pure true

private theorem roFeedbackEnv_isPPT : roFeedbackEnv.IsPPT fcomPartyPort roBitsPort := by
  let iE := WordInterface.exec fcomPartyPort roBitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (ComputableInPolyTime.const [true])
    hstep (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [roFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem ro_two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type}
    {iI : WordInterface I}
    {M : Machine I (execSpec 2 CommitmentInput CommitmentOutput (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp
      (execSpec 2 CommitmentInput CommitmentOutput (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec fcomPartyPort roBitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 CommitmentInput CommitmentOutput (List Bool) (List Bool)) (.inr u)) w
        >>= cont)
      s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 2 CommitmentInput CommitmentOutput
      (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem ro_not_adversaryCap_feedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap fcomPartyPort net roBitsPort S C roFeedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ C).init.eval.support_nonempty
  have h := ro_two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Negative `#10521` separation: `roDoublingAdv` is eligible for `roCommitExecCutSource` and
uncapped `roCommitTarget` accepts `roFeedbackEnv`, whereas `roCommitExecCutTarget` rejects
`compSim (roCommitSim id id) roDoublingAdv` on `roFeedbackEnv` (`¬ AdversaryCap`), so
`roCommitExecCutSource` rejects `roFeedbackEnv` too. Also confirms `roCommitSim` is not globally
`Machine.IsReplyBounded`. -/
theorem roExecCut_feedbackEnv_separation (C : Finset (Fin 2)) :
    let Sim := compSim (roCommitSim id id) roDoublingAdv
    (roCommitExecCutSource roBitsPort).Eligible roBitsPort roDoublingAdv ∧
    (roCommitTarget (List Bool) (List Bool)).Tests fcomPartyPort roBitsPort Sim C roFeedbackEnv ∧
    ¬ (roCommitExecCutTarget roBitsPort).Tests fcomPartyPort roBitsPort Sim C roFeedbackEnv ∧
    ¬ (roCommitExecCutSource roBitsPort).Tests fcomPartyPort roBitsPort roDoublingAdv C
        roFeedbackEnv ∧
    ¬ Machine.IsReplyBounded (roCommitSim id id)
        (WordInterface.net fcomIdealNetPort) (WordInterface.net roCommitRealNetPort) := by
  intro Sim
  have hp : ROCommitParamsEfficient id id := ⟨.id', .id'⟩
  have hSalt : ∀ᶠ κ : ℕ in Filter.atTop, κ ≤ id κ := Filter.Eventually.of_forall fun _ => le_rfl
  have hA : (roCommitExecCutSource roBitsPort).Eligible roBitsPort roDoublingAdv :=
    ⟨roDoublingAdv_isPPT, roDoublingAdv_steady⟩
  have hrej : ¬ (roCommitExecCutTarget roBitsPort).Tests fcomPartyPort roBitsPort Sim C
      roFeedbackEnv := fun h =>
    ro_not_adversaryCap_feedbackEnv C (fun κ w s => ⟨s, by
      simp only [Sim, compSim, Machine.comp, roDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩)
      ((tests_roCommitExecCutTarget_iff roBitsPort Sim C roFeedbackEnv).mp h).2
  have hnoRB : ¬ Machine.IsReplyBounded (roCommitSim id id)
      (WordInterface.net fcomIdealNetPort) (WordInterface.net roCommitRealNetPort) := by
    rintro ⟨bound, -, hbound⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let s : ROCommitSimState := { simCommit := some (2 ^ bound p) }
    have hle := hbound p (.inr (.inl .readCommit)) s
      ((.inr (.inl (.commitMsg (some (2 ^ bound p)))) : ROCommitRoutedR), s) (by
        simp only [p, s, roCommitSim, StateT.run, Finset.notMem_empty, ↓reduceIte,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
        exact Set.mem_singleton _)
    have hlen := length_encNat_two_pow (bound p)
    change (true :: false :: true :: false :: true :: encNat (2 ^ bound p)).length ≤ bound p
      at hle
    simp only [List.length_cons] at hle
    omega
  exact ⟨hA, ⟨roFeedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej ((roCommit_execCut_admissible_witness hp hSalt hSalt roBitsPort hA).carry
      C roFeedbackEnv h), hnoRB⟩

end ExecCutTests

end CslibFrontierTests.Crypto.UCROCommitment
