/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability.Protocol
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Adaptive malicious-issuer unlinkability experiment

This module defines the adaptive malicious-issuer unlinkability adversary interface, the oracle
programs driving issuance, pre-challenge spends, and challenge spends, the guarded and unguarded
unlinkability experiments, and the exact query bound (`2 + preRounds + challengeSpends`) for
`unlinkOracleProgram`.

## Main definitions

* `ClientNote`, `InitOutput`, `IssueResp`, `PreSpendChoice`, `SpendResp`, `ChallengeChoice`,
  `UnlinkAdversary`: client note state and adversary interaction records.
* `spendAdmissible`: range-admissibility guard for a single spend step.
* `SimNote`, `SimContinuation`, `PauseResult`: simulator-side note state and pause/resume
  continuation structures shared with the hiding reduction.
* `challengeLoopOracle`, `preLoopOracle`, `unlinkOracleProgram`: oracle-based adaptive
  unlinkability programs.
* `unlinkabilityExperiment`, `unguardedUnlinkabilityExperiment`: guarded (`guardBoth = true`) and
  unguarded (`guardBoth = false`) adaptive malicious-issuer unlinkability games.

## Main results

* `unlinkOracleProgram_isQueryBounded`: `unlinkOracleProgram` makes at most
  `2 + preRounds + challengeSpends` queries to `ProofSpec`.

## Implementation notes

`challengeLoopOracle`, `preLoopOracle`, `unlinkOracleProgram`, `unlinkabilityExperiment`, and
`unguardedUnlinkabilityExperiment` are marked `@[expose]` so sibling submodules and downstream
word-level equivalence proofs in `UnlinkabilityPolyTime` can unfold them directly. Loop indices
count down via `rem ≤ total` so structural induction on `rem` drives both query-count proofs here
and hybrid equivalences in `Unlinkability`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Initial Issuance (`#issuance`) and Spending
  (`#spending`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

section AdversaryAndState

/-- Client note state maintained across issuance and spends. -/
structure ClientNote (Nullifier C O Sig : Type) where
  /-- Current note nullifier. -/
  nf : Nullifier
  /-- Current note balance `t`. -/
  bal : ℕ
  /-- Current opening randomness `r`. -/
  r : O
  /-- Current commitment `c`. -/
  com : C
  /-- Prior issuer refund `x` (`0` immediately after issuance). -/
  ref : ℕ
  /-- Issuer signature `s` on `Tag(c, ref)`. -/
  sig : Sig

/-- Adversary response to the initial setup query `init ck`. -/
structure InitOutput (PK Context State : Type) where
  /-- Maliciously chosen issuer public key `pk`. -/
  pk : PK
  /-- Chosen issuance context `ctx`. -/
  ctx : Context
  /-- Initial balance `T₀` agreed for client `0`. -/
  t0 : ℕ
  /-- Initial balance `T₁` agreed for client `1`. -/
  t1 : ℕ
  /-- Adversary state carried into issuance. -/
  st : State

/-- Adversary response finalizing both client issuances with `(s₀, s₁)`. -/
structure IssueResp (Sig State : Type) where
  /-- Signature on client `0`'s initial token commitment. -/
  s0 : Sig
  /-- Signature on client `1`'s initial token commitment. -/
  s1 : Sig
  /-- Updated adversary state. -/
  st : State

/-- Adversary pre-challenge spend command selecting client `0` or `1` and debit `d`. -/
structure PreSpendChoice (State : Type) where
  /-- Target client (`false` for `0`, `true` for `1`). -/
  client : Bool
  /-- Requested debit amount `d`. -/
  debit : ℕ
  /-- Updated adversary state. -/
  st : State

/-- Adversary response finalizing a spend with refund `x'` and signature `s'`. -/
structure SpendResp (Sig State : Type) where
  /-- Refund amount `x'` chosen by the issuer. -/
  refund : ℕ
  /-- Signature `s'` on `Tag(c', x')`. -/
  sig : Sig
  /-- Updated adversary state. -/
  st : State

/-- Adversary challenge-phase spend command choosing debit `d`. -/
structure ChallengeChoice (State : Type) where
  /-- Requested debit amount `d`. -/
  debit : ℕ
  /-- Updated adversary state. -/
  st : State

/-- Adaptive malicious-issuer unlinkability adversary choosing `(pk, ctx, T₀, T₁)`, signing
both client issuances, issuing `preRounds` adaptive pre-challenge spends on chosen clients,
executing `challengeSpends` adaptive challenge-thread spends, and guessing the challenge bit. -/
structure UnlinkAdversary
    (CommitKey PK Context C Nullifier Proof Sig State : Type)
    (preRounds challengeSpends : ℕ) where
  /-- Setup choice `(pk, ctx, T₀, T₁)` given commitment key `ck`. -/
  init : CommitKey → ProbComp (InitOutput PK Context State)
  /-- FinalizeIssue response given `(c₀, π₀)` and `(c₁, π₁)`. -/
  issue : State → C → Proof → C → Proof → ProbComp (IssueResp Sig State)
  /-- Select client (`false` = `0`, `true` = `1`) and debit for pre-challenge round `i`. -/
  choosePre : Fin preRounds → State → ProbComp (PreSpendChoice State)
  /-- FinalizeSpend response in pre-challenge round `i` on `(nf, d, c', π')`. -/
  finalizePre : Fin preRounds → State → Nullifier → ℕ → C → Proof →
    ProbComp (SpendResp Sig State)
  /-- Choose debit for challenge spend round `j`. -/
  chooseChallenge : Fin challengeSpends → State → ProbComp (ChallengeChoice State)
  /-- FinalizeSpend response in challenge spend round `j` on `(nf, d, c', π')`. -/
  finalizeChallenge : Fin challengeSpends → State → Nullifier → ℕ → C → Proof →
    ProbComp (SpendResp Sig State)
  /-- Final challenge-bit guess `b' : Bool`. -/
  guess : State → ProbComp Bool

/-- Non-abort range admissibility test for spending a note with balance/refund `(bal, ref)`
on debit `d`: requires `d ≤ bal + ref`, `d < bound`, and `bal + ref - d < bound`. -/
@[expose] def spendAdmissible (bound bal ref d : ℕ) : Bool :=
  decide (d < bound ∧ d ≤ bal + ref ∧ bal + ref - d < bound)

/-- Minimal simulator note state tracking only `(nf, bal, ref)`, without commitment openings or
signatures (used by simulator hybrids and `TwoStage` hiding reductions). -/
structure SimNote (Nullifier : Type) where
  /-- Current note nullifier. -/
  nf : Nullifier
  /-- Current note credit balance. -/
  bal : ℕ
  /-- Current note refund value. -/
  ref : ℕ

/-- Resumable continuation point right before commitment slot `idx` is evaluated into `cStar`. -/
inductive SimContinuation
    (PK Context C Nullifier Proof State : Type) (preRounds challengeSpends : ℕ) where
  /-- Paused immediately before client `0` initial issuance commitment. -/
  | issue0 (b : Bool) (pk : PK) (ctx : Context) (t0 t1 : ℕ) (st : State) (nf0 : Nullifier)
  /-- Paused immediately before client `1` initial issuance commitment. -/
  | issue1 (b : Bool) (pk : PK) (ctx : Context) (t0 t1 : ℕ) (st : State)
      (nf0 : Nullifier) (c0 : C) (pi0 : Proof) (nf1 : Nullifier)
  /-- Paused immediately before pre-challenge spend `i` commitment. -/
  | pre (b : Bool) (pk : PK) (ctx : Context) (note0 note1 : SimNote Nullifier)
      (cClient : Bool) (d : ℕ) (st : State) (nfPrime : Nullifier) (tPrime : ℕ)
      (i : ℕ) (hi : i < preRounds)
  /-- Paused immediately before challenge-phase spend `j` commitment. -/
  | chal (pk : PK) (ctx : Context) (noteAct : SimNote Nullifier)
      (balOther refOther : ℕ) (st : State) (d : ℕ) (nfPrime : Nullifier) (tPrime : ℕ)
      (j : ℕ) (hj : j < challengeSpends)
  /-- Execution already terminated with final output `res`. -/
  | done (res : Bool)

/-- Output of running the simulator hybrid until pause slot `pauseSlot`. -/
structure PauseResult
    (PK Context C Nullifier Proof State : Type) (preRounds challengeSpends : ℕ) where
  /-- Real note message submitted as left hiding challenge. -/
  msgReal : CommitMsg Nullifier Context
  /-- Dummy note message submitted as right hiding challenge. -/
  msgDummy : CommitMsg Nullifier Context
  /-- Continuation resuming execution after receiving challenge commitment `cStar`. -/
  cont : SimContinuation PK Context C Nullifier Proof State preRounds challengeSpends

end AdversaryAndState

section UnlinkPrograms

variable {CommitKey PK C Context Nullifier O Sig Target SK Proof State : Type}
variable [DecidableEq C]
variable (Com : OpeningCommitment CommitKey (CommitMsg Nullifier Context) C O)
variable (nfGen : ProbComp Nullifier) (tag : C → ℕ → Target)
variable (S : Signature.Scheme PK SK Target Sig) (bound : ℕ)

/-- Challenge-spend loop inside `ProbOracleComp (ProofSpec ...) Bool`. An invalid refund or
invalid issuer signature in `finalizeChallenge` terminates the loop by sampling `adv.guess resp.st`
so the adversary's guess is not suppressed after observing the challenge spend. -/
@[expose] def challengeLoopOracle {preRounds challengeSpends : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends)
    (ck : CommitKey) (pk : PK) (ctx : Context) (guardBoth : Bool)
    (rem : ℕ) (hrem : rem ≤ challengeSpends)
    (noteAct : ClientNote Nullifier C O Sig) (balOther refOther : ℕ) (st : State) :
    ProbOracleComp (ProofSpec PK C Context Nullifier O Sig Proof) Bool :=
  match rem with
  | 0 => ProbOracleComp.sample (adv.guess st)
  | rem' + 1 =>
    let j : Fin challengeSpends := ⟨challengeSpends - (rem' + 1), by omega⟩
    do
      let choice ← ProbOracleComp.sample (adv.chooseChallenge j st)
      let okAct := spendAdmissible bound noteAct.bal noteAct.ref choice.debit
      let okOther := spendAdmissible bound balOther refOther choice.debit
      if !(okAct && (!guardBoth || okOther)) then
        return false
      else
        let nfPrime ← ProbOracleComp.sample nfGen
        let rPrime ← ProbOracleComp.sample Com.openSample
        let tPrime := noteAct.bal + noteAct.ref - choice.debit
        let cPrime := Com.eval ck ⟨nfPrime, ctx, tPrime⟩ rPrime
        let stmt : ProofStatement PK C Context Nullifier :=
          .spend ⟨pk, ctx, noteAct.nf, choice.debit, cPrime⟩
        let wit : ProofWitness O Sig Nullifier :=
          .spend ⟨noteAct.bal, noteAct.r, noteAct.ref, noteAct.sig, nfPrime, tPrime, rPrime⟩
        let pi? ← ProbOracleComp.query ⟨stmt, wit⟩
        match pi? with
        | none => return false
        | some pi =>
          let resp ← ProbOracleComp.sample
            (adv.finalizeChallenge j choice.st noteAct.nf choice.debit cPrime pi)
          if !(resp.refund < bound && S.verify pk (tag cPrime resp.refund) resp.sig) then
            ProbOracleComp.sample (adv.guess resp.st)
          else
            let noteNext : ClientNote Nullifier C O Sig :=
              ⟨nfPrime, tPrime, rPrime, cPrime, resp.refund, resp.sig⟩
            let balOtherNext := balOther + refOther - choice.debit
            challengeLoopOracle adv ck pk ctx guardBoth rem' (by omega)
              noteNext balOtherNext resp.refund resp.st

/-- Adaptive pre-challenge spend loop inside `ProbOracleComp (ProofSpec ...) Bool`, transitioning
into `challengeLoopOracle` once all `preRounds` complete. -/
@[expose] def preLoopOracle {preRounds challengeSpends : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends)
    (ck : CommitKey) (pk : PK) (ctx : Context) (guardBoth b : Bool)
    (rem : ℕ) (hrem : rem ≤ preRounds)
    (note0 note1 : ClientNote Nullifier C O Sig) (st : State) :
    ProbOracleComp (ProofSpec PK C Context Nullifier O Sig Proof) Bool :=
  match rem with
  | 0 =>
    if b then
      challengeLoopOracle Com nfGen tag S bound adv ck pk ctx guardBoth
        challengeSpends (le_refl _) note1 note0.bal note0.ref st
    else
      challengeLoopOracle Com nfGen tag S bound adv ck pk ctx guardBoth
        challengeSpends (le_refl _) note0 note1.bal note1.ref st
  | rem' + 1 =>
    let i : Fin preRounds := ⟨preRounds - (rem' + 1), by omega⟩
    do
      let choice ← ProbOracleComp.sample (adv.choosePre i st)
      let noteSel := if choice.client then note1 else note0
      if !spendAdmissible bound noteSel.bal noteSel.ref choice.debit then
        return false
      else
        let nfPrime ← ProbOracleComp.sample nfGen
        let rPrime ← ProbOracleComp.sample Com.openSample
        let tPrime := noteSel.bal + noteSel.ref - choice.debit
        let cPrime := Com.eval ck ⟨nfPrime, ctx, tPrime⟩ rPrime
        let stmt : ProofStatement PK C Context Nullifier :=
          .spend ⟨pk, ctx, noteSel.nf, choice.debit, cPrime⟩
        let wit : ProofWitness O Sig Nullifier :=
          .spend ⟨noteSel.bal, noteSel.r, noteSel.ref, noteSel.sig, nfPrime, tPrime, rPrime⟩
        let pi? ← ProbOracleComp.query ⟨stmt, wit⟩
        match pi? with
        | none => return false
        | some pi =>
          let resp ← ProbOracleComp.sample
            (adv.finalizePre i choice.st noteSel.nf choice.debit cPrime pi)
          if !(resp.refund < bound && S.verify pk (tag cPrime resp.refund) resp.sig) then
            return false
          else
            let noteUpdated : ClientNote Nullifier C O Sig :=
              ⟨nfPrime, tPrime, rPrime, cPrime, resp.refund, resp.sig⟩
            let note0' := if choice.client then note0 else noteUpdated
            let note1' := if choice.client then noteUpdated else note1
            preLoopOracle adv ck pk ctx guardBoth b rem' (by omega)
              note0' note1' resp.st

/-- Oracle-based adaptive unlinkability program queried against `ProofOracle`. -/
@[expose] def unlinkOracleProgram {preRounds challengeSpends : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends)
    (guardBoth b : Bool) (ck : CommitKey) :
    ProbOracleComp (ProofSpec PK C Context Nullifier O Sig Proof) Bool := do
  let initOut ← ProbOracleComp.sample (adv.init ck)
  if !(0 < initOut.t0 && initOut.t0 < bound && 0 < initOut.t1 && initOut.t1 < bound) then
    return false
  else
    let nf0 ← ProbOracleComp.sample nfGen
    let r0 ← ProbOracleComp.sample Com.openSample
    let c0 := Com.eval ck ⟨nf0, initOut.ctx, initOut.t0⟩ r0
    let pi0? ← ProbOracleComp.query ⟨.issue ⟨initOut.ctx, c0, initOut.t0⟩, .issue ⟨nf0, r0⟩⟩
    match pi0? with
    | none => return false
    | some pi0 =>
      let nf1 ← ProbOracleComp.sample nfGen
      let r1 ← ProbOracleComp.sample Com.openSample
      let c1 := Com.eval ck ⟨nf1, initOut.ctx, initOut.t1⟩ r1
      let pi1? ← ProbOracleComp.query ⟨.issue ⟨initOut.ctx, c1, initOut.t1⟩, .issue ⟨nf1, r1⟩⟩
      match pi1? with
      | none => return false
      | some pi1 =>
        let issResp ← ProbOracleComp.sample (adv.issue initOut.st c0 pi0 c1 pi1)
        if !(S.verify initOut.pk (tag c0 0) issResp.s0 &&
            S.verify initOut.pk (tag c1 0) issResp.s1) then
          return false
        else
          let note0 : ClientNote Nullifier C O Sig :=
            ⟨nf0, initOut.t0, r0, c0, 0, issResp.s0⟩
          let note1 : ClientNote Nullifier C O Sig :=
            ⟨nf1, initOut.t1, r1, c1, 0, issResp.s1⟩
          preLoopOracle Com nfGen tag S bound adv ck initOut.pk initOut.ctx guardBoth b
            preRounds (le_refl _) note0 note1 issResp.st

/-- Guarded adaptive malicious-issuer unlinkability experiment (`guardBoth = true`, cross-branch
non-abort check enforced). -/
@[expose] noncomputable def unlinkabilityExperiment
    (sys : ProverSystem CommitKey PK C Context Nullifier O Sig Proof)
    {preRounds challengeSpends : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends)
    (b : Bool) : Game :=
  ProbComp.eval do
    let ck ← Com.keyGen
    (unlinkOracleProgram Com nfGen tag S bound adv true b ck).run
      (realProofOracle Com tag S bound sys ck)

/-- Unguarded adaptive malicious-issuer unlinkability experiment (`guardBoth = false`, active-branch
abort check only, exposing balance-partitioning attacks). -/
@[expose] noncomputable def unguardedUnlinkabilityExperiment
    (sys : ProverSystem CommitKey PK C Context Nullifier O Sig Proof)
    {preRounds challengeSpends : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends)
    (b : Bool) : Game :=
  ProbComp.eval do
    let ck ← Com.keyGen
    (unlinkOracleProgram Com nfGen tag S bound adv false b ck).run
      (realProofOracle Com tag S bound sys ck)

end UnlinkPrograms

section QueryBounds

variable {CommitKey PK C Context Nullifier O Sig Target SK Proof State : Type}
variable (Com : OpeningCommitment CommitKey (CommitMsg Nullifier Context) C O)
variable (nfGen : ProbComp Nullifier) (tag : C → ℕ → Target)
variable (S : Signature.Scheme PK SK Target Sig) (bound : ℕ)

/-- Query bound for `challengeLoopOracle`: at most `rem` queries. -/
private lemma challengeLoopOracle_isQueryBounded {preRounds challengeSpends : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends)
    (ck : CommitKey) (pk : PK) (ctx : Context) (guardBoth : Bool)
    (rem : ℕ) (hrem : rem ≤ challengeSpends)
    (noteAct : ClientNote Nullifier C O Sig) (balOther refOther : ℕ) (st : State) :
    ProbOracleComp.IsQueryBounded
      (challengeLoopOracle Com nfGen tag S bound adv ck pk ctx guardBoth rem hrem
        noteAct balOther refOther st)
      rem := by
  induction rem generalizing noteAct balOther refOther st with
  | zero =>
    simp only [challengeLoopOracle]
    exact ProbOracleComp.IsQueryBounded.sample _
  | succ rem' ih =>
    simp only [challengeLoopOracle]
    refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    split_ifs
    · exact .pure _ _
    · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind fun pi? => ?_
      cases pi? with
      | none => exact .pure _ _
      | some pi =>
        refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
        split_ifs
        · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le _)
        · exact ih (by omega) _ _ _ _

/-- Query bound for `preLoopOracle`: at most `rem + challengeSpends` queries. -/
private lemma preLoopOracle_isQueryBounded {preRounds challengeSpends : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends)
    (ck : CommitKey) (pk : PK) (ctx : Context) (guardBoth b : Bool)
    (rem : ℕ) (hrem : rem ≤ preRounds)
    (note0 note1 : ClientNote Nullifier C O Sig) (st : State) :
    ProbOracleComp.IsQueryBounded
      (preLoopOracle Com nfGen tag S bound adv ck pk ctx guardBoth b rem hrem note0 note1 st)
      (rem + challengeSpends) := by
  induction rem generalizing note0 note1 st with
  | zero =>
    simp only [preLoopOracle, Nat.zero_add]
    split_ifs <;>
      exact challengeLoopOracle_isQueryBounded Com nfGen tag S bound adv ck pk ctx guardBoth
        challengeSpends (le_refl _) _ _ _ _
  | succ rem' ih =>
    simp only [preLoopOracle, Nat.succ_add]
    refine ProbOracleComp.isCostBounded_sample_bind fun choice => ?_
    set noteSel := if choice.client then note1 else note0
    cases spendAdmissible bound noteSel.bal noteSel.ref choice.debit
    · exact .pure _ _
    · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind fun pi? => ?_
      cases pi? with
      | none => exact .pure _ _
      | some pi =>
        refine ProbOracleComp.isCostBounded_sample_bind fun resp => ?_
        cases decide (resp.refund < bound) && S.verify pk _ resp.sig
        · exact .pure _ _
        · exact ih (by omega) _ _ _

private lemma issueStep_isQueryBounded (sampleOpen : ProbComp O)
    (q : Nullifier → O → ProofQuery PK C Context Nullifier O Sig) {n : ℕ}
    (k : Nullifier → O → Option Proof →
      ProbOracleComp (ProofSpec PK C Context Nullifier O Sig Proof) Bool)
    (hkNone : ∀ nf r, (k nf r none).IsQueryBounded n)
    (hkSome : ∀ nf r pi, (k nf r (some pi)).IsQueryBounded n) :
    ((do
      let nf ← ProbOracleComp.sample nfGen
      let r ← ProbOracleComp.sample sampleOpen
      let pi? ← ProbOracleComp.query (q nf r)
      k nf r pi? :
        ProbOracleComp (ProofSpec PK C Context Nullifier O Sig Proof) Bool)).IsQueryBounded
      (1 + n) := by
  rw [Nat.add_comm]
  exact ProbOracleComp.isCostBounded_sample_bind fun nf =>
    ProbOracleComp.isCostBounded_sample_bind fun r =>
      ProbOracleComp.isCostBounded_query_bind fun
        | none => hkNone nf r
        | some pi => hkSome nf r pi

/-- `unlinkOracleProgram` makes at most `2 + preRounds + challengeSpends` calls to `ProofOracle`. -/
theorem unlinkOracleProgram_isQueryBounded {preRounds challengeSpends : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends) (guardBoth b : Bool) (ck : CommitKey) :
    ProbOracleComp.IsQueryBounded (unlinkOracleProgram Com nfGen tag S bound adv guardBoth b ck)
      (2 + preRounds + challengeSpends) := by
  simp only [unlinkOracleProgram]
  have hq : 2 + preRounds + challengeSpends = 1 + (1 + (preRounds + challengeSpends)) := by omega
  rw [hq]
  refine ProbOracleComp.isCostBounded_sample_bind fun initOut => ?_
  split_ifs
  · exact .pure _ _
  · refine issueStep_isQueryBounded nfGen Com.openSample _ _
      (fun _ _ => .pure _ _) fun _ _ _ =>
      issueStep_isQueryBounded nfGen Com.openSample _ _
        (fun _ _ => .pure _ _) fun _ _ _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    split_ifs
    · exact .pure _ _
    · exact preLoopOracle_isQueryBounded Com nfGen tag S bound adv ck _ _ guardBoth b
        _ (le_refl _) _ _ _

end QueryBounds

end Cslib.Crypto.AnonymousToken.Unlinkability
