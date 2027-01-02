/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability.Experiment
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop

/-!
# Balance-partitioning attacks on unguarded VOLE-ACT unlinkability

This module exhibits two concrete malicious-issuer adversaries demonstrating why the cross-branch
non-abort guard (`guardBoth = true`) in `unlinkabilityExperiment` is essential:

1. **`balancePartitionInitAdversary`**: issues unequal initial balances `T₀ = 2`, `T₁ = 1` with
   `preRounds = 0` and requests challenge debit `d = 2`, breaking `unguardedUnlinkabilityExperiment`
   with `Game.advantage = 1` while collapsing to `Game.advantage = 0` under
   `unlinkabilityExperiment`.
2. **`balancePartitionRefundAdversary`**: issues equal initial balances `T₀ = T₁ = 2`, uses two
   pre-challenge spends to assign unequal refunds `x'₀ = 2` vs `x'₁ = 0` (leaving `bal + ref = 3`
   vs `1`), and requests challenge debit `d = 2`, again achieving `Game.advantage = 1` unguarded and
   `Game.advantage = 0` guarded.

## Main definitions

* `balancePartitionInitAdversary`: initial-balance partitioning adversary (`T₀ = 2`, `T₁ = 1`).
* `balancePartitionRefundAdversary`: equal-initial-balance refund-partitioning adversary
  (`T₀ = T₁ = 2`, `preRounds = 2`).

## Main results

* `balancePartitionInit_unguarded_advantage_eq_one`,
  `balancePartitionInit_guarded_advantage_eq_zero`: unguarded attack and guarded neutralization for
  `balancePartitionInitAdversary` (`3 ≤ bound`).
* `balancePartitionRefund_unguarded_advantage_eq_one`,
  `balancePartitionRefund_guarded_advantage_eq_zero`: unguarded attack and guarded neutralization
  for `balancePartitionRefundAdversary` (`5 ≤ bound`).

## Implementation notes

Oracle evaluation proofs normalize `ProbComp.eval (prog.run oracle)` via `runWith_norm` and
`pmf_norm`, peeling shared leading draws with `peel_binds` and collapsing valid oracle queries into
`sys.prove` via `bind_realProofOracle_valid`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Initial Issuance (`#issuance`) and Spending
  (`#spending`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability

section Adversaries

variable {CommitKey PK C Context Nullifier Proof Sig Target : Type}

/-- Negative balance-partitioning adversary with distinct initial balances `T₀ = 2`, `T₁ = 1`
and `preRounds = 0`: requests challenge debit `d = 2`, succeeding only when `b = false`. -/
def balancePartitionInitAdversary (tag : C → ℕ → Target) (pk : PK) (ctx : Context)
    (mkSig : Target → Sig) :
    UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig Unit 0 1 where
  init _ := pure ⟨pk, ctx, 2, 1, ()⟩
  issue _ c0 _ c1 _ := pure ⟨mkSig (tag c0 0), mkSig (tag c1 0), ()⟩
  choosePre i _ := Fin.elim0 i
  finalizePre i _ _ _ _ _ := Fin.elim0 i
  chooseChallenge _ _ := pure ⟨2, ()⟩
  finalizeChallenge _ _ _ _ cPrime _ := pure ⟨0, mkSig (tag cPrime 0), ()⟩
  guess _ := pure true

/-- Negative balance-partitioning adversary with equal initial balances `T₀ = T₁ = 2` and
`preRounds = 2`: pre-spend `0` gives client `0` refund `2` (`bal + ref = 3`), pre-spend `1` gives
client `1` refund `0` (`bal + ref = 1`), and challenge spend requests debit `2`. -/
def balancePartitionRefundAdversary (tag : C → ℕ → Target) (pk : PK) (ctx : Context)
    (mkSig : Target → Sig) :
    UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig Unit 2 1 where
  init _ := pure ⟨pk, ctx, 2, 2, ()⟩
  issue _ c0 _ c1 _ := pure ⟨mkSig (tag c0 0), mkSig (tag c1 0), ()⟩
  choosePre i _ := if i.val = 0 then pure ⟨false, 1, ()⟩ else pure ⟨true, 1, ()⟩
  finalizePre i _ _ _ cPrime _ :=
    if i.val = 0 then pure ⟨2, mkSig (tag cPrime 2), ()⟩
    else pure ⟨0, mkSig (tag cPrime 0), ()⟩
  chooseChallenge _ _ := pure ⟨2, ()⟩
  finalizeChallenge _ _ _ _ cPrime _ := pure ⟨0, mkSig (tag cPrime 0), ()⟩
  guess _ := pure true

end Adversaries

section EvaluationHelpers

variable {CommitKey PK C Context Nullifier O Sig Target SK Proof : Type}
variable [DecidableEq C]
variable (Com : OpeningCommitment CommitKey (CommitMsg Nullifier Context) C O)
variable (nfGen : ProbComp Nullifier) (tag : C → ℕ → Target)
variable (S : Signature.Scheme PK SK Target Sig) (bound : ℕ)
variable (sys : ProverSystem CommitKey PK C Context Nullifier O Sig Proof)

/-- Shared helper collapsing a valid `realProofOracle` query bind into `sys.prove` at `PMF`
level. -/
private lemma bind_realProofOracle_valid
    {stmt : ProofStatement PK C Context Nullifier} {wit : ProofWitness O Sig Nullifier}
    (ck : CommitKey)
    (hval : validStatement Com tag S bound ck stmt wit = true)
    (k : Option Proof → PMF Bool) :
    (ProbComp.eval (realProofOracle Com tag S bound sys ck ⟨stmt, wit⟩)).bind k =
    (ProbComp.eval (sys.prove ck stmt wit)).bind fun pi => k (some pi) := by
  simp only [realProofOracle, hval, ↓reduceIte, pmf_norm]

/-- Shared issuance-phase reduction for any deterministic `mkSig` balance-partitioning adversary
issuing initial balances `(t0, t1)` (`0 < t0 < bound`, `0 < t1 < bound`). -/
private lemma eval_unlinkOracleProgram_mkSig_issue
    {preRounds challengeSpends : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig Unit
      preRounds challengeSpends)
    (pk : PK) (ctx : Context) (t0 t1 : ℕ) (mkSig : Target → Sig)
    (ht0_pos : 0 < t0) (ht0_lt : t0 < bound) (ht1_pos : 0 < t1) (ht1_lt : t1 < bound)
    (hmksig : ∀ t, S.verify pk t (mkSig t) = true)
    (hinit : ∀ ck, adv.init ck = pure ⟨pk, ctx, t0, t1, ()⟩)
    (hissue : ∀ st c0 pi0 c1 pi1,
      adv.issue st c0 pi0 c1 pi1 = pure ⟨mkSig (tag c0 0), mkSig (tag c1 0), ()⟩)
    (guardBoth b : Bool) (ck : CommitKey) :
    ProbComp.eval ((unlinkOracleProgram Com nfGen tag S bound adv guardBoth b ck).run
        (realProofOracle Com tag S bound sys ck)) =
      (ProbComp.eval nfGen).bind fun nf0 =>
      (ProbComp.eval Com.openSample).bind fun r0 =>
      (ProbComp.eval (sys.prove ck
        (.issue ⟨ctx, Com.eval ck ⟨nf0, ctx, t0⟩ r0, t0⟩) (.issue ⟨nf0, r0⟩))).bind fun _ =>
      (ProbComp.eval nfGen).bind fun nf1 =>
      (ProbComp.eval Com.openSample).bind fun r1 =>
      (ProbComp.eval (sys.prove ck
        (.issue ⟨ctx, Com.eval ck ⟨nf1, ctx, t1⟩ r1, t1⟩) (.issue ⟨nf1, r1⟩))).bind fun _ =>
      ProbComp.eval ((preLoopOracle Com nfGen tag S bound adv ck pk ctx guardBoth b preRounds
        (le_refl _)
        ⟨nf0, t0, r0, Com.eval ck ⟨nf0, ctx, t0⟩ r0, 0,
          mkSig (tag (Com.eval ck ⟨nf0, ctx, t0⟩ r0) 0)⟩
        ⟨nf1, t1, r1, Com.eval ck ⟨nf1, ctx, t1⟩ r1, 0,
          mkSig (tag (Com.eval ck ⟨nf1, ctx, t1⟩ r1) 0)⟩
        ()).run (realProofOracle Com tag S bound sys ck)) := by
  -- Evaluate setup and clear the initial balance range guard.
  have hbounds : (decide (0 < t0) && decide (t0 < bound) &&
      decide (0 < t1) && decide (t1 < bound)) = true := by
    simp [ht0_pos, ht0_lt, ht1_pos, ht1_lt]
  simp only [unlinkOracleProgram, hinit, runWith_norm, pmf_norm]
  rw [hbounds]
  -- Step through client 0 and client 1 issuance proof queries.
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
  peel_binds nf0 r0
  rw [bind_realProofOracle_valid Com tag S bound sys ck (by
    dsimp only [validStatement]
    simp [ht0_pos, ht0_lt])]
  peel_binds pi0
  simp only [runWith_norm, pmf_norm]
  peel_binds nf1 r1
  rw [bind_realProofOracle_valid Com tag S bound sys ck (by
    dsimp only [validStatement]
    simp [ht1_pos, ht1_lt])]
  peel_binds pi1
  -- Finalize issuance signatures and fold back into `preLoopOracle.run`.
  simp [hissue, hmksig, runWith_norm, pmf_norm]

/-- Helper evaluating a single-round `challengeLoopOracle` when `chooseChallenge 0` requests
debit `2`, `finalizeChallenge 0` grants refund `0`, `guess` returns `true`, and `balAct + refAct`
admits debit `2` (respecting the cross-branch guard when enabled). -/
private lemma eval_challengeLoop_debit2_true {preRounds : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig Unit preRounds 1)
    (hbound : 3 ≤ bound) (pk : PK) (ctx : Context) (mkSig : Target → Sig)
    (hchoose : ∀ st, adv.chooseChallenge 0 st = pure ⟨2, ()⟩)
    (hfin : ∀ st nf d cPrime pi,
      adv.finalizeChallenge 0 st nf d cPrime pi = pure ⟨0, mkSig (tag cPrime 0), ()⟩)
    (hguess : ∀ st, adv.guess st = pure true)
    (ck : CommitKey) (guardBoth : Bool)
    (noteAct : ClientNote Nullifier C O Sig) (balOther refOther : ℕ)
    (hsum_ge : 2 ≤ noteAct.bal + noteAct.ref)
    (hsum_lt : noteAct.bal + noteAct.ref - 2 < bound)
    (hoth_ge : guardBoth = true → 2 ≤ balOther + refOther)
    (hoth_lt : guardBoth = true → balOther + refOther - 2 < bound)
    (hnote_com : noteAct.com = Com.eval ck ⟨noteAct.nf, ctx, noteAct.bal⟩ noteAct.r)
    (hnote_bal : noteAct.bal < bound) (hnote_ref : noteAct.ref < bound)
    (hnote_sig : S.verify pk (tag noteAct.com noteAct.ref) noteAct.sig = true) :
    ProbComp.eval ((challengeLoopOracle Com nfGen tag S bound adv ck pk ctx guardBoth 1
        (le_refl _) noteAct balOther refOther ()).run (realProofOracle Com tag S bound sys ck)) =
      (ProbComp.eval nfGen).bind fun nfC =>
      (ProbComp.eval Com.openSample).bind fun rC =>
      (ProbComp.eval (sys.prove ck
        (.spend ⟨pk, ctx, noteAct.nf, 2, Com.eval ck ⟨nfC, ctx, noteAct.bal + noteAct.ref - 2⟩
          rC⟩)
        (.spend ⟨noteAct.bal, noteAct.r, noteAct.ref, noteAct.sig, nfC,
          noteAct.bal + noteAct.ref - 2, rC⟩))).bind fun _ =>
        PMF.pure true := by
  have hj0 : (⟨1 - (0 + 1), by omega⟩ : Fin 1) = 0 := rfl
  have h2 : 2 < bound := by omega
  have hguard : (spendAdmissible bound noteAct.bal noteAct.ref 2 &&
      (!guardBoth || spendAdmissible bound balOther refOther 2)) = true := by
    cases guardBoth <;> simp [spendAdmissible, h2, hsum_ge, hsum_lt, hoth_ge, hoth_lt]
  simp only [challengeLoopOracle, hj0, hchoose, runWith_norm, pmf_norm]
  rw [hguard]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
  peel_binds nfC rC
  have hv : validStatement Com tag S bound ck
      (.spend ⟨pk, ctx, noteAct.nf, 2, Com.eval ck ⟨nfC, ctx, noteAct.bal + noteAct.ref - 2⟩ rC⟩)
      (.spend ⟨noteAct.bal, noteAct.r, noteAct.ref, noteAct.sig, nfC,
        noteAct.bal + noteAct.ref - 2, rC⟩) = true := by
    dsimp only [validStatement]
    simp [← hnote_com, hnote_sig, hsum_ge, hsum_lt, hnote_bal, hnote_ref, h2]
  rw [bind_realProofOracle_valid Com tag S bound sys ck hv]
  peel_binds piC
  simp [hfin, hguess, runWith_norm, pmf_norm]

/-- Helper showing a `challengeLoopOracle` debit-`2` call aborts immediately (`PMF.pure false`)
whenever `balAct + refAct < 2` or `(guardBoth = true ∧ balOther + refOther < 2)`. -/
private lemma eval_challengeLoop_debit2_false {preRounds : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig Unit preRounds 1)
    (hchoose : ∀ st, adv.chooseChallenge 0 st = pure ⟨2, ()⟩)
    (ck : CommitKey) (pk : PK) (ctx : Context) (guardBoth : Bool)
    (noteAct : ClientNote Nullifier C O Sig) (balOther refOther : ℕ)
    (habort : noteAct.bal + noteAct.ref < 2 ∨ (guardBoth = true ∧ balOther + refOther < 2)) :
    ProbComp.eval ((challengeLoopOracle Com nfGen tag S bound adv ck pk ctx guardBoth 1
        (le_refl _) noteAct balOther refOther ()).run (realProofOracle Com tag S bound sys ck)) =
      PMF.pure false := by
  have hj0 : (⟨1 - (0 + 1), by omega⟩ : Fin 1) = 0 := rfl
  simp only [challengeLoopOracle, hj0, hchoose, runWith_norm, pmf_norm]
  rcases habort with h1 | ⟨rfl, h2⟩ <;>
    simp [spendAdmissible, not_le.mpr ‹_›, runWith_norm, pmf_norm]

/-- Shared evaluation helper for `balancePartitionInitAdversary` across worlds. -/
private lemma eval_balancePartitionInit_eq
    (hbound : 3 ≤ bound) (pk : PK) (ctx : Context) (mkSig : Target → Sig)
    (hmksig : ∀ t, S.verify pk t (mkSig t) = true) (guardBoth b res : Bool)
    (htail : ∀ ck nf r,
      ProbComp.eval ((challengeLoopOracle Com nfGen tag S bound
        (balancePartitionInitAdversary tag pk ctx mkSig) ck pk ctx guardBoth 1 (le_refl _)
        ⟨nf, if b then 1 else 2, r, Com.eval ck ⟨nf, ctx, if b then 1 else 2⟩ r, 0,
          mkSig (tag (Com.eval ck ⟨nf, ctx, if b then 1 else 2⟩ r) 0)⟩
        (if b then 2 else 1) 0 ()).run (realProofOracle Com tag S bound sys ck)) =
      PMF.pure res) :
    ProbComp.eval (do
      let ck ← Com.keyGen
      (unlinkOracleProgram Com nfGen tag S bound
        (balancePartitionInitAdversary tag pk ctx mkSig) guardBoth b ck).run
        (realProofOracle Com tag S bound sys ck)) = PMF.pure res := by
  rw [ProbComp.eval_bind, ← PMF.bind_const Com.keyGen.eval (PMF.pure res)]
  peel_binds ck
  rw [eval_unlinkOracleProgram_mkSig_issue Com nfGen tag S bound sys _ pk ctx 2 1 mkSig
    (by omega) (by omega) (by omega) (by omega) hmksig
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) guardBoth b ck]
  cases b <;>
  · simp only [preLoopOracle, Bool.false_eq_true, ↓reduceIte] at htail ⊢
    simp only [htail ck, PMF.bind_const]

private lemma eval_balancePartitionInit_abort
    (hbound : 3 ≤ bound) (pk : PK) (ctx : Context) (mkSig : Target → Sig)
    (hmksig : ∀ t, S.verify pk t (mkSig t) = true) (guardBoth b : Bool)
    (hbad : if b then True else guardBoth = true) :
    ProbComp.eval (do
      let ck ← Com.keyGen
      (unlinkOracleProgram Com nfGen tag S bound
        (balancePartitionInitAdversary tag pk ctx mkSig) guardBoth b ck).run
        (realProofOracle Com tag S bound sys ck)) = PMF.pure false := by
  refine eval_balancePartitionInit_eq Com nfGen tag S bound sys hbound pk ctx mkSig hmksig
    guardBoth b false fun ck nf r =>
      eval_challengeLoop_debit2_false Com nfGen tag S bound sys _ (fun _ => rfl) ck pk ctx
        guardBoth _ _ 0 (by cases b <;> simp_all)

/-- Without the cross-branch non-abort guard, `balancePartitionInitAdversary` achieves
unlinkability advantage `1` whenever `bound ≥ 3` and `mkSig` produces valid signatures under
`pk`. -/
theorem balancePartitionInit_unguarded_advantage_eq_one
    (hbound : 3 ≤ bound) (pk : PK) (ctx : Context) (mkSig : Target → Sig)
    (hmksig : ∀ t, S.verify pk t (mkSig t) = true) :
    Game.advantage
      (unguardedUnlinkabilityExperiment Com nfGen tag S bound sys
        (balancePartitionInitAdversary tag pk ctx mkSig) false)
      (unguardedUnlinkabilityExperiment Com nfGen tag S bound sys
        (balancePartitionInitAdversary tag pk ctx mkSig) true) = 1 := by
  have h0 : 0 < bound := by omega
  have h2 : 2 < bound := by omega
  let adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig Unit 0 1 :=
    balancePartitionInitAdversary tag pk ctx mkSig
  have hfalse :
      unguardedUnlinkabilityExperiment Com nfGen tag S bound sys adv false = PMF.pure true := by
    refine eval_balancePartitionInit_eq Com nfGen tag S bound sys hbound pk ctx mkSig hmksig
      false false true fun ck nf0 r0 => ?_
    refine (eval_challengeLoop_debit2_true Com nfGen tag S bound sys adv hbound pk ctx mkSig
      (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) ck false
      ⟨nf0, 2, r0, Com.eval ck ⟨nf0, ctx, 2⟩ r0, 0,
        mkSig (tag (Com.eval ck ⟨nf0, ctx, 2⟩ r0) 0)⟩
      1 0 le_rfl h0 (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) rfl
      h2 h0 (hmksig _)).trans ?_
    simp only [PMF.bind_const]
  rw [hfalse, unguardedUnlinkabilityExperiment, eval_balancePartitionInit_abort Com nfGen tag S
    bound sys hbound pk ctx mkSig hmksig false true trivial,
    Game.advantage_pure_of_ne Bool.false_ne_true.symm]

/-- With the cross-branch non-abort guard enabled, `balancePartitionInitAdversary` aborts
identically in both worlds and achieves unlinkability advantage `0`. -/
theorem balancePartitionInit_guarded_advantage_eq_zero
    (hbound : 3 ≤ bound) (pk : PK) (ctx : Context) (mkSig : Target → Sig)
    (hmksig : ∀ t, S.verify pk t (mkSig t) = true) :
    Game.advantage
      (unlinkabilityExperiment Com nfGen tag S bound sys
        (balancePartitionInitAdversary tag pk ctx mkSig) false)
      (unlinkabilityExperiment Com nfGen tag S bound sys
        (balancePartitionInitAdversary tag pk ctx mkSig) true) = 0 := by
  have hzero (b : Bool) : unlinkabilityExperiment Com nfGen tag S bound sys
      (balancePartitionInitAdversary tag pk ctx mkSig) b = PMF.pure false :=
    eval_balancePartitionInit_abort Com nfGen tag S bound sys hbound pk ctx mkSig hmksig
      true b (by cases b <;> trivial)
  rw [hzero false, hzero true, Game.advantage_self]

private lemma spendValid_mkSig_note2
    (hbound : 5 ≤ bound) (ck : CommitKey) (pk : PK) (ctx : Context) (mkSig : Target → Sig)
    (hmksig : ∀ t, S.verify pk t (mkSig t) = true) (nf : Nullifier) (r : O)
    (nf' : Nullifier) (r' : O) :
    validStatement Com tag S bound ck
      (.spend ⟨pk, ctx, nf, 1, Com.eval ck ⟨nf', ctx, 1⟩ r'⟩)
      (.spend ⟨2, r, 0, mkSig (tag (Com.eval ck ⟨nf, ctx, 2⟩ r) 0), nf', 1, r'⟩) = true := by
  dsimp only [validStatement]
  simp only [hmksig, Bool.true_and, decide_eq_true_eq]
  exact ⟨trivial, by omega, trivial, by omega, by omega, by omega, by omega⟩

/-- Shared pre-challenge reduction for `balancePartitionRefundAdversary`: executes both `1`-debit
pre-spends and hands off the resulting notes (`bal0' + ref0' = 3`, `bal1' + ref1' = 1`) into the
challenge spend phase. -/
private lemma eval_refund_preLoopOracle
    (hbound : 5 ≤ bound) (pk : PK) (ctx : Context) (mkSig : Target → Sig)
    (hmksig : ∀ t, S.verify pk t (mkSig t) = true)
    (ck : CommitKey) (guardBoth b : Bool) (nf0 nf1 : Nullifier) (r0 r1 : O) :
    ProbComp.eval ((preLoopOracle Com nfGen tag S bound
        (balancePartitionRefundAdversary tag pk ctx mkSig) ck pk ctx guardBoth b 2 (by omega)
        ⟨nf0, 2, r0, Com.eval ck ⟨nf0, ctx, 2⟩ r0, 0,
          mkSig (tag (Com.eval ck ⟨nf0, ctx, 2⟩ r0) 0)⟩
        ⟨nf1, 2, r1, Com.eval ck ⟨nf1, ctx, 2⟩ r1, 0,
          mkSig (tag (Com.eval ck ⟨nf1, ctx, 2⟩ r1) 0)⟩ ()).run
        (realProofOracle Com tag S bound sys ck)) =
      (ProbComp.eval nfGen).bind fun nf0' =>
      (ProbComp.eval Com.openSample).bind fun r0' =>
      (ProbComp.eval (sys.prove ck (.spend ⟨pk, ctx, nf0, 1, Com.eval ck ⟨nf0', ctx, 1⟩ r0'⟩)
        (.spend ⟨2, r0, 0, mkSig (tag (Com.eval ck ⟨nf0, ctx, 2⟩ r0) 0), nf0', 1, r0'⟩))).bind
        fun _ =>
      (ProbComp.eval nfGen).bind fun nf1' =>
      (ProbComp.eval Com.openSample).bind fun r1' =>
      (ProbComp.eval (sys.prove ck (.spend ⟨pk, ctx, nf1, 1, Com.eval ck ⟨nf1', ctx, 1⟩ r1'⟩)
        (.spend ⟨2, r1, 0, mkSig (tag (Com.eval ck ⟨nf1, ctx, 2⟩ r1) 0), nf1', 1, r1'⟩))).bind
        fun _ =>
      ProbComp.eval ((preLoopOracle Com nfGen tag S bound
        (balancePartitionRefundAdversary tag pk ctx mkSig) ck pk ctx guardBoth b 0 (by omega)
        ⟨nf0', 1, r0', Com.eval ck ⟨nf0', ctx, 1⟩ r0', 2,
          mkSig (tag (Com.eval ck ⟨nf0', ctx, 1⟩ r0') 2)⟩
        ⟨nf1', 1, r1', Com.eval ck ⟨nf1', ctx, 1⟩ r1', 0,
          mkSig (tag (Com.eval ck ⟨nf1', ctx, 1⟩ r1') 0)⟩ ()).run
        (realProofOracle Com tag S bound sys ck)) := by
  -- Pre-spend 0: spend client 0 with debit 1 and refund 2.
  have hadm0 : spendAdmissible bound 2 0 1 = true := by
    simp only [spendAdmissible, decide_eq_true_eq]
    omega
  have h2lt : 2 < bound := by omega
  simp only [preLoopOracle, balancePartitionRefundAdversary, runWith_norm, pmf_norm, ↓reduceIte]
  simp only [Bool.false_eq_true, ↓reduceIte, hadm0, Bool.not_true]
  simp only [runWith_norm, pmf_norm]
  peel_binds nf0' r0'
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceSub]
  rw [bind_realProofOracle_valid Com tag S bound sys ck
    (spendValid_mkSig_note2 Com tag S bound hbound ck pk ctx mkSig hmksig nf0 r0 nf0' r0')]
  peel_binds pi0'
  -- Pre-spend 1: spend client 1 with debit 1 and refund 0.
  simp only [runWith_norm, pmf_norm]
  simp only [hmksig, h2lt, decide_true, Bool.and_self]
  simp only [Bool.not_true, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte, runWith_norm, pmf_norm]
  rw [hadm0]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
  peel_binds nf1' r1'
  simp only [Nat.reduceAdd, Nat.reduceSub]
  rw [bind_realProofOracle_valid Com tag S bound sys ck
    (spendValid_mkSig_note2 Com tag S bound hbound ck pk ctx mkSig hmksig nf1 r1 nf1' r1')]
  peel_binds pi1'
  simp [hmksig, (Nat.zero_lt_of_lt h2lt).ne', runWith_norm, pmf_norm]

private lemma eval_balancePartitionRefund_eq
    (hbound : 5 ≤ bound) (pk : PK) (ctx : Context) (mkSig : Target → Sig)
    (hmksig : ∀ t, S.verify pk t (mkSig t) = true) (guardBoth b res : Bool)
    (hchal : ∀ ck nf0' r0' nf1' r1',
      ProbComp.eval ((preLoopOracle Com nfGen tag S bound
        (balancePartitionRefundAdversary tag pk ctx mkSig) ck pk ctx guardBoth b 0 (by omega)
        ⟨nf0', 1, r0', Com.eval ck ⟨nf0', ctx, 1⟩ r0', 2,
          mkSig (tag (Com.eval ck ⟨nf0', ctx, 1⟩ r0') 2)⟩
        ⟨nf1', 1, r1', Com.eval ck ⟨nf1', ctx, 1⟩ r1', 0,
          mkSig (tag (Com.eval ck ⟨nf1', ctx, 1⟩ r1') 0)⟩ ()).run
        (realProofOracle Com tag S bound sys ck)) = PMF.pure res) :
    ProbComp.eval (do
      let ck ← Com.keyGen
      (unlinkOracleProgram Com nfGen tag S bound
        (balancePartitionRefundAdversary tag pk ctx mkSig) guardBoth b ck).run
        (realProofOracle Com tag S bound sys ck)) = PMF.pure res := by
  rw [ProbComp.eval_bind, ← PMF.bind_const Com.keyGen.eval (PMF.pure res)]
  peel_binds ck
  rw [eval_unlinkOracleProgram_mkSig_issue Com nfGen tag S bound sys _ pk ctx 2 2 mkSig
    (by omega) (by omega) (by omega) (by omega) hmksig
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) guardBoth b ck]
  simp only [eval_refund_preLoopOracle Com nfGen tag S bound sys hbound pk ctx mkSig hmksig ck
    guardBoth b, hchal ck, PMF.bind_const]

/-- Even when `T₀ = T₁`, omitting the cross-branch non-abort guard lets
`balancePartitionRefundAdversary` achieve advantage `1` whenever `bound ≥ 5`. -/
theorem balancePartitionRefund_unguarded_advantage_eq_one
    (hbound : 5 ≤ bound) (pk : PK) (ctx : Context) (mkSig : Target → Sig)
    (hmksig : ∀ t, S.verify pk t (mkSig t) = true) :
    Game.advantage
      (unguardedUnlinkabilityExperiment Com nfGen tag S bound sys
        (balancePartitionRefundAdversary tag pk ctx mkSig) false)
      (unguardedUnlinkabilityExperiment Com nfGen tag S bound sys
        (balancePartitionRefundAdversary tag pk ctx mkSig) true) = 1 := by
  have h1 : 1 < bound := by omega
  have h2 : 2 < bound := by omega
  let adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig Unit 2 1 :=
    balancePartitionRefundAdversary tag pk ctx mkSig
  have hside (b : Bool) :
      unguardedUnlinkabilityExperiment Com nfGen tag S bound sys adv b = PMF.pure (!b) :=
    eval_balancePartitionRefund_eq Com nfGen tag S bound sys hbound pk ctx mkSig hmksig
      false b (!b) fun ck nf0' r0' nf1' r1' => by
      cases b
      · simp only [preLoopOracle, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        refine (eval_challengeLoop_debit2_true Com nfGen tag S bound sys adv (by omega) pk ctx
          mkSig (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) ck false
          ⟨nf0', 1, r0', _, 2, _⟩ 1 0 (Nat.le_succ 2) h1 (fun h => Bool.noConfusion h)
          (fun h => Bool.noConfusion h) rfl h1 h2 (hmksig _)).trans ?_
        simp only [PMF.bind_const]
      · simp only [preLoopOracle, ↓reduceIte, Bool.not_true]
        exact eval_challengeLoop_debit2_false Com nfGen tag S bound sys adv (fun _ => rfl) ck
          pk ctx false _ 1 2 (Or.inl (Nat.lt_succ_self 1))
  rw [hside false, hside true]
  exact NNReal.eq_iff.mpr (by simp [Game.coe_succProbability])

/-- With the cross-branch non-abort guard enabled, `balancePartitionRefundAdversary` also aborts
identically in both worlds and achieves unlinkability advantage `0`. -/
theorem balancePartitionRefund_guarded_advantage_eq_zero
    (hbound : 5 ≤ bound) (pk : PK) (ctx : Context) (mkSig : Target → Sig)
    (hmksig : ∀ t, S.verify pk t (mkSig t) = true) :
    Game.advantage
      (unlinkabilityExperiment Com nfGen tag S bound sys
        (balancePartitionRefundAdversary tag pk ctx mkSig) false)
      (unlinkabilityExperiment Com nfGen tag S bound sys
        (balancePartitionRefundAdversary tag pk ctx mkSig) true) = 0 := by
  let adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig Unit 2 1 :=
    balancePartitionRefundAdversary tag pk ctx mkSig
  have hzero (b : Bool) : unlinkabilityExperiment Com nfGen tag S bound sys adv b =
      PMF.pure false :=
    eval_balancePartitionRefund_eq Com nfGen tag S bound sys hbound pk ctx mkSig hmksig
      true b false fun ck _ _ _ _ => by
      cases b <;> exact eval_challengeLoop_debit2_false Com nfGen tag S bound sys adv
        (fun _ => rfl) ck pk ctx true _ _ _ (by simp)
  rw [hzero false, hzero true, Game.advantage_self]

end EvaluationHelpers

end Cslib.Crypto.AnonymousToken.Unlinkability
