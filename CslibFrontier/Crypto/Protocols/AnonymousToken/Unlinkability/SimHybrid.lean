/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability.Experiment
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Simulator hybrids `G1`–`G4` for VOLE-ACT unlinkability

This module defines the direct-simulator hybrid sequence `runSimProgram` indexed by commitment
cutoff `hop : ℕ` (`0` = `G1` with all real commitments and simulated proofs, `2 + preRounds +
challengeSpends` = `G4` with all dummy commitments) and establishes its two endpoint properties:

1. **Oracle-to-simulator equivalence (`G0 → G1`, `unlinkOracleProgram_sim_eq`):** running
   `unlinkOracleProgram` against `simProofOracle` has the exact same law as `runSimProgram` at
   `hop = 0`, proved inductively via the `NoteInv` invariant structure.
2. **Challenge-bit independence (`G4`, `g4_false_eq_true`):** at the final cutoff
   `hop = 2 + preRounds + challengeSpends`, all emitted commitments hide their note contents under
   dummy messages, so unused nullifier draws commute out via `pmf_swap` and the `b = false` and
   `b = true` worlds coincide.

## Main definitions

* `SimEnv`: protocol environment bundling fixed parameters across simulator hybrid loops.
* `challengeLoopSim`, `preLoopSim`, `runSimProgram`: direct-simulator hybrid loops and full program
  parameterized by commitment cutoff `hop`.

## Main results

* `challengeLoopSim_cutoff_congr`, `preLoopSim_cutoff_congr`: cutoff invariance once
  `hop₁, hop₂` lie at or below the current commitment slot index.
* `unlinkOracleProgram_sim_eq`: law equivalence between `unlinkOracleProgram` under
  `simProofOracle` and `runSimProgram` at `hop = 0`.
* `g4_false_eq_true`: exact equality of the two challenge-bit worlds at the final hybrid `G4`.

## Implementation notes

* **Commitment slot indexing:** slots are numbered `0` (client `0` issuance), `1` (client `1`
  issuance), `2 + i` (pre-challenge spend `i`), and `2 + preRounds + j` (challenge spend `j`).
* **Normal forms:** oracle-run evaluations normalize via `runWith_norm` and `pmf_norm`, peeling
  coupled leading draws with `peel_binds` and hoisting independent unused nullifier draws at `G4`
  with `pmf_swap`.
* **Invariant packaging:** `NoteInv` is a private `Prop`-valued `structure` with named fields
  (`com_eq`, `bal_lt`, `ref_lt`, `sig_valid`).
* `challengeLoopSim`, `preLoopSim`, and `runSimProgram` are marked `@[expose]` so
  `Unlinkability` and `UnlinkabilityPolyTime` can unfold them directly.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Initial Issuance (`#issuance`), Spending
  (`#spending`), and Proof Status (`#proof-status`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability

variable {CommitKey PK C Context Nullifier O Sig Target SK Proof State : Type}

/-- Environment bundling fixed protocol parameters across simulator hybrid loops. -/
structure SimEnv
    (CommitKey PK C Context Nullifier O Sig Target SK Proof : Type) where
  /-- Deterministic-evaluation opening commitment scheme. -/
  Com : OpeningCommitment CommitKey (CommitMsg Nullifier Context) C O
  /-- Fresh nullifier sampler. -/
  nfGen : ProbComp Nullifier
  /-- Commitment-refund tag function. -/
  tag : C → ℕ → Target
  /-- Blind/issuer signature scheme. -/
  S : Signature.Scheme PK SK Target Sig
  /-- Protocol integer range bound. -/
  bound : ℕ
  /-- Prover and zero-knowledge simulator system. -/
  sys : ProverSystem CommitKey PK C Context Nullifier O Sig Proof
  /-- Sampled public commitment key. -/
  ck : CommitKey
  /-- Fixed dummy nullifier used in dummy-message commitment slots. -/
  dummyNf : Nullifier

/-- Project a full `ClientNote` to its simulator note state `(nf, bal, ref)`. -/
private def ClientNote.toSim (n : ClientNote Nullifier C O Sig) : SimNote Nullifier :=
  ⟨n.nf, n.bal, n.ref⟩

/-- Loop invariant guaranteeing that a client note holds a valid commitment opening within `bound`
and a valid issuer signature under `pk`. -/
private structure NoteInv
    (Com : OpeningCommitment CommitKey (CommitMsg Nullifier Context) C O)
    (tag : C → ℕ → Target) (S : Signature.Scheme PK SK Target Sig)
    (bound : ℕ) (ck : CommitKey) (pk : PK) (ctx : Context)
    (note : ClientNote Nullifier C O Sig) : Prop where
  com_eq : note.com = Com.eval ck ⟨note.nf, ctx, note.bal⟩ note.r
  bal_lt : note.bal < bound
  ref_lt : note.ref < bound
  sig_valid : S.verify pk (tag note.com note.ref) note.sig = true

section SimLoops

variable {preRounds challengeSpends : ℕ}
variable (env : SimEnv CommitKey PK C Context Nullifier O Sig Target SK Proof)
variable (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
  preRounds challengeSpends)

/-- Challenge-spend simulator loop parameterized by commitment hybrid cutoff `hop` (`idx < hop`
uses `dummy`, `hop ≤ idx` uses the real note message). -/
@[expose] def challengeLoopSim (pk : PK) (ctx : Context) (hop : ℕ)
    (rem : ℕ) (hrem : rem ≤ challengeSpends)
    (noteAct : SimNote Nullifier) (balOther refOther : ℕ) (st : State) : ProbComp Bool :=
  match rem with
  | 0 => adv.guess st
  | rem' + 1 =>
    let j : Fin challengeSpends := ⟨challengeSpends - (rem' + 1), by omega⟩
    let idx := 2 + preRounds + (challengeSpends - (rem' + 1))
    do
      let choice ← adv.chooseChallenge j st
      let okAct := spendAdmissible env.bound noteAct.bal noteAct.ref choice.debit
      let okOther := spendAdmissible env.bound balOther refOther choice.debit
      if !(okAct && okOther) then
        return false
      else
        let nfPrime ← env.nfGen
        let rPrime ← env.Com.openSample
        let tPrime := noteAct.bal + noteAct.ref - choice.debit
        let realMsg : CommitMsg Nullifier Context := ⟨nfPrime, ctx, tPrime⟩
        let dummyMsg : CommitMsg Nullifier Context := ⟨env.dummyNf, ctx, 0⟩
        let cPrime := env.Com.eval env.ck (if idx < hop then dummyMsg else realMsg) rPrime
        let pi ← env.sys.simulate env.ck (.spend ⟨pk, ctx, noteAct.nf, choice.debit, cPrime⟩)
        let resp ← adv.finalizeChallenge j choice.st noteAct.nf choice.debit cPrime pi
        if !(resp.refund < env.bound &&
            env.S.verify pk (env.tag cPrime resp.refund) resp.sig) then
          adv.guess resp.st
        else
          let noteNext : SimNote Nullifier := ⟨nfPrime, tPrime, resp.refund⟩
          let balOtherNext := balOther + refOther - choice.debit
          challengeLoopSim pk ctx hop rem' (by omega)
            noteNext balOtherNext resp.refund resp.st

/-- Pre-challenge simulator loop parameterized by commitment hybrid cutoff `hop`. -/
@[expose] def preLoopSim (pk : PK) (ctx : Context) (b : Bool) (hop : ℕ)
    (rem : ℕ) (hrem : rem ≤ preRounds)
    (note0 note1 : SimNote Nullifier) (st : State) : ProbComp Bool :=
  match rem with
  | 0 =>
    if b then
      challengeLoopSim env adv pk ctx hop challengeSpends (le_refl _)
        note1 note0.bal note0.ref st
    else
      challengeLoopSim env adv pk ctx hop challengeSpends (le_refl _)
        note0 note1.bal note1.ref st
  | rem' + 1 =>
    let i : Fin preRounds := ⟨preRounds - (rem' + 1), by omega⟩
    let idx := 2 + (preRounds - (rem' + 1))
    do
      let choice ← adv.choosePre i st
      let noteSel := if choice.client then note1 else note0
      if !spendAdmissible env.bound noteSel.bal noteSel.ref choice.debit then
        return false
      else
        let nfPrime ← env.nfGen
        let rPrime ← env.Com.openSample
        let tPrime := noteSel.bal + noteSel.ref - choice.debit
        let realMsg : CommitMsg Nullifier Context := ⟨nfPrime, ctx, tPrime⟩
        let dummyMsg : CommitMsg Nullifier Context := ⟨env.dummyNf, ctx, 0⟩
        let cPrime := env.Com.eval env.ck (if idx < hop then dummyMsg else realMsg) rPrime
        let pi ← env.sys.simulate env.ck (.spend ⟨pk, ctx, noteSel.nf, choice.debit, cPrime⟩)
        let resp ← adv.finalizePre i choice.st noteSel.nf choice.debit cPrime pi
        if !(resp.refund < env.bound &&
            env.S.verify pk (env.tag cPrime resp.refund) resp.sig) then
          return false
        else
          let noteUpdated : SimNote Nullifier := ⟨nfPrime, tPrime, resp.refund⟩
          let note0' := if choice.client then note0 else noteUpdated
          let note1' := if choice.client then noteUpdated else note1
          preLoopSim pk ctx b hop rem' (by omega) note0' note1' resp.st

/-- Full direct-simulator hybrid game at cutoff `hop : ℕ` (`0` = `G1`, `2 + pre + chal` = `G4`). -/
@[expose] def runSimProgram (b : Bool) (hop : ℕ) : ProbComp Bool := do
  let initOut ← adv.init env.ck
  if !(0 < initOut.t0 && initOut.t0 < env.bound &&
      0 < initOut.t1 && initOut.t1 < env.bound) then
    return false
  else
    let dummyMsg : CommitMsg Nullifier Context := ⟨env.dummyNf, initOut.ctx, 0⟩
    let nf0 ← env.nfGen
    let r0 ← env.Com.openSample
    let c0 := env.Com.eval env.ck
      (if 0 < hop then dummyMsg else ⟨nf0, initOut.ctx, initOut.t0⟩) r0
    let pi0 ← env.sys.simulate env.ck (.issue ⟨initOut.ctx, c0, initOut.t0⟩)
    let nf1 ← env.nfGen
    let r1 ← env.Com.openSample
    let c1 := env.Com.eval env.ck
      (if 1 < hop then dummyMsg else ⟨nf1, initOut.ctx, initOut.t1⟩) r1
    let pi1 ← env.sys.simulate env.ck (.issue ⟨initOut.ctx, c1, initOut.t1⟩)
    let issResp ← adv.issue initOut.st c0 pi0 c1 pi1
    if !(env.S.verify initOut.pk (env.tag c0 0) issResp.s0 &&
        env.S.verify initOut.pk (env.tag c1 0) issResp.s1) then
      return false
    else
      let note0 : SimNote Nullifier := ⟨nf0, initOut.t0, 0⟩
      let note1 : SimNote Nullifier := ⟨nf1, initOut.t1, 0⟩
      preLoopSim env adv initOut.pk initOut.ctx b hop preRounds (le_refl _)
        note0 note1 issResp.st

/-- Cutoff congruence for `challengeLoopSim` once `hop₁, hop₂ ≤ idx0`. -/
theorem challengeLoopSim_cutoff_congr
    (pk : PK) (ctx : Context) (hop1 hop2 : ℕ)
    (rem : ℕ) (hrem : rem ≤ challengeSpends)
    (h1 : hop1 ≤ 2 + preRounds + (challengeSpends - rem))
    (h2 : hop2 ≤ 2 + preRounds + (challengeSpends - rem))
    (noteAct : SimNote Nullifier) (balOther refOther : ℕ) (st : State) :
    challengeLoopSim env adv pk ctx hop1 rem hrem noteAct balOther refOther st =
      challengeLoopSim env adv pk ctx hop2 rem hrem noteAct balOther refOther st := by
  induction rem generalizing noteAct balOther refOther st with
  | zero => rfl
  | succ rem' ih =>
    have hf1 : ¬ (2 + preRounds + (challengeSpends - (rem' + 1)) < hop1) := by omega
    have hf2 : ¬ (2 + preRounds + (challengeSpends - (rem' + 1)) < hop2) := by omega
    simp only [challengeLoopSim, hf1, hf2, ↓reduceIte]
    congr 1 with choice
    split_ifs
    · rfl
    · congr 1 with nfPrime
      congr 1 with rPrime
      congr 1 with pi
      congr 1 with resp
      exact ite_congr rfl (fun _ => rfl) fun _ => ih (by omega) (by omega) (by omega) _ _ _ _

/-- Cutoff congruence for `preLoopSim` once `hop₁, hop₂ ≤ idx0`. -/
theorem preLoopSim_cutoff_congr
    (pk : PK) (ctx : Context) (b : Bool) (hop1 hop2 : ℕ)
    (rem : ℕ) (hrem : rem ≤ preRounds)
    (h1 : hop1 ≤ 2 + (preRounds - rem)) (h2 : hop2 ≤ 2 + (preRounds - rem))
    (note0 note1 : SimNote Nullifier) (st : State) :
    preLoopSim env adv pk ctx b hop1 rem hrem note0 note1 st =
      preLoopSim env adv pk ctx b hop2 rem hrem note0 note1 st := by
  induction rem generalizing note0 note1 st with
  | zero =>
    cases b <;>
      exact challengeLoopSim_cutoff_congr env adv pk ctx hop1 hop2 challengeSpends
        (le_refl _) (by omega) (by omega) _ _ _ _
  | succ rem' ih =>
    have hf1 : ¬ (2 + (preRounds - (rem' + 1)) < hop1) := by omega
    have hf2 : ¬ (2 + (preRounds - (rem' + 1)) < hop2) := by omega
    simp only [preLoopSim, hf1, hf2, ↓reduceIte]
    congr 1 with choice
    cases spendAdmissible env.bound
        (if choice.client then note1 else note0).bal
        (if choice.client then note1 else note0).ref choice.debit
    · simp only [Bool.not_false, ↓reduceIte]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      congr 1 with nfPrime
      congr 1 with rPrime
      congr 1 with pi
      congr 1 with resp
      exact ite_congr rfl (fun _ => rfl) fun _ => ih (by omega) (by omega) (by omega) _ _ _

/-! ### Oracle-to-simulator equivalence (`G0 → G1`) -/

/-- Shared helper collapsing a valid `simProofOracle` query bind into `sys.simulate` at `PMF`
level. -/
private lemma bind_simProofOracle_valid [DecidableEq C]
    {stmt : ProofStatement PK C Context Nullifier} {wit : ProofWitness O Sig Nullifier}
    (hval : validStatement env.Com env.tag env.S env.bound env.ck stmt wit = true)
    (k : Option Proof → PMF Bool) :
    (ProbComp.eval (simProofOracle env.Com env.tag env.S env.bound env.sys env.ck ⟨stmt, wit⟩)).bind
      k =
    (ProbComp.eval (env.sys.simulate env.ck stmt)).bind fun pi => k (some pi) := by
  simp only [simProofOracle, hval, ↓reduceIte, pmf_norm]

private lemma spendValid_of_noteInv [DecidableEq C]
    (pk : PK) (ctx : Context) (note : ClientNote Nullifier C O Sig) (debit : ℕ)
    (nfPrime : Nullifier) (rPrime : O)
    (hinv : NoteInv env.Com env.tag env.S env.bound env.ck pk ctx note)
    (hok : spendAdmissible env.bound note.bal note.ref debit = true) :
    validStatement env.Com env.tag env.S env.bound env.ck
      (.spend ⟨pk, ctx, note.nf, debit,
        env.Com.eval env.ck ⟨nfPrime, ctx, note.bal + note.ref - debit⟩ rPrime⟩)
      (.spend ⟨note.bal, note.r, note.ref, note.sig, nfPrime,
        note.bal + note.ref - debit, rPrime⟩) = true := by
  obtain ⟨hd_lt, hd_le, hrem_lt⟩ := decide_eq_true_eq.mp hok
  dsimp only [validStatement]
  simp [← hinv.com_eq, hinv.sig_valid, hd_le, hinv.bal_lt, hinv.ref_lt, hrem_lt, hd_lt]

private lemma eval_simGate [DecidableEq C]
    (c1 c2 : Bool)
    (abortOra kOra : ProbOracleComp (ProofSpec PK C Context Nullifier O Sig Proof) Bool)
    (abortSim kSim : ProbComp Bool)
    (habort : ProbComp.eval (abortOra.run
        (simProofOracle env.Com env.tag env.S env.bound env.sys env.ck)) =
      ProbComp.eval abortSim)
    (hk : c1 = true → c2 = true →
      ProbComp.eval (kOra.run (simProofOracle env.Com env.tag env.S env.bound env.sys env.ck)) =
        ProbComp.eval kSim) :
    ProbComp.eval ((if !(c1 && c2) then abortOra else kOra).run
        (simProofOracle env.Com env.tag env.S env.bound env.sys env.ck)) =
      ProbComp.eval (if !(c1 && c2) then abortSim else kSim) := by
  cases hfin : c1 && c2
  · simp only [Bool.not_false, ↓reduceIte]
    exact habort
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hfin
    exact hk hc1 hc2

private lemma issueValid_of_pos_lt [DecidableEq C]
    (ctx : Context) (t : ℕ) (nf : Nullifier) (r : O)
    (htpos : 0 < t) (htub : t < env.bound) :
    validStatement env.Com env.tag env.S env.bound env.ck
      (.issue ⟨ctx, env.Com.eval env.ck ⟨nf, ctx, t⟩ r, t⟩) (.issue ⟨nf, r⟩) = true := by
  dsimp only [validStatement]
  simp [htpos, htub]

/-- Shared single-spend-query equivalence under `simProofOracle` for `challengeLoopOracle_sim_eq`
and `preLoopOracle_sim_eq`. -/
private lemma eval_spendQuery_sim_eq [DecidableEq C]
    (pk : PK) (ctx : Context) (note : ClientNote Nullifier C O Sig) (debit : ℕ)
    (nfPrime : Nullifier) (rPrime : O)
    (hinv : NoteInv env.Com env.tag env.S env.bound env.ck pk ctx note)
    (hok : spendAdmissible env.bound note.bal note.ref debit = true)
    {cPrime : C}
    (hc : cPrime = env.Com.eval env.ck ⟨nfPrime, ctx, note.bal + note.ref - debit⟩ rPrime)
    (k : Option Proof → ProbOracleComp (ProofSpec PK C Context Nullifier O Sig Proof) Bool)
    (finalize : Proof → ProbComp (SpendResp Sig State))
    (abortOra kOra : SpendResp Sig State →
      ProbOracleComp (ProofSpec PK C Context Nullifier O Sig Proof) Bool)
    (abortSim kSim : SpendResp Sig State → ProbComp Bool)
    (habort : ∀ resp, ProbComp.eval ((abortOra resp).run
        (simProofOracle env.Com env.tag env.S env.bound env.sys env.ck)) =
      ProbComp.eval (abortSim resp))
    (hSome : ∀ pi, k (some pi) = do
      let resp ← ProbOracleComp.sample (finalize pi)
      if !(resp.refund < env.bound &&
          env.S.verify pk (env.tag cPrime resp.refund) resp.sig) then abortOra resp
      else kOra resp)
    (hk : ∀ resp,
      NoteInv env.Com env.tag env.S env.bound env.ck pk ctx
        ⟨nfPrime, note.bal + note.ref - debit, rPrime, cPrime, resp.refund, resp.sig⟩ →
      ProbComp.eval ((kOra resp).run
        (simProofOracle env.Com env.tag env.S env.bound env.sys env.ck)) =
        ProbComp.eval (kSim resp)) :
    (ProbComp.eval (simProofOracle env.Com env.tag env.S env.bound env.sys env.ck
      ⟨.spend ⟨pk, ctx, note.nf, debit, cPrime⟩,
        .spend ⟨note.bal, note.r, note.ref, note.sig,
          nfPrime, note.bal + note.ref - debit, rPrime⟩⟩)).bind
      (fun pi? => ProbComp.eval ((k pi?).run
        (simProofOracle env.Com env.tag env.S env.bound env.sys env.ck))) =
    (ProbComp.eval (env.sys.simulate env.ck (.spend ⟨pk, ctx, note.nf, debit, cPrime⟩))).bind
      fun pi => (ProbComp.eval (finalize pi)).bind fun resp =>
        ProbComp.eval (if !(resp.refund < env.bound &&
            env.S.verify pk (env.tag cPrime resp.refund) resp.sig) then abortSim resp
          else kSim resp) := by
  subst hc
  obtain ⟨_, _, hrem_lt⟩ := decide_eq_true_eq.mp hok
  rw [bind_simProofOracle_valid env
    (spendValid_of_noteInv env pk ctx note debit nfPrime rPrime hinv hok)]
  peel_binds pi
  rw [hSome]
  simp only [ProbOracleComp.run_sample, ProbOracleComp.run_bind, pmf_norm]
  peel_binds resp
  refine eval_simGate env _ _ _ _ _ _ (habort resp) fun hrf hvs => ?_
  rw [decide_eq_true_eq] at hrf
  exact hk resp ⟨rfl, hrem_lt, hrf, hvs⟩

/-- Equivalence between `challengeLoopOracle` under `simProofOracle` and `challengeLoopSim` at
`hop = 0` whenever the active note satisfies `NoteInv`. -/
private lemma challengeLoopOracle_sim_eq [DecidableEq C]
    (pk : PK) (ctx : Context) (rem : ℕ) (hrem : rem ≤ challengeSpends)
    (noteAct : ClientNote Nullifier C O Sig) (balOther refOther : ℕ) (st : State)
    (hinv : NoteInv env.Com env.tag env.S env.bound env.ck pk ctx noteAct) :
    ProbComp.eval ((challengeLoopOracle env.Com env.nfGen env.tag env.S env.bound adv env.ck pk
        ctx true rem hrem noteAct balOther refOther st).run
        (simProofOracle env.Com env.tag env.S env.bound env.sys env.ck)) =
      ProbComp.eval (challengeLoopSim env adv pk ctx 0 rem hrem noteAct.toSim balOther
        refOther st) := by
  induction rem generalizing noteAct balOther refOther st with
  | zero =>
    simp [challengeLoopOracle, challengeLoopSim, ProbOracleComp.run_sample]
  | succ rem' ih =>
    simp only [challengeLoopOracle, challengeLoopSim, ClientNote.toSim, Nat.not_lt_zero,
      ↓reduceIte]
    simp only [Bool.not_true, Bool.false_or, runWith_norm, pmf_norm]
    peel_binds choice
    cases hguard : spendAdmissible env.bound noteAct.bal noteAct.ref choice.debit &&
        spendAdmissible env.bound balOther refOther choice.debit
    · simp [runWith_norm, pmf_norm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
      peel_binds nfPrime rPrime
      have hact := ((Bool.and_eq_true _ _).mp hguard).1
      simpa only [← ProbOracleComp.eval_run_eq_evalWith] using
        eval_spendQuery_sim_eq env pk ctx noteAct choice.debit nfPrime rPrime hinv hact rfl
          _ _ (fun resp => ProbOracleComp.sample (adv.guess resp.st)) _
          (fun resp => adv.guess resp.st) _
          (fun _ => by simp [ProbOracleComp.run_sample]) (fun _ => rfl)
          fun resp hnext => ih (by omega) _ _ _ _ hnext

/-- Equivalence between `preLoopOracle` under `simProofOracle` and `preLoopSim` at `hop = 0`
whenever both client notes satisfy `NoteInv`. -/
private lemma preLoopOracle_sim_eq [DecidableEq C]
    (pk : PK) (ctx : Context) (b : Bool) (rem : ℕ) (hrem : rem ≤ preRounds)
    (note0 note1 : ClientNote Nullifier C O Sig) (st : State)
    (h0 : NoteInv env.Com env.tag env.S env.bound env.ck pk ctx note0)
    (h1 : NoteInv env.Com env.tag env.S env.bound env.ck pk ctx note1) :
    ProbComp.eval ((preLoopOracle env.Com env.nfGen env.tag env.S env.bound adv env.ck pk ctx
        true b rem hrem note0 note1 st).run
        (simProofOracle env.Com env.tag env.S env.bound env.sys env.ck)) =
      ProbComp.eval (preLoopSim env adv pk ctx b 0 rem hrem note0.toSim note1.toSim st) := by
  induction rem generalizing note0 note1 st with
  | zero =>
    cases b <;> refine challengeLoopOracle_sim_eq env adv pk ctx challengeSpends (le_refl _)
      _ _ _ st ‹_›
  | succ rem' ih =>
    simp only [preLoopOracle, preLoopSim, Nat.not_lt_zero, ↓reduceIte]
    simp only [runWith_norm, pmf_norm]
    peel_binds choice
    rw [← apply_ite ClientNote.toSim]
    set noteSel := if choice.client then note1 else note0
    have hsel : NoteInv env.Com env.tag env.S env.bound env.ck pk ctx noteSel := by
      cases hcl : choice.client <;> simp only [noteSel, hcl, ↓reduceIte, Bool.false_eq_true] <;>
        assumption
    cases hguard : spendAdmissible env.bound noteSel.bal noteSel.ref choice.debit
    · simp [ClientNote.toSim, hguard, runWith_norm, pmf_norm]
    · simp only [ClientNote.toSim, hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [runWith_norm, pmf_norm]
      peel_binds nfPrime rPrime
      simp only [← ProbOracleComp.eval_run_eq_evalWith]
      exact eval_spendQuery_sim_eq env pk ctx noteSel choice.debit nfPrime rPrime hsel hguard rfl
        _ _ (fun _ => pure false) _ (fun _ => pure false) _
        (fun _ => by simp [runWith_norm, pmf_norm]) (fun _ => rfl) fun resp hnext => by
        cases choice.client
        · simpa only [Bool.false_eq_true, ↓reduceIte, ClientNote.toSim] using
            ih (by omega) _ note1 resp.st hnext h1
        · simpa only [↓reduceIte, ClientNote.toSim] using
            ih (by omega) note0 _ resp.st h0 hnext

/-- Equivalence between `unlinkOracleProgram` under `simProofOracle` and `runSimProgram` at
`hop = 0`. -/
theorem unlinkOracleProgram_sim_eq [DecidableEq C] (b : Bool) :
    ProbComp.eval ((unlinkOracleProgram env.Com env.nfGen env.tag env.S env.bound adv true b
        env.ck).run (simProofOracle env.Com env.tag env.S env.bound env.sys env.ck)) =
      ProbComp.eval (runSimProgram env adv b 0) := by
  simp only [unlinkOracleProgram, runSimProgram, Nat.not_lt_zero, ↓reduceIte]
  simp only [runWith_norm, pmf_norm]
  peel_binds initOut
  cases hinit : decide (0 < initOut.t0) && decide (initOut.t0 < env.bound) &&
      decide (0 < initOut.t1) && decide (initOut.t1 < env.bound)
  · simp [runWith_norm, pmf_norm]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    obtain ⟨⟨⟨ht0pos, ht0ub⟩, ht1pos⟩, ht1ub⟩ := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hinit
    -- Couple client 0 and client 1 simulated issuance queries.
    peel_binds nf0 r0
    rw [bind_simProofOracle_valid env
      (issueValid_of_pos_lt env initOut.ctx initOut.t0 nf0 r0 ht0pos ht0ub)]
    peel_binds pi0
    simp only [runWith_norm, pmf_norm]
    peel_binds nf1 r1
    rw [bind_simProofOracle_valid env
      (issueValid_of_pos_lt env initOut.ctx initOut.t1 nf1 r1 ht1pos ht1ub)]
    peel_binds pi1
    simp only [runWith_norm, pmf_norm]
    peel_binds issResp
    rw [← ProbOracleComp.eval_run_eq_evalWith]
    exact eval_simGate env _ _ (pure false) _ (pure false) _
      (by simp [runWith_norm, pmf_norm]) fun hs0 hs1 =>
      preLoopOracle_sim_eq env adv initOut.pk initOut.ctx b preRounds (le_refl _) _ _ issResp.st
        ⟨rfl, ht0ub, Nat.zero_lt_of_lt ht0ub, hs0⟩ ⟨rfl, ht1ub, Nat.zero_lt_of_lt ht1ub, hs1⟩

/-! ### Final hybrid `G4` symmetry (challenge-bit independence) -/

/-- Skeleton of the challenge loop at the final hybrid `hop = 2 + preRounds + challengeSpends`,
sampling fresh `nf` on the fly at each spend without inspecting `balAct` or `balOther`. -/
private def challengeLoopG4Skeleton (pk : PK) (ctx : Context) (rem : ℕ)
    (hrem : rem ≤ challengeSpends) (balAct refAct balOther refOther : ℕ) (st : State) :
    ProbComp Bool :=
  match rem with
  | 0 => adv.guess st
  | rem' + 1 =>
    let j : Fin challengeSpends := ⟨challengeSpends - (rem' + 1), by omega⟩
    do
      let choice ← adv.chooseChallenge j st
      let okAct := spendAdmissible env.bound balAct refAct choice.debit
      let okOther := spendAdmissible env.bound balOther refOther choice.debit
      if !(okAct && okOther) then
        return false
      else
        let nfAct ← env.nfGen
        let rPrime ← env.Com.openSample
        let cPrime := env.Com.eval env.ck ⟨env.dummyNf, ctx, 0⟩ rPrime
        let pi ← env.sys.simulate env.ck (.spend ⟨pk, ctx, nfAct, choice.debit, cPrime⟩)
        let resp ← adv.finalizeChallenge j choice.st nfAct choice.debit cPrime pi
        if !(resp.refund < env.bound &&
            env.S.verify pk (env.tag cPrime resp.refund) resp.sig) then
          adv.guess resp.st
        else
          challengeLoopG4Skeleton pk ctx rem' (by omega)
            (balAct + refAct - choice.debit) resp.refund
            (balOther + refOther - choice.debit) resp.refund resp.st

/-- Symmetry of `challengeLoopG4Skeleton` under swapping the active and inactive client balances
`(bal0, ref0) ↔ (bal1, ref1)`. -/
private lemma challengeLoopG4Skeleton_symm (pk : PK) (ctx : Context) (rem : ℕ)
    (hrem : rem ≤ challengeSpends) (bal0 ref0 bal1 ref1 : ℕ) (st : State) :
    challengeLoopG4Skeleton env adv pk ctx rem hrem bal0 ref0 bal1 ref1 st =
      challengeLoopG4Skeleton env adv pk ctx rem hrem bal1 ref1 bal0 ref0 st := by
  induction rem generalizing bal0 ref0 bal1 ref1 st with
  | zero => rfl
  | succ rem' ih =>
    simp only [challengeLoopG4Skeleton]
    congr 1 with choice
    rw [Bool.and_comm (spendAdmissible env.bound bal0 ref0 choice.debit)]
    split_ifs
    · rfl
    · congr 1 with nfAct
      congr 1 with rPrime
      congr 1 with pi
      congr 1 with resp
      exact ite_congr rfl (fun _ => rfl) fun _ => ih (by omega) _ _ _ _ _

/-- Equivalence pulling fresh unused `nfAct` out to the front of `challengeLoopSim` at the final
hybrid `hop = 2 + preRounds + challengeSpends`. -/
private lemma challengeLoopSim_G4_eq_skeleton (pk : PK) (ctx : Context) (rem : ℕ)
    (hrem : rem ≤ challengeSpends) (balAct refAct balOther refOther : ℕ) (st : State) :
    ((ProbComp.eval env.nfGen).bind fun nfAct =>
      ProbComp.eval (challengeLoopSim env adv pk ctx (2 + preRounds + challengeSpends) rem
        hrem ⟨nfAct, balAct, refAct⟩ balOther refOther st)) =
      ProbComp.eval (challengeLoopG4Skeleton env adv pk ctx rem hrem balAct refAct balOther
        refOther st) := by
  induction rem generalizing balAct refAct balOther refOther st with
  | zero =>
    simp [challengeLoopSim, challengeLoopG4Skeleton, PMF.bind_const]
  | succ rem' ih =>
    have hlt : 2 + preRounds + (challengeSpends - (rem' + 1)) <
        2 + preRounds + challengeSpends := by omega
    simp only [challengeLoopSim, challengeLoopG4Skeleton, hlt, ↓reduceIte, pmf_norm]
    pmf_swap with choice
    split_ifs with hguard
    · simp [ProbComp.eval_pure, PMF.bind_const]
    · simp only [pmf_norm]
      pmf_swap with nfAct rPrime pi resp
      split_ifs with hfin
      · simp [PMF.bind_const]
      · exact ih (by omega) _ _ _ _ _

/-- Pre-challenge skeleton at the final hybrid `hop = 2 + preRounds + challengeSpends`. -/
private def preLoopG4Skeleton (pk : PK) (ctx : Context) (rem : ℕ) (hrem : rem ≤ preRounds)
    (bal0 ref0 bal1 ref1 : ℕ) (st : State) : ProbComp Bool :=
  match rem with
  | 0 => challengeLoopG4Skeleton env adv pk ctx challengeSpends (le_refl _)
      bal0 ref0 bal1 ref1 st
  | rem' + 1 =>
    let i : Fin preRounds := ⟨preRounds - (rem' + 1), by omega⟩
    do
      let choice ← adv.choosePre i st
      let balSel := if choice.client then bal1 else bal0
      let refSel := if choice.client then ref1 else ref0
      if !spendAdmissible env.bound balSel refSel choice.debit then
        return false
      else
        let nfSel ← env.nfGen
        let rPrime ← env.Com.openSample
        let cPrime := env.Com.eval env.ck ⟨env.dummyNf, ctx, 0⟩ rPrime
        let pi ← env.sys.simulate env.ck (.spend ⟨pk, ctx, nfSel, choice.debit, cPrime⟩)
        let resp ← adv.finalizePre i choice.st nfSel choice.debit cPrime pi
        if !(resp.refund < env.bound &&
            env.S.verify pk (env.tag cPrime resp.refund) resp.sig) then
          return false
        else
          let balNext := balSel + refSel - choice.debit
          let bal0' := if choice.client then bal0 else balNext
          let ref0' := if choice.client then ref0 else resp.refund
          let bal1' := if choice.client then balNext else bal1
          let ref1' := if choice.client then resp.refund else ref1
          preLoopG4Skeleton pk ctx rem' (by omega) bal0' ref0' bal1' ref1' resp.st

/-- Equivalence pulling both unused nullifiers `(nf0, nf1)` through `preLoopSim` at the final
hybrid `hop = 2 + preRounds + challengeSpends`, independently of `b`. -/
private lemma preLoopSim_G4_eq_skeleton (pk : PK) (ctx : Context) (b : Bool) (rem : ℕ)
    (hrem : rem ≤ preRounds) (bal0 ref0 bal1 ref1 : ℕ) (st : State) :
    ((ProbComp.eval env.nfGen).bind fun nf0 => (ProbComp.eval env.nfGen).bind fun nf1 =>
      ProbComp.eval (preLoopSim env adv pk ctx b (2 + preRounds + challengeSpends) rem hrem
        ⟨nf0, bal0, ref0⟩ ⟨nf1, bal1, ref1⟩ st)) =
      ProbComp.eval (preLoopG4Skeleton env adv pk ctx rem hrem bal0 ref0 bal1 ref1 st) := by
  induction rem generalizing bal0 ref0 bal1 ref1 st with
  | zero =>
    -- At the challenge transition, drop the inactive nullifier and apply `G4` symmetry when `b`.
    simp only [preLoopSim, preLoopG4Skeleton]
    cases b
    · simpa only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const] using
        challengeLoopSim_G4_eq_skeleton env adv pk ctx challengeSpends (le_refl _)
          bal0 ref0 bal1 ref1 st
    · simp only [↓reduceIte]
      rw [PMF.bind_const, challengeLoopSim_G4_eq_skeleton env adv pk ctx challengeSpends
        (le_refl _) bal1 ref1 bal0 ref0 st]
      exact congrArg ProbComp.eval (challengeLoopG4Skeleton_symm env adv pk ctx challengeSpends
        (le_refl _) bal1 ref1 bal0 ref0 st)
  | succ rem' ih =>
    -- Commute the selected client's nullifier draw into the active spend step.
    have hlt : 2 + (preRounds - (rem' + 1)) < 2 + preRounds + challengeSpends := by omega
    simp only [preLoopSim, preLoopG4Skeleton, hlt, ↓reduceIte, pmf_norm]
    pmf_swap with choice
    cases choice.client
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases spendAdmissible env.bound bal0 ref0 choice.debit
      · simp [ProbComp.eval_pure, PMF.bind_const]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
        pmf_swap with nf0 rPrime pi resp
        split_ifs
        · simp [ProbComp.eval_pure, PMF.bind_const]
        · rw [PMF.bind_comm]
          exact ih (by omega) _ _ _ _ _
    · simp only [↓reduceIte]
      cases spendAdmissible env.bound bal1 ref1 choice.debit
      · simp [ProbComp.eval_pure, PMF.bind_const]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
        rw [PMF.bind_comm]
        pmf_swap with nf1 rPrime pi resp
        split_ifs
        · simp [ProbComp.eval_pure, PMF.bind_const]
        · exact ih (by omega) _ _ _ _ _

/-- At the final hybrid `hop = 2 + preRounds + challengeSpends` (`G4`), the two challenge-bit
worlds are identically distributed (`G4 false = G4 true`). -/
theorem g4_false_eq_true :
    ProbComp.eval (runSimProgram env adv false (2 + preRounds + challengeSpends)) =
      ProbComp.eval (runSimProgram env adv true (2 + preRounds + challengeSpends)) := by
  -- Reduce both challenge-bit worlds to the same bit-independent `G4` skeleton.
  have heq (b : Bool) :
      ProbComp.eval (runSimProgram env adv b (2 + preRounds + challengeSpends)) =
      ProbComp.eval (do
        let initOut ← adv.init env.ck
        if !(0 < initOut.t0 && initOut.t0 < env.bound &&
            0 < initOut.t1 && initOut.t1 < env.bound) then
          return false
        else
          let dummyMsg : CommitMsg Nullifier Context := ⟨env.dummyNf, initOut.ctx, 0⟩
          let r0 ← env.Com.openSample
          let c0 := env.Com.eval env.ck dummyMsg r0
          let pi0 ← env.sys.simulate env.ck (.issue ⟨initOut.ctx, c0, initOut.t0⟩)
          let r1 ← env.Com.openSample
          let c1 := env.Com.eval env.ck dummyMsg r1
          let pi1 ← env.sys.simulate env.ck (.issue ⟨initOut.ctx, c1, initOut.t1⟩)
          let issResp ← adv.issue initOut.st c0 pi0 c1 pi1
          if !(env.S.verify initOut.pk (env.tag c0 0) issResp.s0 &&
              env.S.verify initOut.pk (env.tag c1 0) issResp.s1) then
            return false
          else
            preLoopG4Skeleton env adv initOut.pk initOut.ctx preRounds (le_refl _)
              initOut.t0 0 initOut.t1 0 issResp.st) := by
    have h0 : 0 < 2 + preRounds + challengeSpends := by omega
    have h1 : 1 < 2 + preRounds + challengeSpends := by omega
    simp only [runSimProgram, h0, h1, ↓reduceIte, pmf_norm]
    peel_binds initOut
    split_ifs
    · rfl
    · simp only [pmf_norm]
      pmf_swap with r0 pi0 r1 pi1 issResp
      split_ifs
      · simp [ProbComp.eval_pure, PMF.bind_const]
      · exact preLoopSim_G4_eq_skeleton env adv initOut.pk initOut.ctx b preRounds (le_refl _)
          initOut.t0 0 initOut.t1 0 issResp.st
  rw [heq false, heq true]

end SimLoops

end Cslib.Crypto.AnonymousToken.Unlinkability
