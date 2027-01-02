/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Simulator loops and post-commitment resumption for `unlinkHidingReductionWord`

Defines and certifies the unified word-level simulator pre-challenge and challenge spend loops
(`isChal = false` for pre-challenge, `isChal = true` for challenge) together with post-commitment
continuation resumption (`resumeAfterComWord`), and exports the shared loop state, step, and
size-bound interface consumed by `HidingReduction`.

## Implementation notes

- **Unified phase loop:** Pre-challenge (`isChal = false`) and challenge (`isChal = true`) spend
  loops share one state record (`WordSimLoopState`), argument record (`WordSimLoopArgs`), and step
  tail (`simLoopStepAfterOpen`), bridged at the phase boundary by `WordSimLoopArgs.toChalArgs`.
- **Structured loop invariants:** Componentwise note bounds (`SimNoteWithin`), inductive loop-state
  bounds (`SimLoopWithin`), single-step spend bounds (`SimLoopStepBounds`), and the full per-input
  invariant (`SimLoopSpendInvariant`) are packaged as `Prop`-valued structures with named fields so
  both `SimLoops` and `HidingReduction` avoid positional conjunction projections.
- **Normal forms:** Law-equivalence proofs normalize `ProbComp.eval` / `PMF` compositions with
  `pmf_norm` and `peel_binds`, bit-length bounds with `enc_len`, and uniform strict-PPT
  certificates with `realize_ppt` and `fun_prop`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section SimLoops

/-! ### 1. Unified simulator loop states, arguments, and step -/

/-- Unified word-level simulator loop state for both pre-challenge (`isChal = false`) and
challenge-spend (`isChal = true`) phases. In pre-challenge mode `note0` and `note1` track client `0`
and client `1` notes and `round = i`; in challenge mode `note0` tracks the active challenge note,
`note1` tracks `⟨[], balOther, refOther⟩` on the opposite branch, and `round = j`. -/
structure WordSimLoopState where
  /-- Issuer public signature verification key `pk`. -/
  pk : List Bool
  /-- Context `ctx`. -/
  ctx : List Bool
  /-- Client `0` simulated note (pre-challenge) or active challenge note (challenge phase). -/
  note0 : SimNote (List Bool)
  /-- Client `1` simulated note (pre-challenge) or opposite-branch `(balOther, refOther)` pair
  with empty nullifier (challenge phase). -/
  note1 : SimNote (List Bool)
  /-- Adversary state word `st`. -/
  st : List Bool
  /-- Zero-based round index (`i` in pre-challenge, `j` in challenge; unary). -/
  round : ℕ

/-- Word encoding of `WordSimLoopState`. -/
enc_structure encWordSimLoopState : WordSimLoopState where
  pk : encBits, ctx : encBits, note0 : encSimNote, note1 : encSimNote, st : encBits,
  round : encUnary

attribute [fun_prop] encWordSimLoopState_pk_polyTime encWordSimLoopState_ctx_polyTime
  encWordSimLoopState_note0_polyTime encWordSimLoopState_note1_polyTime
  encWordSimLoopState_st_polyTime encWordSimLoopState_round_polyTime
  encWordSimLoopState_mk_polyTime

/-- Captured inputs for the unified word-level simulator pre-challenge and challenge loops. -/
structure WordSimLoopArgs where
  /-- Security parameter `n` (unary). -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Sampled dummy nullifier `dummyNf`. -/
  dummyNf : List Bool
  /-- Challenge bit `b` (used when transitioning from pre-challenge to challenge phase). -/
  b : Bool
  /-- Commitment replacement cutoff slot `cutoff` (unary). -/
  cutoff : ℕ
  /-- Remaining iterations `rem` (unary). -/
  rem : ℕ
  /-- Initial simulator loop state. -/
  init : WordSimLoopState

/-- Word encoding of `WordSimLoopArgs`. -/
enc_structure encWordSimLoopArgs : WordSimLoopArgs where
  n : encUnary, ck : encBits, dummyNf : encBits, b : encBool, cutoff : encUnary, rem : encUnary,
  init : encWordSimLoopState

attribute [fun_prop] encWordSimLoopArgs_n_polyTime encWordSimLoopArgs_ck_polyTime
  encWordSimLoopArgs_dummyNf_polyTime encWordSimLoopArgs_b_polyTime
  encWordSimLoopArgs_cutoff_polyTime encWordSimLoopArgs_rem_polyTime
  encWordSimLoopArgs_init_polyTime encWordSimLoopArgs_mk_polyTime

/-- Transition from the end of the pre-challenge phase to round zero of the challenge phase,
selecting the active note with `a.b` and recording the opposite note's `(bal, ref)` in `note1`. -/
@[expose] def WordSimLoopArgs.toChalArgs (a : WordSimLoopArgs) (remaining : ℕ)
    (s : WordSimLoopState) : WordSimLoopArgs :=
  let active := if a.b then s.note1 else s.note0
  let other := if a.b then s.note0 else s.note1
  { n := a.n, ck := a.ck, dummyNf := a.dummyNf, b := false, cutoff := a.cutoff, rem := remaining,
    init := ⟨s.pk, s.ctx, active, ⟨[], other.bal, other.ref⟩, s.st, 0⟩ }

/-- Context passed into `simLoopStepAfterOpen` after sampling `nfPrime` and `rPrime`. -/
structure WordSimLoopCtx where
  /-- Loop arguments `(n, ck, dummyNf, b, cutoff, rem, init)`. -/
  args : WordSimLoopArgs
  /-- Active simulator loop state. -/
  state : WordSimLoopState
  /-- Decoded spend choice `(client, debit, st)` (with `client = false` in challenge mode). -/
  choice : PreSpendChoice (List Bool)
  /-- Sampled fresh nullifier `nfPrime`. -/
  nfPrime : List Bool
  /-- Sampled commitment opening randomness `rPrime`. -/
  rPrime : List Bool

/-- Word encoding of `WordSimLoopCtx`. -/
enc_structure encWordSimLoopCtx : WordSimLoopCtx where
  args : encWordSimLoopArgs, state : encWordSimLoopState, choice : encPreSpendChoice,
  nfPrime : encBits, rPrime : encBits

attribute [fun_prop] encWordSimLoopCtx_args_polyTime encWordSimLoopCtx_state_polyTime
  encWordSimLoopCtx_choice_polyTime encWordSimLoopCtx_nfPrime_polyTime
  encWordSimLoopCtx_rPrime_polyTime encWordSimLoopCtx_mk_polyTime

/-- Typed simulator environment induced by word-level protocol components at security parameter `n`
and setup pair `(ck, dummyNf)`. -/
abbrev wordSimEnv (Com : WordOpeningCommitment)
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool)) (n : ℕ)
    (ck dummyNf : List Bool) :
    SimEnv (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) :=
  ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck, dummyNf⟩

section LoopDefs

variable (isChal : Bool) (preRounds : ℕ → ℕ)
  (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
  (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)

/-- Unified tail step of the simulator spend loop after sampling `nfPrime` and `rPrime`
(`isChal = false` for pre-challenge, `isChal = true` for challenge). -/
@[expose] noncomputable def simLoopStepAfterOpen (adv : WordUnlinkAdversary)
    (c : WordSimLoopCtx) : ProbComp (WordSimLoopState ⊕ Bool) := do
  let a := c.args
  let s := c.state
  let choice := c.choice
  let sel1 := !isChal && choice.client
  let noteSel := if sel1 then s.note1 else s.note0
  let tPrime := noteSel.bal + noteSel.ref - choice.debit
  let idx := 2 + (if isChal then preRounds a.n else 0) + s.round
  let msg : CommitMsg (List Bool) (List Bool) :=
    if idx < a.cutoff then ⟨a.dummyNf, s.ctx, 0⟩ else ⟨c.nfPrime, s.ctx, tPrime⟩
  let cPrime := Com.eval a.n a.ck (encCommitMsg msg) c.rPrime
  let stmtWord := encProofStatement
    (.spend ⟨s.pk, s.ctx, noteSel.nf, choice.debit, cPrime⟩)
  let pi ← sys.simulate a.n a.ck stmtWord
  let finComp :=
    if isChal then
      adv.finalizeChallenge a.n s.round choice.st noteSel.nf choice.debit cPrime pi
    else
      adv.finalizePre a.n s.round choice.st noteSel.nf choice.debit cPrime pi
  let rawResp ← finComp
  let resp := spendRespDecoder.decode rawResp
  if !(resp.refund < bound a.n && S.verify s.pk (tag a.n cPrime resp.refund) resp.sig) then
    if isChal then
      let g ← adv.guess a.n resp.st
      return .inr g
    else
      return .inr false
  else
    let noteUpdated : SimNote (List Bool) := ⟨c.nfPrime, tPrime, resp.refund⟩
    let note0' := if sel1 then s.note0 else noteUpdated
    let note1' :=
      if isChal then
        ⟨[], s.note1.bal + s.note1.ref - choice.debit, resp.refund⟩
      else if choice.client then noteUpdated else s.note1
    return .inl {
      pk := s.pk, ctx := s.ctx, note0 := note0', note1 := note1',
      st := resp.st, round := s.round + 1
    }

private theorem mem_support_simLoopStepAfterOpen_inl (adv : WordUnlinkAdversary)
    (c : WordSimLoopCtx) (nextSt : WordSimLoopState)
    (hmem : Sum.inl nextSt ∈ (ProbComp.eval
      (simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv c)).support) :
    let sel1 := !isChal && c.choice.client
    let noteSel := if sel1 then c.state.note1 else c.state.note0
    let tPrime := noteSel.bal + noteSel.ref - c.choice.debit
    let idx := 2 + (if isChal then preRounds c.args.n else 0) + c.state.round
    let cPrime := Com.eval c.args.n c.args.ck (encCommitMsg
      (if idx < c.args.cutoff then ⟨c.args.dummyNf, c.state.ctx, 0⟩
      else ⟨c.nfPrime, c.state.ctx, tPrime⟩)) c.rPrime
    ∃ pi rawResp,
      pi ∈ (ProbComp.eval (sys.simulate c.args.n c.args.ck (encProofStatement
        (.spend ⟨c.state.pk, c.state.ctx, noteSel.nf, c.choice.debit, cPrime⟩)))).support ∧
      rawResp ∈ (ProbComp.eval (if isChal then
          adv.finalizeChallenge c.args.n c.state.round c.choice.st noteSel.nf c.choice.debit
            cPrime pi
        else
          adv.finalizePre c.args.n c.state.round c.choice.st noteSel.nf c.choice.debit
            cPrime pi)).support ∧
      (spendRespDecoder.decode rawResp).refund < bound c.args.n ∧
      nextSt = {
        pk := c.state.pk
        ctx := c.state.ctx
        note0 := if sel1 then c.state.note0
          else ⟨c.nfPrime, tPrime, (spendRespDecoder.decode rawResp).refund⟩
        note1 := if isChal then
            ⟨[], c.state.note1.bal + c.state.note1.ref - c.choice.debit,
              (spendRespDecoder.decode rawResp).refund⟩
          else if c.choice.client then
            ⟨c.nfPrime, tPrime, (spendRespDecoder.decode rawResp).refund⟩
          else c.state.note1
        st := (spendRespDecoder.decode rawResp).st
        round := c.state.round + 1
      } := by
  intro sel1 noteSel tPrime idx cPrime
  simp only [simLoopStepAfterOpen, pmf_norm, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨pi, hpi, rawResp, hraw, hres⟩
  cases hok : (spendRespDecoder.decode rawResp).refund < bound c.args.n &&
      S.verify c.state.pk (tag c.args.n cPrime (spendRespDecoder.decode rawResp).refund)
        (spendRespDecoder.decode rawResp).sig
  · dsimp only [cPrime, idx, tPrime, noteSel, sel1] at hok hres
    simp only [hok, Bool.not_false, ↓reduceIte] at hres
    cases isChal <;> simp [pmf_norm] at hres
  · dsimp only [cPrime, idx, tPrime, noteSel, sel1] at hok hpi hraw hres ⊢
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
    simp only [pmf_norm, PMF.mem_support_pure_iff, Sum.inl.injEq] at hres
    exact ⟨pi, rawResp, hpi, hraw, of_decide_eq_true ((Bool.and_eq_true _ _).mp hok).1, hres⟩

/-- `simLoopStepAfterOpen` is uniform strict PPT for both pre-challenge and challenge modes. -/
theorem isPPTOn_simLoopStepAfterOpen
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimLoopCtx (encSum encWordSimLoopState encBool)
      (simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv) := by
  cases isChal <;> realize_ppt [simLoopStepAfterOpen]

variable (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)

/-- One step body of the unified simulator loop on active state `s`. -/
private noncomputable def simLoopStepBody (a : WordSimLoopArgs) (s : WordSimLoopState) :
    ProbComp (WordSimLoopState ⊕ Bool) := do
  let chooseComp :=
    if isChal then adv.chooseChallenge a.n s.round s.st
    else adv.choosePre a.n s.round s.st
  let rawChoice ← chooseComp
  let choice : PreSpendChoice (List Bool) :=
    if isChal then
      let c := challengeChoiceDecoder.decode rawChoice
      ⟨false, c.debit, c.st⟩
    else
      preSpendChoiceDecoder.decode rawChoice
  let noteSel := if !isChal && choice.client then s.note1 else s.note0
  let ok := spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit &&
    (!isChal || spendAdmissible (bound a.n) s.note1.bal s.note1.ref choice.debit)
  if !ok then
    return .inr false
  else
    let nfPrime ← nfGen a.n
    let rPrime ← Com.openSample a.n
    simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv ⟨a, s, choice, nfPrime, rPrime⟩

/-- Iteration step of the unified simulator loop on `WordSimLoopState ⊕ Bool`. -/
private noncomputable def simLoopStepWord (a : WordSimLoopArgs) :
    WordSimLoopState ⊕ Bool → ProbComp (WordSimLoopState ⊕ Bool)
  | .inr g => return .inr g
  | .inl s => simLoopStepBody isChal preRounds Com tag S bound sys nfGen adv a s

/-- Run the unified simulator loop for `a.rem` steps and hand any surviving final state to
`finish`. -/
private noncomputable def runSimLoopWord
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp Bool)
    (a : WordSimLoopArgs) : ProbComp Bool := do
  let res ← OracleComp.iterate a.rem
    (simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv a) (.inl a.init)
  match res with
  | .inr g => return g
  | .inl s => finish a s

end LoopDefs

section LoopRunners

variable (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
  (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
  (nfGen : ℕ → ProbComp (List Bool)) (preRounds : ℕ → ℕ)

/-- Standalone word-level simulator challenge loop matching `challengeLoopSim`. -/
private noncomputable def runSimChalLoopWord (adv : WordUnlinkAdversary)
    (a : WordSimLoopArgs) : ProbComp Bool :=
  runSimLoopWord true preRounds Com tag S bound sys nfGen adv (fun a s => adv.guess a.n s.st) a

/-- Standalone word-level simulator pre-challenge loop followed by `runSimChalLoopWord`. -/
private noncomputable def runSimPreLoopWord (challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (a : WordSimLoopArgs) : ProbComp Bool :=
  runSimLoopWord false preRounds Com tag S bound sys nfGen adv
    (fun a s => runSimChalLoopWord Com tag S bound sys nfGen preRounds adv
      (a.toChalArgs (challengeSpends a.n) s)) a

end LoopRunners

/-! ### 2. Spend-step length bounds and loop invariant -/

/-- Encoded bit-length bound for a zero-balance dummy commitment message `⟨nf, ctx, 0⟩`. -/
theorem length_encCommitMsg_zero_le (nf ctx : List Bool) :
    (encCommitMsg ⟨nf, ctx, 0⟩).length ≤ 2 * nf.length + 2 * ctx.length + 4 := by
  have h0 : (encNat 0).length ≤ 1 := by simp [encNat_apply]
  have h1 := length_encCommitMsg_le nf ctx 0
  omega

private theorem length_encCommitMsg_ite_le {dummyNf nfPrime ctx : List Bool}
    {ctxLen nfCap bndBitsL tPrime : ℕ} (p : Prop) [Decidable p]
    (hctx : ctx.length = ctxLen) (hdn : dummyNf.length ≤ nfCap)
    (hnfP : nfPrime.length ≤ nfCap) (htP : (encNat tPrime).length ≤ bndBitsL) :
    (encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩ else ⟨nfPrime, ctx, tPrime⟩)).length ≤
      2 * nfCap + 2 * ctxLen + bndBitsL + 4 := by
  split_ifs
  · have h1 := length_encCommitMsg_zero_le dummyNf ctx
    omega
  · have h1 := length_encCommitMsg_le nfPrime ctx tPrime
    omega

private def simComMax (ceval deval n ckLen nfCap ctxLen bndBitsL openL : ℕ) : ℕ :=
  ceval * (2 * n + 2 * ckLen + 4 * nfCap + 4 * ctxLen + 2 * bndBitsL + openL + 12) ^ deval

private def simQMax (pkLen ctxLen nfCap bndBitsL comMax : ℕ) : ℕ :=
  2 * pkLen + 2 * ctxLen + 2 * nfCap + 2 * bndBitsL + comMax + 14

private def simPiMax (cpi dpi n ckLen qMax : ℕ) : ℕ :=
  cpi * (2 * n + 2 * ckLen + 2 * qMax + 4) ^ dpi

private def simSpendGrowth (ceval deval cpi dpi cg dg n ckLen pkLen ctxLen roundMax nfCap
    bndBitsL openL : ℕ) : ℕ :=
  let comMax := simComMax ceval deval n ckLen nfCap ctxLen bndBitsL openL
  let qMax := simQMax pkLen ctxLen nfCap bndBitsL comMax
  let piMax := simPiMax cpi dpi n ckLen qMax
  spendStepMax cg dg n roundMax nfCap bndBitsL comMax piMax

private theorem simSpend_choice_bounds
    {cnf dnf cb db cg dg n nfCap bal ref debit roundIdx roundMax idx rem initStLen
      stepMax : ℕ}
    {nfPrime st choiceSt : List Bool} {bound : ℕ → ℕ}
    (hnfPLen_raw : nfPrime.length ≤ cnf * ((encUnary n).length + 1) ^ dnf)
    (hnfL_le : cnf * (n + 1) ^ dnf ≤ nfCap)
    (hbnd_raw : (encNat (bound n)).length ≤ cb * ((encUnary n).length + 1) ^ db)
    (hok : spendAdmissible (bound n) bal ref debit = true)
    (hchg_raw : choiceSt.length ≤ st.length + cg * (n + roundIdx + 1) ^ dg)
    (hround : roundIdx ≤ roundMax) (hidx : idx < rem)
    (hst : st.length ≤ initStLen + idx * stepMax)
    (hstep : cg * (n + roundMax + 1) ^ dg ≤ stepMax) :
    nfPrime.length ≤ nfCap ∧
    (encNat (bal + ref - debit)).length ≤ cb * (n + 1) ^ db ∧
    (encNat debit).length ≤ cb * (n + 1) ^ db ∧
    choiceSt.length ≤ initStLen + rem * stepMax := by
  simp only [encUnary_apply, List.length_replicate] at hnfPLen_raw hbnd_raw
  simp only [spendAdmissible, decide_eq_true_eq] at hok
  obtain ⟨hdeb_lt, _, ht_lt⟩ := hok
  have hmul : cg * (n + roundIdx + 1) ^ dg ≤ stepMax :=
    (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)).trans hstep
  have hrem : idx * stepMax + stepMax ≤ rem * stepMax := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right stepMax hidx
  exact ⟨hnfPLen_raw.trans hnfL_le, (length_encNat_mono ht_lt.le).trans hbnd_raw,
    (length_encNat_mono hdeb_lt.le).trans hbnd_raw, by omega⟩

private theorem simStep_iteCommit_bounds
    {copen dopen cb db ceval deval cpi dpi cg dg n ckLen pkLen ctxLen nfCap openL
      roundMax idx initStLen roundIdx debit refund tPrime : ℕ}
    {ck pk ctx nf dummyNf nfPrime rPrime pi choiceSt respSt st : List Bool}
    {Com : WordOpeningCommitment} {bound : ℕ → ℕ}
    (p : Prop) [Decidable p]
    (hrP_raw : rPrime.length ≤ copen * ((encUnary n).length + 1) ^ dopen)
    (hopen_le : copen * (n + 1) ^ dopen ≤ openL)
    (hbnd_raw : (encNat (bound n)).length ≤ cb * ((encUnary n).length + 1) ^ db)
    (href_lt : refund < bound n)
    (hdn : dummyNf.length ≤ nfCap) (hnfP : nfPrime.length ≤ nfCap)
    (htP : (encNat tPrime).length ≤ cb * (n + 1) ^ db)
    (hdeb : (encNat debit).length ≤ cb * (n + 1) ^ db)
    (hck : ck.length = ckLen) (hpk : pk.length = pkLen) (hctx : ctx.length = ctxLen)
    (hnf : nf.length ≤ nfCap) (hround : roundIdx ≤ roundMax)
    (hst : st.length ≤ initStLen + idx *
      simSpendGrowth ceval deval cpi dpi cg dg n ckLen pkLen ctxLen roundMax nfCap
        (cb * (n + 1) ^ db) openL)
    (hevalBound :
      (Com.eval n ck (encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩
        else ⟨nfPrime, ctx, tPrime⟩)) rPrime).length ≤
      ceval * ((encProd encUnary (encProd encBits (encProd encBits encBits))
        (n, ck, encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩ else ⟨nfPrime, ctx, tPrime⟩),
          rPrime)).length + 1) ^ deval)
    (hpiBound : pi.length ≤
      cpi * ((encProd encUnary (encProd encBits encBits)
        (n, ck, encProofStatement (.spend ⟨pk, ctx, nf, debit,
          Com.eval n ck (encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩
            else ⟨nfPrime, ctx, tPrime⟩)) rPrime⟩))).length + 1) ^ dpi)
    (hchg : choiceSt.length ≤ st.length + cg * (n + roundIdx + 1) ^ dg)
    (hfin : respSt.length ≤ choiceSt.length +
      cg * (n + roundIdx + nf.length + (encNat debit).length +
        (Com.eval n ck (encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩
          else ⟨nfPrime, ctx, tPrime⟩)) rPrime).length + pi.length + 1) ^ dg) :
    (encNat refund).length ≤ cb * (n + 1) ^ db ∧
    respSt.length ≤ initStLen + (idx + 1) *
      simSpendGrowth ceval deval cpi dpi cg dg n ckLen pkLen ctxLen roundMax nfCap
        (cb * (n + 1) ^ db) openL := by
  simp only [encUnary_apply, List.length_replicate] at hrP_raw hbnd_raw
  let bndBitsL := cb * (n + 1) ^ db
  let mPrime := encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩ else ⟨nfPrime, ctx, tPrime⟩)
  let cPrime := Com.eval n ck mPrime rPrime
  let comMax := simComMax ceval deval n ckLen nfCap ctxLen bndBitsL openL
  let qMax := simQMax pkLen ctxLen nfCap bndBitsL comMax
  let piMax := simPiMax cpi dpi n ckLen qMax
  let stepMax := spendStepMax cg dg n roundMax nfCap bndBitsL comMax piMax
  -- Bound commitment `cPrime`, spend statement `stmtWord`, and simulated proof `pi`.
  have hrP_len := hrP_raw.trans hopen_le
  have hmLen := length_encCommitMsg_ite_le p hctx hdn hnfP htP
  have hcPrime : cPrime.length ≤ comMax := hevalBound.trans
    (Nat.mul_le_mul_left ceval (Nat.pow_le_pow_left (by
      dsimp only [mPrime, bndBitsL] at hmLen ⊢
      enc_len) deval))
  have hstmt : (encProofStatement (.spend ⟨pk, ctx, nf, debit, cPrime⟩)).length ≤ qMax := by
    enc_len [encProofStatement, encOfEquiv_apply, proofStatementEquivSum, Equiv.coe_fn_mk,
      encSpendStmt_apply, qMax, simQMax]
  have hpi : pi.length ≤ piMax := hpiBound.trans
    (Nat.mul_le_mul_left cpi (Nat.pow_le_pow_left (by
      dsimp only [cPrime, mPrime] at hstmt ⊢
      enc_len) dpi))
  -- Combine adversary choose-stage and finalize-stage state growth into `stepMax`.
  have hchgLe : choiceSt.length ≤ st.length + cg * (n + roundMax + 1) ^ dg :=
    hchg.trans (by gcongr)
  have hfinLe : respSt.length ≤ choiceSt.length +
      cg * (n + roundMax + nfCap + bndBitsL + comMax + piMax + 1) ^ dg :=
    hfin.trans (by gcongr)
  refine ⟨(length_encNat_mono href_lt.le).trans hbnd_raw, ?_⟩
  have h1 : respSt.length ≤ st.length + stepMax := by
    dsimp only [stepMax, spendStepMax]
    omega
  rw [Nat.add_one_mul, ← Nat.add_assoc]
  exact h1.trans (Nat.add_le_add_right hst stepMax)

/-- Componentwise length bounds on a simulated note `(nf, bal, ref)`. -/
structure SimNoteWithin (nfCap balCap refCap : ℕ) (note : SimNote (List Bool)) : Prop where
  /-- Nullifier bit-length is at most `nfCap`. -/
  nf_le : note.nf.length ≤ nfCap
  /-- Binary-encoded note balance length is at most `balCap`. -/
  bal_le : (encNat note.bal).length ≤ balCap
  /-- Binary-encoded note refund length is at most `refCap`. -/
  ref_le : (encNat note.ref).length ≤ refCap

/-- Encoded bit-length bound for a `SimNote` satisfying `SimNoteWithin`. -/
theorem SimNoteWithin.length_encSimNote_le {nfCap balCap refCap : ℕ} {note : SimNote (List Bool)}
    (hnote : SimNoteWithin nfCap balCap refCap note) :
    (encSimNote note).length ≤ 2 * nfCap + 2 * balCap + refCap + 2 := by
  obtain ⟨hnf, hbal, href⟩ := hnote
  enc_len [encSimNote_apply]

/-- Unary polynomial-time size bounds on note fields and per-spend adversary state growth. -/
structure SimLoopBounds {A : Type} (input : A ↪ List Bool) where
  /-- Cap on nullifier bit-length. -/
  nf : A → ℕ
  /-- Cap on binary-encoded note balance length. -/
  bal : A → ℕ
  /-- Cap on binary-encoded note refund length. -/
  ref : A → ℕ
  /-- Additive per-round adversary state-word growth cap. -/
  step : A → ℕ
  /-- Polynomial-time computability of `nf` in unary. -/
  nf_poly : ComputableInPolyTime nf input encUnary
  /-- Polynomial-time computability of `bal` in unary. -/
  bal_poly : ComputableInPolyTime bal input encUnary
  /-- Polynomial-time computability of `ref` in unary. -/
  ref_poly : ComputableInPolyTime ref input encUnary
  /-- Polynomial-time computability of `step` in unary. -/
  step_poly : ComputableInPolyTime step input encUnary

attribute [fun_prop] SimLoopBounds.nf_poly SimLoopBounds.bal_poly
  SimLoopBounds.ref_poly SimLoopBounds.step_poly

/-- Encoded `SimNote` size cap derived from `SimLoopBounds`. -/
@[expose] def SimLoopBounds.noteSize {A : Type} {input : A ↪ List Bool}
    (caps : SimLoopBounds input) (a : A) : ℕ :=
  2 * caps.nf a + 2 * caps.bal a + caps.ref a + 2

private def simLoopNfCap (cnf dnf : ℕ) (a : WordSimLoopArgs) : ℕ :=
  max (max (max a.init.note0.nf.length a.init.note1.nf.length) a.dummyNf.length)
    (cnf * (a.n + 1) ^ dnf)

private def simLoopBalCap (cb db : ℕ) (a : WordSimLoopArgs) : ℕ :=
  max (max (encNat a.init.note0.bal).length (encNat a.init.note1.bal).length)
    (cb * (a.n + 1) ^ db)

private def simLoopRefCap (cb db : ℕ) (a : WordSimLoopArgs) : ℕ :=
  max (max (encNat a.init.note0.ref).length (encNat a.init.note1.ref).length)
    (cb * (a.n + 1) ^ db)

private def simLoopBounds (cnf dnf copen dopen cb db ceval deval cpi dpi cg dg : ℕ) :
    SimLoopBounds encWordSimLoopArgs where
  nf := simLoopNfCap cnf dnf
  nf_poly := by
    unfold simLoopNfCap
    fun_prop
  bal := simLoopBalCap cb db
  bal_poly := by
    unfold simLoopBalCap
    fun_prop
  ref := simLoopRefCap cb db
  ref_poly := by
    unfold simLoopRefCap
    fun_prop
  step := fun a => simSpendGrowth ceval deval cpi dpi cg dg a.n a.ck.length a.init.pk.length
    a.init.ctx.length (a.init.round + a.rem) (simLoopNfCap cnf dnf a)
    (cb * (a.n + 1) ^ db) (copen * (a.n + 1) ^ dopen)
  step_poly := by
    unfold simSpendGrowth simLoopNfCap spendStepMax simPiMax simQMax simComMax
    fun_prop

/-- Inductive loop invariant on `WordSimLoopState` after `idx` iterations. -/
structure SimLoopWithin (caps : SimLoopBounds encWordSimLoopArgs) (a : WordSimLoopArgs)
    (idx : ℕ) (s : WordSimLoopState) : Prop where
  /-- Issuer public key matches `a.init.pk`. -/
  pk_eq : s.pk = a.init.pk
  /-- Context word matches `a.init.ctx`. -/
  ctx_eq : s.ctx = a.init.ctx
  /-- Round index advances by `idx` from `a.init.round`. -/
  round_eq : s.round = a.init.round + idx
  /-- First note satisfies the componentwise length caps. -/
  note0_within : SimNoteWithin (caps.nf a) (caps.bal a) (caps.ref a) s.note0
  /-- Second note satisfies the componentwise length caps. -/
  note1_within : SimNoteWithin (caps.nf a) (caps.bal a) (caps.ref a) s.note1
  /-- Adversary state word grows by at most `caps.step a` per iteration. -/
  st_le : s.st.length ≤ a.init.st.length + idx * caps.step a

/-- Uniform unary bit-length cap on any `WordSimLoopState` satisfying `SimLoopWithin`. -/
@[expose] def simLoopStateSize (caps : SimLoopBounds encWordSimLoopArgs)
    (a : WordSimLoopArgs) : ℕ :=
  2 * a.init.pk.length + 2 * a.init.ctx.length + 4 * caps.noteSize a +
    2 * (a.init.st.length + a.rem * caps.step a) + (a.init.round + a.rem) + 5

/-- Every state satisfying `SimLoopWithin` for `idx ≤ a.rem` has encoded length bounded by
`simLoopStateSize`. -/
theorem SimLoopWithin.length_le {caps : SimLoopBounds encWordSimLoopArgs} {idx : ℕ}
    {a : WordSimLoopArgs} {s : WordSimLoopState} (hs : SimLoopWithin caps a idx s)
    (hidx : idx ≤ a.rem) :
    (encWordSimLoopState s).length ≤ simLoopStateSize caps a := by
  obtain ⟨hpk, hctx, hround, hn0, hn1, hst⟩ := hs
  have hsn0 : (encSimNote s.note0).length ≤ caps.noteSize a := hn0.length_encSimNote_le
  have hsn1 : (encSimNote s.note1).length ≤ caps.noteSize a := hn1.length_encSimNote_le
  have hr' : s.round ≤ a.init.round + a.rem := by omega
  have hst' : s.st.length ≤ a.init.st.length + a.rem * caps.step a :=
    hst.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hidx) _)
  enc_len [encWordSimLoopState_apply, simLoopStateSize, hpk, hctx]

/-- Single-step spend bounds obtained after sampling a fresh nullifier `nfPrime`, bundling the
encoded sizes of the updated spend payload and preservation of `SimLoopWithin` across
`simLoopStepAfterOpen`. -/
structure SimLoopStepBounds (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (adv : WordUnlinkAdversary) (caps : SimLoopBounds encWordSimLoopArgs)
    (a : WordSimLoopArgs) (idx : ℕ) (s : WordSimLoopState)
    (choice : PreSpendChoice (List Bool)) (nfPrime : List Bool) : Prop where
  /-- Fresh nullifier length is bounded by `caps.nf a`. -/
  nfPrime_le : nfPrime.length ≤ caps.nf a
  /-- Updated remaining balance length is bounded by `caps.bal a`. -/
  tPrime_le :
    (encNat ((if !isChal && choice.client then s.note1 else s.note0).bal +
      (if !isChal && choice.client then s.note1 else s.note0).ref - choice.debit)).length ≤
      caps.bal a
  /-- Encoded debit length is bounded by `caps.bal a`. -/
  debit_le : (encNat choice.debit).length ≤ caps.bal a
  /-- Choose-stage adversary state length stays within the total loop budget. -/
  choiceSt_le : choice.st.length ≤ a.init.st.length + a.rem * caps.step a
  /-- Any surviving post-open state satisfies `SimLoopWithin` at iteration `idx + 1`. -/
  next_within :
    ∀ rPrime ∈ (ProbComp.eval (Com.openSample a.n)).support, ∀ nextSt,
      Sum.inl nextSt ∈ (ProbComp.eval
        (simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv
          ⟨a, s, choice, nfPrime, rPrime⟩)).support →
      SimLoopWithin caps a (idx + 1) nextSt

/-- Per-input loop invariant witness for `SimLoopBounds`, packaging the dummy nullifier bound,
initial-state satisfaction, and step-level spend preservation. -/
structure SimLoopSpendInvariant (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (caps : SimLoopBounds encWordSimLoopArgs) (a : WordSimLoopArgs) : Prop where
  /-- Dummy nullifier length is bounded by `caps.nf a`. -/
  dummyNf_le : a.dummyNf.length ≤ caps.nf a
  /-- Initial loop state satisfies `SimLoopWithin` at iteration `0`. -/
  init_within : SimLoopWithin caps a 0 a.init
  /-- Every admissible spend step satisfies `SimLoopStepBounds`. -/
  step_bounds :
    ∀ (idx : ℕ) (s : WordSimLoopState), idx < a.rem → SimLoopWithin caps a idx s →
      ∀ choiceWord ∈ (ProbComp.eval (if isChal then adv.chooseChallenge a.n s.round s.st
        else adv.choosePre a.n s.round s.st)).support,
      let choice : PreSpendChoice (List Bool) :=
        if isChal then
          let c := challengeChoiceDecoder.decode choiceWord
          ⟨false, c.debit, c.st⟩
        else
          preSpendChoiceDecoder.decode choiceWord
      let noteSel := if !isChal && choice.client then s.note1 else s.note0
      (spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit &&
        (!isChal || spendAdmissible (bound a.n) s.note1.bal s.note1.ref choice.debit)) = true →
      ∀ nfPrime ∈ (ProbComp.eval (nfGen a.n)).support,
        SimLoopStepBounds isChal preRounds Com tag S bound sys adv caps a idx s choice nfPrime

/-- Unified polynomial-time size bounds preserved by every spend step in both pre-challenge
(`isChal = false`) and challenge (`isChal = true`) simulator loops. -/
theorem exists_simLoopSpendBounds (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    ∃ caps : SimLoopBounds encWordSimLoopArgs, ∀ a,
      SimLoopSpendInvariant isChal preRounds Com tag S bound sys nfGen adv caps a := by
  -- Extract polynomial length bounds from each protocol component and adversary stage.
  obtain ⟨cnf, dnf, hnfLen⟩ := hnfGen.length_le
  obtain ⟨copen, dopen, hopenLen⟩ := Com.openSample_ppt.length_le
  obtain ⟨cb, db, hbLen⟩ := hbound.polyBounded_length.exists_le
  obtain ⟨ceval, deval, hevalLen⟩ := Com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cpi, dpi, hpiLen⟩ := sys.simulate_ppt.length_le
  obtain ⟨cg, dg, hpreChg, hpreFin, hchalChg, hchalFin⟩ := hadv.exists_state_growth
  let caps := simLoopBounds cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
  refine ⟨caps, fun a =>
    ⟨le_max_of_le_left (le_max_right _ _),
      ⟨rfl, rfl, (Nat.add_zero _).symm,
        ⟨le_max_of_le_left (le_max_of_le_left (le_max_left _ _)),
          le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_left _ _)⟩,
        ⟨le_max_of_le_left (le_max_of_le_left (le_max_right _ _)),
          le_max_of_le_left (le_max_right _ _), le_max_of_le_left (le_max_right _ _)⟩,
        by simp⟩, ?_⟩⟩
  -- Bound the choose-stage payload and fresh nullifier before entering `simLoopStepAfterOpen`.
  intro idx s hidx ⟨hpk, hctx, hround, hn0, hn1, hst⟩ choiceWord hchW choice noteSel hguard
    nfPrime hnfP
  have hselB : SimNoteWithin (caps.nf a) (caps.bal a) (caps.ref a) noteSel := by
    dsimp only [noteSel]
    split_ifs <;> assumption
  have hchGrow : choice.st.length ≤ s.st.length + cg * (a.n + s.round + 1) ^ dg := by
    cases isChal <;> first | exact hpreChg _ _ _ _ hchW | exact hchalChg _ _ _ _ hchW
  have hroundLe : s.round ≤ a.init.round + a.rem := by omega
  obtain ⟨hnfPLen, htPLen, hdebLen, hchSt_raw⟩ := simSpend_choice_bounds
    (hnfLen a.n nfPrime hnfP) (le_max_right _ _) (hbLen a.n) ((Bool.and_eq_true _ _).mp hguard).1
    hchGrow hroundLe hidx hst (Nat.le_add_right _ _)
  refine ⟨hnfPLen, htPLen.trans (le_max_right _ _), hdebLen.trans (le_max_right _ _),
    hchSt_raw, fun rPrime hrP nextSt hnext => ?_⟩
  -- Unpack a surviving `simLoopStepAfterOpen` output and bound the finalize-stage state growth.
  obtain ⟨pi, rawResp, hpi, hraw, hrefNew, rfl⟩ :=
    mem_support_simLoopStepAfterOpen_inl isChal preRounds Com tag S bound sys adv _ _ hnext
  obtain ⟨href_raw, hstNext⟩ := simStep_iteCommit_bounds
    (2 + (if isChal then preRounds a.n else 0) + s.round < a.cutoff)
    (hopenLen a.n rPrime hrP) le_rfl (hbLen a.n) hrefNew
    (le_max_of_le_left (le_max_right _ _)) hnfPLen htPLen hdebLen
    rfl (congrArg List.length hpk) (congrArg List.length hctx) hselB.nf_le hroundLe hst
    (hevalLen (a.n, a.ck, _, rPrime)) (hpiLen _ pi hpi) hchGrow
    (by cases isChal <;> first | exact hpreFin _ _ _ _ _ _ _ _ hraw
                               | exact hchalFin _ _ _ _ _ _ _ _ hraw)
  have hnewB : SimNoteWithin (caps.nf a) (caps.bal a) (caps.ref a)
      ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit,
        (spendRespDecoder.decode rawResp).refund⟩ :=
    ⟨hnfPLen, htPLen.trans (le_max_right _ _), href_raw.trans (le_max_right _ _)⟩
  -- Re-establish `SimLoopWithin` for both notes in pre-challenge and challenge modes.
  refine ⟨hpk, hctx, by rw [hround, Nat.add_assoc], ?_, ?_, hstNext⟩
  · by_cases hsel : (!isChal && choice.client) = true
    · simpa [hsel] using hn0
    · simpa [hsel, noteSel] using hnewB
  · cases isChal
    · by_cases hcl : choice.client = true
      · simpa [hcl, noteSel] using hnewB
      · simpa [hcl] using hn1
    · simp only [Bool.not_true, Bool.false_or, spendAdmissible, Bool.and_eq_true,
        decide_eq_true_eq] at hguard
      obtain ⟨_, _, _, ht1_lt⟩ := hguard
      exact ⟨Nat.zero_le _, ((length_encNat_mono ht1_lt.le).trans
        (by simpa [encUnary_apply] using hbLen a.n)).trans (le_max_right _ _),
        href_raw.trans (le_max_right _ _)⟩

/-! ### 3. PPT certification and exact law equivalence for the unified simulator loop -/

section LoopPPT

variable (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
  (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
    encSecParamKeyBound encBits)
  (S : WordSignatureScheme) (bound : ℕ → ℕ)
  (hbound : ComputableInPolyTime bound encUnary encNat)
  (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
  (hnfGen : IsPPTOn encUnary encBits nfGen)
  (preRounds : ℕ → ℕ) (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
  (adv : WordUnlinkAdversary) (hadv : adv.IsPPT)

include htag hbound hnfGen hpreRounds hadv in
private theorem isPPTOn_simLoopStepBody (isChal : Bool) :
    IsPPTOn (encProd encWordSimLoopArgs encWordSimLoopState) (encSum encWordSimLoopState encBool)
      (fun p => simLoopStepBody isChal preRounds Com tag S bound sys nfGen adv p.1 p.2) := by
  have hafter := isPPTOn_simLoopStepAfterOpen isChal preRounds Com tag S bound sys hpreRounds
    htag hbound adv hadv
  cases isChal <;> realize_ppt [simLoopStepBody]

include htag hbound hnfGen hpreRounds hadv in
private theorem isPPTOn_simLoopStepWord (isChal : Bool) :
    IsPPTOn (encProd encWordSimLoopArgs (encSum encWordSimLoopState encBool))
      (encSum encWordSimLoopState encBool)
      (fun p => simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv p.1 p.2) := by
  have hbody := isPPTOn_simLoopStepBody Com tag htag S bound hbound sys nfGen hnfGen preRounds
    hpreRounds adv hadv isChal
  refine (by realize_ppt : IsPPTOn (encProd encWordSimLoopArgs (encSum encWordSimLoopState encBool))
    (encSum encWordSimLoopState encBool)
    (fun p => Sum.elim (simLoopStepBody isChal preRounds Com tag S bound sys nfGen adv p.1)
      (fun g => pure (.inr g)) p.2)).congr ?_
  rintro ⟨a, s | g⟩ <;> rfl

include htag hbound hnfGen hpreRounds hadv in
private theorem isPPTOn_runSimLoopWord (isChal : Bool)
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp Bool)
    (hfinish : IsPPTOn (encProd encWordSimLoopArgs encWordSimLoopState) encBool
      (fun p => finish p.1 p.2)) :
    IsPPTOn encWordSimLoopArgs encBool
      (runSimLoopWord isChal preRounds Com tag S bound sys nfGen adv finish) := by
  obtain ⟨caps, hcaps⟩ :=
    exists_simLoopSpendBounds isChal preRounds Com tag S bound hbound sys nfGen hnfGen adv hadv
  let stateSize (a : WordSimLoopArgs) := simLoopStateSize caps a + 1
  let inv : WordSimLoopArgs → ℕ → WordSimLoopState ⊕ Bool → Prop := fun a idx s =>
    Sum.elim (SimLoopWithin caps a idx) (fun _ => True) s
  have hstep := isPPTOn_simLoopStepWord Com tag htag S bound hbound sys nfGen hnfGen preRounds
    hpreRounds adv hadv isChal
  -- Prove `SimLoopWithin` is preserved by one loop step.
  have hpres : ∀ a idx st (_ : idx < a.rem) (_ : inv a idx st) next,
      next ∈ (ProbComp.eval
        (simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv a st)).support →
      inv a (idx + 1) next := by
    rintro a idx (s | g) hi hs (nextSt | g') hnext
    · simp only [simLoopStepWord, simLoopStepBody, pmf_norm, PMF.mem_support_bind_iff] at hnext
      rcases hnext with ⟨rawChoice, hrawChoice, hrest⟩
      let choice : PreSpendChoice (List Bool) :=
        if isChal then
          let c := challengeChoiceDecoder.decode rawChoice
          ⟨false, c.debit, c.st⟩
        else preSpendChoiceDecoder.decode rawChoice
      let noteSel := if !isChal && choice.client then s.note1 else s.note0
      cases hadm : spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit &&
          (!isChal || spendAdmissible (bound a.n) s.note1.bal s.note1.ref choice.debit) with
      | true =>
        dsimp only [choice, noteSel] at hadm hrest
        simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
        simp only [pmf_norm, PMF.mem_support_bind_iff] at hrest
        rcases hrest with ⟨nfPrime, hnfP, rPrime, hrP, hstep⟩
        exact ((hcaps a).step_bounds idx s hi hs rawChoice hrawChoice hadm nfPrime hnfP).next_within
          rPrime hrP nextSt hstep
      | false =>
        dsimp only [choice, noteSel] at hadm hrest
        simp only [hadm, Bool.not_false, ↓reduceIte, pmf_norm, PMF.mem_support_pure_iff,
          reduceCtorEq] at hrest
    · trivial
    · simp [simLoopStepWord] at hnext
    · trivial
  -- Bound the encoded `WordSimLoopState ⊕ Bool` length along the loop and apply `iterateWith_spec`.
  have hSizePoly : ComputableInPolyTime stateSize encWordSimLoopArgs encUnary := by
    realize_ppt [stateSize, simLoopStateSize, SimLoopBounds.noteSize]
  have hSizeInv : ∀ a idx st, idx ≤ a.rem → inv a idx st →
      ((encSum encWordSimLoopState encBool) st).length ≤ stateSize a := by
    rintro a idx (s | g) hi hs
    · rw [length_encSum]
      exact Nat.add_le_add_right (hs.length_le hi) 1
    · simp only [length_encSum, Sum.elim_inr]
      enc_len [stateSize, simLoopStateSize]
  have hloop := (IsPPTOn.iterateWith_spec (input := encWordSimLoopArgs)
    (stateEncoding := encSum encWordSimLoopState encBool)
    (count := fun a : WordSimLoopArgs => a.rem) (initial := fun a : WordSimLoopArgs => .inl a.init)
    (step := simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv)
    (by fun_prop) (by realize_ppt) hstep inv (fun a => (hcaps a).init_within) hpres
    (ComputableInPolyTime.polyBounded hSizePoly) hSizeInv).1
  refine (hloop.bind_with (second := fun a res => Sum.elim (finish a) pure res)
    (by realize_ppt : IsPPTOn
      (encProd encWordSimLoopArgs (encSum encWordSimLoopState encBool)) encBool
      fun p => Sum.elim (finish p.1) pure p.2)).congr fun a => ?_
  simp only [runSimLoopWord, ProbComp.eval_bind]
  exact congrArg (PMF.bind _) (funext fun s => by cases s <;> rfl)

include htag hbound hnfGen hpreRounds hadv in
private theorem isPPTOn_runSimChalLoopWord :
    IsPPTOn encWordSimLoopArgs encBool
      (runSimChalLoopWord Com tag S bound sys nfGen preRounds adv) :=
  isPPTOn_runSimLoopWord Com tag htag S bound hbound sys nfGen hnfGen preRounds hpreRounds adv hadv
    true _ (by realize_ppt)

include htag hbound hnfGen hpreRounds hadv in
private theorem isPPTOn_runSimPreLoopWord (challengeSpends : ℕ → ℕ)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary) :
    IsPPTOn encWordSimLoopArgs encBool
      (runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  have hchal := isPPTOn_runSimChalLoopWord Com tag htag S bound hbound sys nfGen hnfGen preRounds
    hpreRounds adv hadv
  exact isPPTOn_runSimLoopWord Com tag htag S bound hbound sys nfGen hnfGen preRounds hpreRounds
    adv hadv false _ (by realize_ppt [WordSimLoopArgs.toChalArgs])

end LoopPPT

section LoopLaw

variable (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
  (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
  (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)

private theorem simLoopStepWord_eq (isChal : Bool) {preRounds : ℕ → ℕ}
    (n : ℕ) (ck dummyNf : List Bool) (b1 b2 : Bool) (cutoff rem1 rem2 : ℕ)
    (init1 init2 : WordSimLoopState) :
    simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, b1, cutoff, rem1, init1⟩ =
      simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, b2, cutoff, rem2, init2⟩ := by
  funext s?
  cases s? <;> simp only [simLoopStepWord, simLoopStepBody, simLoopStepAfterOpen]

section TypedSimLoop

variable {preRounds challengeSpends : ℕ}
  (env : SimEnv (List Bool) (List Bool) (List Bool) (List Bool)
    (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
  (advT : UnlinkAdversary (List Bool) (List Bool) (List Bool) (List Bool)
    (List Bool) (List Bool) (List Bool) (List Bool) preRounds challengeSpends)
  (pk ctx : List Bool) (b : Bool) (cutoff rem : ℕ)

/-- Typed simulator loop corresponding to `isChal = false` (`preLoopSim`) or `isChal = true`
(`challengeLoopSim`). -/
private def typedSimLoop (isChal : Bool)
    (hrem : rem ≤ if isChal then challengeSpends else preRounds)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) : ProbComp Bool :=
  if h : isChal then
    challengeLoopSim env advT pk ctx cutoff rem (by simpa [h] using hrem)
      note0 note1.bal note1.ref st
  else
    preLoopSim env advT pk ctx b cutoff rem (by simpa [h] using hrem) note0 note1 st

private theorem typedSimLoop_false (hrem : rem ≤ preRounds)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    typedSimLoop env advT pk ctx b cutoff rem false hrem note0 note1 st =
      preLoopSim env advT pk ctx b cutoff rem hrem note0 note1 st := by
  simp [typedSimLoop]

private theorem typedSimLoop_true (hrem : rem ≤ challengeSpends)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    typedSimLoop env advT pk ctx b cutoff rem true hrem note0 note1 st =
      challengeLoopSim env advT pk ctx cutoff rem hrem note0 note1.bal note1.ref st := by
  simp [typedSimLoop]

end TypedSimLoop

private theorem eval_simLoop_succ_after_choice (isChal : Bool) {preRounds : ℕ → ℕ}
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp Bool)
    (hfinEq : ∀ a₁ a₂ s, a₁.n = a₂.n → a₁.ck = a₂.ck → a₁.dummyNf = a₂.dummyNf →
      a₁.b = a₂.b → a₁.cutoff = a₂.cutoff → finish a₁ s = finish a₂ s)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff rem' round : ℕ)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) (choice : PreSpendChoice (List Bool))
    (typedNext : List Bool → SpendResp (List Bool) (List Bool) → ProbComp Bool)
    (hnext : ∀ nfPrime (resp : SpendResp (List Bool) (List Bool)),
      let sel1 := !isChal && choice.client
      let noteSel := if sel1 then note1 else note0
      let noteUpdated : SimNote (List Bool) :=
        ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
      let note0' := if sel1 then note0 else noteUpdated
      let note1' :=
        if isChal then ⟨[], note1.bal + note1.ref - choice.debit, resp.refund⟩
        else if choice.client then noteUpdated else note1
      ProbComp.eval (runSimLoopWord isChal preRounds Com tag S bound sys nfGen adv finish
        ⟨n, ck, dummyNf, b, cutoff, rem', ⟨pk, ctx, note0', note1', resp.st, round + 1⟩⟩) =
        ProbComp.eval (typedNext nfPrime resp)) :
    let sel1 := !isChal && choice.client
    let noteSel := if sel1 then note1 else note0
    let idx := 2 + (if isChal then preRounds n else 0) + round
    let args : WordSimLoopArgs :=
      ⟨n, ck, dummyNf, b, cutoff, rem' + 1, ⟨pk, ctx, note0, note1, st, round⟩⟩
    (ProbComp.eval (nfGen n)).bind (fun nfPrime =>
      (ProbComp.eval (Com.openSample n)).bind (fun rPrime =>
        (ProbComp.eval (simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv
          ⟨args, args.init, choice, nfPrime, rPrime⟩)).bind (fun s =>
          (ProbComp.eval (OracleComp.iterate rem'
            (simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv args) s)).bind
            fun res => ProbComp.eval (match res with
              | .inr g => pure g
              | .inl s' => finish args s')))) =
    (ProbComp.eval (nfGen n)).bind (fun nfPrime =>
      (ProbComp.eval (Com.openSample n)).bind (fun rPrime =>
        let tPrime := noteSel.bal + noteSel.ref - choice.debit
        let cPrime := Com.eval n ck (encCommitMsg
          (if idx < cutoff then ⟨dummyNf, ctx, 0⟩ else ⟨nfPrime, ctx, tPrime⟩)) rPrime
        (ProbComp.eval (sys.simulate n ck
          (encProofStatement (.spend ⟨pk, ctx, noteSel.nf, choice.debit, cPrime⟩)))).bind
          (fun pi =>
            ((ProbComp.eval (if isChal then
                adv.finalizeChallenge n round choice.st noteSel.nf choice.debit cPrime pi
              else
                adv.finalizePre n round choice.st noteSel.nf choice.debit cPrime pi)).map
              spendRespDecoder.decode).bind (fun resp =>
                ProbComp.eval (if !(resp.refund < bound n &&
                    (S.toScheme n).verify pk (tag n cPrime resp.refund) resp.sig) then
                  if isChal then adv.guess n resp.st else pure false
                else typedNext nfPrime resp))))) := by
  intro sel1 noteSel idx args
  peel_binds nfPrime rPrime
  dsimp only [simLoopStepAfterOpen, args]
  simp only [pmf_norm]
  peel_binds pi rawResp
  set resp := spendRespDecoder.decode rawResp
  set cPrime := Com.eval n ck (encCommitMsg
    (if idx < cutoff then ⟨dummyNf, ctx, 0⟩
     else ⟨nfPrime, ctx, noteSel.bal + noteSel.ref - choice.debit⟩)) rPrime
  -- Split on whether the issuer's refund bound and signature verify.
  cases hok : resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig with
  | false =>
    dsimp only [resp, cPrime, idx, noteSel, sel1] at hok ⊢
    simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte]
    cases isChal
    · simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm]
      rw [OracleComp.iterate_eq_pure rem'
        (simLoopStepWord false preRounds Com tag S bound sys nfGen adv _) (.inr false) rfl]
      simp only [pmf_norm]
    · simp only [↓reduceIte, pmf_norm]
      conv_rhs => rw [← PMF.bind_pure (ProbComp.eval (adv.guess n resp.st))]
      refine congrArg (PMF.bind _) (funext fun g => ?_)
      rw [OracleComp.iterate_eq_pure rem'
        (simLoopStepWord true preRounds Com tag S bound sys nfGen adv _) (.inr g) rfl]
      simp only [pmf_norm]
  | true =>
    dsimp only [resp, cPrime, idx, noteSel, sel1] at hok ⊢
    simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, pmf_norm]
    let noteUpdated : SimNote (List Bool) :=
      ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
    let note0' := if sel1 then note0 else noteUpdated
    let note1' :=
      if isChal then ⟨[], note1.bal + note1.ref - choice.debit, resp.refund⟩
      else if choice.client then noteUpdated else note1
    rw [simLoopStepWord_eq Com tag S bound sys nfGen adv isChal n ck dummyNf b b cutoff
      (rem' + 1) rem' _ ⟨pk, ctx, note0', note1', resp.st, round + 1⟩]
    refine Eq.trans ?_ (by simpa only [runSimLoopWord, ProbComp.eval_bind] using hnext nfPrime resp)
    refine congrArg (PMF.bind _) (funext fun res => ?_)
    cases res with
    | inr g => rfl
    | inl s => exact congrArg ProbComp.eval (hfinEq _ _ s rfl rfl rfl rfl rfl)

private theorem eval_runSimLoopWord_eq (isChal : Bool) {preRounds challengeSpends : ℕ → ℕ}
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp Bool)
    (hfinEq : ∀ a₁ a₂ s, a₁.n = a₂.n → a₁.ck = a₂.ck → a₁.dummyNf = a₂.dummyNf →
      a₁.b = a₂.b → a₁.cutoff = a₂.cutoff → finish a₁ s = finish a₂ s)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff : ℕ)
    (hzero : ∀ note0 note1 st,
      ProbComp.eval (finish
        ⟨n, ck, dummyNf, b, cutoff, 0,
          ⟨pk, ctx, note0, note1, st, if isChal then challengeSpends n else preRounds n⟩⟩
        ⟨pk, ctx, note0, note1, st, if isChal then challengeSpends n else preRounds n⟩) =
      ProbComp.eval (typedSimLoop
        (wordSimEnv Com tag S bound sys nfGen n ck dummyNf)
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff 0 isChal (Nat.zero_le _)
        note0 note1 st))
    (rem : ℕ) (hrem : rem ≤ if isChal then challengeSpends n else preRounds n)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    ProbComp.eval (runSimLoopWord isChal preRounds Com tag S bound sys nfGen adv finish
      ⟨n, ck, dummyNf, b, cutoff, rem,
        ⟨pk, ctx, note0, note1, st, (if isChal then challengeSpends n else preRounds n) - rem⟩⟩) =
      ProbComp.eval (typedSimLoop
        (wordSimEnv Com tag S bound sys nfGen n ck dummyNf)
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem isChal hrem
        note0 note1 st) := by
  induction rem generalizing note0 note1 st with
  | zero =>
    simpa [runSimLoopWord, OracleComp.iterate_zero, pmf_norm] using hzero note0 note1 st
  | succ rem' ih =>
    simp only [runSimLoopWord]
    rw [OracleComp.iterate_succ_bind]
    have hnone : OracleComp.iterate rem'
        (simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv
          ⟨n, ck, dummyNf, b, cutoff, rem' + 1,
            ⟨pk, ctx, note0, note1, st,
              (if isChal then challengeSpends n else preRounds n) - (rem' + 1)⟩⟩)
        (.inr false) = pure (.inr false) := OracleComp.iterate_eq_pure _ _ _ rfl
    -- Split into pre-challenge (`false`) and challenge (`true`) modes and peel the spend choice.
    cases isChal
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at hrem hnone ⊢
      dsimp only [typedSimLoop, preLoopSim, challengeLoopSim, simLoopStepWord, simLoopStepBody,
        WordUnlinkAdversary.toTyped]
      simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, bind_assoc, ProbComp.eval_bind,
        ProbComp.eval_map, PMF.bind_map, Function.comp_def]
      peel_binds rawChoice
    · let choice := preSpendChoiceDecoder.decode rawChoice
      let noteSel := if choice.client then note1 else note0
      by_cases hadm : spendAdmissible (bound n) noteSel.bal noteSel.ref choice.debit
      · simp only [hadm, choice, noteSel, Bool.not_false, Bool.true_and, Bool.true_or,
          Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        dsimp only [wordSimEnv]
        simp only [WordOpeningCommitment.openingCommitment, WordProverSystem.prover,
          ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_map]
        exact eval_simLoop_succ_after_choice Com tag S bound sys nfGen adv false finish hfinEq
          n ck dummyNf pk ctx b cutoff rem' (preRounds n - (rem' + 1)) note0 note1 st choice _
          fun nfPrime resp => by
            have hsub : preRounds n - (rem' + 1) + 1 = preRounds n - rem' := by omega
            dsimp only [choice, noteSel]
            simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hsub]
            simpa only [typedSimLoop, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, wordSimEnv,
              WordOpeningCommitment.openingCommitment, WordProverSystem.prover,
              WordUnlinkAdversary.toTyped] using ih (by omega) _ _ resp.st
      · simp [hadm, hnone, choice, noteSel, pmf_norm]
    · let choice : PreSpendChoice (List Bool) :=
        ⟨false, (challengeChoiceDecoder.decode rawChoice).debit,
          (challengeChoiceDecoder.decode rawChoice).st⟩
      by_cases hadm : spendAdmissible (bound n) note0.bal note0.ref choice.debit &&
          spendAdmissible (bound n) note1.bal note1.ref choice.debit
      · simp only [hadm, choice, Bool.not_true, Bool.false_eq_true, Bool.false_and, Bool.false_or,
          ↓reduceIte]
        dsimp only [wordSimEnv]
        simp only [WordOpeningCommitment.openingCommitment, WordProverSystem.prover,
          ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_map]
        exact eval_simLoop_succ_after_choice Com tag S bound sys nfGen adv true finish hfinEq
          n ck dummyNf pk ctx b cutoff rem' (challengeSpends n - (rem' + 1)) note0 note1 st choice _
          fun nfPrime resp => by
            have hsub : challengeSpends n - (rem' + 1) + 1 = challengeSpends n - rem' := by omega
            dsimp only [choice]
            simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsub]
            simpa only [typedSimLoop, ↓reduceIte, ↓reduceDIte, wordSimEnv,
              WordOpeningCommitment.openingCommitment, WordProverSystem.prover,
              WordUnlinkAdversary.toTyped] using ih (by omega) _ _ resp.st
      · simp [hadm, hnone, choice, pmf_norm]

private theorem run_simChalLoopIterate_eq {preRounds challengeSpends : ℕ → ℕ}
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (cutoff rem : ℕ) (hrem : rem ≤ challengeSpends n)
    (noteAct : SimNote (List Bool)) (balOther refOther : ℕ) (st : List Bool) :
    ProbComp.eval (runSimChalLoopWord Com tag S bound sys nfGen preRounds adv
      ⟨n, ck, dummyNf, false, cutoff, rem,
        ⟨pk, ctx, noteAct, ⟨[], balOther, refOther⟩, st, challengeSpends n - rem⟩⟩) =
      ProbComp.eval (challengeLoopSim
        (wordSimEnv Com tag S bound sys nfGen n ck dummyNf)
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx cutoff rem hrem
        noteAct balOther refOther st) :=
  eval_runSimLoopWord_eq Com tag S bound sys nfGen adv true (fun a s => adv.guess a.n s.st)
    (fun _ _ _ hn _ _ _ _ => by rw [hn]) n ck dummyNf pk ctx false cutoff
    (fun _ _ _ => by simp [typedSimLoop_true, challengeLoopSim, WordUnlinkAdversary.toTyped])
    rem hrem noteAct ⟨[], balOther, refOther⟩ st

private theorem run_simPreLoopIterate_eq {preRounds challengeSpends : ℕ → ℕ}
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff rem : ℕ) (hrem : rem ≤ preRounds n)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    ProbComp.eval (runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, ck, dummyNf, b, cutoff, rem, ⟨pk, ctx, note0, note1, st, preRounds n - rem⟩⟩) =
      ProbComp.eval (preLoopSim
        (wordSimEnv Com tag S bound sys nfGen n ck dummyNf)
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem hrem
        note0 note1 st) :=
  eval_runSimLoopWord_eq Com tag S bound sys nfGen adv false
    (fun a s => runSimChalLoopWord Com tag S bound sys nfGen preRounds adv
      (a.toChalArgs (challengeSpends a.n) s))
    (fun _ _ _ hn hck hdnf hb hcut => by
      simp only [WordSimLoopArgs.toChalArgs, hn, hck, hdnf, hb, hcut])
    n ck dummyNf pk ctx b cutoff
    (fun note0 note1 st => by
      rw [typedSimLoop_false]
      simp only [preLoopSim]
      cases b <;>
        simpa [WordSimLoopArgs.toChalArgs] using
          run_simChalLoopIterate_eq Com tag S bound sys nfGen adv (preRounds := preRounds) n ck
            dummyNf pk ctx cutoff (challengeSpends n) (le_refl _) _ _ _ st)
    rem hrem note0 note1 st

end LoopLaw

/-! ### 4. Post-commitment resumption `resumeAfterComWord` -/

section Resumption

variable (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
  (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
  (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
  (adv : WordUnlinkAdversary)

private noncomputable def resumeIssue0Word
    (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (v : WordContIssue0) : ProbComp Bool := do
  let pi0 ← sys.simulate n st.ck (encProofStatement (.issue ⟨v.ctx, cStar, v.t0⟩))
  let nf1 ← nfGen n
  let r1 ← Com.openSample n
  let c1 := Com.eval n st.ck (encCommitMsg ⟨nf1, v.ctx, v.t1⟩) r1
  let pi1 ← sys.simulate n st.ck (encProofStatement (.issue ⟨v.ctx, c1, v.t1⟩))
  let rawIss ← adv.issue n v.st cStar pi0 c1 pi1
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify v.pk (tag n cStar 0) issResp.s0 && S.verify v.pk (tag n c1 0) issResp.s1) then
    return false
  else
    runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, st.ck, st.dummyNf, v.b, st.hop + 1, preRounds n,
        ⟨v.pk, v.ctx, ⟨v.nf0, v.t0, 0⟩, ⟨nf1, v.t1, 0⟩, issResp.st, 0⟩⟩

private noncomputable def resumeIssue1Word
    (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (v : WordContIssue1) : ProbComp Bool := do
  let pi1 ← sys.simulate n st.ck (encProofStatement (.issue ⟨v.ctx, cStar, v.t1⟩))
  let rawIss ← adv.issue n v.st v.c0 v.pi0 cStar pi1
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify v.pk (tag n v.c0 0) issResp.s0 && S.verify v.pk (tag n cStar 0) issResp.s1) then
    return false
  else
    runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, st.ck, st.dummyNf, v.b, st.hop + 1, preRounds n,
        ⟨v.pk, v.ctx, ⟨v.nf0, v.t0, 0⟩, ⟨v.nf1, v.t1, 0⟩, issResp.st, 0⟩⟩

private noncomputable def resumeSpendWord (isChal : Bool)
    (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (b : Bool) (pk ctx : List Bool) (note0 note1 : SimNote (List Bool))
    (cClient : Bool) (d : ℕ) (advSt nfPrime : List Bool) (tPrime round : ℕ) : ProbComp Bool :=
  let limit := if isChal then challengeSpends n else preRounds n
  if !(round < limit) then
    return false
  else
    let sel1 := !isChal && cClient
    let noteSel := if sel1 then note1 else note0
    do
      let pi ←
        sys.simulate n st.ck (encProofStatement (.spend ⟨pk, ctx, noteSel.nf, d, cStar⟩))
      let finComp :=
        if isChal then adv.finalizeChallenge n round advSt noteSel.nf d cStar pi
        else adv.finalizePre n round advSt noteSel.nf d cStar pi
      let rawResp ← finComp
      let resp := spendRespDecoder.decode rawResp
      if !(resp.refund < bound n && S.verify pk (tag n cStar resp.refund) resp.sig) then
        if isChal then adv.guess n resp.st else return false
      else
        let noteUpdated : SimNote (List Bool) := ⟨nfPrime, tPrime, resp.refund⟩
        let note0' := if sel1 then note0 else noteUpdated
        let note1' :=
          if isChal then ⟨[], note1.bal + note1.ref - d, resp.refund⟩
          else if cClient then noteUpdated else note1
        let args : WordSimLoopArgs :=
          ⟨n, st.ck, st.dummyNf, !isChal && b, st.hop + 1, limit - (round + 1),
            ⟨pk, ctx, note0', note1', resp.st, round + 1⟩⟩
        if isChal then
          runSimChalLoopWord Com tag S bound sys nfGen preRounds adv args
        else
          runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv args

/-- Word-level resumption of the simulator hybrid after receiving challenge commitment `cStar`,
matching `Unlinkability.resumeAfterCom`. -/
noncomputable def resumeAfterComWord
    (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool) :
    ProbComp Bool :=
  match st.cont with
  | .issue0 v =>
    resumeIssue0Word Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar v
  | .issue1 v =>
    resumeIssue1Word Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar v
  | .pre v =>
    resumeSpendWord Com tag S bound sys nfGen preRounds challengeSpends adv false n st cStar
      v.b v.pk v.ctx v.note0 v.note1 v.cClient v.d v.st v.nfPrime v.tPrime v.i
  | .chal v =>
    resumeSpendWord Com tag S bound sys nfGen preRounds challengeSpends adv true n st cStar
      false v.pk v.ctx v.noteAct ⟨[], v.balOther, v.refOther⟩ false v.d v.st v.nfPrime
      v.tPrime v.j
  | .done res => pure res

/-- Equation for `resumeAfterComWord` on a terminated `.done` continuation. -/
@[simp]
theorem resumeAfterComWord_done
    (n : ℕ) (ck dummyNf : List Bool) (b : Bool) (hop : ℕ)
    (res : Bool) (cStar : List Bool) :
    resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends adv n
        ⟨ck, dummyNf, b, hop, .done res⟩ cStar = pure res := by
  simp [resumeAfterComWord]

private structure WordResumeIssue0Ctx where
  n : ℕ
  hs : WordUnlinkHidingState
  cStar : List Bool
  b : Bool
  pk : List Bool
  ctx : List Bool
  t0 : ℕ
  t1 : ℕ
  advSt : List Bool
  nf0 : List Bool
  pi0 : List Bool
  nf1 : List Bool
  r1 : List Bool

private enc_structure encWordResumeIssue0Ctx : WordResumeIssue0Ctx where
  n : encUnary, hs : encWordUnlinkHidingState, cStar : encBits, b : encBool, pk : encBits,
  ctx : encBits, t0 : encNat, t1 : encNat, advSt : encBits, nf0 : encBits, pi0 : encBits,
  nf1 : encBits, r1 : encBits

attribute [local fun_prop] encWordResumeIssue0Ctx_n_polyTime encWordResumeIssue0Ctx_hs_polyTime
  encWordResumeIssue0Ctx_cStar_polyTime encWordResumeIssue0Ctx_b_polyTime
  encWordResumeIssue0Ctx_pk_polyTime encWordResumeIssue0Ctx_ctx_polyTime
  encWordResumeIssue0Ctx_t0_polyTime encWordResumeIssue0Ctx_t1_polyTime
  encWordResumeIssue0Ctx_advSt_polyTime encWordResumeIssue0Ctx_nf0_polyTime
  encWordResumeIssue0Ctx_pi0_polyTime encWordResumeIssue0Ctx_nf1_polyTime
  encWordResumeIssue0Ctx_r1_polyTime encWordResumeIssue0Ctx_mk_polyTime

private noncomputable def resumeIssue0AfterOpen (c : WordResumeIssue0Ctx) : ProbComp Bool := do
  let c1 := Com.eval c.n c.hs.ck (encCommitMsg ⟨c.nf1, c.ctx, c.t1⟩) c.r1
  let pi1 ← sys.simulate c.n c.hs.ck (encProofStatement (.issue ⟨c.ctx, c1, c.t1⟩))
  let rawIss ← adv.issue c.n c.advSt c.cStar c.pi0 c1 pi1
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify c.pk (tag c.n c.cStar 0) issResp.s0 &&
      S.verify c.pk (tag c.n c1 0) issResp.s1) then
    return false
  else
    runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨c.n, c.hs.ck, c.hs.dummyNf, c.b, c.hs.hop + 1, preRounds c.n,
        ⟨c.pk, c.ctx, ⟨c.nf0, c.t0, 0⟩, ⟨c.nf1, c.t1, 0⟩, issResp.st, 0⟩⟩

/-- Private context record `(n, hs, cStar)` for `isPPTOn_resumeAfterComWord`, avoiding
`.1.1`/`.1.2.1`/`.1.2.2` projection chains across the four continuation branch certificates. -/
private structure ResumeAfterComCtx where
  /-- Security parameter (unary-encoded). -/
  secParam : ℕ
  /-- Word-level hiding reduction state. -/
  hidingState : WordUnlinkHidingState
  /-- Challenge commitment `c*`. -/
  comStar : List Bool

/-- Private right-nested encoding of `ResumeAfterComCtx` (`secParam` unary, `hidingState`,
`comStar`), bit-for-bit identical to
`encProd encUnary (encProd encWordUnlinkHidingState encBits)`. -/
private enc_structure encResumeAfterComCtx : ResumeAfterComCtx where
  secParam : encUnary,
  hidingState : encWordUnlinkHidingState,
  comStar : encBits

private theorem isPPTOn_wordSimContElimSnd {Caller γ : Type}
    {encC : Caller ↪ List Bool} {encG : γ ↪ List Bool}
    {onIssue0 : Caller × WordContIssue0 → ProbComp γ}
    {onIssue1 : Caller × WordContIssue1 → ProbComp γ}
    {onPre : Caller × WordContPre → ProbComp γ}
    {onChal : Caller × WordContChal → ProbComp γ}
    {onDone : Caller × Bool → ProbComp γ}
    (h0 : IsPPTOn (encProd encC encWordContIssue0) encG onIssue0)
    (h1 : IsPPTOn (encProd encC encWordContIssue1) encG onIssue1)
    (hpre : IsPPTOn (encProd encC encWordContPre) encG onPre)
    (hchal : IsPPTOn (encProd encC encWordContChal) encG onChal)
    (hdone : IsPPTOn (encProd encC encBool) encG onDone) :
    IsPPTOn (encProd encC encWordSimContinuation) encG fun p =>
      match p.2 with
      | .issue0 v => onIssue0 (p.1, v)
      | .issue1 v => onIssue1 (p.1, v)
      | .pre v => onPre (p.1, v)
      | .chal v => onChal (p.1, v)
      | .done res => onDone (p.1, res) := by
  have hcases := h0.sumElimSnd (h1.sumElimSnd (hpre.sumElimSnd (hchal.sumElimSnd hdone)))
  have hprep : ComputableInPolyTime
      (fun p : Caller × WordSimContinuation => (p.1, wordSimContEquiv p.2))
      (encProd encC encWordSimContinuation)
      (encProd encC (encSum encWordContIssue0 (encSum encWordContIssue1
        (encSum encWordContPre (encSum encWordContChal encBool))))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (hcases.preprocess hprep).congr fun p => by
    rcases p with ⟨c, s⟩
    cases s <;> rfl

/-- `resumeAfterComWord` is uniform strict PPT. -/
theorem isPPTOn_resumeAfterComWord
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (hadv : adv.IsPPT) :
    IsPPTOn (encProd encUnary (encProd encWordUnlinkHidingState encBits)) encBool
      (fun p => resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends
        adv p.1 p.2.1 p.2.2) := by
  -- Certify each continuation branch over `ResumeAfterComCtx`.
  have := isPPTOn_runSimPreLoopWord Com tag htag S bound hbound sys nfGen hnfGen
    preRounds hpreRounds adv hadv challengeSpends hchallengeSpends
  have := isPPTOn_runSimChalLoopWord Com tag htag S bound hbound sys nfGen hnfGen
    preRounds hpreRounds adv hadv
  have h0After : IsPPTOn encWordResumeIssue0Ctx encBool
      (resumeIssue0AfterOpen Com tag S bound sys nfGen preRounds challengeSpends adv) := by
    realize_ppt [resumeIssue0AfterOpen]
  have h0 : IsPPTOn (encProd encResumeAfterComCtx encWordContIssue0) encBool fun q =>
      resumeIssue0Word Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.secParam q.1.hidingState q.1.comStar q.2 := by
    refine IsPPTOn.congr (program := fun q => do
      let pi0 ← sys.simulate q.1.secParam q.1.hidingState.ck
        (encProofStatement (.issue ⟨q.2.ctx, q.1.comStar, q.2.t0⟩))
      let nf1 ← nfGen q.1.secParam
      let r1 ← Com.openSample q.1.secParam
      resumeIssue0AfterOpen Com tag S bound sys nfGen preRounds challengeSpends adv
        ⟨q.1.secParam, q.1.hidingState, q.1.comStar, q.2.b, q.2.pk, q.2.ctx, q.2.t0, q.2.t1,
          q.2.st, q.2.nf0, pi0, nf1, r1⟩) (by realize_ppt) fun q => by
      rcases q with ⟨⟨_, _, _⟩, _⟩
      simp only [resumeIssue0Word, resumeIssue0AfterOpen]
  have h1 : IsPPTOn (encProd encResumeAfterComCtx encWordContIssue1) encBool fun q =>
      resumeIssue1Word Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.secParam q.1.hidingState q.1.comStar q.2 := by
    realize_ppt [resumeIssue1Word]
  have hpre : IsPPTOn (encProd encResumeAfterComCtx encWordContPre) encBool fun q =>
      resumeSpendWord Com tag S bound sys nfGen preRounds challengeSpends adv false
        q.1.secParam q.1.hidingState q.1.comStar q.2.b q.2.pk q.2.ctx q.2.note0 q.2.note1
        q.2.cClient q.2.d q.2.st q.2.nfPrime q.2.tPrime q.2.i := by
    realize_ppt [resumeSpendWord]
  have hchal : IsPPTOn (encProd encResumeAfterComCtx encWordContChal) encBool fun q =>
      resumeSpendWord Com tag S bound sys nfGen preRounds challengeSpends adv true
        q.1.secParam q.1.hidingState q.1.comStar false q.2.pk q.2.ctx q.2.noteAct
        ⟨[], q.2.balOther, q.2.refOther⟩ false q.2.d q.2.st q.2.nfPrime q.2.tPrime q.2.j := by
    realize_ppt [resumeSpendWord]
  -- Assemble all five continuation cases and preprocess the input triple into `ResumeAfterComCtx`.
  have helim := isPPTOn_wordSimContElimSnd (encC := encResumeAfterComCtx) (encG := encBool)
    h0 h1 hpre hchal (onDone := fun q => pure q.2) (by fun_prop)
  exact (helim.preprocess (by fun_prop : ComputableInPolyTime
      (fun p : ℕ × WordUnlinkHidingState × List Bool =>
        (ResumeAfterComCtx.mk p.1 p.2.1 p.2.2, p.2.1.cont))
      (encProd encUnary (encProd encWordUnlinkHidingState encBits))
      (encProd encResumeAfterComCtx encWordSimContinuation))).congr fun ⟨n, st, cStar⟩ => by
    cases hcont : st.cont <;> simp [resumeAfterComWord, hcont]

private theorem eval_issueVerifyGate_eq
    (n : ℕ) (st : WordUnlinkHidingState)
    (b : Bool) (pk ctx nf0 nf1 c0 c1 : List Bool) (t0 t1 : ℕ)
    (issResp : IssueResp (List Bool) (List Bool)) :
    ProbComp.eval (if !(S.verify pk (tag n c0 0) issResp.s0 &&
        S.verify pk (tag n c1 0) issResp.s1) then
      pure false
    else
      runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
        ⟨n, st.ck, st.dummyNf, b, st.hop + 1, preRounds n,
          ⟨pk, ctx, ⟨nf0, t0, 0⟩, ⟨nf1, t1, 0⟩, issResp.st, 0⟩⟩) =
    ProbComp.eval (if !((S.toScheme n).verify pk (tag n c0 0) issResp.s0 &&
        (S.toScheme n).verify pk (tag n c1 0) issResp.s1) then
      pure false
    else
      preLoopSim
        (wordSimEnv Com tag S bound sys nfGen n st.ck st.dummyNf)
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b (st.hop + 1)
        (preRounds n) (le_refl _) ⟨nf0, t0, 0⟩ ⟨nf1, t1, 0⟩ issResp.st) := by
  cases hiss : S.verify pk (tag n c0 0) issResp.s0 && S.verify pk (tag n c1 0) issResp.s1 with
  | false => simp only [WordSignatureScheme.toScheme_verify, hiss, Bool.not_false, ↓reduceIte]
  | true =>
    simp only [WordSignatureScheme.toScheme_verify, hiss, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    simpa only [Nat.sub_self] using
      run_simPreLoopIterate_eq Com tag S bound sys nfGen adv (preRounds := preRounds)
        (challengeSpends := challengeSpends) n st.ck st.dummyNf pk ctx b
        (st.hop + 1) (preRounds n) (le_refl _) ⟨nf0, t0, 0⟩ ⟨nf1, t1, 0⟩ issResp.st

private theorem eval_resumeSpendWord_eq (isChal : Bool)
    (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (b : Bool) (pk ctx : List Bool) (note0 note1 : SimNote (List Bool))
    (cClient : Bool) (d : ℕ) (advSt nfPrime : List Bool) (tPrime round : ℕ)
    (hround : round < if isChal then challengeSpends n else preRounds n) :
    let sel1 := !isChal && cClient
    let noteSel := if sel1 then note1 else note0
    let env := wordSimEnv Com tag S bound sys nfGen n st.ck st.dummyNf
    let advT := adv.toTyped (preRounds n) (challengeSpends n) n
    ProbComp.eval (resumeSpendWord Com tag S bound sys nfGen preRounds challengeSpends
      adv isChal n st cStar b pk ctx note0 note1 cClient d advSt nfPrime tPrime round) =
    ProbComp.eval (do
      let pi ← env.sys.simulate env.ck (.spend ⟨pk, ctx, noteSel.nf, d, cStar⟩)
      let finTyped := if h : isChal then
          advT.finalizeChallenge ⟨round, by simpa [h] using hround⟩ advSt noteSel.nf d cStar pi
        else
          advT.finalizePre ⟨round, by simpa [h] using hround⟩ advSt noteSel.nf d cStar pi
      let resp ← finTyped
      if !(resp.refund < env.bound && env.S.verify pk (env.tag cStar resp.refund) resp.sig) then
        if isChal then advT.guess resp.st else return false
      else
        let noteUpdated : SimNote (List Bool) := ⟨nfPrime, tPrime, resp.refund⟩
        let note0' := if sel1 then note0 else noteUpdated
        let note1' :=
          if isChal then ⟨[], note1.bal + note1.ref - d, resp.refund⟩
          else if cClient then noteUpdated else note1
        typedSimLoop env advT pk ctx b (st.hop + 1)
          ((if isChal then challengeSpends n else preRounds n) - (round + 1)) isChal
          (Nat.sub_le _ _) note0' note1' resp.st) := by
  intro sel1 noteSel env advT
  -- Discharge the round-range guard and align the finalize-stage adversary output decoding.
  dsimp only [resumeSpendWord]
  simp only [hround, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [env, wordSimEnv, advT, WordProverSystem.prover, pmf_norm]
  have hfin (pi : List Bool) :
      ProbComp.eval (if h : isChal = true then
        (adv.toTyped (preRounds n) (challengeSpends n) n).finalizeChallenge
          ⟨round, by simpa [h] using hround⟩ advSt noteSel.nf d cStar pi
      else
        (adv.toTyped (preRounds n) (challengeSpends n) n).finalizePre
          ⟨round, by simpa [h] using hround⟩ advSt noteSel.nf d cStar pi) =
      (ProbComp.eval
        (if isChal then adv.finalizeChallenge n round advSt noteSel.nf d cStar pi
         else adv.finalizePre n round advSt noteSel.nf d cStar pi)).map
        spendRespDecoder.decode := by
    cases isChal <;> simp [WordUnlinkAdversary.toTyped]
  simp only [hfin, pmf_norm]
  peel_binds pi rawResp
  set resp := spendRespDecoder.decode rawResp
  -- Split on refund-bound and issuer-signature verification, then hand off to the loop law.
  cases hok : resp.refund < bound n && S.verify pk (tag n cStar resp.refund) resp.sig with
  | false =>
    cases isChal <;>
      simp [resp, hok, WordSignatureScheme.toScheme_verify, WordUnlinkAdversary.toTyped]
  | true =>
    dsimp only [resp] at hok ⊢
    simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    cases isChal with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hround ⊢
      have hsub : preRounds n - (preRounds n - (round + 1)) = round + 1 := by omega
      simpa [hsub, sel1, typedSimLoop_false, wordSimEnv, WordProverSystem.prover] using
        run_simPreLoopIterate_eq Com tag S bound sys nfGen adv (preRounds := preRounds)
          (challengeSpends := challengeSpends) n st.ck st.dummyNf pk ctx b (st.hop + 1)
          (preRounds n - (round + 1)) (Nat.sub_le _ _) _ _ resp.st
    | true =>
      simp only [↓reduceIte] at hround ⊢
      have hsub : challengeSpends n - (challengeSpends n - (round + 1)) = round + 1 := by omega
      simpa [hsub, sel1, typedSimLoop_true, wordSimEnv, WordProverSystem.prover] using
        run_simChalLoopIterate_eq Com tag S bound sys nfGen adv (preRounds := preRounds)
          (challengeSpends := challengeSpends) n st.ck st.dummyNf pk ctx (st.hop + 1)
          (challengeSpends n - (round + 1)) (Nat.sub_le _ _) _ _ _ resp.st

/-- Exact `PMF` law equality between `resumeAfterComWord` and `Unlinkability.resumeAfterCom`. -/
theorem eval_resumeAfterComWord_eq
    (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool) :
    ProbComp.eval (resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends
        adv n st cStar) =
      ProbComp.eval (resumeAfterCom
        (wordSimEnv Com tag S bound sys nfGen n st.ck st.dummyNf)
        (adv.toTyped (preRounds n) (challengeSpends n) n) st.hop
        (st.cont.toTyped (preRounds n) (challengeSpends n)) cStar) := by
  cases hcont : st.cont with
  | done res =>
    simp [resumeAfterComWord, hcont, WordSimContinuation.toTyped, resumeAfterCom]
  | issue0 v =>
    rcases v with ⟨b, pk, ctx, t0, t1, advSt, nf0⟩
    rw [resumeAfterComWord, hcont]
    dsimp only [WordSimContinuation.toTyped, resumeAfterCom, wordSimEnv]
    simp only [resumeIssue0Word, WordOpeningCommitment.openingCommitment,
      WordProverSystem.prover, WordUnlinkAdversary.toTyped, pmf_norm]
    peel_binds pi0 nf1 r1 pi1 rawIss
    exact eval_issueVerifyGate_eq Com tag S bound sys nfGen preRounds challengeSpends adv n st b
      pk ctx nf0 nf1 cStar (Com.eval n st.ck (encCommitMsg ⟨nf1, ctx, t1⟩) r1) t0 t1
      (issueRespDecoder.decode rawIss)
  | issue1 v =>
    rcases v with ⟨b, pk, ctx, t0, t1, advSt, nf0, c0, pi0, nf1⟩
    rw [resumeAfterComWord, hcont]
    dsimp only [WordSimContinuation.toTyped, resumeAfterCom]
    simp only [resumeIssue1Word, wordSimEnv, WordProverSystem.prover,
      WordUnlinkAdversary.toTyped, pmf_norm]
    peel_binds pi1 rawIss
    exact eval_issueVerifyGate_eq Com tag S bound sys nfGen preRounds challengeSpends adv n st b
      pk ctx nf0 nf1 c0 cStar t0 t1 (issueRespDecoder.decode rawIss)
  | pre v =>
    rcases v with ⟨b, pk, ctx, note0, note1, cClient, d, advSt, nfPrime, tPrime, i⟩
    by_cases hi : i < preRounds n
    · simpa [resumeAfterComWord, hcont, WordSimContinuation.toTyped, hi, typedSimLoop_false,
        resumeAfterCom] using
        eval_resumeSpendWord_eq Com tag S bound sys nfGen preRounds challengeSpends adv false n st
          cStar b pk ctx note0 note1 cClient d advSt nfPrime tPrime i (by simpa using hi)
    · simp [resumeAfterComWord, hcont, resumeSpendWord, hi, WordSimContinuation.toTyped,
        resumeAfterCom]
  | chal v =>
    rcases v with ⟨pk, ctx, noteAct, balOther, refOther, advSt, d, nfPrime, tPrime, j⟩
    by_cases hj : j < challengeSpends n
    · simpa [resumeAfterComWord, hcont, WordSimContinuation.toTyped, hj, typedSimLoop_true,
        resumeAfterCom] using
        eval_resumeSpendWord_eq Com tag S bound sys nfGen preRounds challengeSpends adv true n st
          cStar false pk ctx noteAct ⟨[], balOther, refOther⟩ false d advSt nfPrime tPrime j
          (by simpa using hj)
    · simp [resumeAfterComWord, hcont, resumeSpendWord, hj, WordSimContinuation.toTyped,
        resumeAfterCom]

end Resumption

end SimLoops

end Cslib.Crypto.AnonymousToken.Unlinkability
