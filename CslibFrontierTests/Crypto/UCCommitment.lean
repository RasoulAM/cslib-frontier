/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfHCom2
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2CircuitFamilyOfBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComChallengeSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComDeliverySteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComNetSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBCBitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Completeness
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.BitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.Growth
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.BitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.SwapTransport
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.HonestIdealGame
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Crypto.Protocols.UC.Functionality.CommitmentConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitmentConcrete
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# UC commitment and RO commitment PPT tests
-/

set_option linter.privateModule false

/-!
## Tests for ideal UC bit commitment and the Canetti–Fischlin impossibility theorem

We verify non-vacuity and concrete behavior of `fcom` and `PlainCommitmentScheme`:
1. `trivialScheme` commits by sending the bit `b` in the clear (`commit _ b := pure (b, ())`,
   `verify _ c _ := pure (some c)`): it is deterministic (`IsPolyBounded 0 0`) and perfectly
   complete (`trivialScheme_perfectlyComplete`), so its honest UC execution (`C = ∅`) succeeds with
   probability `1`, yet by Canetti–Fischlin it cannot UC-realize `fcom`
   (`not_realizes_trivialScheme`) or emulate `fcom` within error `1 / 5`
   (`not_realizesWithin_trivialScheme`).
2. `oneTimePadScheme` masks the committed bit with a uniform Boolean pad `r` in the commit phase
   (`c = b ^^ r`, `o = r`) and unmasks `c ^^ o` on opening: its commit message alone is
   information-theoretically hiding, it is polynomial-call bounded (`IsPolyBounded 1 0`) and
   perfectly complete (`oneTimePadScheme_perfectlyComplete`). In the uncorrupted case (`C = ∅`)
   the explicit simulator `oneTimePadEmptySim` perfectly simulates two fixed honest schedules:
   `honestCommitEnv` (`advantage_oneTimePadEmptySim_honestCommitEnv`) and every predicate of the
   eight fields of `HonestView` recorded by the ten-query schedule `honestViewEnv` (committer
   replies, receiver replies before and after each delivery, and the `(c, o)` transcript;
   `advantage_oneTimePadEmptySim_honestViewEnv`). This is not a simulation of every `C = ∅`
   environment. Nevertheless, by the Canetti–Fischlin argument it cannot UC-realize `fcom` against
   static corruptions (`not_realizes_oneTimePadScheme`).
-/

namespace CslibFrontierTests.Crypto.UCCommitment

open Polynomial
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Deterministic plain-model commitment scheme that sends `b` as the commit message and `()` as the
opening message. -/
def trivialScheme : PlainCommitmentScheme Bool Unit where
  commit _ b := pure (b, ())
  verify _ c _ := pure (some c)

theorem trivialScheme_isPolyBounded : trivialScheme.IsPolyBounded 0 0 where
  commit κ b := by
    rw [Polynomial.eval_zero]
    exact OracleComp.IsCostBounded.pure _ 0
  verify κ c o := by
    rw [Polynomial.eval_zero]
    exact OracleComp.IsCostBounded.pure _ 0

theorem trivialScheme_toProtocol_polyBounded : trivialScheme.toProtocol.PolyBounded (0 + 0) :=
  trivialScheme.toProtocol_polyBounded trivialScheme_isPolyBounded

@[simp] theorem acceptGame_trivialScheme (κ : ℕ) (b : Bool) :
    trivialScheme.acceptGame κ b = PMF.pure true := by
  simp [PlainCommitmentScheme.acceptGame, trivialScheme]

@[simp] theorem acceptProb_trivialScheme (κ : ℕ) (b : Bool) :
    trivialScheme.acceptProb κ b = 1 := by
  simp [PlainCommitmentScheme.acceptProb, Game.succProbability]

theorem trivialScheme_perfectlyComplete : trivialScheme.PerfectlyComplete :=
  acceptProb_trivialScheme

/-- Honest UC execution (`C = ∅`) of `trivialScheme` with `honestCommitEnv b` outputs `true` with
certainty. -/
example (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec trivialScheme.toProtocol (dummyAdversary 2 _ _) ∅ (honestCommitEnv b) κ z).eval =
      PMF.pure true := by
  rw [eval_exec_honestCommitEnv, acceptGame_trivialScheme]

-- Cross-module definitional unfolding check for `simCommit` and `simOpen` without `import all`.
example :
    let S : PlainCommitmentSim Bool Unit := fun _ _ =>
      { State := Unit, init := pure (), handle := fun q _ => match q with
          | .inr .readCommit => pure (.inr (.commitMsg (some true)), ())
          | .inr .readOpen => pure (.inr (.openMsg (some ())), ())
          | _ => pure (.inl none, ()) }
    (simCommit S 0).eval = PMF.pure ((.inr (.commitMsg (some true)), ()), false) ∧
    (simOpen S true 0 () false).eval = PMF.pure (.inr (.openMsg (some ()))) := by
  dsimp only [simCommit, simOpen]
  refine ⟨?_, ?_⟩
  · uc_norm [fcomCommittedView, Machine.runFrom, Machine.closeProgram]
  · simp only [StateT.run, liftNet]
    uc_norm

/-- Concrete Canetti–Fischlin bound for `trivialScheme`: for every pair of simulators `S₁, S₀`, the
four distinguishing advantages of `corruptReceiverEnv` and `corruptCommitterEnv` sum to at least
`1`. -/
theorem one_le_sum_advantage_trivialScheme
    (S₁ S₀ : PlainCommitmentSim Bool Unit)
    (κ : ℕ) (z : List Bool) :
    1 ≤
      advantage trivialScheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (corruptReceiverEnv trivialScheme false) κ z +
      advantage trivialScheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (corruptReceiverEnv trivialScheme true) κ z +
      advantage trivialScheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (corruptCommitterEnv S₁ false) κ z +
      advantage trivialScheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (corruptCommitterEnv S₁ true) κ z := by
  have h := acceptProb_add_le_one_add_advantage trivialScheme S₁ S₀ κ z
  rw [acceptProb_trivialScheme, acceptProb_trivialScheme] at h
  rw [← NNReal.coe_le_coe] at h ⊢
  push_cast at h ⊢
  linarith

/-- Concrete impossibility: `trivialScheme` cannot UC-realize `fcom` within constant error `1 / 5`
for any simulator budget polynomial `g`. -/
theorem not_realizesWithin_trivialScheme (g : Polynomial ℕ) :
    ¬ RealizesWithin trivialScheme.toProtocol fcom g (fun _ _ _ => (1 / 5 : ℝ≥0)) := by
  refine not_realizesWithin_fcom (pV := 0) trivialScheme_isPolyBounded.verify g
    (fun _ _ _ => (1 / 5 : ℝ≥0)) 0 ?_
  rw [acceptProb_trivialScheme, acceptProb_trivialScheme]
  norm_num

/-- Asymptotic impossibility: `trivialScheme` does not UC-realize `fcom`. -/
theorem not_realizes_trivialScheme : ¬ Realizes trivialScheme.toProtocol fcom :=
  not_realizes_fcom_of_perfectlyComplete trivialScheme_isPolyBounded.verify
    trivialScheme_perfectlyComplete

/-- Randomized one-time-pad commitment scheme: commits to `b` by sampling a uniform Boolean mask
`r ← unifFin 1` (`decide (r = 1)`) and sending `c = b ^^ mask` with opening `o = mask`. -/
def oneTimePadScheme : PlainCommitmentScheme Bool Bool where
  commit _ b := do
    let r ← ProbComp.unifFin 1
    let mask := decide (r.val = 1)
    return (b ^^ mask, mask)
  verify _ c o := pure (some (c ^^ o))

theorem oneTimePadScheme_isPolyBounded : oneTimePadScheme.IsPolyBounded 1 0 where
  commit κ b := by
    rw [Polynomial.eval_one]
    simp only [oneTimePadScheme, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query 1)
  verify κ c o := by
    rw [Polynomial.eval_zero]
    exact OracleComp.IsCostBounded.pure _ 0

theorem oneTimePadScheme_perfectlyComplete : oneTimePadScheme.PerfectlyComplete := fun κ b => by
  have hxor (r : Fin 2) :
      decide (some ((b ^^ decide (r.val = 1)) ^^ decide (r.val = 1)) = some b) = true := by
    cases b <;> fin_cases r <;> rfl
  simp only [PlainCommitmentScheme.acceptProb, PlainCommitmentScheme.acceptGame, oneTimePadScheme,
    bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, hxor, PMF.bind_const,
    Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- The ideal network port specification of `fcom`. -/
abbrev fcomIdealNet :=
  netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (RoutedNetR CommitmentOutput (Option CommitmentOutput))

/-- Explicit simulator for `oneTimePadScheme` in the uncorrupted case (`C = ∅`): when a commitment
is recorded in `fcom`, `.readCommit` samples and caches a uniform commit bit `c`; `.deliverCommit`
gates receipt delivery in `fcom` via `.deliverCommit`; once `fcom` reveals `some (.opened b)` on
`.query`, `.readOpen` computes `o := c ^^ b`; and `.deliverOpen` gates opening delivery in
`fcom` via `.deliverOpen`.

It forwards `.deliverCommit _` and `.deliverOpen _` without checking the delivered message, so it is
not a general `C = ∅` simulator: an environment that delivers `!c` instead of `c` and then polls the
receiver sees `none` in the real world but the receipt here. It is only used for the honest
schedules `honestCommitEnv` and `honestViewEnv`. -/
def oneTimePadEmptySim : PlainCommitmentSim Bool Bool := fun _ _ =>
  { State := Option Bool
    init := pure none
    handle := fun q st =>
      match q with
      | .inl _ => pure (.inl none, st)
      | .inr .readCommit => do
        let fcomSt ← ProbOracleComp.query (spec := fcomIdealNet) (Sum.inr .query)
        match fcomSt with
        | Sum.inr (some _) =>
          match st with
          | some c => return (.inr (.commitMsg (some c)), some c)
          | none =>
            let r ← ProbOracleComp.sample (ProbComp.unifFin 1)
            let c := decide (r.val = 1)
            return (.inr (.commitMsg (some c)), some c)
        | _ => return (.inr (.commitMsg none), st)
      | .inr (.deliverCommit _) => do
        let _ ← ProbOracleComp.query (spec := fcomIdealNet) (Sum.inr .deliverCommit)
        return (.inr .ack, st)
      | .inr .readOpen => do
        let fcomSt ← ProbOracleComp.query (spec := fcomIdealNet) (Sum.inr .query)
        match fcomSt, st with
        | Sum.inr (some (.opened b)), some c =>
          return (.inr (.openMsg (some (c ^^ b))), st)
        | _, _ => return (.inr (.openMsg none), st)
      | .inr (.deliverOpen _) => do
        let _ ← ProbOracleComp.query (spec := fcomIdealNet) (Sum.inr .deliverOpen)
        return (.inr .ack, st) }

private def otpIdealState (κ : ℕ) (st : Option Bool) (s : CommitmentState) :
    (execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).State := (st, s)

private def otpIdealReply (q : RoutedNetQ 2 CommitmentInput (PlainNetQ Bool Bool))
    (r : RoutedNetR CommitmentOutput (PlainNetR Bool Bool)) :
    execSpec 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (PlainNetQ Bool Bool))
      (RoutedNetR CommitmentOutput (PlainNetR Bool Bool)) (.inr q) := r

private theorem init_otpIdeal (κ : ℕ) :
    (execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).init =
      pure (otpIdealState κ none .idle) := rfl

private theorem handle_otpIdeal_commit (κ : ℕ) (b : Bool) (st : Option Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (0, .commit b))).run
      (otpIdealState κ st .idle) =
      pure (none, otpIdealState κ st (.committed b false)) := rfl

private theorem handle_otpIdeal_query_idle (κ : ℕ) (st : Option Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (1, .query))).run
      (otpIdealState κ st .idle) =
      pure (none, otpIdealState κ st .idle) := rfl

private theorem handle_otpIdeal_query_active (κ : ℕ) (st : Option Bool) (b : Bool)
    (phase : CommitmentPhase) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (1, .query))).run
      (otpIdealState κ st (.active b phase)) =
      pure (fcomLockedReply b phase, otpIdealState κ st (.active b phase)) := by
  rcases phase with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

private theorem handle_otpIdeal_query_committed_false (κ : ℕ) (st : Option Bool) (b : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (1, .query))).run
      (otpIdealState κ st (.committed b false)) =
      pure (none, otpIdealState κ st (.committed b false)) := rfl

private theorem handle_otpIdeal_query_committed_true (κ : ℕ) (st : Option Bool) (b : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (1, .query))).run
      (otpIdealState κ st (.committed b true)) =
      pure (some .receipt, otpIdealState κ st (.committed b true)) := rfl

private theorem handle_otpIdeal_query_opened_true (κ : ℕ) (st : Option Bool) (b : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (1, .query))).run
      (otpIdealState κ st (.opened b true)) =
      pure (some .receipt, otpIdealState κ st (.opened b true)) := rfl

private theorem handle_otpIdeal_readCommit (κ : ℕ) (b : Bool) (recDel : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inr (.inr .readCommit))).run
      (otpIdealState κ none (.committed b recDel)) =
      (fun r : Fin 2 =>
        (otpIdealReply (.inr .readCommit) (.inr (.commitMsg (some (decide (r.val = 1))))),
          otpIdealState κ (some (decide (r.val = 1))) (.committed b recDel))) <$>
        ProbOracleComp.sample (ProbComp.unifFin 1) := by
  change Equiv.prodAssoc _ _ _ <$>
    (corruptRouter (∅ : Finset (Fin 2)) (fcom.toProtocol κ ∅)).runFrom
      (liftNet (((oneTimePadEmptySim κ ∅).handle (.inr .readCommit)).run none))
      (.committed b recDel) = _
  dsimp only [oneTimePadEmptySim, StateT.run, liftNet]
  erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
    Machine.runFrom_query]
  change Equiv.prodAssoc _ _ _ <$>
    (pure (Sum.inr (some ValComOutput.receipt), ValComState.committed b recDel) >>= _) = _
  erw [pure_bind, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
    Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
  rfl

private theorem handle_otpIdeal_deliverCommit (κ : ℕ) (st : Option Bool) (b : Bool)
    (c : Bool) (recDel : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle
      (.inr (.inr (.deliverCommit c)))).run (otpIdealState κ st (.committed b recDel)) =
      pure (otpIdealReply (.inr (.deliverCommit c)) (.inr .ack),
        otpIdealState κ st (.committed b true)) := rfl

private theorem handle_otpIdeal_openCom (κ : ℕ) (st : Option Bool) (b : Bool) (recDel : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inl (0, .openCom))).run
      (otpIdealState κ st (.committed b recDel)) =
      pure (none, otpIdealState κ st (.opened b recDel)) := rfl

private theorem handle_otpIdeal_readOpen (κ : ℕ) (c b : Bool) (recDel : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle (.inr (.inr .readOpen))).run
      (otpIdealState κ (some c) (.opened b recDel)) =
      pure (otpIdealReply (.inr .readOpen) (.inr (.openMsg (some (c ^^ b)))),
        otpIdealState κ (some c) (.opened b recDel)) := rfl

private theorem handle_otpIdeal_deliverOpen (κ : ℕ) (st : Option Bool) (b o : Bool) :
    ((execMachine fcom.toProtocol oneTimePadEmptySim κ ∅).handle
      (.inr (.inr (.deliverOpen o)))).run (otpIdealState κ st (.opened b true)) =
      pure (otpIdealReply (.inr (.deliverOpen o)) (.inr .ack),
        otpIdealState κ st
          (.active b { opened := true, recDelivered := true, openDelivered := true })) := rfl

private theorem exec_fcom_oneTimePadEmptySim_honestCommitEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    exec fcom.toProtocol oneTimePadEmptySim ∅ (honestCommitEnv b) κ z =
      (ProbComp.unifFin 1 >>= fun _ => pure true) := by
  simp only [exec, Machine.run, Machine.link, honestCommitEnv, init_otpIdeal,
    Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
    pure_bind, map_bind]
  rw [handle_otpIdeal_commit]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_readCommit]
  simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
  refine bind_congr fun r => ?_
  simp only [otpIdealReply, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, map_bind]
  rw [handle_otpIdeal_deliverCommit]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_openCom]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_readOpen]
  simp only [otpIdealReply, Machine.closeProgram_pure, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind, map_bind]
  rw [handle_otpIdeal_deliverOpen]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_query_active]
  simp only [fcomLockedReply, Machine.closeProgram_pure, pure_bind, Machine.runFrom_pure, map_pure]
  cases b <;> rfl

/-- In the ideal world (`C = ∅`), running `honestCommitEnv b` with `oneTimePadEmptySim` against
`fcom` outputs `true` with probability `1`. -/
theorem eval_exec_fcom_oneTimePadEmptySim_honestCommitEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol oneTimePadEmptySim ∅ (honestCommitEnv b) κ z).eval = PMF.pure true := by
  rw [exec_fcom_oneTimePadEmptySim_honestCommitEnv]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-- `oneTimePadEmptySim` perfectly simulates the honest schedule `honestCommitEnv b` at `C = ∅`:
the distinguishing advantage on this environment is zero. -/
theorem advantage_oneTimePadEmptySim_honestCommitEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    advantage oneTimePadScheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _)
      oneTimePadEmptySim ∅ (honestCommitEnv b) κ z = 0 := by
  have hreal : (exec oneTimePadScheme.toProtocol (dummyAdversary 2 _ _) ∅
      (honestCommitEnv b) κ z).eval = PMF.pure true := by
    rw [eval_exec_honestCommitEnv]
    have hxor (r : Fin 2) :
        decide (some ((b ^^ decide (r.val = 1)) ^^ decide (r.val = 1)) = some b) = true := by
      cases b <;> fin_cases r <;> rfl
    simp only [PlainCommitmentScheme.acceptGame, oneTimePadScheme, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, hxor, PMF.bind_const]
  rw [advantage, hreal, eval_exec_fcom_oneTimePadEmptySim_honestCommitEnv]
  simp

/-- The view recorded by `honestViewEnv`: the committer's replies, the receiver's replies before and
after each delivery, and the network transcript `(c, o)`. -/
structure HonestView where
  /-- Committer `0`'s reply to `.commit b`. -/
  commitReply : Option CommitmentOutput
  /-- Receiver `1`'s reply to `.query` before the commit message is delivered. -/
  receiverBeforeDelivery : Option CommitmentOutput
  /-- The commit message `c` read from the network. -/
  commitMessage : Bool
  /-- Receiver `1`'s reply to `.query` after the commit message is delivered. -/
  receiverAfterCommitDelivery : Option CommitmentOutput
  /-- Committer `0`'s reply to `.openCom`. -/
  openReply : Option CommitmentOutput
  /-- Receiver `1`'s reply to `.query` after the opening but before the opening message is
  delivered. -/
  receiverBeforeOpenDelivery : Option CommitmentOutput
  /-- The opening message `o` read from the network. -/
  openMessage : Bool
  /-- Receiver `1`'s reply to `.query` after the opening message is delivered. -/
  receiverFinal : Option CommitmentOutput

/-- Environment that exercises the full honest commit-and-open schedule at `C = ∅` while recording
the committer's outputs on `.commit b` and `.openCom`, the receiver's outputs before and after
`.deliverCommit` and `.deliverOpen`, and the network transcript `(c, o)`, then evaluates an
arbitrary distinguisher predicate `P : HonestView → Bool`. -/
def honestViewEnv (b : Bool) (P : HonestView → Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (PlainNetQ Bool Bool))
      (RoutedNetR CommitmentOutput (PlainNetR Bool Bool)) := fun _ _ => do
  let outCom₀ ← ProbOracleComp.query
    (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inl (0, .commit b))
  let outRecPre ← ProbOracleComp.query
    (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inl (1, .query))
  let r₁ ← ProbOracleComp.query
    (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inr (.inr .readCommit))
  match r₁ with
  | .inr (.commitMsg (some c)) =>
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inr (.inr (.deliverCommit c)))
    let outRecMid ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inl (1, .query))
    let outOpen₀ ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inl (0, .openCom))
    let outRecPreOpen ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inl (1, .query))
    let r₂ ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inr (.inr .readOpen))
    match r₂ with
    | .inr (.openMsg (some o)) =>
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inr (.inr (.deliverOpen o)))
      let outRecFinal ← ProbOracleComp.query
        (spec := execSpec 2 CommitmentInput CommitmentOutput _ _) (Sum.inl (1, .query))
      return P
        { commitReply := outCom₀, receiverBeforeDelivery := outRecPre,
          commitMessage := c, receiverAfterCommitDelivery := outRecMid, openReply := outOpen₀,
          receiverBeforeOpenDelivery := outRecPreOpen, openMessage := o,
          receiverFinal := outRecFinal }
    | _ => return false
  | _ => return false

private def otpRealState (κ : ℕ) (s₁ : CommitterState Bool Bool) (s₂ : ReceiverState Bool) :
    (corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).State := (s₁, s₂)

private theorem init_otpReal (κ : ℕ) :
    (corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).init =
      pure (otpRealState κ .idle .waiting) := rfl

private theorem handle_otpReal_commit (κ : ℕ) (b : Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle (Sum.inl (0, .commit b))).run
      (otpRealState κ .idle .waiting) =
      (fun r : Fin 2 =>
        (none,
          otpRealState κ (.committed (b ^^ decide (r.val = 1)) (decide (r.val = 1))) .waiting)) <$>
        ProbOracleComp.sample (ProbComp.unifFin 1) := by
  simp [corruptRouter, PlainCommitmentScheme.toProtocol, oneTimePadScheme, otpRealState,
    StateT.run, bind_pure_comp, ProbOracleComp.sample_pure, Functor.map_map]

private theorem handle_otpReal_query_waiting (κ : ℕ) (s₁ : CommitterState Bool Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle (Sum.inl (1, .query))).run
      (otpRealState κ s₁ .waiting) =
      pure (none, otpRealState κ s₁ .waiting) := rfl

private theorem handle_otpReal_readCommit (κ : ℕ) (c o : Bool) (s₂ : ReceiverState Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle
      (Sum.inr (.inr .readCommit))).run (otpRealState κ (.committed c o) s₂) =
      pure (.inr (.commitMsg (some c)), otpRealState κ (.committed c o) s₂) := rfl

private theorem handle_otpReal_deliverCommit (κ : ℕ) (c o : Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle
      (Sum.inr (.inr (.deliverCommit c)))).run (otpRealState κ (.committed c o) .waiting) =
      pure (.inr .ack, otpRealState κ (.committed c o) (.committed c)) := by
  simp [corruptRouter, routeNet, PlainCommitmentScheme.toProtocol, otpRealState, StateT.run,
    Functor.map, StateT.map]

private theorem handle_otpReal_query_committed (κ : ℕ) (s₁ : CommitterState Bool Bool) (c : Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle (Sum.inl (1, .query))).run
      (otpRealState κ s₁ (.committed c)) =
      pure (some .receipt, otpRealState κ s₁ (.committed c)) := rfl

private theorem handle_otpReal_openCom (κ : ℕ) (c o : Bool) (s₂ : ReceiverState Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle (Sum.inl (0, .openCom))).run
      (otpRealState κ (.committed c o) s₂) =
      pure (none, otpRealState κ (.opened c o) s₂) := rfl

private theorem handle_otpReal_readOpen (κ : ℕ) (c o : Bool) (s₂ : ReceiverState Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle
      (Sum.inr (.inr .readOpen))).run (otpRealState κ (.opened c o) s₂) =
      pure (.inr (.openMsg (some o)), otpRealState κ (.opened c o) s₂) := rfl

private theorem handle_otpReal_deliverOpen (κ : ℕ) (c o : Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle
      (Sum.inr (.inr (.deliverOpen o)))).run (otpRealState κ (.opened c o) (.committed c)) =
      pure (.inr .ack, otpRealState κ (.opened c o) (.finished (some (c ^^ o)))) := by
  dsimp only [corruptRouter, routeNet, PlainCommitmentScheme.toProtocol, oneTimePadScheme,
    otpRealState, StateT.run, Functor.map, StateT.map]
  simp [ProbOracleComp.sample_pure]

private theorem handle_otpReal_query_finished (κ : ℕ) (s₁ : CommitterState Bool Bool) (b : Bool) :
    ((corruptRouter ∅ (oneTimePadScheme.toProtocol κ ∅)).handle (Sum.inl (1, .query))).run
      (otpRealState κ s₁ (.finished (some b))) =
      pure (some (.opened b), otpRealState κ s₁ (.finished (some b))) := rfl

private theorem exec_real_honestViewEnv (b : Bool) (P : HonestView → Bool)
    (κ : ℕ) (z : List Bool) :
    exec oneTimePadScheme.toProtocol (dummyAdversary 2 _ _) ∅ (honestViewEnv b P) κ z =
      (fun r : Fin 2 =>
        P
          { commitReply := none, receiverBeforeDelivery := none,
            commitMessage := b ^^ decide (r.val = 1), receiverAfterCommitDelivery := some .receipt,
            openReply := none, receiverBeforeOpenDelivery := some .receipt,
            openMessage := decide (r.val = 1),
            receiverFinal := some (.opened ((b ^^ decide (r.val = 1)) ^^ decide (r.val = 1))) }) <$>
        ProbComp.unifFin 1 := by
  rw [exec_dummyAdversary, map_eq_bind_pure_comp]
  simp only [Machine.run, Machine.link, honestViewEnv, init_otpReal,
    Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
    pure_bind, map_bind]
  rw [handle_otpReal_commit]
  simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
  refine bind_congr fun r => ?_
  rw [handle_otpReal_query_waiting]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpReal_readCommit]
  simp only [Machine.closeProgram_pure, pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.closeProgram_bind, map_bind]
  rw [handle_otpReal_deliverCommit]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpReal_query_committed]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpReal_openCom]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpReal_query_committed]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpReal_readOpen]
  simp only [Machine.closeProgram_pure, pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.closeProgram_bind, map_bind]
  rw [handle_otpReal_deliverOpen]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpReal_query_finished]
  simp only [Machine.closeProgram_pure, pure_bind, Machine.runFrom_pure, map_pure,
    Function.comp_apply]

private theorem exec_fcom_oneTimePadEmptySim_honestViewEnv (b : Bool) (P : HonestView → Bool)
    (κ : ℕ) (z : List Bool) :
    exec fcom.toProtocol oneTimePadEmptySim ∅ (honestViewEnv b P) κ z =
      (fun r : Fin 2 =>
        P
          { commitReply := none, receiverBeforeDelivery := none,
            commitMessage := decide (r.val = 1), receiverAfterCommitDelivery := some .receipt,
            openReply := none, receiverBeforeOpenDelivery := some .receipt,
            openMessage := decide (r.val = 1) ^^ b, receiverFinal := some (.opened b) }) <$>
        ProbComp.unifFin 1 := by
  rw [map_eq_bind_pure_comp]
  simp only [exec, Machine.run, Machine.link, honestViewEnv, init_otpIdeal,
    Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
    pure_bind, map_bind]
  rw [handle_otpIdeal_commit]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_query_committed_false]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_readCommit]
  simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
  refine bind_congr fun r => ?_
  simp only [otpIdealReply, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_bind, map_bind]
  rw [handle_otpIdeal_deliverCommit]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_query_committed_true]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_openCom]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_query_opened_true]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_readOpen]
  simp only [otpIdealReply, Machine.closeProgram_pure, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind, map_bind]
  rw [handle_otpIdeal_deliverOpen]
  simp only [Machine.closeProgram_pure, pure_bind]
  rw [handle_otpIdeal_query_active]
  simp only [fcomLockedReply, Machine.closeProgram_pure, pure_bind, Machine.runFrom_pure,
    map_pure, Function.comp_apply, ite_true]

/-- For every bit `b` and every distinguisher predicate `P : HonestView → Bool`, the real (`C = ∅`,
`dummyAdversary`) and ideal (`C = ∅`, `oneTimePadEmptySim`) executions of `honestViewEnv b P` have
identical output distributions. -/
theorem eval_exec_oneTimePadEmptySim_honestViewEnv (b : Bool) (P : HonestView → Bool)
    (κ : ℕ) (z : List Bool) :
    (exec oneTimePadScheme.toProtocol (dummyAdversary 2 _ _) ∅ (honestViewEnv b P) κ z).eval =
      (exec fcom.toProtocol oneTimePadEmptySim ∅ (honestViewEnv b P) κ z).eval := by
  rw [exec_real_honestViewEnv, exec_fcom_oneTimePadEmptySim_honestViewEnv,
    ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_unifFin]
  cases b
  · congr 1
    ext r
    fin_cases r <;> rfl
  · calc
      PMF.map _ (Probability.PMF.uniformOfFintype (Fin 2))
        = PMF.map _ (PMF.map (Equiv.swap (0 : Fin 2) 1)
            (Probability.PMF.uniformOfFintype (Fin 2))) := by
          rw [Probability.PMF.uniformOfFintype_map_equiv (Equiv.swap (0 : Fin 2) 1)]
      _ = PMF.map _ (Probability.PMF.uniformOfFintype (Fin 2)) := by
          rw [PMF.map_comp]
          congr 1
          ext r
          fin_cases r <;> rfl

/-- `oneTimePadEmptySim` perfectly simulates the honest schedule `honestViewEnv b P`: the
advantage is zero for every committed bit `b` and every predicate `P : HonestView → Bool`. -/
theorem advantage_oneTimePadEmptySim_honestViewEnv (b : Bool) (P : HonestView → Bool)
    (κ : ℕ) (z : List Bool) :
    advantage oneTimePadScheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _)
      oneTimePadEmptySim ∅ (honestViewEnv b P) κ z = 0 := by
  rw [advantage, eval_exec_oneTimePadEmptySim_honestViewEnv]
  simp

/-- Even though `oneTimePadScheme`'s commit message `b ^^ mask` hides `b` perfectly and the honest
schedules `honestCommitEnv` and `honestViewEnv` are perfectly simulated when `C = ∅`, it still
cannot UC-realize `fcom` in the plain model against static corruptions. -/
theorem not_realizes_oneTimePadScheme : ¬ Realizes oneTimePadScheme.toProtocol fcom :=
  not_realizes_fcom_of_perfectlyComplete oneTimePadScheme_isPolyBounded.verify
    oneTimePadScheme_perfectlyComplete

/-- Plain-model commitment scheme whose `verify` rejects mismatched openings (`c ≠ o` returns
`none`), witnessing sticky-receipt behavior on `PlainCommitmentScheme.toProtocol`. -/
def rejectingPlainScheme : PlainCommitmentScheme Bool Bool where
  commit _ b := pure (b, b)
  verify _ c o := pure (if c = o then some c else none)

/-- Positive and negative sticky-receipt witness for `rejectingPlainScheme.toProtocol` at `C = {0}`:
a valid opening `(b, b)` yields `some (.opened b)`, while a rejected opening `(false, true)`
transitions to `.finished none` and continues returning `some .receipt` rather than `none`. -/
example (κ : ℕ) (b : Bool) :
    let proto := rejectingPlainScheme.toProtocol κ {0}
    (proto.handle (.inr (.deliverCommit b))).run (.idle, .waiting) =
      pure (.ack, (.idle, .committed b)) ∧
    (proto.handle (.inl (1, .query))).run (.idle, .committed b) =
      pure (some .receipt, (.idle, .committed b)) ∧
    (proto.handle (.inr (.deliverOpen b))).run (.idle, .committed b) =
      pure (.ack, (.idle, .finished (some b))) ∧
    (proto.handle (.inl (1, .query))).run (.idle, .finished (some b)) =
      pure (some (.opened b), (.idle, .finished (some b))) ∧
    (proto.handle (.inr (.deliverOpen true))).run (.idle, .committed false) =
      pure (.ack, (.idle, .finished none)) ∧
    (proto.handle (.inl (1, .query))).run (.idle, .finished none) =
      pure (some .receipt, (.idle, .finished none)) := by
  refine ⟨rfl, rfl, ?_, rfl, ?_, rfl⟩
  · simp [PlainCommitmentScheme.toProtocol, rejectingPlainScheme, StateT.run,
      ProbOracleComp.sample_pure]
  · simp [PlainCommitmentScheme.toProtocol, rejectingPlainScheme, StateT.run,
      ProbOracleComp.sample_pure]

end CslibFrontierTests.Crypto.UCCommitment

/-!
## Module-Mode Tests for Strict-PPT UC Emulation of Random-Oracle Commitment

Ordinary `module` client exercising `ROCommitment.Ports`, `ROCommitment.Certificates`, and
`ROCommitment.Realize` through public exports alone (#8377, #5293):
* concrete wire-layout `decide` checks for every constructor of `fcomIdealNetPort` and
  `roCommitRealNetPort` (encoding, decoding, and off-image normalization);
* `rfl` compatibility with `coinTossRealNetPort`;
* a concrete non-dummy admissible adversary on a `Unit`/`Unit` control port instantiating
  `roCommit_emulatesOn_admissible`;
* boundary witnesses showing a reply-dependent adversary fails `SteadyAdversaryAdmissible` and
  that `roCommitSim` is not universally `Machine.IsReplyBounded`;
* an interactive strict-PPT environment exercising `roCommit_dummy_witness` across all
  `C : Finset (Fin 2)`.
-/

namespace CslibFrontierTests.Crypto.UCROCommitmentPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Concrete wire-layout checks for `fcomIdealNetPort` and `roCommitRealNetPort` -/

example :
    fcomIdealNetPort.query (.inl (0, .commit false)) = [false, false, false, false] ∧
    fcomIdealNetPort.query (.inl (0, .commit true)) = [false, false, false, true] ∧
    fcomIdealNetPort.query (.inl (1, .openCom)) = [false, true, true, false, true, false] ∧
    fcomIdealNetPort.query (.inl (1, .query)) = [false, true, true, false, true, true] ∧
    fcomIdealNetPort.query (.inr .query) = [true] ∧
    fcomIdealNetPort.query (.inr .deliverCommit) = [true, true, false] ∧
    fcomIdealNetPort.query (.inr .deliverOpen) = [true, true, true] := by
  decide

example :
    fcomIdealNetPort.reply (.inl none) = [false] ∧
    fcomIdealNetPort.reply (.inl (some .receipt)) = [false, true] ∧
    fcomIdealNetPort.reply (.inl (some (.opened false))) = [false, true, true, false] ∧
    fcomIdealNetPort.reply (.inl (some (.opened true))) = [false, true, true, true] ∧
    fcomIdealNetPort.reply (.inr none) = [true] ∧
    fcomIdealNetPort.reply (.inr (some .receipt)) = [true, true] ∧
    fcomIdealNetPort.reply (.inr (some (.opened false))) = [true, true, true, false] ∧
    fcomIdealNetPort.reply (.inr (some (.opened true))) = [true, true, true, true] := by
  decide

example :
    roCommitRealNetPort.query (.inl (0, .commit true)) = [false, false, false, true] ∧
    roCommitRealNetPort.query (.inl (0, .openCom)) = [false, false, true, false] ∧
    roCommitRealNetPort.query (.inl (1, .query)) = [false, true, true, false, true, true] ∧
    roCommitRealNetPort.query (.inr (.inl .readCommit)) = [true, false, false, false] ∧
    roCommitRealNetPort.query (.inr (.inl .readOpen)) = [true, false, false, true] ∧
    roCommitRealNetPort.query (.inr (.inl (.deliverCommit 1))) =
      [true, false, true, false, true] ∧
    roCommitRealNetPort.query (.inr (.inl (.deliverOpen (true, 1)))) =
      [true, false, true, true, true, true, false, true] ∧
    roCommitRealNetPort.query (.inr (.inr (.inl (0, (false, 1))))) =
      [true, true, false, false, true, false, false, true] ∧
    roCommitRealNetPort.query (.inr (.inr (.inl (1, (true, 0))))) =
      [true, true, false, true, true, false, true, true, false] ∧
    roCommitRealNetPort.query (.inr (.inr (.inr (true, 1)))) =
      [true, true, true, true, true, false, true] := by
  decide

example :
    roCommitRealNetPort.reply (.inl none) = [false] ∧
    roCommitRealNetPort.reply (.inl (some .receipt)) = [false, true] ∧
    roCommitRealNetPort.reply (.inl (some (.opened true))) = [false, true, true, true] ∧
    roCommitRealNetPort.reply (.inr (.inl .ack)) = [true, false] ∧
    roCommitRealNetPort.reply (.inr (.inl (.commitMsg none))) = [true, false, true, false] ∧
    roCommitRealNetPort.reply (.inr (.inl (.commitMsg (some 1)))) =
      [true, false, true, false, true, true] ∧
    roCommitRealNetPort.reply (.inr (.inl (.openMsg none))) = [true, false, true, true] ∧
    roCommitRealNetPort.reply (.inr (.inl (.openMsg (some (true, 1))))) =
      [true, false, true, true, true, true, true, false, true] ∧
    roCommitRealNetPort.reply (.inr (.inr (.inl none))) = [true, true, false] ∧
    roCommitRealNetPort.reply (.inr (.inr (.inl (some 1)))) = [true, true, false, true, true] ∧
    roCommitRealNetPort.reply (.inr (.inr (.inr 1))) = [true, true, true, true] := by
  decide

example :
    roCommitRealNetPort.queryDecoder.decode [true, false, true, false, true, false, false] =
      .inr (.inl (.deliverCommit 1)) ∧
    roCommitRealNetPort.replyDecoder.decode [true, true, true, true, false, false] =
      .inr (.inr (.inr 1)) ∧
    fcomIdealNetPort.queryDecoder.decode [] = .inl (0, .commit false) := by
  decide

/-! ### `CoinTossing` port compatibility -/

example : ∃ rawPort : WordPort CoinTossNetQ CoinTossNetR,
    coinTossRealNetPort =
      Computational.outerNetPort coinTossPartyPort rawPort fcomPartyPort fcomBackPort :=
  ⟨_, rfl⟩

/-! ### Non-dummy admissible adversary on a `Unit`/`Unit` control port -/

example :
    let unitDec : Decoder encUnit :=
      { decode := fun _ => ()
        decode_enc := fun _ => rfl
        computable :=
          (ComputableInPolyTime.const (encIn := encBits) (encOut := encUnit) ()).exists_degree }
    let unitPort : WordPort Unit Unit := ⟨encUnit, unitDec, encUnit, unitDec⟩
    let pollAdv : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ
        ROCommitFullNetR Unit Unit :=
      fun _ _ =>
        { State := PUnit
          init := pure PUnit.unit
          handle := fun _ s => do
            let _ ← ProbOracleComp.query (spec := netSpec ROCommitRoutedQ ROCommitRoutedR)
              (.inr (.inl .readCommit))
            return ((), s) }
    (roCommitSource unitPort).Eligible unitPort pollAdv ∧
    ∃ S, Computational.Witness fcomPartyPort unitPort
      (roCommitSource unitPort) (roCommitTarget Unit Unit)
      (roCommitProtocol id id) fcom.toProtocol pollAdv S := by
  intro unitDec unitPort pollAdv
  let netI := WordInterface.net roCommitRealNetPort
  let ctrlI := WordInterface.net unitPort
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hrb : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.replyBound) eX encUnary := by
    unfold eX encHandlerCall
    fun_prop
  have hq : IsOraclePPTOn eX encBits (fun x =>
      netI.reply (.inr (.inl .readCommit)) <$>
        ProbOracleComp.lowerWith netI x.1.replyBound
          (ProbOracleComp.query (spec := netSpec ROCommitRoutedQ ROCommitRoutedR)
            (.inr (.inl .readCommit)))) :=
    netI.isOraclePPTOn_lowerWith_query (.const _) (.const _) hrb
  have hhandle : IsOraclePPTOn eX (encProd encBits encBits) fun x =>
      wordHandle pollAdv netI ctrlI (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2 := by
    refine (hq.map (.const (encIn := encBits) (encOut := encProd encBits encBits) ([], []))).congr
      fun x _ o t => congrArg (fun p => ProbOracleComp.runWith o p t) ?_
    simp only [wordHandle, pollAdv, punitWordCodec, ProbOracleComp.lowerWith,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl
  have hppt : pollAdv.IsPPT roCommitRealNetPort unitPort :=
    ⟨⟨fun _ _ => punitWordCodec,
      (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn,
      hhandle,
      ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits) (encOut := encBits) [],
      fun _ _ => 0,
      (ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
        (encOut := encUnary) 0).polyBounded_length.mono fun _ => by simp,
      fun _ _ _ _ hr => by
        obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
        exact Nat.zero_le _⟩⟩
  have hadm : SteadyAdversaryAdmissible roCommitRealNetPort unitPort pollAdv :=
    { steady := by
        obtain ⟨c⟩ := hppt
        exact c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
      sends := ⟨fun _ _ => 5,
        ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
          (encOut := encUnary) 5,
        fun _ _ _ =>
          ((OracleComp.IsCostBounded.query (cost := netI.requestCost)
            (Sum.inr (.inr (.inl .readCommit)))).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by
            change (roCommitRealNetPort.query (.inr (.inl .readCommit))).length + 1 + 0 ≤ 5
            decide)⟩ }
  exact ⟨⟨hppt, hadm⟩,
    roCommit_emulatesOn_admissible ⟨.id', .id'⟩
      (Filter.Eventually.of_forall fun _ => le_rfl)
      (Filter.Eventually.of_forall fun _ => le_rfl)
      unitPort pollAdv ⟨hppt, hadm⟩⟩

/-! ### Boundary witnesses: non-admissible adversary and off-invariant `roCommitSim` reply -/

example :
    let unitDec : Decoder encUnit :=
      { decode := fun _ => ()
        decode_enc := fun _ => rfl
        computable :=
          (ComputableInPolyTime.const (encIn := encBits) (encOut := encUnit) ()).exists_degree }
    let unitPort : WordPort Unit Unit := ⟨encUnit, unitDec, encUnit, unitDec⟩
    let echoOpenAdv : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ
        ROCommitFullNetR Unit Unit :=
      fun _ _ =>
        { State := PUnit
          init := pure PUnit.unit
          handle := fun _ s => do
            match ← ProbOracleComp.query (spec := netSpec ROCommitRoutedQ ROCommitRoutedR)
                (.inr (.inl .readOpen)) with
            | .inr (.inl (.openMsg (some o))) =>
                let _ ← ProbOracleComp.query (spec := netSpec ROCommitRoutedQ ROCommitRoutedR)
                  (.inr (.inr (.inr o)))
                return ((), s)
            | _ => return ((), s) }
    ¬ SteadyAdversaryAdmissible roCommitRealNetPort unitPort echoOpenAdv := by
  intro unitDec unitPort echoOpenAdv
  rintro ⟨-, budget, -, hsends⟩
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let k : ℕ := budget p []
  have hbd := hsends p [] PUnit.unit
  dsimp only [echoOpenAdv, StateT.run, ProbOracleComp.query, OracleComp.query, bind,
    PFunctor.FreeM.bind, pure] at hbd
  obtain ⟨_, hcont₁⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hbd
  have hq₂ := hcont₁ (.inr (.inl (.openMsg (some (false, 2 ^ k)))))
  obtain ⟨hcost, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq₂
  have hlen := length_encNat_two_pow k
  have hqlen := length_encNat_le_roCommitRealNetPort_roBack (false, 2 ^ k)
  dsimp only at hqlen
  change (roCommitRealNetPort.query (.inr (.inr (.inr (false, 2 ^ k))))).length + 1 ≤ _ at hcost
  omega

example : ¬ Machine.IsReplyBounded (roCommitSim id id)
    (WordInterface.net fcomIdealNetPort) (WordInterface.net roCommitRealNetPort) := by
  rintro ⟨bound, -, hbound⟩
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let s : ROCommitSimState := { simCommit := some (2 ^ bound p) }
  have hle := hbound p (.inr (.inl .readCommit)) s
    ((.inr (.inl (.commitMsg (some (2 ^ bound p)))) : ROCommitRoutedR), s) (by
      simp only [p, s, roCommitSim, StateT.run, Finset.notMem_empty, ↓reduceIte,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact Set.mem_singleton_self _)
  have := length_encNat_two_pow (bound p)
  change (true :: false :: true :: false :: true :: encNat (2 ^ bound p)).length ≤ bound p at hle
  simp only [List.length_cons] at hle
  omega

/-! ### Interactive strict-PPT environment exercising `roCommit_dummy_witness` -/

private def extractROCommit : ROCommitRoutedR → ℕ
  | .inr (.inl (.commitMsg (some c))) => c
  | _ => 0

private def roCommitDeliverEnv :
    Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (spec := ROExecSpec) (.inl (0, .commit true))
    let msg ← ProbOracleComp.query (spec := ROExecSpec) (.inr (.inr (.inl .readCommit)))
    let _ ← ProbOracleComp.query (spec := ROExecSpec)
      (.inr (.inr (.inl (.deliverCommit (extractROCommit msg)))))
    let out ← ProbOracleComp.query (spec := ROExecSpec) (.inl (1, .query))
    return decide (out = some .receipt)

private theorem isPPT_roCommitDeliverEnv :
    roCommitDeliverEnv.IsPPT fcomPartyPort roCommitRealNetPort := by
  have : Finite CommitmentOutput := finite_commitmentOutput
  have hext : ComputableInPolyTime extractROCommit roCommitRealNetPort.reply encNat := by
    let rawToSum : ROCommitNetR → Option (Option ℕ ⊕ Option ROCommitQuery)
      | .ack => none
      | .commitMsg c => some (.inl c)
      | .openMsg o => some (.inr o)
    have hrawToSum : ComputableInPolyTime rawToSum roCommitRawNetPort.reply
        (encOption (encSum (encOption encNat) (encOption (encProd encBool encNat)))) :=
      .of_eq fun r => by cases r <;> rfl
    have hraw : ComputableInPolyTime
        (fun r : ROCommitNetR => match r with | .commitMsg (some c) => c | _ => 0)
        roCommitRawNetPort.reply encNat := by
      have h : (fun r : ROCommitNetR => match r with | .commitMsg (some c) => c | _ => 0) =
          fun r => ((rawToSum r).getD (.inr none)).elim (fun o => o.getD 0) (fun _ => 0) :=
        funext fun r => by
          cases r with
          | ack => rfl
          | commitMsg c => cases c <;> rfl
          | openMsg _ => rfl
      rw [h]
      realize_ppt
    have h : extractROCommit = Sum.elim (fun _ => 0) (Sum.elim
        (fun r : ROCommitNetR => match r with | .commitMsg (some c) => c | _ => 0)
        (fun _ => 0)) := funext fun r => by
      rcases r with _ | (r | _)
      · rfl
      · cases r with
        | ack => rfl
        | commitMsg c => cases c <;> rfl
        | openMsg _ => rfl
      · rfl
    rw [h]
    realize_ppt
  have hdel (c : ℕ) :
      roCommitRealNetPort.query (.inr (.inl (.deliverCommit c))) =
        true :: false :: true :: false :: encNat c := rfl
  simp only [Environment.IsPPT, roCommitDeliverEnv, WordInterface.exec, WordInterface.sum,
    WordInterface.net, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    Sum.map, Sum.elim_inl, Sum.elim_inr, hdel]
  realize_ppt

private theorem eval_exec_fcom_roCommitDeliverEnv (κ : ℕ) (z : List Bool) :
    ProbComp.eval (exec fcom.toProtocol (roCommitSim id id) ∅ roCommitDeliverEnv κ z) =
      PMF.pure true := by
  rw [← ROCommitmentInternal.g2_to_ideal id id (Finset.notMem_empty 0) roCommitDeliverEnv κ z]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [roCommitDeliverEnv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, ROCommitmentInternal.g2Step, Finset.notMem_empty, h10,
    Bool.false_eq_true, ↓reduceIte, ValComState.committed, PMF.map, Function.comp_apply,
    PMF.bind_bind, PMF.pure_bind, extractROCommit, decide_true, PMF.bind_const]

example :
    (∀ (κ : ℕ) (z : List Bool),
      ProbComp.eval (exec fcom.toProtocol (roCommitSim id id) ∅ roCommitDeliverEnv κ z) =
        PMF.pure true) ∧
    ∀ C : Finset (Fin 2),
      (roCommitSource roCommitRealNetPort).Eligible roCommitRealNetPort
        (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) ∧
      (roCommitSource roCommitRealNetPort).Tests fcomPartyPort roCommitRealNetPort
        (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) C roCommitDeliverEnv ∧
      Computational.Close
        (exec (roCommitProtocol id id) (dummyAdversary 2 _ _) C roCommitDeliverEnv)
        (exec fcom.toProtocol (roCommitSim id id) C roCommitDeliverEnv) :=
  ⟨eval_exec_fcom_roCommitDeliverEnv, fun C =>
    let htests := roCommitSource_tests_dummy C isPPT_roCommitDeliverEnv
    ⟨roCommitSource_eligible_dummy, htests,
      (roCommit_dummy_witness ⟨.id', .id'⟩
        (Filter.Eventually.of_forall fun _ => le_rfl)
        (Filter.Eventually.of_forall fun _ => le_rfl)).close C roCommitDeliverEnv htests⟩⟩

end CslibFrontierTests.Crypto.UCROCommitmentPPT

/-!
## Concrete UC tests for `fcomVal` separation breaks and active-state reachability

Non-vacuity and falsification checks (`0` new user exports) over `Fin 5`:
1. `leakyFcomVal` refutes `Game.IndistinguishableWithin` under `comHidingEnv` and
   `Game.WithinQueries` at `1 / 2 < 1`.
2. Reachable `.deliverCommit` execution trace inhabiting `execMachine_fcomVal_mem_support_active`'s
   support premise.
3. `equivocalFcomVal` refutes `Game.SuccWithin` under `comBindGame` and `bindWithin` at
   `1 / 3 < 1`.
-/

namespace CslibFrontierTests.Crypto.ConcreteCommitment

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def leakyFcomVal (sender : Fin 2) (E : Type) :
    IdealFunctionality 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) where
  State := ValComState E
  init _ _ := pure .idle
  onInput i x s := pure (s.stepInput sender i x)
  onBackdoor q s := pure <| match q with
    | .query =>
      (match s with
        | .idle => none
        | .active v _ => some (.opened v), s)
    | _ => s.stepBackdoor q

private def leakyComDistinguishEnv {E : Type} [DecidableEq E] (sender : Fin 2) (v₀ : E) :
    Environment 2 ComHidingInput (ValComOutput E)
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) :=
  fun _ _ => do
    let _ ← queryParty sender .commit
    let r ← queryAdv (.inr .query)
    return match r with
      | .inr (some (.opened v)) => decide (v = v₀)
      | _ => false

private theorem leakyComDistinguishEnv_isQueryBounded {E : Type} [DecidableEq E]
    (sender : Fin 2) (v₀ : E) (κ : ℕ) (z : List Bool) :
    (leakyComDistinguishEnv sender v₀ κ z).IsQueryBounded 2 := by
  have h1 : (queryParty (In := ComHidingInput) (Out := ValComOutput E)
      (AdvQ := RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (AdvR := RoutedNetR (ValComOutput E) (Option (ValComOutput E))) sender .commit).IsQueryBounded
      1 :=
    OracleComp.IsCostBounded.query _
  have h2 : (queryAdv (n := 2) (In := ComHidingInput) (Out := ValComOutput E)
      (AdvQ := RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (AdvR := RoutedNetR (ValComOutput E) (Option (ValComOutput E))) (.inr .query)).IsQueryBounded
      1 :=
    OracleComp.IsCostBounded.query _
  have htot : (leakyComDistinguishEnv sender v₀ κ z).IsQueryBounded (1 + (1 + 0)) :=
    h1.bind fun _ => h2.bind fun r =>
      match r with
      | .inr (some (.opened _)) => OracleComp.IsCostBounded.pure _ 0
      | _ => OracleComp.IsCostBounded.pure _ 0
  exact htot.mono (by decide)

private theorem eval_exec_leakyFcomVal_distinguish {E : Type} [DecidableEq E]
    (sender : Fin 2) (v₀ v : E) (C : Finset (Fin 2)) (hsender : sender ∉ C)
    (κ : ℕ) (z : List Bool) :
    (exec (leakyFcomVal sender E).toProtocol (dummyAdversary 2 _ _) C
      (comHidingEnv v (leakyComDistinguishEnv sender v₀)) κ z).eval =
      PMF.pure (decide (v = v₀)) := by
  let s₁ : ValComState E := .committed v false
  have hstep1 :
      ((corruptRouter C ((leakyFcomVal sender E).toProtocol κ C)).handle
        (.inl (sender, .commit v))).run .idle = pure (none, s₁) := by
    rw [corruptRouter_handle_inl_of_notMem C _ hsender]
    uc_norm [IdealFunctionality.toProtocol, leakyFcomVal, StateT.run, ValComState.stepInput, s₁,
      ValComState.committed]
  have hstep2 :
      ((corruptRouter C ((leakyFcomVal sender E).toProtocol κ C)).handle (.inr (.inr .query))).run
        s₁ = pure (.inr (some (.opened v)), s₁) := by
    rw [corruptRouter_handle_inr_inr]
    uc_norm [IdealFunctionality.toProtocol, leakyFcomVal, StateT.run, s₁, ValComState.committed]
  have hinit : ((corruptRouter C ((leakyFcomVal sender E).toProtocol κ C)).init).eval =
      PMF.pure (.idle : (corruptRouter C ((leakyFcomVal sender E).toProtocol κ C)).State) := rfl
  have hprog : comHidingEnv v (leakyComDistinguishEnv sender v₀) κ z =
      (do let _ ← queryParty sender (ValComInput.commit v)
          let r ← queryAdv (.inr .query)
          pure (match r with | .inr (some (.opened v')) => decide (v' = v₀) | _ => false)) := by
    simp only [comHidingEnv, leakyComDistinguishEnv, queryParty, queryAdv,
      OracleComp.interpret_bind, OracleComp.interpret_pure]
    rfl
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hinit, hprog]
  uc_norm [hstep1, hstep2]

private theorem advantage_leakyFcomVal_comHidingEnv_eq_one {E : Type} [DecidableEq E]
    (sender : Fin 2) {v₀ v₁ : E} (hv : v₀ ≠ v₁) (C : Finset (Fin 2)) (hsender : sender ∉ C)
    (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (leakyFcomVal sender E).toProtocol (dummyAdversary 2 _ _) C
        (comHidingEnv v₀ (leakyComDistinguishEnv sender v₀)) κ z).eval
      (exec (leakyFcomVal sender E).toProtocol (dummyAdversary 2 _ _) C
        (comHidingEnv v₁ (leakyComDistinguishEnv sender v₀)) κ z).eval = 1 := by
  rw [eval_exec_leakyFcomVal_distinguish sender v₀ v₀ C hsender κ z,
    eval_exec_leakyFcomVal_distinguish sender v₀ v₁ C hsender κ z]
  simp [Game.advantage, Game.succProbability, hv.symm]

private def equivocalFcomVal (sender : Fin 2) (E : Type) :
    IdealFunctionality 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) where
  State := ValComState E
  init _ _ := pure .idle
  onInput i x s := pure <|
    if i = sender then
      match x, s with
      | .commit v, .idle => (none, .committed v false)
      | .commit v, .active _ phase =>
        if !phase.opened then (none, .active v phase) else (none, s)
      | .openCom, s => (none, s.applyOpen)
      | _, _ => (none, s)
    else
      s.stepInput sender i x
  onBackdoor q s := pure (s.stepBackdoor q)

private def equivocalBindWitness {E : Type} (sender : Fin 2) (v₁ : E) (aux : List Bool) :
    ComBindInstance E CommitmentBackdoor (Option (ValComOutput E))
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) where
  adv := dummyAdversary 2 _ _
  body := fun _ _ => do
    let _ ← queryAdv (.inl (sender, .commit v₁))
    let _ ← queryAdv (.inl (sender, .openCom))
    let _ ← queryAdv (.inr .deliverCommit)
    let _ ← queryAdv (.inr .deliverOpen)
    pure ()
  aux := aux

private theorem equivocalBindWitness_isQueryBounded {E : Type} (sender : Fin 2) (v₁ : E)
    (aux : List Bool) (κ : ℕ) (C : Finset (Fin 2)) (z : List Bool) :
    ((equivocalBindWitness sender v₁ aux).adv κ C).IsBounded 1 ∧
      ((equivocalBindWitness sender v₁ aux).body κ z).IsQueryBounded 4 := by
  refine ⟨Machine.isBounded_id _, ?_⟩
  have hq : ∀ q : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor,
      (queryAdv (n := 2) (In := ValComInput E) (Out := ValComOutput E)
        (AdvQ := RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
        (AdvR := RoutedNetR (ValComOutput E) (Option (ValComOutput E))) q).IsQueryBounded 1 :=
    fun q => OracleComp.IsCostBounded.query _
  refine ((hq _).bind fun _ => (hq _).bind fun _ => (hq _).bind fun _ =>
    (hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem succProbability_comBindGame_equivocal_fin5 (κ : ℕ) :
    Game.succProbability
      (comBindGame (equivocalFcomVal 0 (Fin 5)).toProtocol {0}
        (fun _ => .committed (2 : Fin 5) true) 0 (2 : Fin 5)
        (equivocalBindWitness 0 (3 : Fin 5) []) κ) = 1 := by
  let F := equivocalFcomVal 0 (Fin 5)
  let st (s : ValComState (Fin 5)) :
      (execMachine F.toProtocol (dummyAdversary 2 _ _) κ {0}).State := ((), s)
  let s₁ : ValComState (Fin 5) := .active 3 { opened := false, recDelivered := true }
  let s₂ : ValComState (Fin 5) := .active 3 { opened := true, recDelivered := true }
  let s₃ : ValComState (Fin 5) :=
    .active 3 { opened := true, recDelivered := true, openDelivered := true }
  have hnetInl (x : ValComInput (Fin 5)) {s s' : ValComState (Fin 5)}
      (hx : F.onInput 0 x s = pure (none, s')) :
      Machine.closeEval (((execMachine F.toProtocol (dummyAdversary 2 _ _) κ {0}).handle
          (.inr (.inl (0, x)))).run (st s)) = PMF.pure (.inl none, st s') := by
    rw [execMachine_handle_inr]
    uc_norm [st, liftNet, queryNet, dummyAdversary, Machine.id, StateT.lift,
      corruptRouter_handle_inr_inl_of_mem ({0} : Finset (Fin 2)) _
        (Finset.mem_singleton_self (0 : Fin 2)),
      IdealFunctionality.toProtocol]
    dsimp only [StateT.run]
    rw [show F.onInput 0 x s = pure (none, s') from hx]
    uc_norm
  have hnetInr (bq : CommitmentBackdoor) {s s' : ValComState (Fin 5)}
      (hq : F.onBackdoor bq s = pure (none, s')) :
      Machine.closeEval (((execMachine F.toProtocol (dummyAdversary 2 _ _) κ {0}).handle
          (.inr (.inr bq))).run (st s)) = PMF.pure (.inr none, st s') := by
    rw [execMachine_handle_inr]
    uc_norm [st, liftNet, queryNet, dummyAdversary, Machine.id, StateT.lift,
      corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol]
    dsimp only [StateT.run]
    rw [show F.onBackdoor bq s = pure (none, s') from hq]
    uc_norm
  have hpoll : Machine.closeEval (((execMachine F.toProtocol (dummyAdversary 2 _ _) κ {0}).handle
        (.inl (1 - (0 : Fin 2), .query))).run (st s₃)) = PMF.pure (some (.opened 3), st s₃) := by
    rw [execMachine_handle_inl_of_notMem _ _ κ {0} (by decide)]
    dsimp only [st, IdealFunctionality.toProtocol, F, equivocalFcomVal, StateT.run, s₃,
      ValComState.stepInput, ValComState.receiverView]
    uc_norm
  have heval : comBindGame F.toProtocol {0} (fun _ => .committed (2 : Fin 5) true) 0 (2 : Fin 5)
      (equivocalBindWitness 0 (3 : Fin 5) []) κ = PMF.pure true := by
    have h1 : F.onInput 0 (.commit 3) (.committed 2 true) = pure (none, s₁) := by
      simp [F, equivocalFcomVal, s₁, ValComState.committed]
    have h2 : F.onInput 0 .openCom s₁ = pure (none, s₂) := by
      simp [F, equivocalFcomVal, s₁, s₂, ValComState.applyOpen]
    have h3 : F.onBackdoor .deliverCommit s₂ = pure (none, s₂) := rfl
    have h4 : F.onBackdoor .deliverOpen s₂ = pure (none, s₃) := by
      simp [F, equivocalFcomVal, s₂, s₃, ValComState.stepBackdoor, ValComState.applyDeliverOpen]
    have hinitA : ((dummyAdversary 2 (RoutedNetQ 2 (ValComInput (Fin 5)) CommitmentBackdoor)
        (RoutedNetR (ValComOutput (Fin 5)) (Option (ValComOutput (Fin 5)))) κ {0}).init).eval =
        PMF.pure () := rfl
    uc_norm [comBindGame, equivocalBindWitness, hinitA]
    change (Machine.closeEval (((execMachine F.toProtocol (dummyAdversary 2 _ _) κ {0}).handle
      (.inr (.inl (0, .commit 3)))).run (st (.committed 2 true)))).bind _ = _
    uc_norm [st, hnetInl (.commit 3) h1, hnetInl .openCom h2, hnetInr .deliverCommit h3,
      hnetInr .deliverOpen h4, hpoll]
  dsimp only [F] at heval
  simp [heval, Game.succProbability]

private def bindWithinFin5 :
    ℕ → Unit →
      ComBindInstance (Fin 5) CommitmentBackdoor (Option (ValComOutput (Fin 5)))
        (RoutedNetQ 2 (ValComInput (Fin 5)) CommitmentBackdoor)
        (RoutedNetR (ValComOutput (Fin 5)) (Option (ValComOutput (Fin 5)))) → Prop :=
  fun κ _ cfg => (cfg.adv κ {0}).IsBounded 1 ∧ (cfg.body κ cfg.aux).IsQueryBounded 4 ∧ cfg.aux = []

/-- `leakyFcomVal 0 (Fin 5)` fails `Game.IndistinguishableWithin` under `comHidingEnv` and
`Game.WithinQueries` at bound `1 / 2 < 1` via `2`-query `leakyComDistinguishEnv`. -/
example (κ : ℕ) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (leakyFcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) {1}
        (comHidingEnv (0 : Fin 5) Z) κ' []).eval)
      (fun Z κ' => (exec (leakyFcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) {1}
        (comHidingEnv (1 : Fin 5) Z) κ' []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt κ 2 (leakyComDistinguishEnv 0 (0 : Fin 5))
    (leakyComDistinguishEnv_isQueryBounded 0 0 κ [])
    (by
      rw [advantage_leakyFcomVal_comHidingEnv_eq_one 0 (by decide) {1} (by decide) κ []]
      norm_num)

/-- Reachable `.deliverCommit` execution trace inhabiting `execMachine_fcomVal_mem_support_active`'s
premise, paired with `Game.SuccWithin` refutation (`1 / 3 < 1`) against `equivocalFcomVal`. -/
example (κ : ℕ) :
    (∃ st₁ : (execMachine (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) κ {0}).State,
      (.inr none, st₁) ∈ (Machine.closeEval
        ((execMachine (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) κ {0}).runFrom
          (queryAdv (.inr CommitmentBackdoor.deliverCommit))
          ((), .committed 2 false))).support ∧
      ∃ ph', st₁.2 = .active (2 : Fin 5) ph') ∧
    ¬ Game.SuccWithin (comBindGame (equivocalFcomVal 0 (Fin 5)).toProtocol {0}
      (fun _ => .committed 2 true) 0 2) bindWithinFin5 (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have hqb := equivocalBindWitness_isQueryBounded (E := Fin 5) 0 3 [] κ {0} []
  have hmem : bindWithinFin5 κ () (equivocalBindWitness 0 (3 : Fin 5) []) := ⟨hqb.1, hqb.2, rfl⟩
  let sMid : (execMachine (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) κ {0}).State :=
    ((), .committed (2 : Fin 5) true)
  have hsup :
      (.inr none, sMid) ∈ (Machine.closeEval
        ((execMachine (fcomVal 0 (Fin 5)).toProtocol (dummyAdversary 2 _ _) κ {0}).runFrom
          (queryAdv (.inr CommitmentBackdoor.deliverCommit))
          ((), .committed 2 false))).support := by
    uc_norm [execMachine_handle_inr, liftNet, queryNet, corruptRouter_handle_inr_inr,
      IdealFunctionality.toProtocol, fcomVal, ValComState.stepBackdoor,
      ValComState.applyDeliverCommit]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  exact ⟨⟨sMid, hsup,
      execMachine_fcomVal_mem_support_active 0 2 _ (dummyAdversary 2 _ _) κ {0} _ () hsup⟩,
    Game.SuccWithin.not_of_lt κ () (equivocalBindWitness 0 (3 : Fin 5) []) hmem (by
      rw [succProbability_comBindGame_equivocal_fin5 κ]
      norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteCommitment

/-!
## Concrete UC tests for `fHCom`, `fHCom2`, `fHComAnd`, and `fMultiHCom`
-/

namespace CslibFrontierTests.Crypto.ConcreteUcHomomorphicCommitment

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Capacity monotonicity vs. boundary separation: within `HComWithinCap (fun _ => 2)` the error
is `0`, while dropping that guard allows `hcomCapBoundaryEnv` to achieve advantage `1` at `3` calls
against `cap₂ := fun _ => 3`, refuting error `1 / 2 < 1`. -/
example (sender : Fin 2) :
    Game.IndistinguishableWithin
      (ucDummyGame (fHCom sender (fun _ => 2)).toProtocol)
      (ucDummyGame (fHCom sender (fun _ => 3)).toProtocol)
      (fun κ (_ : Unit) test => True ∧ HComWithinCap (fun _ => 2) κ test) (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (fHCom sender (fun _ => 2)).toProtocol)
        (ucDummyGame (fHCom sender (fun _ => 3)).toProtocol)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨fHCom_cap_mono_indistinguishableWithin (fun _ => by decide),
   not_fHCom_cap_indistinguishableWithin_of_lt sender (cap₁ := fun _ => 2)
    (cap₂ := fun _ => 3) (κ := 0) (by decide) (ε := fun _ _ => 1 / 2) (by norm_num)⟩

/-- XOR-even linear-opening hiding vs. `4`-query odd-parity break: `fHComXorChallenge` has error
`0` when `openLin` is restricted to even parity (`allowOdd := false`), while `hcomOddOpenAttack`
achieves advantage `1` at `4` calls when `allowOdd := true`, refuting error `1 / 2 < 1`. -/
example (sender : Fin 2) :
    Game.IndistinguishableWithin
      (ucGame (fHComXorChallenge sender (fun _ => 2) 0 1 false false).toProtocol
        (dummyAdversary 2 _ _))
      (ucGame (fHComXorChallenge sender (fun _ => 2) 0 1 false true).toProtocol
        (dummyAdversary 2 _ _))
      ucWithinCalls (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (fHComXorChallenge sender (fun _ => 2) 0 1 true false).toProtocol)
        (ucDummyGame (fHComXorChallenge sender (fun _ => 2) 0 1 true true).toProtocol)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨fHCom_xorOpen_indistinguishableWithin sender (fun _ => 2) 0 1
     (dummyAdversary 2 _ _) ucWithinCalls,
   not_fHCom_xorOpen_indistinguishableWithin_of_lt sender (cap := fun _ => 2)
     (id₀ := 0) (id₁ := 1) (κ := 0) (by decide) (by decide) (by decide)
     (ε := fun _ _ => 1 / 2) (by norm_num)⟩

/-- Committed-AND soundness vs. `11`-query unchecked-AND break: `fHComAnd` gives `0` soundness
error for every adversary, while `brokenAndHCom (fun _ => 3)` refutes any error `1 / 2 < 1` at
`11` queries via `hcomBrokenAndAttack`. -/
example (sender : Fin 2)
    (A : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput HComAndBackdoor) (RoutedNetR HComAndOutput (Option HComAndOutput)))
    (C : Finset (Fin 2)) :
    Game.SuccWithin (hcomAndSoundGame sender (fHComAnd (fun _ => 3)) A C)
      (Resource := ℕ) (fun _ _ _ => True) (fun _ _ => 0) ∧
    ¬ Game.SuccWithin (hcomAndSoundGame sender (brokenAndHCom (fun _ => 3))
        (dummyAdversary 2 _ _) ∅)
      (fun κ q env => ProbOracleComp.IsQueryBounded (env κ) q)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨fHComAnd_andSound_succWithin sender (fun _ => 3) A C _,
   not_brokenAndHCom_andSound_succWithin_of_lt sender (cap := fun _ => 3) (κ := 0)
     (by decide) (ε := fun _ _ => 1 / 2) (by norm_num)⟩

/-- Boundary pair counts (`n = 0, 1, 2, 3`) for unordered-pair session indexing. -/
private example :
    pairCount 0 = 0 ∧ pairCount 1 = 0 ∧ pairCount 2 = 1 ∧ pairCount 3 = 3 := by
  decide

/-- Concrete ideal `fMultiHCom` execution trace (`n = 3`) plus `n = 1` isolated-party boundary. -/
private example :
    (let s0 : MultiHComState 3 := MultiHComState.init 3 2 true
     let s1 := (s0.stepInput 0 (.commit 0 true)).2
     let s2 := (s1.stepInput 0 (.commit 1 false)).2
     let s3 := (s2.stepBackdoor (.deliverCommit 0 0 2)).2
     let r2Com := (s3.stepInput 2 (.queryCommit 0 0)).1
     let s4 := (s3.stepInput 0 (.openLin [0, 1])).2
     let s5 := (s4.stepBackdoor (.deliverOpen 0 [0, 1] 2)).2
     let r2Open := (s5.stepInput 2 (.queryOpen 0 [0, 1])).1
     let s6 := (s5.stepBackdoor (.abort 0)).2
     let r1Com := (s6.stepInput 1 (.queryCommit 0 0)).1
     let r2OpenAfterAbort := (s6.stepInput 2 (.queryOpen 0 [0, 1])).1
     (s2.bank 0).allCommitted [0, 1] = true ∧
       r2Com = some (.committed 0 0) ∧
       r2Open = some (.openedLin 0 [0, 1] true) ∧
       r1Com = some .aborted ∧
       r2OpenAfterAbort = some (.openedLin 0 [0, 1] true)) ∧
    (let u0 : MultiHComState 1 := MultiHComState.init 1 1
     (u0.stepInput 0 (.queryCommit 0 0)).1 = none ∧
       (u0.stepInput 0 (.queryOpen 0 [0])).1 = none ∧
       (u0.stepBackdoor (.deliverCommit 0 0 0)).2 = u0) := by
  refine ⟨?_, ?_⟩
  · decide
  · refine ⟨rfl, rfl, rfl⟩

/-- Concrete `allAckMask`, `canDeliverCommit`, and `extractPairOpened` boundary checks (`κ = 0`). -/
private example :
    (let vk : VerKey 3 := ⟨1, ⟨0, 0, 2, 0⟩⟩
     let pub0 : MultiHComPubState 3 := {}
     let pub1 := (((pub0.setAckMask vk).setAckMask ⟨2, ⟨0, 0, 2, 0⟩⟩).setAckMask
       ⟨1, ⟨0, 0, 1, 0⟩⟩).setAckMask ⟨2, ⟨0, 0, 1, 0⟩⟩
     let pub2 := ((((pub1.setChallenge ⟨0, 0, 1, 0⟩ false).setResponse ⟨0, 0, 1, 0⟩ true).setVer
       ⟨1, ⟨0, 0, 1, 0⟩⟩).setVer ⟨2, ⟨0, 0, 1, 0⟩⟩).setVer vk |>.setVer ⟨2, ⟨0, 0, 2, 0⟩⟩
     allAckMask pub1 ⟨0, 0, 2, 0⟩ = true ∧
       canDeliverCommit 0 pub2 0 0 = true ∧
       extractPairOpened [0, 3] (some (.openedLin [0, 3] true)) = some true ∧
       extractPairOpened [0, 3] (some (.openedLin [0] true)) = none) := by
  decide


/-- Concrete `MultiHComSim` (`MultiHComSimState`, `pairSubBit`, `multiHComSim`,
`MultiHComIdealState`, `closeEval_multiHComIdeal_*`) checks for `n = 2`, `κ = 0`, `C = {0}`. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 1
    let hm1 := applySenderAllPeers (0 : Fin 2) (.commit (multiHComDataSlot 2 0 0) true)
      (fun _ => HCom2State.init (multiHComPairCap 2 cap 0))
    let s0 : MultiHComSimState 2 := { hm := hm1 }
    let sF0 := MultiHComState.init 2 1 true
    let e01 := findPair (0 : Fin 2) 1 (by decide)
    pairSubBit hm1 0 1 (by decide) 0 = some true ∧
      Machine.closeEval (((execMachine (fMultiHCom 2 cap).toProtocol
          (multiHComSim 2 cap) 0 {0}).handle (.inl (0, .commit 0 true))).run (s0, sF0)) =
        PMF.pure (none, (s0, sF0)) ∧
      Machine.closeEval (((execMachine (fMultiHCom 2 cap).toProtocol
          (multiHComSim 2 cap) 0 {0}).handle (.inr (.inl (0, .commit 0 true)))).run (s0, sF0)) =
        PMF.pure (.inl none, (s0, sF0)) ∧
      Machine.closeEval (((execMachine (fMultiHCom 2 cap).toProtocol
          (multiHComSim 2 cap) 0 {0}).handle
          (.inr (.inr (.sub e01 (.inl (0, .commit 0 true)))))).run (s0, sF0)) =
        (let res := stepPairSubRouted {0} e01 (.inl (0, .commit 0 true)) (s0.hm e01)
         PMF.pure (.inr (.inr res.1),
           ({ s0 with hm := Function.update s0.hm e01 res.2 }, sF0))) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simpa only [Finset.mem_singleton, ↓reduceIte] using
      closeEval_multiHComIdeal_party (n := 2) (fun κ => κ + 1) 0 {0} 0 (.commit 0 true) _ _
  · exact closeEval_multiHComIdeal_routedParty (n := 2) (fun κ => κ + 1) 0 {0} 0
      (.commit 0 true) _ _
  · exact closeEval_multiHComIdeal_subNet (n := 2) (fun κ => κ + 1) 0 {0}
      (findPair (0 : Fin 2) 1 (by decide)) (.inl (0, .commit 0 true)) _ _

/-- Concrete `MultiHComKernel` potential (`multiHComTotalBudget`, `slotBudget`, `kRem`,
`firstHonest`, `alive`) and `equivocating` witness (`n = 2` vs `n = 3`, `C = {0}`). -/
private example :
    let init2 : MultiHComIdealState 2 :=
      ({ hm := fun _ => HCom2State.init 3 }, MultiHComState.init 2 1 true)
    let s3 : MultiHComSimState 3 := { hm := fun _ => HCom2State.init 4 }
    let init3 : MultiHComIdealState 3 := (s3, MultiHComState.init 3 1 true)
    let hmEq : MultiHComSubState 3 :=
      fun e =>
        if e = findPair (0 : Fin 3) 1 (by decide) then
          ((HCom2State.init 4).stepInput (pairRoleOf (0 : Fin 3) 1) (.commit 0 true)).2
        else if e = findPair (0 : Fin 3) 2 (by decide) then
          ((HCom2State.init 4).stepInput (pairRoleOf (0 : Fin 3) 2) (.commit 0 false)).2
        else HCom2State.init 4
    ∃ hH : (Finset.univ \ ({0} : Finset (Fin 3))).Nonempty,
      firstHonest ({0} : Finset (Fin 3)) hH = 1 ∧
      kRem 0 ({0} : Finset (Fin 3)) s3 0 0 = 1 ∧
      alive 0 ({0} : Finset (Fin 3)) s3 0 0 ∧
      slotBudget 0 ({0} : Finset (Fin 3)) s3 0 0 = ((2 : ENNReal)⁻¹) ∧
      multiHComTotalBudget 0 1 ({0} : Finset (Fin 2)) init2 ≤ 0 ∧
      multiHComTotalBudget 0 1 ({0} : Finset (Fin 3)) init3 = ((2 : ENNReal)⁻¹) ∧
      equivocating 0 ({0} : Finset (Fin 3)) hmEq 0 0 := by
  have hH : (Finset.univ \ ({0} : Finset (Fin 3))).Nonempty := by decide
  have hal : alive 0 ({0} : Finset (Fin 3)) { hm := fun _ => HCom2State.init 4 } 0 0 := by
    intro _ _ _ ⟨_, hch, _⟩
    cases hch
  have hneq : ¬ equivocating 0 ({0} : Finset (Fin 3)) (fun _ => HCom2State.init 4) 0 0 := by
    rintro ⟨j₁, _, _, _, hne, _, b₁, _, hb, _⟩
    fin_cases j₁
    · exact hne rfl
    · cases hb
    · cases hb
  have hsb : slotBudget 0 ({0} : Finset (Fin 3)) { hm := fun _ => HCom2State.init 4 } 0 0 =
      ((2 : ENNReal)⁻¹) := by
    dsimp only [slotBudget]
    rw [ite_eq_right (not_not.mpr hal), ite_eq_right hneq]
    simp only [zero_add, pow_one]
  have hfh : firstHonest ({0} : Finset (Fin 3)) hH = 1 := by
    refine (Finset.min'_eq_iff _ hH 1).mpr ⟨by decide, fun y hy => ?_⟩
    fin_cases y
    · exact False.elim (by simp at hy)
    · decide
    · decide
  refine ⟨hH, hfh, by decide, hal, hsb, ?_, ?_,
    ⟨1, 2, by decide, by decide, by decide, by decide, true, false, by decide, by decide,
      by decide⟩⟩
  · have hcard2 : (Finset.univ \ ({0} : Finset (Fin 2))).card ≤ 1 := by decide
    simp only [multiHComTotalBudget, hcard2, ↓reduceIte, le_rfl]
  · have hcard3 : ¬ (Finset.univ \ ({0} : Finset (Fin 3))).card ≤ 1 := by decide
    simp only [multiHComTotalBudget, hcard3, ↓reduceIte, Finset.sum_singleton, Finset.range_one,
      hsb]

/-- Concrete `realMaskBit`, `realBits`, `realBits_isSome_congr_coins`, `mkRealParty`, `mkRealBank`,
`mkRealHm`, `mkRealMultiHCom`, and `multiHComKernel` checks (`n = 3`, `κ = 0`, `C = {0}`). -/
private example (ω : MaskCoins 3 0 1) :
    let s0 : MultiHComSimState 3 := { hm := fun _ => HCom2State.init 4 }
    let sF0 := MultiHComState.init 3 1 true
    let e01 := findPair (0 : Fin 3) 1 (by decide)
    realMaskBit 0 1 s0 sF0 ω ⟨0, 0, 0, 0⟩ = false ∧
      realBits 0 1 s0 sF0 ω 1 (multiHComMaskSlot 0 0 (0 : Fin 3) 0) = none ∧
      (realBits 0 1 s0 sF0 ω 1 0).isSome = (realBits 0 1 s0 sF0 (fun _ => true) 1 0).isSome ∧
      (mkRealParty 0 1 {0} s0 sF0 ω 0).dataCommitted 0 = false ∧
      (mkRealBank 0 1 {0} s0 sF0 ω e01 0).bits 0 = none ∧
      ((mkRealHm 0 1 {0} s0 sF0 ω e01).bank 0).bits 0 = none ∧
      (mkRealMultiHCom 0 1 {0} ω (s0, sF0)).1.pub = {} ∧
      (multiHComKernel 0 1 {0} (s0, sF0)).toOuterMeasure Set.univ = 1 :=
  ⟨rfl, rfl, realBits_isSome_congr_coins 0 1 _ _ ω (fun _ => true) 1 0, rfl, rfl, rfl, rfl,
    (_root_.PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)⟩

/-- Concrete `MultiHComInv` witness when only honest party `1`'s committed bits may vary from
`MultiHComState.init 3 1`. -/
private theorem test_init_multiHComInv (sF : MultiHComState 3)
    (hcap : ∀ j, (sF.bank j).cap = 1) (hcanAb : ∀ j, (sF.bank j).canAbort = true)
    (hbits0 : (sF.bank 0).bits = fun _ => none)
    (hcd : ∀ j, (sF.bank j).comDelivered = fun _ => false)
    (hop : ∀ j, (sF.bank j).opened = fun _ => none)
    (hod : ∀ j, (sF.bank j).openDelivered = fun _ => false)
    (hab : ∀ j, (sF.bank j).aborted = false) :
    MultiHComInv 0 1 ({0} : Finset (Fin 3)) { hm := fun _ => HCom2State.init 4 } sF :=
  { capF := hcap, canAbortF := fun j => by simp [hcanAb j], capHm := fun _ _ => rfl
    hmCorruptOpen := fun _ _ _ _ _ h => by cases h
    hmComDel := fun _ _ _ h => by cases h
    hmOpenDel := fun _ _ _ h => by cases h
    idealOpen := fun j _ _ h => by simp [hop j] at h
    idealComDel := fun j _ _ h => by simp [hcd j] at h
    idealOpenDel := fun j _ _ h => by simp [hod j] at h
    abortedSync := fun j => by simp [hab j]
    comDelSync := fun _ j _ _ => by simp [hcd j]
    openDelSync := fun _ j _ _ => by simp [hod j]
    dataCom := fun _ _ _ h => by cases h
    maskCom := fun _ _ h => by cases h
    respHon := fun _ _ _ h => by cases h
    openSent := fun _ _ _ h => by cases h
    honBits := fun _ _ _ _ => by
      dsimp only [realBits]
      split_ifs
      all_goals first | rfl | contradiction
    honOpened := fun _ _ _ _ _ h => by cases h
    ackMaskInv := fun _ _ _ h => by cases h
    verCheckInv := fun _ _ _ h => by cases h
    chalAck := fun _ h => by cases h
    corruptBitWitness := fun j hj _ _ h => by
      obtain rfl : j = 0 := Finset.mem_singleton.mp hj
      simp [hbits0] at h
    corruptComMatch := fun j _ _ _ _ h => by simp [hcd j] at h
    noBadEquiv := fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hb, _⟩ => by
      simp [pairSubBit, HCom2State.init] at hb }

/-- Concrete `MultiHComInv` check and instantiation of all three `MultiHComSteps` single-step
coupling discharges (`party`, `routedParty`, `subNet`) on `n = 3`, `C = {0}`. -/
private example :
    let s0 : MultiHComSimState 3 := { hm := fun _ => HCom2State.init 4 }
    let sF0 := MultiHComState.init 3 1 true
    let cap : ℕ → ℕ := fun κ => κ + 1
    let e01 := findPair (0 : Fin 3) 1 (by decide)
    let k₁P : Option (MultiHComOutput 3) × MultiHComRealState 3 →
        PMF (Option (MultiHComOutput 3)) := fun p => PMF.pure p.1
    let k₂P : Option (MultiHComOutput 3) × MultiHComIdealState 3 →
        PMF (Option (MultiHComOutput 3)) := fun p => PMF.pure p.1
    let k₁R : MultiHComRealR 3 × MultiHComRealState 3 → PMF (MultiHComRealR 3) :=
      fun p => PMF.pure p.1
    let k₂R : MultiHComRealR 3 × MultiHComIdealState 3 → PMF (MultiHComRealR 3) :=
      fun p => PMF.pure p.1
    MultiHComInv 0 1 ({0} : Finset (Fin 3)) s0 sF0 ∧
      Probability.CloseTo ((multiHComKernel 0 1 {0} (s0, sF0)).bind fun t =>
          (Machine.closeEval (((corruptRouter {0} (multiHComProtocol 3 cap 0 {0})).handle
            (.inl (0, .commit 0 true))).run t)).bind k₁P)
        ((Machine.closeEval (((execMachine (fMultiHCom 3 cap).toProtocol
            (multiHComSim 3 cap) 0 {0}).handle (.inl (0, .commit 0 true))).run (s0, sF0))).bind
          k₂P)
        (multiHComTotalBudget 0 1 {0} (s0, sF0)) ∧
      Probability.CloseTo ((multiHComKernel 0 1 {0} (s0, sF0)).bind fun t =>
          (Machine.closeEval (((corruptRouter {0} (multiHComProtocol 3 cap 0 {0})).handle
            (.inr (.inl (0, .commit 0 true)))).run t)).bind k₁R)
        ((Machine.closeEval (((execMachine (fMultiHCom 3 cap).toProtocol
            (multiHComSim 3 cap) 0 {0}).handle (.inr (.inl (0, .commit 0 true)))).run
            (s0, sF0))).bind k₂R)
        (multiHComTotalBudget 0 1 {0} (s0, sF0)) ∧
      Probability.CloseTo ((multiHComKernel 0 1 {0} (s0, sF0)).bind fun t =>
          (Machine.closeEval (((corruptRouter {0} (multiHComProtocol 3 cap 0 {0})).handle
            (.inr (.inr (.sub e01 (.inl (0, .commit 0 true)))))).run t)).bind k₁R)
        ((Machine.closeEval (((execMachine (fMultiHCom 3 cap).toProtocol
            (multiHComSim 3 cap) 0 {0}).handle
            (.inr (.inr (.sub e01 (.inl (0, .commit 0 true)))))).run (s0, sF0))).bind k₂R)
        (multiHComTotalBudget 0 1 {0} (s0, sF0)) := by
  have hInv := test_init_multiHComInv (MultiHComState.init 3 1 true) (fun _ => rfl) (fun _ => rfl)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine ⟨hInv, ?_, ?_, ?_⟩
  · exact closeTo_step_multiHCom_party (fun κ => κ + 1) 0 {0} 0 (.commit 0 true) _ _ hInv _ _
      fun r st'' _ => by
        dsimp only
        rw [PMF.bind_const]
        exact (Probability.CloseTo.refl (PMF.pure r)).mono zero_le
  · exact closeTo_step_multiHCom_routedParty (fun κ => κ + 1) 0 {0} 0 (.commit 0 true) _ _ hInv _ _
      fun r st'' _ => by
        dsimp only
        rw [PMF.bind_const]
        exact (Probability.CloseTo.refl (PMF.pure r)).mono zero_le
  · exact closeTo_step_multiHCom_subNet (fun κ => κ + 1) 0 {0}
      (findPair (0 : Fin 3) 1 (by decide)) (.inl (0, .commit 0 true)) _ _ hInv _ _
      fun r st'' _ => by
        dsimp only
        rw [PMF.bind_const]
        exact (Probability.CloseTo.refl (PMF.pure r)).mono zero_le

/-- Concrete `MultiHComNetSteps` outer-step `CloseTo` discharges across all six outer actions
(including non-vacuous honest `.commitData 1 0` on `sF1`) for `n = 3`, `κ = 0`, `C = {0}`. -/
private example :
    let s0 : MultiHComSimState 3 := { hm := fun _ => HCom2State.init 4 }
    let sF0 := MultiHComState.init 3 1 true
    let sF1 : MultiHComState 3 :=
      { sF0 with
        bank := Function.update sF0.bank 1
          { sF0.bank 1 with bits := Function.update (sF0.bank 1).bits 0 (some false) } }
    let cap : ℕ → ℕ := fun κ => κ + 1
    let ck : CheckKey 3 := ⟨0, 0, 1, 0⟩
    let vk : VerKey 3 := ⟨1, ck⟩
    let k₁ : MultiHComRealR 3 × MultiHComRealState 3 → PMF (MultiHComRealR 3) :=
      fun p => PMF.pure p.1
    let k₂ : MultiHComRealR 3 × MultiHComIdealState 3 → PMF (MultiHComRealR 3) :=
      fun p => PMF.pure p.1
    Probability.CloseTo ((multiHComKernel 0 1 ({0} : Finset (Fin 3)) (s0, sF1)).bind fun t =>
        (Machine.closeEval (((corruptRouter ({0} : Finset (Fin 3))
          (multiHComProtocol 3 cap 0 ({0} : Finset (Fin 3)))).handle
          (.inr (.inr (.outer (.commitData 1 0))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom 3 cap).toProtocol
          (multiHComSim 3 cap) 0 ({0} : Finset (Fin 3))).handle
          (.inr (.inr (.outer (.commitData 1 0))))).run (s0, sF1))).bind k₂)
      (multiHComTotalBudget 0 1 ({0} : Finset (Fin 3)) (s0, sF1)) ∧
    (∀ q ∈ ([MultiHComNetQ.commitData 0 0, .commitMask ck, .ackMask vk, .verifyCheck vk,
        .respondCheck ck false, .abort 0] : List (MultiHComNetQ 3)),
      Probability.CloseTo ((multiHComKernel 0 1 ({0} : Finset (Fin 3)) (s0, sF0)).bind fun t =>
          (Machine.closeEval (((corruptRouter ({0} : Finset (Fin 3))
            (multiHComProtocol 3 cap 0 ({0} : Finset (Fin 3)))).handle
            (.inr (.inr (.outer q)))).run t)).bind k₁)
        ((Machine.closeEval (((execMachine (fMultiHCom 3 cap).toProtocol
            (multiHComSim 3 cap) 0 ({0} : Finset (Fin 3))).handle
            (.inr (.inr (.outer q)))).run (s0, sF0))).bind k₂)
        (multiHComTotalBudget 0 1 ({0} : Finset (Fin 3)) (s0, sF0))) := by
  let sF0 := MultiHComState.init 3 1 true
  let sF1 : MultiHComState 3 :=
    { sF0 with
      bank := Function.update sF0.bank 1
        { sF0.bank 1 with bits := Function.update (sF0.bank 1).bits 0 (some false) } }
  have hInv := test_init_multiHComInv sF0 (fun _ => rfl) (fun _ => rfl) rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hInv1 := test_init_multiHComInv sF1
    (fun j => by by_cases hj : j = 1 <;> simp [sF1, sF0, MultiHComState.init, hj])
    (fun j => by by_cases hj : j = 1 <;> simp [sF1, sF0, MultiHComState.init, hj])
    (by simp [sF1, sF0, MultiHComState.init, show (0 : Fin 3) ≠ 1 from by decide])
    (fun j => by by_cases hj : j = 1 <;> simp [sF1, sF0, MultiHComState.init, hj])
    (fun j => by by_cases hj : j = 1 <;> simp [sF1, sF0, MultiHComState.init, hj])
    (fun j => by by_cases hj : j = 1 <;> simp [sF1, sF0, MultiHComState.init, hj])
    (fun j => by by_cases hj : j = 1 <;> simp [sF1, sF0, MultiHComState.init, hj])
  have hk : ∀ (r : MultiHComRealR 3) (st'' : MultiHComIdealState 3),
      MultiHComInv 0 1 ({0} : Finset (Fin 3)) st''.1 st''.2 →
      Probability.CloseTo ((multiHComKernel 0 1 {0} st'').bind fun _ => PMF.pure r)
        (PMF.pure r) (multiHComTotalBudget 0 1 {0} st'') := fun r st'' _ => by
    rw [PMF.bind_const]
    exact (Probability.CloseTo.refl (PMF.pure r)).mono zero_le
  refine ⟨closeTo_step_multiHCom_outer_commitData (fun κ => κ + 1) 0 {0} 1 0 _ _ hInv1 _ _ hk,
    fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closeTo_step_multiHCom_outer_commitData (fun κ => κ + 1) 0 {0} 0 0 _ _ hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_commitMask (fun κ => κ + 1) 0 {0} ⟨0, 0, 1, 0⟩ _ _
      hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_ackMask (fun κ => κ + 1) 0 {0} ⟨1, ⟨0, 0, 1, 0⟩⟩ _ _
      hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_verifyCheck (fun κ => κ + 1) 0 {0} ⟨1, ⟨0, 0, 1, 0⟩⟩ _ _
      hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_respondCheck (fun κ => κ + 1) 0 {0} ⟨0, 0, 1, 0⟩ false _ _
      hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_abort (fun κ => κ + 1) 0 {0} 0 _ _ hInv _ _ hk

/-- Concrete `MultiHComDeliverySteps` and `MultiHComChallengeSteps` step discharges across
`.deliverCommit`, `.execOpen`, `.deliverOpen`, `.sampleChallenge`, and top-level
`closeTo_step_multiHCom` on `n = 3`, `κ = 0`, `C = {0}`. -/
private example :
    let s0 : MultiHComSimState 3 := { hm := fun _ => HCom2State.init 4 }
    let sF0 := MultiHComState.init 3 1 true
    let cap : ℕ → ℕ := fun κ => κ + 1
    let ck : CheckKey 3 := ⟨0, 0, 1, 0⟩
    let k₁R : MultiHComRealR 3 × MultiHComRealState 3 → PMF (MultiHComRealR 3) :=
      fun p => PMF.pure p.1
    let k₂R : MultiHComRealR 3 × MultiHComIdealState 3 → PMF (MultiHComRealR 3) :=
      fun p => PMF.pure p.1
    (∀ q ∈ ([MultiHComNetQ.deliverCommit 1 0 0, .execOpen 1 [0], .deliverOpen 1 0 [0],
        .sampleChallenge ck false] : List (MultiHComNetQ 3)),
      Probability.CloseTo ((multiHComKernel 0 1 ({0} : Finset (Fin 3)) (s0, sF0)).bind fun t =>
          (Machine.closeEval (((corruptRouter ({0} : Finset (Fin 3))
            (multiHComProtocol 3 cap 0 ({0} : Finset (Fin 3)))).handle
            (.inr (.inr (.outer q)))).run t)).bind k₁R)
        ((Machine.closeEval (((execMachine (fMultiHCom 3 cap).toProtocol
            (multiHComSim 3 cap) 0 ({0} : Finset (Fin 3))).handle
            (.inr (.inr (.outer q)))).run (s0, sF0))).bind k₂R)
        (multiHComTotalBudget 0 1 ({0} : Finset (Fin 3)) (s0, sF0))) := by
  let s0 : MultiHComSimState 3 := { hm := fun _ => HCom2State.init 4 }
  let sF0 := MultiHComState.init 3 1 true
  have hInv := test_init_multiHComInv sF0 (fun _ => rfl) (fun _ => rfl) rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hk : ∀ (r : MultiHComRealR 3) (st'' : MultiHComIdealState 3),
      MultiHComInv 0 1 ({0} : Finset (Fin 3)) st''.1 st''.2 →
      Probability.CloseTo ((multiHComKernel 0 1 {0} st'').bind fun _ => PMF.pure r)
        (PMF.pure r) (multiHComTotalBudget 0 1 {0} st'') := fun r st'' _ => by
    rw [PMF.bind_const]
    exact (Probability.CloseTo.refl (PMF.pure r)).mono zero_le
  dsimp only
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact closeTo_step_multiHCom_outer_deliverCommit (fun κ => κ + 1) 0 {0} 1 0 0 _ _ hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_execOpen (fun κ => κ + 1) 0 {0} 1 [0] _ _ hInv _ _ hk
  · exact closeTo_step_multiHCom_outer_deliverOpen (fun κ => κ + 1) 0 {0} 1 0 [0] _ _ hInv _ _ hk
  · exact closeTo_step_multiHCom (fun κ => κ + 1) 0 {0}
      (.inr (.inr (.outer (.sampleChallenge ⟨0, 0, 1, 0⟩ false)))) (s0, sF0) hInv _ _ hk

/-- Concrete non-vacuous `multiHComErr` values and vanishing boundary regimes (`C = ∅`,
`C = Finset.univ`, at most one honest party, `n ≤ 2`, and `multiHComErr_le_global`). -/
private example :
    let cap : ℕ → ℕ := fun _ => 4
    let C : Finset (Fin 5) := {0, 1}
    multiHComErr 5 cap C 3 = ((2 * 4 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 ∧
      multiHComErr 5 cap C 3 < 1 ∧
      multiHComErr 5 cap C 10 < (64 : ℝ≥0)⁻¹ ∧
      multiHComErr 5 cap ∅ 3 = 0 ∧
      multiHComErr 5 cap Finset.univ 3 = 0 ∧
      multiHComErr 3 cap ({0, 1} : Finset (Fin 3)) 3 = 0 ∧
      multiHComErr 2 cap ({0} : Finset (Fin 2)) 3 = 0 ∧
      multiHComErr 5 cap C 3 ≤ ((5 * 4 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 := by
  have hcard5 : (Finset.univ \ ({0, 1} : Finset (Fin 5))).card = 3 := by decide
  have hC5 : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
  have hcard3 : (Finset.univ \ ({0, 1} : Finset (Fin 3))).card ≤ 1 := by decide
  refine ⟨?_, ?_, ?_, multiHComErr_empty 5 _ 3, multiHComErr_univ 5 _ 3,
    multiHComErr_of_honest_card_le_one _ hcard3 3,
    multiHComErr_of_le_two (by omega) _ {0} 3, multiHComErr_le_global 5 _ {0, 1} 3⟩
  · simp [multiHComErr, hcard5, hC5]
  · simp only [multiHComErr, hcard5, hC5]
    norm_num
  · simp only [multiHComErr, hcard5, hC5]
    norm_num

/-- External-`module` usability of `multiHComSim_polyBounded`, concrete `CloseTo` / advantage /
exact `0`-error equality, `emulatesDummyWithin_multiHCom`, `realizesWithin_multiHCom`,
`realizes_multiHCom`, and `realizes_multiHCom_of_hCom2` (instantiated with `fHCom2`). -/
private example
    (Z3 : Environment 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComRealQ 3) (MultiHComRealR 3))
    (Z2 : Environment 2 (MultiHComInput 2) (MultiHComOutput 2)
      (MultiHComRealQ 2) (MultiHComRealR 2))
    (z : List Bool) :
    let cap : ℕ → ℕ := fun κ => κ + 2
    (multiHComSim 3 cap).PolyBounded (Polynomial.C 2) ∧
      Probability.CloseTo
        (exec (multiHComProtocol 3 cap) (dummyAdversary 3 _ _) {0} Z3 2 z).eval
        (exec (fMultiHCom 3 cap).toProtocol (multiHComSim 3 cap) {0} Z3 2 z).eval
        (multiHComErr 3 cap {0} 2) ∧
      advantage (multiHComProtocol 3 cap) (fMultiHCom 3 cap).toProtocol
        (dummyAdversary 3 _ _) (multiHComSim 3 cap) {0} Z3 2 z ≤ multiHComErr 3 cap {0} 2 ∧
      (exec (multiHComProtocol 3 cap) (dummyAdversary 3 _ _) ∅ Z3 2 z).eval =
        (exec (fMultiHCom 3 cap).toProtocol (multiHComSim 3 cap) ∅ Z3 2 z).eval ∧
      (exec (multiHComProtocol 2 cap) (dummyAdversary 2 _ _) {0} Z2 2 z).eval =
        (exec (fMultiHCom 2 cap).toProtocol (multiHComSim 2 cap) {0} Z2 2 z).eval ∧
      EmulatesDummyWithin (multiHComProtocol 3 cap) (fMultiHCom 3 cap).toProtocol (Polynomial.C 2)
        (fun _ κ => ((3 * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      RealizesWithin (multiHComProtocol 3 cap) (fMultiHCom 3 cap) (compSimPoly (Polynomial.C 2))
        (fun _ _ κ => ((3 * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Realizes (multiHComProtocol 3 cap) (fMultiHCom 3 cap) ∧
      Realizes
        (composeFamily (multiHComHybrid 3 cap) fun e =>
          (fHCom2 (multiHComPairCap 3 cap)).toProtocol.embedPair
            (pair0 e) (pair1 e) (pair0_ne_pair1 e))
        (fMultiHCom 3 cap) := by
  have hcap : PolynomiallyBounded (fun κ : ℕ => κ + 2) := by fun_prop
  exact ⟨multiHComSim_polyBounded 3 _, closeTo_exec_multiHCom_dummy _ {0} Z3 2 z,
    advantage_multiHCom_dummy_le _ {0} Z3 2 z, eval_exec_multiHCom_dummy_eq_of_empty _ Z3 2 z,
    eval_exec_multiHCom_dummy_eq_of_le_two (by omega) _ {0} Z2 2 z,
    emulatesDummyWithin_multiHCom 3 _, realizesWithin_multiHCom 3 _, realizes_multiHCom hcap,
    realizes_multiHCom_of_hCom2 hcap (fHCom2 _).toProtocol (fHCom2_polyBounded _) (Emulates.refl _)⟩

/-- Checked honest-run completeness witnesses for `n = 3` (`κ = 1`, XOR `true`) and `n = 2`
(`κ = 0`, XOR `false`), plus duplicate-commit overwrite rejection and `canAbort`-gated abort
propagation (positive at `canAbort = true`, no-op at `canAbort = false`) on `fMultiHCom 3`. -/
private example :
    (exec (multiHComProtocol 3 fun _ => 4) (dummyAdversary 3 _ _) ∅
        (honestMultiHComEnv 3 0 2 0 2 true false) 1 []).eval = PMF.pure true ∧
      (exec (multiHComProtocol 2 fun _ => 2) (dummyAdversary 2 _ _) ∅
        (honestMultiHComEnv 2 0 1 0 1 true true) 0 []).eval = PMF.pure true ∧
      (let s0 := MultiHComState.init 3 2 true
       let s1 := (s0.stepInput 0 (.commit 0 true)).2
       let s2 := (s1.stepInput 0 (.commit 0 false)).2
       let s3 := (s2.stepBackdoor (.abort 0)).2
       let sNoAb := MultiHComState.init 3 2 false
       (s2.bank 0).bits 0 = some true ∧
         (s3.stepInput 1 (.queryCommit 0 0)).1 = some .aborted ∧
         ((sNoAb.stepBackdoor (.abort 0)).2.stepInput 1 (.queryCommit 0 0)).1 = none) := by
  refine ⟨eval_exec_multiHCom_honest_complete (fun _ => 4) 0 2 true false 1 []
      (by decide) (by omega) (by omega) (by omega),
    eval_exec_multiHCom_honest_complete (fun _ => 2) 0 1 true true 0 []
      (by decide) (by omega) (by omega) (by omega), ?_⟩
  simp [MultiHComState.init, MultiHComState.stepInput, MultiHComState.stepBackdoor]

/-!
### Word ports and word states for `fHCom2` and `fHComAnd`
-/

section HComWordLayer2Tests

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-- Port-decoder round-trips and `HComOutput.toAnd` embedding for `fHCom2` and `fHComAnd`. -/
private example :
    (let q2 : HCom2Backdoor := { sender := 1, cmd := .deliverOpen [0, 2] }
     let qaIn : Fin 2 × HComAndInput := (0, .proveAnd 0 1 2)
     let qaBack : HComAndBackdoor := .deliverAnd 1 2
     hcom2BackPort.queryDecoder.decode (hcom2BackPort.query q2) = q2 ∧
       hcomAndPartyPort.queryDecoder.decode (hcomAndPartyPort.query qaIn) = qaIn ∧
       hcomAndBackPort.queryDecoder.decode (hcomAndBackPort.query qaBack) = qaBack ∧
       HComOutput.toAnd (.openedLin [0, 2] true) = .openedLin [0, 2] true) := by
  refine ⟨hcom2BackPort.queryDecoder.decode_enc _, hcomAndPartyPort.queryDecoder.decode_enc _,
    hcomAndBackPort.queryDecoder.decode_enc _, rfl⟩

/-- Bidirectional `HCom2WordState` commit, delivery, cross-party query, and per-bank abort
isolation. -/
private example :
    (let s0 := HCom2WordState.init 2
     let s1 := (s0.stepInput 0 (.commit 0 true)).2
     let s2 := (s1.stepInput 1 (.commit 0 false)).2
     let s3 := (s2.stepBackdoor { sender := 0, cmd := .deliverCommit 0 }).2
     let r0 := (s3.stepInput 1 (.queryCommit 0)).1
     let r1Before := (s3.stepInput 0 (.queryCommit 0)).1
     let s4 := (s3.stepBackdoor { sender := 1, cmd := .abort }).2
     let r1After := (s4.stepInput 0 (.queryCommit 0)).1
     hcom2WordStateDecoder.decode (encHCom2WordState s3) = s3 ∧
       r0 = some (.committed 0) ∧
       r1Before = none ∧
       r1After = some .aborted ∧
       (s4.bank 0).aborted = false) := by
  refine ⟨hcom2WordStateDecoder.decode_enc _, rfl, rfl, rfl, rfl⟩

/-- Execution equivalence and strict-PPT instantiation for `fHCom2Word` and `fHComAndWord` at
linear capacity `fun κ => κ + 1`. -/
private example {AdvQ AdvR : Type}
    (A2 : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) AdvQ AdvR)
    (AAnd : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z2 : Environment 2 HComInput HComOutput AdvQ AdvR)
    (ZAnd : Environment 2 HComAndInput HComAndOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fHCom2Word (fun k => k + 1)).toProtocol A2 C Z2 κ z).eval =
        (exec (fHCom2 (fun k => k + 1)).toProtocol A2 C Z2 κ z).eval ∧
      (fHCom2Word (fun k => k + 1)).IsPPT hcomPartyPort hcom2BackPort ∧
      (exec (fHComAndWord (fun k => k + 1)).toProtocol AAnd C ZAnd κ z).eval =
        (exec (fHComAnd (fun k => k + 1)).toProtocol AAnd C ZAnd κ z).eval ∧
      (fHComAndWord (fun k => k + 1)).IsPPT hcomAndPartyPort hcomAndBackPort := by
  have hcap : ComputableInPolyTime (fun k : ℕ => k + 1) encUnary encNat := by realize_ppt
  exact ⟨eval_exec_fHCom2Word_eq _ A2 C Z2 κ z, fHCom2Word_isPPT hcap,
    eval_exec_fHComAndWord_eq _ AAnd C ZAnd κ z, fHComAndWord_isPPT hcap⟩

end HComWordLayer2Tests

/-!
### Computational strict-PPT UC emulation of `comAndProtocol`
-/

section ComAndEmulatesTests

open Cslib.Probability Turing.MultiTapeTM

/-- Non-vacuity and boundary of the statistical error `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`: at `cap κ = κ`
it is `4 / 16 < 1` at `κ = 4` and `10 / 1024 < 1 / 100` at `κ = 10`, whereas `cap κ = 2 ^ κ`
(computable in polynomial time from unary `κ` to binary, but not `PolynomiallyBounded`) gives
error `1` at every `κ`. -/
private example (κ : ℕ) :
    ((4 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 < 1) ∧
      ((10 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 10 < (100 : ℝ≥0)⁻¹) ∧
      ((2 ^ κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ = 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

/-- External-`module` instantiation of `ComAnd.Realize` and `isPPT_compSim_comAndSimWord` on
`cap := fun κ => κ`, every static corruption set `C : Finset (Fin 2)`, an explicit strict-PPT
environment reading the head bit of its auxiliary word `z`, and the deterministic `pure [true]`
sampler. -/
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ
    let Z : Environment 2 HComAndInput HComAndOutput
        (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR) :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun _ => pure [true]
    let D := dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)
    Computational.EmulatesOn hcomAndPartyPort control (comAndSource control) (comAndTarget Q R)
        (comAndProtocol cap) (fHComAnd cap).toProtocol ∧
      Computational.EmulatesOn hcomAndPartyPort control (comAndSource control) (comAndTarget Q R)
        (comAndProtocol cap) (fHComAndWord cap).toProtocol ∧
      Computational.ConcreteEmulates (comAndRuntimeSource control) (comAndRuntimeTarget control)
        (comAndProtocol cap) (fHComAnd cap).toProtocol
        (fun _ b => b) (fun κ _ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
      (fHComAndWord cap).IsPPT hcomAndPartyPort hcomAndBackPort ∧
      (compSim (comAndSimWord cap) D).IsPPT comAndIdealNetPort comAndRealNetPort ∧
      Game.Indistinguishable
        (Computational.sampled (exec (comAndProtocol cap) D C Z))
        (Computational.sampled (exec (fHComAnd cap).toProtocol (comAndSimWord cap) C Z))
        (IsPPTOn encUnary encBits) ∧
      Computational.Close
        (exec (comAndProtocol cap) D C Z)
        (exec (fHComAnd cap).toProtocol (compSim (comAndSimWord cap) D) C Z) ∧
      advantage (comAndProtocol cap) (fHComAnd cap).toProtocol D
        (compSim (comAndSimWord cap) D) C Z 5 [true, false] ≤ (5 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 5 ∧
      Game.advantage
        (Computational.sampled (exec (comAndProtocol cap) D C Z) draw 4)
        (Computational.sampled (exec (fHComAnd cap).toProtocol
          (compSim (comAndSimWord cap) D) C Z) draw 4) ≤ (4 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 := by
  intro cap Z draw D
  have hcap : ComputableInPolyTime cap encUnary encNat := ComputableInPolyTime.unary_to_binary
  have hcapPoly : PolynomiallyBounded cap := PolynomiallyBounded.id
  have hZ : Z.IsPPT hcomAndPartyPort comAndRealNetPort := by
    have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam encBool := by
      realize_ppt
    exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hTests : (comAndSource comAndRealNetPort).Tests hcomAndPartyPort comAndRealNetPort D C Z :=
    ⟨hZ, trivial⟩
  have hdraw : IsPPTOn encUnary encBits draw := (ComputableInPolyTime.const [true]).isPPTOn
  obtain ⟨budget, _, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have wD := comAndDummyWitness hcap hcapPoly
  have wC := comAnd_concreteWitness hcap comAndRealNetPort comAndSource_eligible_dummy
  have w := comAndWitness hcap hcapPoly comAndRealNetPort comAndSource_eligible_dummy
  exact ⟨comAnd_emulatesOn_admissible hcap hcapPoly control,
    comAnd_emulatesOn_fHComAndWord_admissible hcap hcapPoly control,
    comAnd_concreteEmulates hcap control,
    fHComAndWord_isPPT hcap,
    isPPT_compSim_comAndSimWord hcap (steadyAdversaryAdmissible_dummy 2 comAndRealNetPort),
    wD.close C Z hTests, w.close C Z hTests,
    by simpa [cap] using advantage_comAndWord_compSim_le cap D C Z 5 [true, false],
    wC.bound 4 (budget 4) C Z draw ⟨trivial, Nat.zero_le _, hrun 4⟩⟩

end ComAndEmulatesTests

section ComAndProtocolWordTests

open Cslib.Probability ComAndProtocolWord

/-- Head-shadowing, directional isolation, off-image out-of-bounds filtering, challenge-length
filtering, `c = 0` boundary, and `openedBit?` extraction for `ComAndHybridWordState`. -/
private example :
    let sB := ((({} : ComAndHybridWordState).setBit 0 1 false).setBit 0 1 true).setBit 0 3 true
    let sP := (({} : ComAndHybridWordState).setProver 0 2 (.committed 0 1 [true])).setProver
      0 2 (.responded 0 1)
    let sPBad := (((sP.setProver 0 2 (.committed 3 0 [])).setProver 0 1 (.responded 0 3)).setProver
      0 3 (.responded 0 1))
    let sV := (({} : ComAndHybridWordState).setVerifier 0 2
      (.challenged 0 1 [true, false])).setVerifier 0 2 (.verified 0 1)
    let sVCh := ((({} : ComAndHybridWordState).setVerifier 1 2
      (.challenged 0 1 [true, false])).setVerifier 1 1 (.challenged 0 1 [true])).setVerifier
      1 0 (.challenged 0 1 [])
    let sVAb := (((({} : ComAndHybridWordState).setVerifier 0 2 .aborted).setVerifier
      0 3 .aborted).setVerifier 0 1 (.verified 3 0)).setVerifier 0 0 (.challenged 0 3 [true, false])
    sB.bitAt 3 0 1 = some true ∧ sB.bitAt 3 1 1 = none ∧ sB.bitAt 3 0 3 = none ∧
      (({} : ComAndHybridWordState).setBit 0 0 true).bitAt 0 0 0 = none ∧
      (1 < 3) ∧
      sP.proverAt 3 0 2 = .responded 0 1 ∧ sP.proverAt 3 1 2 = .idle ∧
      sPBad.proverAt 3 0 2 = .idle ∧ sPBad.proverAt 3 0 1 = .idle ∧
      sPBad.proverAt 3 0 3 = .idle ∧ sP.proverAt 0 0 2 = .idle ∧
      (2 < 3 ∧ proverInBounds 3 (sP.proverAt 3 0 2) = true) ∧
      sV.verifierAt 3 2 0 2 = .verified 0 1 ∧ sV.verifierAt 3 2 1 2 = .idle ∧
      sVCh.verifierAt 3 2 1 2 = .challenged 0 1 [true, false] ∧
      sVCh.verifierAt 3 2 1 1 = .idle ∧
      sVCh.verifierAt 3 0 1 0 = .challenged 0 1 [] ∧
      sVAb.verifierAt 3 2 0 2 = .aborted ∧ sVAb.verifierAt 3 2 0 3 = .idle ∧
      sVAb.verifierAt 3 2 0 1 = .idle ∧ sVAb.verifierAt 3 2 0 0 = .idle ∧
      sV.verifierAt 0 2 0 2 = .idle ∧
      (2 < 3 ∧ verifierInBounds 3 2 (sVCh.verifierAt 3 2 1 2) = true) ∧
      openedBit? (some (.openedLin [0, 1] true)) = some true ∧
      openedBit? (some (.committed 0)) = none ∧
      openedBit? (some .aborted) = none ∧ openedBit? none = none := by
  intro sB sP sPBad sV sVCh sVAb
  have hb : sB.bitAt 3 0 1 = some true := rfl
  have hpEq : sP.proverAt 3 0 2 = .responded 0 1 := rfl
  have hp : sP.proverAt 3 0 2 ≠ .idle := fun h => ProverProofState.noConfusion (hpEq.symm.trans h)
  have hvEq : sVCh.verifierAt 3 2 1 2 = .challenged 0 1 [true, false] := rfl
  have hv : sVCh.verifierAt 3 2 1 2 ≠ .idle :=
    fun h => VerifierProofState.noConfusion (hvEq.symm.trans h)
  exact ⟨hb, rfl, rfl, rfl, bitAt_lt hb, hpEq, rfl, rfl, rfl, rfl, rfl, proverAt_inBounds hp,
    rfl, rfl, hvEq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, verifierAt_inBounds hv,
    rfl, rfl, rfl, rfl⟩

/-- Direct handler checks for `comAndHybridWord`: corrupted-party/verifier short-circuiting,
off-image `readProof` filtering, stored-challenge replay, and `m = 0` loop boundaries. -/
private example :
    let cap3 : ℕ → ℕ := fun _ => 3
    let sGood := ({} : ComAndHybridWordState).setProver 0 2 (.committed 0 1 [true, false])
    let sBad := ({} : ComAndHybridWordState).setProver 0 2 (.committed 3 0 [])
    let sCh := ({} : ComAndHybridWordState).setVerifier 0 2 (.challenged 0 1 [true, false])
    partyHandleWord cap3 2 {0} 0 (.commit 0 true) sGood = pure (none, sGood) ∧
      netHandleWord cap3 2 {0} (.readProof 0 2) sGood = pure (.proofAnn none, sGood) ∧
      netHandleWord cap3 2 ∅ (.readProof 0 2) sBad = pure (.proofAnn none, sBad) ∧
      netHandleWord cap3 2 ∅ (.readProof 0 2) sGood = pure (.proofAnn (some (0, 1)), sGood) ∧
      netHandleWord cap3 2 ∅ (.sendChallenge 0 0 1 2) sCh =
        pure (.challenge (some [true, false]), sCh) ∧
      netHandleWord cap3 2 {1} (.sendChallenge 0 0 1 2) sCh = pure (.challenge none, sCh) ∧
      netHandleWord cap3 2 {0} (.deliverChallenge 0 2 [true, false]) sGood = pure (.ack, sGood) ∧
      netHandleWord cap3 2 {1} (.finishVerify 0 2) sCh = pure (.ack, sCh) ∧
      checkAuxComLoopWord 1 3 0 2 0 = pure true ∧
      verifyAuxLoopWord 1 3 0 2 0 1 [] 0 = pure .accepted ∧
      senderPairLoopWord 0 (fun _ => .commit 0 false) (fun _ => .commit 1 false) 0 = pure () := by
  refine ⟨by simp [partyHandleWord], by simp [netHandleWord], ?_, ?_, ?_,
    by simp [netHandleWord], by simp [netHandleWord], by simp [netHandleWord],
    by simp [checkAuxComLoopWord, indexedLoop, OracleComp.iterate],
    by simp [verifyAuxLoopWord, indexedLoop, OracleComp.iterate],
    by simp [senderPairLoopWord, indexedLoop, OracleComp.iterate]⟩
  · have h : (({} : ComAndHybridWordState).setProver 0 2
        (.committed 3 0 [])).proverAt 3 0 2 = .idle := rfl
    simp [netHandleWord, h, ProverProofState.ann?]
  · have h : (({} : ComAndHybridWordState).setProver 0 2
        (.committed 0 1 [true, false])).proverAt 3 0 2 = .committed 0 1 [true, false] := rfl
    simp [netHandleWord, h, ProverProofState.ann?]
  · have h : (({} : ComAndHybridWordState).setVerifier 0 2
        (.challenged 0 1 [true, false])).verifierAt 3 2 0 2 =
          .challenged 0 1 [true, false] := rfl
    simp [netHandleWord, h]

/-- Concrete multi-step honest-run completeness of `comAndWordProtocol` (both directions, `κ = 0`
boundary, and scaling `cap κ = κ`), exact execution equivalence across all four static corruption
sets and boundary schedules (`cap = 0`, `cap κ = 2 ^ κ`), and statistical advantage transfer against
`fHComAndWord`. -/
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR AdvQ AdvR)
    (Z : Environment 2 HComAndInput HComAndOutput AdvQ AdvR) (z : List Bool) :
    let cap0 : ℕ → ℕ := fun _ => 0
    let cap3 : ℕ → ℕ := fun _ => 3
    let capId : ℕ → ℕ := fun k => k
    let capExp : ℕ → ℕ := fun k => 2 ^ k
    let D := dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)
    let eqW (cap : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ) :=
      (exec (comAndWordProtocol cap) A C Z κ z).eval = (exec (comAndProtocol cap) A C Z κ z).eval
    (exec (comAndWordProtocol cap3) D ∅ (comAndHonestEnv cap3 0 0 1 2 true true) 2 []).eval =
        PMF.pure true ∧
      0 < (exec (comAndWordProtocol cap3) D ∅
        (comAndHonestEnv cap3 0 0 1 2 true true) 2 []).eval true ∧
      (exec (comAndWordProtocol cap3) D ∅ (comAndHonestEnv cap3 1 0 1 2 true false) 0 []).eval =
        PMF.pure true ∧
      (exec (comAndWordProtocol capId) D ∅ (comAndHonestEnv capId 0 0 1 2 false true) 3 z).eval =
        PMF.pure true ∧
      eqW capId ∅ 4 ∧ eqW capId {0} 4 ∧ eqW capId {1} 4 ∧ eqW capId {0, 1} 4 ∧
      eqW cap0 ∅ 0 ∧ eqW capExp {1} 5 ∧
      advantage (comAndWordProtocol capId) (fHComAndWord capId).toProtocol A
        (compSim (comAndSimWord capId) A) {0} Z 4 z ≤ (4 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 := by
  intro cap0 cap3 capId capExp D eqW
  have h0 := (eval_exec_comAndWordProtocol_eq cap3 D ∅ _ 2 []).trans
    (eval_exec_comAndHonestEnv cap3 0 (idA := 0) (idB := 1) (idD := 2) true true 2 []
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h1 := (eval_exec_comAndWordProtocol_eq cap3 D ∅ _ 0 []).trans
    (eval_exec_comAndHonestEnv cap3 1 (idA := 0) (idB := 1) (idD := 2) true false 0 []
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h2 := (eval_exec_comAndWordProtocol_eq capId D ∅ _ 3 z).trans
    (eval_exec_comAndHonestEnv capId 0 (idA := 0) (idB := 1) (idD := 2) false true 3 z
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hadv : advantage (comAndWordProtocol capId) (fHComAndWord capId).toProtocol A
      (compSim (comAndSimWord capId) A) {0} Z 4 z ≤ (4 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 := by
    dsimp only [advantage]
    rw [eval_exec_comAndWordProtocol_eq, eval_exec_fHComAndWord_eq]
    simpa [advantage, capId] using advantage_comAndWord_compSim_le capId A {0} Z 4 z
  exact ⟨h0, by simp [h0], h1, h2,
    eval_exec_comAndWordProtocol_eq capId A ∅ Z 4 z,
    eval_exec_comAndWordProtocol_eq capId A {0} Z 4 z,
    eval_exec_comAndWordProtocol_eq capId A {1} Z 4 z,
    eval_exec_comAndWordProtocol_eq capId A {0, 1} Z 4 z,
    eval_exec_comAndWordProtocol_eq cap0 A ∅ Z 0 z,
    eval_exec_comAndWordProtocol_eq capExp A {1} Z 5 z, hadv⟩

/-- Concrete `C = {0}` partial-corruption execution trace on `comAndWordProtocol`: corrupted sender
`0` commits slot `0` through the routed subroutine port, the adversary delivers slot `0` and queries
`readProof 0 0` (receiving `none`), and honest receiver `1` observes `some (.committed 0)` while an
out-of-range `queryCommit 3` is redirected to the sentinel slot and returns `none`. -/
private example :
    let cap3 : ℕ → ℕ := fun _ => 3
    let envSpec := protocolSpec 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)
    let D := dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)
    let zCorrupt : Environment 2 HComAndInput HComAndOutput
        (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR) := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := envSpec)
        (.inr (.inr (.inr (.inl (0, .commit 0 true)))))
      let _ ← ProbOracleComp.query (spec := envSpec)
        (.inr (.inr (.inr (.inr ⟨0, .deliverCommit 0⟩))))
      let rProof : RoutedNetR HComAndOutput ComAndFullNetR ←
        ProbOracleComp.query (spec := envSpec) (.inr (.inr (.inl (.readProof 0 0))))
      let rOk : Option HComAndOutput ←
        ProbOracleComp.query (spec := envSpec) (.inl (1, .queryCommit 0))
      let rOob : Option HComAndOutput ←
        ProbOracleComp.query (spec := envSpec) (.inl (1, .queryCommit 3))
      pure (match rProof, rOk, rOob with
        | .inr (.inl (.proofAnn none)), some (.committed 0), none => true
        | _, _, _ => false)
    (exec (comAndWordProtocol cap3) D {0} zCorrupt 2 []).eval = PMF.pure true := by
  intro cap3 envSpec D zCorrupt
  rw [eval_exec_comAndWordProtocol_eq, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  refine ((congrArg (PMF.bind · _) (realMachine_init_eval cap3 2 {0})).trans <|
    (PMF.pure_bind ..).trans
      (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom ..))).trans ?_
  let step (q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (st : ComAndHybridState × HCom2State) :
      PMF (envSpec q × (ComAndHybridState × HCom2State)) :=
    Machine.closeEval (((corruptRouter {0} (comAndProtocol cap3 2 {0})).handle q).run st)
  change (ProbOracleComp.runWith step (zCorrupt 2 []) ({}, HCom2State.init (extCap cap3 2))).map
    Prod.fst = PMF.pure true
  have hsub (sq : RoutedNetQ 2 HComInput HCom2Backdoor) (st : ComAndHybridState × HCom2State) :
      step (.inr (.inr (.inr sq))) st =
        PMF.pure (.inr (.inr (routedPure {0} HCom2State.stepInput HCom2State.stepBackdoor sq
          st.2).1), (st.1, (routedPure {0} HCom2State.stepInput HCom2State.stepBackdoor sq
          st.2).2)) :=
    closeEval_comAndProtocol_subNet cap3 2 {0} sq st
  have hread (st : ComAndHybridState × HCom2State) :
      step (.inr (.inr (.inl (.readProof 0 0)))) st =
        PMF.pure (.inr (.inl (.proofAnn none)), st) :=
    (closeEval_real_readProof 0 0 st.1 st.2).trans (by
      simp only [Finset.mem_singleton, ↓reduceIte]
      rfl)
  have hqc (id : ℕ) (st : ComAndHybridState × HCom2State) :
      step (.inl (1, .queryCommit id)) st =
        let q := HComInput.queryCommit (if id < 3 then id else extCap cap3 2)
        PMF.pure ((st.2.stepInput 1 q).1.map HComOutput.toAnd, (st.1, (st.2.stepInput 1 q).2)) :=
    closeEval_real_queryCommit (by decide) id st.1 st.2
  simp only [zCorrupt, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hsub, hread, hqc,
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  simp [routedPure, routeNet, HCom2State.init, HCom2State.stepInput, HCom2State.stepBackdoor,
    HComState.stepSender, HComState.stepBackdoor, HComState.stepReceiver, HComOutput.toAnd,
    extCap, cap3]

end ComAndProtocolWordTests

/-! ### Computational strict-PPT UC emulation of `multiHComWordProtocol` -/

section MultiHComWordRealizeTests

open Cslib.Probability Turing.MultiTapeTM

/-- Scaling non-vacuity witness for `MultiHComWordRealize` at `n = 3`, `cap κ = κ`, every static
corruption set `C : Finset (Fin 3)`, an auxiliary-input-reading strict-PPT environment `Z`, and a
scaling strict-PPT sampler `draw κ = pure (encUnary κ)`. -/
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 3)) :
    let cap : ℕ → ℕ := fun κ => κ
    let D := dummyAdversary 3 (MultiHComRealQ 3) (MultiHComRealR 3)
    let Z : Environment 3 (MultiHComInput 3) (MultiHComOutput 3)
        (MultiHComRealQ 3) (MultiHComRealR 3) := fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let rPort := multiHComRealNetPort 3
    let pPort := multiHComPartyPort 3
    (multiHComWordProtocol 3 cap).IsPPT pPort (multiHComCompNetPort 3) ∧
      (fMultiHComWord 3 cap).IsPPT pPort (multiHComBackPort 3) ∧
      Machine.IsPPTFamily (execMachine (fMultiHComWord 3 cap).toProtocol (multiHComSimWord 3 cap))
        WordInterface.empty (WordInterface.exec pPort rPort) ∧
      Computational.EmulatesOn pPort control (multiHComSource 3 control) (multiHComTarget 3 Q R)
        (multiHComWordProtocol 3 cap) (fMultiHComWord 3 cap).toProtocol ∧
      Computational.EmulatesOn pPort control (multiHComSource 3 control) (multiHComTarget 3 Q R)
        (multiHComWordProtocol 3 cap) (fMultiHCom 3 cap).toProtocol ∧
      Computational.ConcreteEmulates (multiHComRuntimeSource 3 control)
        (multiHComRuntimeTarget 3 control) (multiHComWordProtocol 3 cap)
        (fMultiHComWord 3 cap).toProtocol (fun _ b => b)
        (fun κ _ => ((3 * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.Close (exec (multiHComWordProtocol 3 cap) D C Z)
        (exec (fMultiHComWord 3 cap).toProtocol (multiHComSimWord 3 cap) C Z) ∧
      Computational.Close (exec (multiHComWordProtocol 3 cap) D C Z)
        (exec (fMultiHComWord 3 cap).toProtocol (compSim (multiHComSimWord 3 cap) D) C Z) ∧
      CloseTo (exec (multiHComWordProtocol 3 cap) D C Z 4 [true, false]).eval
        (exec (fMultiHComWord 3 cap).toProtocol (multiHComSimWord 3 cap) C Z 4 [true, false]).eval
        (multiHComErr 3 cap C 4) ∧
      advantage (multiHComWordProtocol 3 cap) (fMultiHComWord 3 cap).toProtocol D
        (compSim (multiHComSimWord 3 cap) D) C Z 4 [true, false] ≤ multiHComErr 3 cap C 4 ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (multiHComRuntimeSource 3 rPort).tester κ (budget κ) D C Z draw ∧
          Game.advantage (Computational.sampled (exec (multiHComWordProtocol 3 cap) D C Z) draw κ)
            (Computational.sampled (exec (fMultiHComWord 3 cap).toProtocol
              (compSim (multiHComSimWord 3 cap) D) C Z) draw κ) ≤
            ((3 * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  intro cap D Z draw rPort pPort
  have hcap : ComputableInPolyTime cap encUnary encNat := .unary_to_binary
  have hZ : Z.IsPPT pPort rPort :=
    (show ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool by
      realize_ppt).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hElig := multiHComSource_eligible_dummy 3
  have wC := multiHCom_concreteWitness 3 hcap rPort hElig
  exact ⟨multiHComWordProtocol_isPPT 3 hcap, fMultiHComWord_isPPT 3 hcap,
    isPPTFamily_execMachine_multiHComSimWord 3 hcap,
    multiHCom_emulatesOn_fMultiHComWord_admissible 3 hcap .id control,
    multiHCom_emulatesOn_admissible 3 hcap .id control, multiHCom_concreteEmulates 3 hcap control,
    (multiHComDummyWitness 3 hcap .id).close C Z ⟨hZ, trivial⟩,
    (multiHComWitness 3 hcap .id rPort hElig).close C Z ⟨hZ, trivial⟩,
    closeTo_exec_multiHComWord_dummy cap C Z 4 [true, false],
    advantage_multiHComWord_compSim_le cap D C Z 4 [true, false],
    ⟨budget, hpoly, fun κ => ⟨⟨trivial, Nat.zero_le _, hrun κ⟩,
      wC.bound κ (budget κ) C Z draw ⟨trivial, Nat.zero_le _, hrun κ⟩⟩⟩⟩

/-- Concrete `< 1` global error evaluation at `n = 3`, `cap κ = κ` (`12 / 32 < 1` at `κ = 4`,
`30 / 2048 < 64⁻¹` at `κ = 10`), and super-polynomial binary-encoded `cap κ = 2 ^ κ` boundary:
`multiHCom_concreteEmulates` and both endpoint `IsPPT` certificates still apply without
`PolynomiallyBounded`, while the statistical error bound stays `2⁻¹` at `C = {0}` (and `3 * 2⁻¹`
globally) for every `κ`. -/
private example (κ : ℕ) :
    let cap : ℕ → ℕ := fun k => 2 ^ k
    ((3 * 4 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 5 < 1 ∧
      ((3 * 10 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 11 < (64 : ℝ≥0)⁻¹ ∧
      (multiHComWordProtocol 3 cap).IsPPT (multiHComPartyPort 3) (multiHComCompNetPort 3) ∧
      (fMultiHComWord 3 cap).IsPPT (multiHComPartyPort 3) (multiHComBackPort 3) ∧
      Computational.ConcreteEmulates (multiHComRuntimeSource 3 (multiHComRealNetPort 3))
        (multiHComRuntimeTarget 3 (multiHComRealNetPort 3)) (multiHComWordProtocol 3 cap)
        (fMultiHComWord 3 cap).toProtocol (fun _ b => b)
        (fun k _ => ((3 * cap k : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (k + 1)) ∧
      multiHComErr 3 cap ({0} : Finset (Fin 3)) κ = (2 : ℝ≥0)⁻¹ ∧
      ((3 * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) = 3 * (2 : ℝ≥0)⁻¹ := by
  have hcap := ComputableInPolyTime.binary_two_pow
  have hpow : ((2 : ℝ≥0) ^ κ) * (2 : ℝ≥0)⁻¹ ^ κ = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have hhon : ¬ (Finset.univ \ ({0} : Finset (Fin 3))).card ≤ 1 := by decide
  refine ⟨by norm_num, by norm_num, multiHComWordProtocol_isPPT 3 hcap,
    fMultiHComWord_isPPT 3 hcap, multiHCom_concreteEmulates 3 hcap (multiHComRealNetPort 3),
    ?_, ?_⟩
  · simp only [multiHComErr, hhon, ↓reduceIte, Finset.card_singleton, one_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_succ, ← mul_assoc, hpow]
  · simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_assoc]
    rw [← mul_assoc ((2 : ℝ≥0) ^ κ), hpow, one_mul]

/-- Boundary regimes for `MultiHComWordRealize`: `n = 0` (no `[NeZero 0]`), `n = 1`
(`pairCount 1 = 0`, `cap = 0`) with zero-state `RuntimeBudget` rejection, exact zero-error
simulation at `n = 2` (`C = {0}`) and `n = 3` (`C = ∅`, `{0, 1}`, `Finset.univ`), and honest-run
completeness of `multiHComWordProtocol 3 (fun _ => 4)`. -/
private example
    (Z0 : Environment 0 (MultiHComInput 0) (MultiHComOutput 0)
      (MultiHComRealQ 0) (MultiHComRealR 0))
    (Z2 : Environment 2 (MultiHComInput 2) (MultiHComOutput 2)
      (MultiHComRealQ 2) (MultiHComRealR 2))
    (Z3 : Environment 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComRealQ 3) (MultiHComRealR 3)) :
    let cap0 : ℕ → ℕ := fun _ => 0
    let cap4 : ℕ → ℕ := fun _ => 4
    let D1 := dummyAdversary 1 (MultiHComRealQ 1) (MultiHComRealR 1)
    let Z1 : Environment 1 (MultiHComInput 1) (MultiHComOutput 1)
        (MultiHComRealQ 1) (MultiHComRealR 1) := fun _ z => pure (z.headD false)
    let r1 := multiHComRealNetPort 1
    let eqW (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n)) (Z : Environment n _ _ _ _) (κ : ℕ) :=
      (exec (multiHComWordProtocol n cap) (dummyAdversary n _ _) C Z κ []).eval =
        (exec (fMultiHComWord n cap).toProtocol (multiHComSimWord n cap) C Z κ []).eval
    eqW 0 cap0 ∅ Z0 0 ∧
      Computational.Witness (multiHComPartyPort 1) r1 (multiHComSource 1 r1)
        (multiHComTarget 1 (MultiHComRealQ 1) (MultiHComRealR 1))
        (multiHComWordProtocol 1 cap0) (fMultiHComWord 1 cap0).toProtocol D1
        (multiHComSimWord 1 cap0) ∧
      Computational.EmulatesOn (multiHComPartyPort 1) r1 (multiHComSource 1 r1)
        (multiHComTarget 1 (MultiHComRealQ 1) (MultiHComRealR 1))
        (multiHComWordProtocol 1 cap0) (fMultiHComWord 1 cap0).toProtocol ∧
      ¬ (multiHComRuntimeSource 1 r1).tester 0
        ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D1 ∅ Z1 (fun _ => pure []) ∧
      eqW 2 cap4 {0} Z2 1 ∧ eqW 3 cap4 ∅ Z3 1 ∧ eqW 3 cap4 {0, 1} Z3 1 ∧
      eqW 3 cap4 Finset.univ Z3 1 ∧
      (exec (multiHComWordProtocol 3 cap4) (dummyAdversary 3 _ _) ∅
        (honestMultiHComEnv 3 0 2 0 2 true false) 1 []).eval = PMF.pure true :=
  ⟨eval_exec_multiHComWord_dummy_eq_of_err_zero _ (multiHComErr_empty 0 _ 0) Z0 [],
    multiHComDummyWitness 1 (.const 0) (.const 0),
    multiHCom_emulatesOn_fMultiHComWord_admissible 1 (.const 0) (.const 0) (multiHComRealNetPort 1),
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun,
    eval_exec_multiHComWord_dummy_eq_of_err_zero _ (multiHComErr_of_le_two le_rfl _ {0} 1) Z2 [],
    eval_exec_multiHComWord_dummy_eq_of_err_zero _ (multiHComErr_empty 3 _ 1) Z3 [],
    eval_exec_multiHComWord_dummy_eq_of_err_zero _
      (multiHComErr_of_honest_card_le_one _ (by decide) 1) Z3 [],
    eval_exec_multiHComWord_dummy_eq_of_err_zero _ (multiHComErr_univ 3 _ 1) Z3 [],
    (eval_exec_multiHComWordProtocol_eq 3 _ _ ∅ _ 1 []).trans
      (eval_exec_multiHCom_honest_complete _ 0 2 true false 1 []
        (by decide) (by omega) (by omega) (by omega))⟩

end MultiHComWordRealizeTests

/-! ### Computational strict-PPT UC emulation of `comAndWordProtocol` -/

section ComAndWordRealizeTests

open Cslib.Probability Turing.MultiTapeTM ComAndProtocolWord

/-- Concrete codec round-trips, `extCap` computability, lowered oracle-PPT handler certificates,
and `comAndHybridWord` / `comAndWordProtocol` strict-PPT and reply-boundedness certificates across
all static corruption sets `C : Finset (Fin 2)` and both linear (`cap κ = κ`) and exponential
(`cap κ = 2 ^ κ`) capacity schedules. -/
private example (C : Finset (Fin 2)) :
    let linCap : ℕ → ℕ := fun κ => κ
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let pst := ProverProofState.committed 3 5 [true, false]
    let hybSt : ComAndHybridWordState :=
      { bits0 := [(1, true)], prover1 := [(0, pst)], verifier0 := [(2, .verified 1 4)] }
    let eCtx := encProd (encPPTParam 2) encComAndHybridWordState
    proverProofDecoder.decode (encProverProofState pst) = pst ∧
      proverProofEquiv (proverProofEquiv.symm (.inr (.inl (3, 5, [true, false])))) =
        .inr (.inl (3, 5, [true, false])) ∧
      comAndHybridWordStateDecoder.decode (encComAndHybridWordState hybSt) = hybSt ∧
      extCap linCap 2 = 10 ∧
      ComputableInPolyTime (extCap expCap) encUnary encNat ∧
      IsOraclePPTOn (encProd eCtx hcomAndPartyPort.query)
        (encProd hcomAndPartyPort.reply encComAndHybridWordState)
        (fun z => ProbOracleComp.lowerWith (WordInterface.net hcomPartyPort) z.1.1.replyBound
          (partyHandleWord linCap z.1.1.secParam C z.2.1 z.2.2 z.1.2)) ∧
      IsOraclePPTOn (encProd eCtx comAndNetPort.query)
        (encProd comAndNetPort.reply encComAndHybridWordState)
        (fun z => ProbOracleComp.lowerWith (WordInterface.net hcomPartyPort) z.1.1.replyBound
          (netHandleWord linCap z.1.1.secParam C z.2 z.1.2)) ∧
      (comAndHybridWord expCap).IsPPT hcomAndPartyPort comAndNetPort hcomPartyPort ∧
      Machine.IsReplyBounded (comAndHybridWord expCap) (WordInterface.net hcomPartyPort)
        (WordInterface.protocol hcomAndPartyPort comAndNetPort) ∧
      (comAndWordProtocol linCap).IsPPT hcomAndPartyPort comAndFullNetPort ∧
      (comAndWordProtocol expCap).IsPPT hcomAndPartyPort comAndFullNetPort := by
  intro linCap expCap pst hybSt eCtx
  have hlin : ComputableInPolyTime linCap encUnary encNat := .unary_to_binary
  have hexp : ComputableInPolyTime expCap encUnary encNat := .binary_two_pow
  exact ⟨proverProofDecoder.decode_enc pst, Equiv.apply_symm_apply proverProofEquiv _,
    comAndHybridWordStateDecoder.decode_enc hybSt, rfl, computable_extCap hexp,
    oppt_partyHandleWord hlin C, oppt_netHandleWord hlin C, comAndHybridWord_isPPT hexp,
    comAndHybridWord_isReplyBounded hexp, comAndWordProtocol_isPPT hlin,
    comAndWordProtocol_isPPT hexp⟩

/-- Scaling non-vacuity witness for `ComAnd.WordRealize` at `cap κ = κ`, every static corruption
set `C : Finset (Fin 2)`, an auxiliary-input-reading strict-PPT environment `Z`, and a scaling
strict-PPT sampler `draw κ = pure (encUnary κ)`, including a `< 16⁻¹` concrete bound at `κ = 8`
and polynomial `RuntimeBudget` schedule extraction. -/
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ
    let D := dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)
    let Z : Environment 2 HComAndInput HComAndOutput
        (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR) := fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let rPort := comAndRealNetPort
    (comAndWordProtocol cap).IsPPT hcomAndPartyPort comAndFullNetPort ∧
      (fHComAndWord cap).IsPPT hcomAndPartyPort hcomAndBackPort ∧
      (comAndSimWord cap).IsPPT comAndIdealNetPort rPort ∧
      (compSim (comAndSimWord cap) D).IsPPT comAndIdealNetPort rPort ∧
      Computational.EmulatesOn hcomAndPartyPort control (comAndSource control)
        (comAndTarget Q R) (comAndWordProtocol cap) (fHComAndWord cap).toProtocol ∧
      Computational.EmulatesOn hcomAndPartyPort control (comAndSource control)
        (comAndTarget Q R) (comAndWordProtocol cap) (fHComAnd cap).toProtocol ∧
      Computational.ConcreteEmulates (comAndRuntimeSource control) (comAndRuntimeTarget control)
        (comAndWordProtocol cap) (fHComAndWord cap).toProtocol
        (fun _ b => b) (fun κ _ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
      Computational.Close (exec (comAndWordProtocol cap) D C Z)
        (exec (fHComAndWord cap).toProtocol (comAndSimWord cap) C Z) ∧
      Computational.Close (exec (comAndWordProtocol cap) D C Z)
        (exec (fHComAndWord cap).toProtocol (compSim (comAndSimWord cap) D) C Z) ∧
      advantage (comAndWordProtocol cap) (fHComAndWord cap).toProtocol D
        (compSim (comAndSimWord cap) D) C Z 8 [true, false] ≤ (8 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 8 ∧
      (8 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 8 < (16 : ℝ≥0)⁻¹ ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (comAndRuntimeSource rPort).tester κ (budget κ) D C Z draw ∧
          Game.advantage (Computational.sampled (exec (comAndWordProtocol cap) D C Z) draw κ)
            (Computational.sampled (exec (fHComAndWord cap).toProtocol
              (compSim (comAndSimWord cap) D) C Z) draw κ) ≤
            (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  intro cap D Z draw rPort
  have hcap : ComputableInPolyTime cap encUnary encNat := .unary_to_binary
  have hcapPoly : PolynomiallyBounded cap := .id
  have hZ : Z.IsPPT hcomAndPartyPort rPort :=
    (show ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool by
      realize_ppt).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hElig := comAndSource_eligible_dummy
  have wC := comAndWord_concreteWitness hcap rPort hElig
  exact ⟨comAndWordProtocol_isPPT hcap, fHComAndWord_isPPT hcap, comAndSimWord_isPPT hcap,
    isPPT_compSim_comAndSimWord hcap (steadyAdversaryAdmissible_dummy 2 rPort),
    comAndWord_emulatesOn_fHComAndWord_admissible hcap hcapPoly control,
    comAndWord_emulatesOn_admissible hcap hcapPoly control,
    comAndWord_concreteEmulates hcap control,
    (comAndWordDummyWitness hcap hcapPoly).close C Z ⟨hZ, trivial⟩,
    (comAndWordWitness hcap hcapPoly rPort hElig).close C Z ⟨hZ, trivial⟩,
    by simpa [cap] using advantage_comAndWordProtocol_compSim_le cap D C Z 8 [true, false],
    by norm_num,
    ⟨budget, hpoly, fun κ => ⟨⟨trivial, Nat.zero_le _, hrun κ⟩,
      wC.bound κ (budget κ) C Z draw ⟨trivial, Nat.zero_le _, hrun κ⟩⟩⟩⟩

/-- Boundary regimes for `ComAnd.WordRealize`: `cap = 0` exact zero-advantage simulation across
all four corruption sets `C ∈ {∅, {0}, {1}, {0, 1}}`, negative zero-state `RuntimeBudget`
rejection via `not_withinEnvControlTime_zero_states`, non-`PolynomiallyBounded` `cap κ = 2 ^ κ`
concrete emulation with advantage bound `1`, and end-to-end honest completeness of
`comAndWordProtocol`. -/
private example
    (Z : Environment 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
    (κ : ℕ) :
    let cap0 : ℕ → ℕ := fun _ => 0
    let cap4 : ℕ → ℕ := fun _ => 4
    let capExp : ℕ → ℕ := fun k => 2 ^ k
    let D := dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)
    let Z1 : Environment 2 HComAndInput HComAndOutput
        (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR) := fun _ z => pure (z.headD false)
    let zeroAdv (C : Finset (Fin 2)) :=
      advantage (comAndWordProtocol cap0) (fHComAndWord cap0).toProtocol D
        (compSim (comAndSimWord cap0) D) C Z κ [true] = 0
    zeroAdv ∅ ∧ zeroAdv {0} ∧ zeroAdv {1} ∧ zeroAdv {0, 1} ∧
      Computational.Witness hcomAndPartyPort comAndRealNetPort
        (comAndSource comAndRealNetPort)
        (comAndTarget (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
          (RoutedNetR HComAndOutput ComAndFullNetR))
        (comAndWordProtocol cap0) (fHComAndWord cap0).toProtocol D (comAndSimWord cap0) ∧
      ¬ (comAndRuntimeSource comAndRealNetPort).tester 0
        ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D ∅ Z1 (fun _ => pure []) ∧
      Computational.ConcreteEmulates (comAndRuntimeSource comAndRealNetPort)
        (comAndRuntimeTarget comAndRealNetPort) (comAndWordProtocol capExp)
        (fHComAndWord capExp).toProtocol (fun _ b => b)
        (fun k _ => (capExp k : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ k) ∧
      ((1024 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 16 < (32 : ℝ≥0)⁻¹) ∧
      ((capExp κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ = 1) ∧
      (exec (comAndWordProtocol cap4) D ∅
        (comAndHonestEnv cap4 0 0 1 2 true false) 1 []).eval = PMF.pure true := by
  intro cap0 cap4 capExp D Z1 zeroAdv
  have hzero : ∀ C, zeroAdv C := fun C =>
    le_antisymm (by simpa [cap0] using advantage_comAndWordProtocol_compSim_le cap0 D C Z κ [true])
      zero_le
  refine ⟨hzero ∅, hzero {0}, hzero {1}, hzero {0, 1},
    comAndWordDummyWitness (.const 0) (.const 0),
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun,
    comAndWord_concreteEmulates .binary_two_pow comAndRealNetPort, by norm_num, ?_, ?_⟩
  · dsimp only [capExp]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  · exact (eval_exec_comAndWordProtocol_eq cap4 D ∅ _ 1 []).trans
      (eval_exec_comAndHonestEnv cap4 0 true false 1 []
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

end ComAndWordRealizeTests

end CslibFrontierTests.Crypto.ConcreteUcHomomorphicCommitment

/-!
## Tests for the word-state `fotFixedLen`-hybrid commitment protocol

Boundary witnesses for `hComHybrid0Word` at `cap = 1`, `κ = 1`: an honest commit-and-open run on
word states, rejection of forged openings, write-once slots, and the exact words of short network
messages. Two further examples concern lengths: the reply premise of the state-growth bound holds
with a polynomial bound for a concrete `fotFixedLen` port, and exported replies are not bounded by
the parameters alone.
-/

namespace CslibFrontierTests.Crypto.HComProtocolWordTests

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HCom
open Turing.MultiTapeTM

/-- Word state after an honest `4`-session setup at `cap = 1`, `κ = 1`, before the setup check. -/
private def sSetup : HComHybridWordState :=
  let r := [true, false]
  let m0s := [[false, true], [true, false], [true, true], [false, false]]
  { sender := { setup := some (r, m0s) }
    receiver :=
      { delta := some [true, false, true, false]
        chal := some ([[true, true], [true, false], [false, true], [false, false]], [[true]]) } }

/-- Word state once the honest setup response has been accepted. -/
private def sPassed : HComHybridWordState :=
  { sender := { sSetup.sender with setupResp := some ⟨[true], [[true, true, false, false]]⟩ }
    receiver := { sSetup.receiver with setupPassed := true } }

/-- Word state once bit `true` has been committed in slot `0` and its masked bit accepted. -/
private def sCommitted : HComHybridWordState :=
  let s := (sPassed.stepParty 1 ∅ 0 (.commit 0 true)).2
  ((s.netSendCommit ∅ 0).2.netRecvCommit 1 ∅ 0 false).2

/-- Word state once committer `0` has published the opening of `[0]`. -/
private def sOpening : HComHybridWordState :=
  ((sCommitted.stepParty 1 ∅ 0 (.openLin [0])).2.netSendOpen 1 ∅ [0]).2

-- The honest setup response passes the check of verifier `1`.
private example :
    let s := (sSetup.netSendSetupResponse 1 1 ∅ [[true]]).2
    s.netVerifySetup 1 1 ∅ ⟨[true], [[true, true, false, false]]⟩ = (.ack, sPassed) := by
  intro s
  rw [show s = { sSetup with sender := sPassed.sender } from rfl]
  have hc : checkSetupResp 1 1 [true, false, true, false]
      [[true, true], [true, false], [false, true], [false, false]] [[true]]
      ⟨[true], [[true, true, false, false]]⟩ = true := by decide
  simp [HComHybridWordState.netVerifySetup, sPassed, sSetup, hc]

-- An honest run delivers the committed bit, and verifier `1` learns nothing about the opening
-- before `recvOpen`.
private example :
    (sCommitted.stepParty 1 ∅ 1 (.queryCommit 0)).1 = some (.committed 0) ∧
      sOpening.sender.sentOpen = [([0], (true, [false, true, true, false]))] ∧
      (sOpening.stepParty 1 ∅ 1 (.queryOpen [0])).1 = none ∧
      ((sOpening.netRecvOpen 1 ∅ [0] true [false, true, true, false]).2.stepParty 1 ∅ 1
        (.queryOpen [0])).1 = some (.openedLin [0] true) :=
  ⟨rfl, rfl, rfl, rfl⟩

-- With both parties honest, a forged opening is ignored. With committer `0` corrupted it reaches
-- the check, fails, and aborts verifier `1`.
private example :
    (sOpening.netRecvOpen 1 ∅ [0] false [false, true, true, false]).2 = sOpening ∧
      (sOpening.netRecvOpen 1 {0} [0] false [false, true, true, false]).2.receiver.aborted =
        true ∧
      ((sOpening.netRecvOpen 1 {0} [0] false [false, true, true, false]).2.stepParty 1 {0} 1
        (.queryOpen [0])).1 = some .aborted :=
  ⟨rfl, rfl, rfl⟩

-- Slots are write-once and bounded by the capacity, and corrupted party ports are inert.
private example :
    (sCommitted.stepParty 1 ∅ 0 (.commit 0 false)).2 = sCommitted ∧
      (sCommitted.stepParty 1 ∅ 0 (.commit 1 true)).2 = sCommitted ∧
      (sPassed.stepParty 1 {0} 0 (.commit 0 true)).2 = sPassed :=
  ⟨rfl, rfl, rfl⟩

-- The head entry of a duplicated key determines the projected table.
private example :
    let s : HComHybridWordState := { sender := { bits := [(0, true), (0, false), (2, false)] } }
    s.toAbstract.sender.bits 0 = some true ∧ s.toAbstract.sender.bits 1 = none ∧
      s.toAbstract.sender.bits 2 = some false := by
  decide

-- The two setup commands and an acknowledgement encode as short constant tags.
private example :
    hComNetPort.query .startCommitterSetup = [false] ∧
      hComNetPort.query .startVerifierSetup = [true, false] ∧
      hComNetPort.reply .ack = [true, true, true, true] := by
  decide

-- The reply premise of `length_hComHybrid0Word_handle_le` holds for a concrete `fotFixedLen` port
-- with `R` polynomial in the reply bound, uniformly in `κ`, `C`, the query, and the state.
private example (cap : ℕ → ℕ) :
    ∃ a d : ℕ, ∀ (κ lim : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × HComInput) ⊕ HComNetQ)
      (s : HComHybridWordState), ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (WordPort.dynParty Decoder.nat (WordPort.party fotBitsIn))) lim
        (((hComHybrid0Word cap κ C).handle q).run s)),
      (encHComHybridWordState y.2).length ≤ (encHComHybridWordState s).length +
        16 * ((WordInterface.protocol hcomPartyPort hComNetPort).request q).length +
          64 * ((κ + 1) * (cap κ + κ + a * (lim + 1) ^ d + 1)) := by
  obtain ⟨a, d, h⟩ := WordPort.exists_decodeReply_length_bound
    (WordPort.dynParty Decoder.nat (WordPort.party (n := 2) fotBitsIn))
  refine ⟨a, d, fun κ lim C q s y hy => length_hComHybrid0Word_handle_le cap κ C _ ?_ q s hy⟩
  intro _ u hu m hm
  have hm' : (WordPort.dynParty Decoder.nat (WordPort.party (n := 2) fotBitsIn)).replyDecoder.decode
      u = some (.delivered m) := hm
  have hlen := h lim u hu
  rw [hm'] at hlen
  exact (Nat.le_add_right m.length 2).trans hlen

-- A `queryOpen` reply repeats the queried index list, so exported replies are not bounded by the
-- parameters alone.
private example (cap : ℕ → ℕ) {I : WordInterface StringOTDynSpec} :
    ¬ Machine.IsReplyBounded (hComHybrid0Word cap) I
      (WordInterface.protocol hcomPartyPort hComNetPort) := by
  rintro ⟨bound, -, h⟩
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let ids := List.replicate (bound p + 1) 0
  let s : HComHybridWordState := { receiver := { recvOpen := [(ids, true)] } }
  have hx := h p (.inl (1, .queryOpen ids)) s (some (.openedLin ids true), s) (by
    have hs : s.stepParty (cap 0) ∅ 1 (.queryOpen ids) = (some (.openedLin ids true), s) := by
      simp [s, HComHybridWordState.stepParty, HComReceiverWordState.poll]
    change _ ∈ OracleComp.support (ProbOracleComp.lowerWith I 0
      (pure (s.stepParty (cap 0) ∅ 1 (.queryOpen ids))))
    rw [hs, ProbOracleComp.lowerWith_pure]
    exact rfl)
  have hlen : ids.length ≤ (encHComOutput (.openedLin ids true)).length := by
    rw [encHComOutput_apply]
    enc_len [encHComOutput_toSum, Cslib.Encoding.length_encList]
  have hids : ids.length = bound p + 1 := List.length_replicate
  have hrep : (hcomPartyPort.reply (some (.openedLin ids true))).length =
      (encHComOutput (.openedLin ids true)).length + 1 := rfl
  have hx' : (hcomPartyPort.reply (some (.openedLin ids true))).length ≤ bound p := hx
  omega

end CslibFrontierTests.Crypto.HComProtocolWordTests

/-! ### Party-swap transport (`HCom2.SwapTransport`) concrete and non-vacuity tests -/

namespace CslibFrontierTests.Crypto.HCom2SwapTransportTests

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

-- Concrete routed-query and corruption-set swaps (`0 ↔ 1`), keeping network payloads invariant.
private example :
    embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) (NQ := ℕ)
        (.inl (0, HComInput.commit 2 true)) = .inl (1, .commit 2 true) ∧
      embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) (NQ := ℕ)
        (.inl (1, HComInput.commit 2 true)) = .inl (0, .commit 2 true) ∧
      embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) (In := HComInput) (.inr (42 : ℕ)) =
        .inr 42 ∧
      pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) ({0} : Finset (Fin 2)) = {1} := by
  exact ⟨rfl, rfl, rfl, by decide⟩

-- Querying strict-PPT environment exercising party `1` (the swapped committer) on the auxiliary
-- bit, returning whether a reply was produced or the auxiliary bit was set.
private def swapQueryEnv : Environment 2 HComInput HComOutput
    (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR) :=
  fun _ z =>
    Cslib.ProbOracleComp.query
      (spec := execSpec 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
      (.inl (1, .commit 0 (z.headD false))) >>= fun r =>
        pure (r.isSome || z.headD false)

private theorem swapQueryEnv_isPPT : swapQueryEnv.IsPPT hcomPartyPort hComRealNetPort := by
  let iE := WordInterface.exec hcomPartyPort hComRealNetPort
  have hq : ComputableInPolyTime
      (fun e : EnvParam => iE.request (.inl (1, .commit 0 (e.aux.headD false))))
      encEnvParam encBits := by
    have hpair : ComputableInPolyTime
        (fun b : Bool => hcomPartyPort.query (1, .commit 0 b)) encBool encBits := .of_finite _
    change ComputableInPolyTime
      (fun e : EnvParam => hcomPartyPort.query (1, .commit 0 (e.aux.headD false))) _ _
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun x : EnvParam × List Bool =>
        (hcomPartyPort.replyDecoder.decode x.2).isSome || x.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    have := hcomPartyPort.replyDecoder.computableInPolyTime
    realize_ppt
  have hk : IsOraclePPTOn (encProd encEnvParam encBits) encBool fun x =>
      Cslib.ProbOracleComp.lowerWith iE x.1.replyBound
        (pure ((hcomPartyPort.replyDecoder.decode x.2).isSome || x.1.aux.headD false)) :=
    hpost.isOraclePPTOn.congr fun _ _ _ _ => rfl
  refine (iE.isOraclePPTOn_lowerWith_queryBind
    (q := fun e : EnvParam => .inl (1, .commit 0 (e.aux.headD false)))
    (k := fun e w => pure ((hcomPartyPort.replyDecoder.decode w).isSome || e.aux.headD false))
    (ComputableInPolyTime.const (Sum.inl () : iE.Channel)) hq
    (by realize_ppt) hk).congr fun e _ o s => ?_
  refine congrArg
    (fun p => Cslib.ProbOracleComp.runWith o (Cslib.ProbOracleComp.lowerWith iE e.replyBound p) s)
    (congrArg (Cslib.ProbOracleComp.query _ >>= ·) (funext fun r => ?_))
  change pure ((hcomPartyPort.replyDecoder.decode (hcomPartyPort.reply r)).isSome ||
    e.aux.headD false) = _
  rw [hcomPartyPort.replyDecoder.decode_enc]

-- Concrete scaling non-vacuity at `cap κ = 2 * κ + 3`: directly lifts `hComWordDummyWitness` via
-- `hCom0_embedPair_dummyWitness` and `hComWord_emulatesOn_fHComWord_admissible` via
-- `hCom0_embedPair_fHComWord_emulatesOn_steady` (no trivial reflexivity), tests the querying
-- environment `swapQueryEnv`, and extracts a positive polynomial `RuntimeBudget` schedule.
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => 2 * κ + 3
    let D := dummyAdversary 2
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let src := Computational.ConcreteProfile.ofRuntime hcomPartyPort hComRealNetPort
      (hComSource hComRealNetPort) (fun _ => 0)
    (embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) (hComSim0Word cap)).IsPPT
        (hcomPartyPort.sum hcomBackPort) hComRealNetPort ∧
      (pairSwapAdv D).IsPPT hComRealNetPort hComRealNetPort ∧
      SteadyAdversaryAdmissible hComRealNetPort hComRealNetPort (pairSwapAdv D) ∧
      Computational.Witness hcomPartyPort hComRealNetPort
        (Computational.Profile.all hComRealNetPort)
        (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
        ((hComProtocol0Word cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
        (fHComWord 1 cap).toProtocol D
        (embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) (hComSim0Word cap)) ∧
      Computational.EmulatesOn hcomPartyPort control (hComSource control)
        (hComTarget Q R)
        ((hComProtocol0Word cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
        (fHComWord 1 cap).toProtocol ∧
      Computational.Close
        (exec ((hComProtocol0Word cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) D C
          swapQueryEnv)
        (exec (fHComWord 1 cap).toProtocol
          (embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) (hComSim0Word cap)) C swapQueryEnv) ∧
      IsPPTOn encUnary encBits draw ∧
      ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, src.tester κ (budget κ) D C swapQueryEnv draw := by
  intro cap D draw src
  have hcap : ComputableInPolyTime cap encUnary encUnary := by fun_prop
  have w0 := hComWordDummyWitness hcap
  have hSwap := hCom0_embedPair_dummyWitness hComCompNetPort cap (hComProtocol0Word cap)
    (hComSim0Word cap) w0
  have hEm1 := hCom0_embedPair_fHComWord_emulatesOn_steady hComCompNetPort control cap
    (hComProtocol0Word cap) (hComWord_emulatesOn_fHComWord_admissible hcap control)
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule swapQueryEnv_isPPT hdraw (fun _ => 0) (.const 0)
  exact ⟨w0.eligible.1.embedDummySim hcomIn (1 : Fin 2) (0 : Fin 2) (by decide),
    pairSwapAdv_isPPT hcomIn (Adversary.isPPT_dummyAdversary 2 hComRealNetPort),
    steadyAdversaryAdmissible_pairSwapAdv hcomIn (steadyAdversaryAdmissible_dummy 2 _),
    hSwap, hEm1, hSwap.close C swapQueryEnv ⟨swapQueryEnv_isPPT, trivial⟩,
    hdraw, budget, hpoly, fun κ => ⟨trivial, Nat.zero_le _, hrun κ⟩⟩

-- Negative boundary witness: the `RuntimeBudget`-indexed profile rejects the degenerate
-- zero-state budget for every adversary, corruption set, environment, and sampler.
private example (κ : ℕ) {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (draw : Computational.Sampler) :
    ¬ (Computational.ConcreteProfile.ofRuntime hcomPartyPort control
        (hComSource control) (fun _ => 0)).tester κ
        ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ A C Z draw :=
  fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun

end CslibFrontierTests.Crypto.HCom2SwapTransportTests

/-! ### Two-session composition (`HCom2.PairSim` and `HCom2WordRealize`) tests -/

namespace CslibFrontierTests.Crypto.HCom2WordRealizeTests

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

-- Concrete branch and off-branch checks for `pkgSubReply` on the commitment reply types.
private example :
    let sub := pkgSubReply (Out := HComOutput) (NetR := Empty)
      (multiReplyPkg 2 HComOutput (Option HComOutput)) 0
    sub (.inl (some .aborted)) = .inl none ∧
      sub (.inr (.inr (.inl (some .aborted)))) = .inl (some .aborted) ∧
      sub (.inr (.inr (.inr (some (.committed 0))))) = .inr (some (.committed 0)) :=
  ⟨rfl, rfl, rfl⟩

private abbrev PairNetQ :=
  RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))

private abbrev PairNetR :=
  RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))

private noncomputable abbrev pairIface :=
  WordInterface.exec hcomPartyPort (hCom2RealNetPortOf hcomBackPort)

private abbrev ask (q : (Fin 2 × HComInput) ⊕ PairNetQ) :=
  Cslib.ProbOracleComp.query (spec := execSpec 2 HComInput HComOutput PairNetQ PairNetR) q

-- Testing one reply of a fixed query against a fixed value is strict PPT.
private theorem askTest_ppt {α : Type} {ea : α ↪ List Bool} {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary) (q : (Fin 2 × HComInput) ⊕ PairNetQ)
    [DecidableEq (execSpec 2 HComInput HComOutput PairNetQ PairNetR q)]
    (r₀ : execSpec 2 HComInput HComOutput PairNetQ PairNetR q) :
    IsOraclePPTOn (Operation := pairIface.Channel) ea encBool fun a =>
      Cslib.ProbOracleComp.lowerWith pairIface (lim a)
        (ask q >>= fun r => pure (decide (r = r₀))) := by
  have hout : ComputableInPolyTime
      (fun x : α × List Bool => decide (x.2 = pairIface.reply q r₀))
      (encProd ea encBits) encBool := by
    realize_ppt
  refine (pairIface.isOraclePPTOn_lowerWith_queryBind (q := fun _ => q)
    (k := fun _ w => pure (decide (w = pairIface.reply q r₀)))
    (.const (pairIface.channel q)) (.const (pairIface.request q)) hlim
    (pairIface.isOraclePPTOn_lowerWith_pure (lim := fun x => lim x.1) hout)).of_eq fun a => ?_
  have hinj : Function.Injective (pairIface.reply q) :=
    Function.LeftInverse.injective (pairIface.decodeReply_reply q)
  simp only [hinj.eq_iff]

-- Party `0` commits to the auxiliary bit; the output reports whether the backdoor of session `0`
-- then shows the commitment.
private def pairQueryEnv : Environment 2 HComInput HComOutput PairNetQ PairNetR := fun _ z =>
  ask (.inl (0, .commit 0 (z.headD false))) >>= fun _ =>
    ask (.inr (.inr (.sub 0 (.inr (.queryCommit 0))))) >>= fun r =>
      pure (decide (r = .inr (.inr (.inr (some (.committed 0))))))

-- Party `1` polls for a commitment that nobody made.
private def phantomReceiptEnv : Environment 2 HComInput HComOutput PairNetQ PairNetR := fun _ _ =>
  ask (.inl (1, .queryCommit 0)) >>= fun r => pure (decide (r = some (.committed 0)))

private theorem pairQueryEnv_tests (A) (C : Finset (Fin 2)) :
    (hCom2CostBoundedSource hcomBackPort).Tests hcomPartyPort (hCom2RealNetPortOf hcomBackPort)
      A C pairQueryEnv := by
  have hq : ComputableInPolyTime
      (fun e : EnvParam => pairIface.request (.inl (0, .commit 0 (e.aux.headD false))))
      encEnvParam encBits := by
    have hb : ComputableInPolyTime
        (fun b : Bool => pairIface.request (.inl (0, .commit 0 b))) encBool encBits := .of_finite _
    realize_ppt
  refine ⟨?_, trivial, fun _ => 100, .const _, fun κ z => ?_⟩
  · exact pairIface.isOraclePPTOn_lowerWith_queryBind
      (q := fun e : EnvParam => .inl (0, .commit 0 (e.aux.headD false)))
      (k := fun _ _ => ask (.inr (.inr (.sub 0 (.inr (.queryCommit 0))))) >>= fun r =>
        pure (decide (r = .inr (.inr (.inr (some (.committed 0)))))))
      (.const (Sum.inl () : pairIface.Channel)) hq (by realize_ppt)
      (askTest_ppt (by realize_ppt) _ _)
  · refine ((Cslib.OracleComp.IsCostBounded.query (cost := pairIface.requestCost) _).bind fun _ =>
      (Cslib.OracleComp.IsCostBounded.query (cost := pairIface.requestCost) _).bind fun _ =>
        .pure _ 0).mono ?_
    change (pairIface.request (.inl (0, .commit 0 (z.headD false)))).length + 1 +
      ((pairIface.request (.inr (.inr (.sub 0 (.inr (.queryCommit 0)))))).length + 1 + 0) ≤ 100
    cases z.headD false <;> decide

private theorem phantomReceiptEnv_tests (A) (C : Finset (Fin 2)) :
    (hCom2CostBoundedSource hcomBackPort).Tests hcomPartyPort (hCom2RealNetPortOf hcomBackPort)
      A C phantomReceiptEnv := by
  refine ⟨askTest_ppt (by realize_ppt) _ _, trivial, fun _ => 100, .const _, fun κ z => ?_⟩
  refine ((Cslib.OracleComp.IsCostBounded.query (cost := pairIface.requestCost) _).bind fun _ =>
    .pure _ 0).mono ?_
  change (pairIface.request (.inl (1, .queryCommit 0))).length + 1 + 0 ≤ 100
  decide

-- `absorbMultiHybrid C hCom2Hybrid` stays strict PPT on `pairQueryEnv`.
private example (C : Finset (Fin 2)) :
    IsOraclePPTOn encEnvParam encBool fun e =>
      Cslib.ProbOracleComp.lowerWith
        (Cslib.Crypto.Protocols.SSP.depSessionInterface fun _ : Fin 2 =>
          WordInterface.exec hcomPartyPort (hcomPartyPort.sum hcomBackPort))
        e.replyBound (absorbMultiHybrid C hCom2Hybrid pairQueryEnv e.secParam e.aux) :=
  absorbMultiHybrid_hCom2Hybrid_isPPT hcomBackPort C pairQueryEnv
    (pairQueryEnv_tests (dummyAdversary 2 _ _) C).1

-- Lifting a single party call forwards it to its session.
private theorem liftAsk (c : SubSessionCall 2 2 HComInput) :
    liftHetMultiParty (NQ := fun _ => RoutedNetQ 2 HComInput HComBackdoor)
      (NR := fun _ => RoutedNetR HComOutput (Option HComOutput))
      ((StateT.lift
        (Cslib.ProbOracleComp.query (spec := multiPartySpec 2 2 HComInput HComOutput) c) :
        StateT Unit (Cslib.ProbOracleComp _) _) ()) =
      Cslib.ProbOracleComp.query
        (spec := hetSessionSpec (m := 2) 2 (fun _ => HComInput) (fun _ => HComOutput)
          (fun _ => RoutedNetQ 2 HComInput HComBackdoor)
          (fun _ => RoutedNetR HComOutput (Option HComOutput)))
        ⟨c.session, .inl (c.party, c.input)⟩ >>= fun a => pure (a, ()) := rfl

-- Against the word protocol `pairQueryEnv` accepts exactly when the capacity admits slot `0`, for
-- both corruption sets in which the committer is honest.
private theorem eval_pairQueryEnv (cap : ℕ → ℕ) (C : Finset (Fin 2)) (hC : 0 ∉ C) (κ : ℕ)
    (z : List Bool) :
    (exec (hCom2WordProtocol cap) (dummyAdversary 2 _ _) C pairQueryEnv κ z).eval =
      PMF.pure (decide (0 < cap κ)) := by
  rw [exec_composeFamily_dummy, Machine.eval_run_of_init_pure _ _
    (s₀ := fun _ => HComWordState.init (cap κ)) (Cslib.ProbComp.eval_pi_pure _)]
  uc_norm [pairQueryEnv, ask, Machine.link, absorbMultiHybrid, pkgAbsorbHetMultiHybrid,
    multiReplyPkg, sessionRouter, hetSessionRouter, Cslib.Crypto.Protocols.SSP.parFinDep,
    routeCorrupt, corruptRouter, routeNet, pkgMultiHybridWrap,
    hCom2Hybrid, fHComWord, IdealFunctionality.toProtocol, StateT.run, hC, ↓reduceIte,
    HComWordState.stepInput, HComWordState.stepSender, HComWordState.stepBackdoor,
    HComWordState.init]
  erw [liftAsk]
  have hmap {σ α β : Type} (f : α → β)
      (x : StateT σ (Cslib.ProbOracleComp Cslib.OracleSpec.empty) α) (s : σ) :
      (f <$> x) s = (fun p => (f p.1, p.2)) <$> x s := StateT.run_map f x s
  uc_norm [StateT.run, hC, hmap, ↓reduceIte]
  by_cases h : 0 < cap κ <;> cases z.head?.getD false <;> simp [h]

-- The directional functionality realizes itself with the dummy simulator.
private theorem hCom0_selfWitness (cap : ℕ → ℕ) :
    Computational.Witness hcomPartyPort (hcomPartyPort.sum hcomBackPort)
      ⟨hcomPartyPort.sum hcomBackPort, fun _ => True, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (fHComWord 0 cap).toProtocol (fHComWord 0 cap).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) where
  eligible := ⟨Adversary.isPPT_dummyAdversary 2 _, trivial⟩
  carry _ _ h := h
  close _ _ _ := Game.Indistinguishable.refl _ _

-- Closed end-to-end instance at capacity `2 * κ + 3`, for every corruption set. The environment is
-- not vacuous: whenever the committer is honest it accepts with probability `1`.
private theorem hCom2_of_hCom0_scaling_and_runtime (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => 2 * κ + 3
    let π₀ := (fHComWord 0 cap).toProtocol
    let S₀ := dummyAdversary 2 (RoutedNetQ 2 HComInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput))
    let src := hCom2RuntimeSource (hCom2RealNetPortOf hcomBackPort)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let proto := composeFamily hCom2Hybrid
      ![π₀, π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)]
    let S := compSim hCom2Sim
      (multiHybridSim ![S₀, embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) S₀])
    S.IsPPT hCom2IdealNetPort (hCom2RealNetPortOf hcomBackPort) ∧
      (0 ∉ C → ∀ κ z, (exec proto (dummyAdversary 2 _ _) C pairQueryEnv κ z).eval =
        PMF.pure true) ∧
      Computational.Close (exec proto (dummyAdversary 2 _ _) C pairQueryEnv)
        (exec (fHCom2Word cap).toProtocol S C pairQueryEnv) ∧
      Computational.Close (exec proto (dummyAdversary 2 _ _) C pairQueryEnv)
        (exec (fHCom2 cap).toProtocol S C pairQueryEnv) ∧
      ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, src.tester κ (budget κ) (dummyAdversary 2 _ _) C pairQueryEnv draw := by
  intro cap π₀ S₀ src draw proto S
  have hcap : ComputableInPolyTime cap encUnary encNat := by
    change ComputableInPolyTime (fun κ : ℕ => 2 * κ + 3) encUnary encNat
    realize_ppt
  have w := hCom2Hybrid_of_hCom0_dummyWitness hcomBackPort hcap π₀ S₀
    (fHComWord_isPPT 0 hcap).toProtocol (steadyAdversaryAdmissible_dummy 2 _)
    (hCom0_selfWitness cap)
  have hclose := w.close C pairQueryEnv (pairQueryEnv_tests _ C)
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun κ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ := Computational.exists_polyRuntimeSchedule
    (pairQueryEnv_tests (dummyAdversary 2 _ _) C).1 hdraw (fun _ => 0) (.const 0)
  have hproto : proto = hCom2WordProtocol cap :=
    congrArg (composeFamily hCom2Hybrid) (funext fun j => by
      fin_cases j
      exacts [rfl, fHComWord_toProtocol_embedPair_swap cap])
  exact ⟨w.eligible.1, fun hC κ z => by
      rw [hproto, eval_pairQueryEnv cap C hC, decide_eq_true (Nat.succ_pos _ : 0 < cap κ)],
    hclose, hclose.trans (Computational.Close.of_eval_eq fun κ z =>
      eval_exec_fHCom2Word_eq cap S C pairQueryEnv κ z), budget, hpoly,
    fun κ => ⟨trivial, Nat.zero_le _, hrun κ⟩⟩

-- Negative boundary: the `RuntimeBudget`-indexed source rejects the zero-state budget.
private example (κ : ℕ) (A) (C : Finset (Fin 2)) (Z) (draw : Computational.Sampler) :
    ¬ (hCom2RuntimeSource (hCom2RealNetPortOf hcomBackPort)).tester κ
      ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ A C Z draw :=
  fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun

-- The session-`0` witness of `HCom.WordRealize` supplies `h0` as it stands. Strict PPT of
-- `hComProtocol0Word cap` and steadiness of `hComSim0Word cap` are not yet certified.
private example {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    (hcap' : ComputableInPolyTime cap encUnary encNat)
    (hπ : (hComProtocol0Word cap).IsPPT hcomPartyPort hComCompNetPort)
    (hS : SteadyAdversaryAdmissible (hcomPartyPort.sum hcomBackPort) hComRealNetPort
      (hComSim0Word cap)) :=
  hCom2Hybrid_of_hCom0_dummyWitness hComCompNetPort hcap' (hComProtocol0Word cap)
    (hComSim0Word cap) hπ hS (hComWordDummyWitness hcap)

-- A broken directional commitment that reports every slot as committed.
private def phantomHCom : Protocol 2 HComInput HComOutput HComBackdoor (Option HComOutput) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl (_, .queryCommit id), s => pure (some (.committed id), s)
        | .inl _, s => pure (none, s)
        | .inr _, s => pure (none, s) }

private theorem eval_phantomHCom (κ : ℕ) (z : List Bool) :
    (exec (composeFamily hCom2Hybrid fun _ => phantomHCom) (dummyAdversary 2 _ _) ∅
      phantomReceiptEnv κ z).eval = PMF.pure true := by
  rw [exec_composeFamily_dummy, Machine.eval_run_of_init_pure _ _ (s₀ := fun _ => ())
    (Cslib.ProbComp.eval_pi_pure _)]
  uc_norm [phantomReceiptEnv, ask, Machine.link, absorbMultiHybrid, pkgAbsorbHetMultiHybrid,
    multiReplyPkg, sessionRouter, hetSessionRouter, Cslib.Crypto.Protocols.SSP.parFinDep,
    routeCorrupt, corruptRouter, routeNet, pkgMultiHybridWrap,
    hCom2Hybrid, phantomHCom, StateT.run, Finset.notMem_empty, ↓reduceIte]
  erw [liftAsk]
  uc_norm [StateT.run]
  simp

private theorem eval_fHCom2Word_phantom (cap : ℕ → ℕ) (S) (κ : ℕ) (z : List Bool) :
    (exec (fHCom2Word cap).toProtocol S ∅ phantomReceiptEnv κ z).eval = PMF.pure false := by
  have hstep (s : (execMachine (fHCom2Word cap).toProtocol S κ ∅).State)
      (hs : s.2 = HCom2WordState.init (cap κ)) :
      (Machine.closeEval ((execMachine (fHCom2Word cap).toProtocol S κ ∅).runFrom
        (phantomReceiptEnv κ z) s)).map Prod.fst = PMF.pure false := by
    rw [phantomReceiptEnv, ask, Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty _), hs]
    uc_norm [IdealFunctionality.toProtocol, fHCom2Word, HCom2WordState.stepInput, StateT.run,
      HComWordState.stepReceiver, HCom2WordState.init, HCom2WordState.bank, HComWordState.init]
  have hinit : (execMachine (fHCom2Word cap).toProtocol S κ ∅).init =
      (fun sA => (sA, HCom2WordState.init (cap κ))) <$> (S κ ∅).init :=
    (pure_bind _ _).trans (bind_pure_comp _ _)
  rw [exec, Machine.eval_run_eq_bind_closeEval, hinit]
  refine (congrArg (PMF.bind · _) (Cslib.ProbComp.eval_map _ _)).trans
    ((PMF.bind_map _ _ _).trans ?_)
  refine (congrArg _ (funext fun sA => ?_)).trans (PMF.bind_const _ _)
  exact hstep _ rfl

-- `phantomReceiptEnv` is admitted by `hCom2CostBoundedSource` and rules out every simulator for the
-- composition of two broken sessions, whatever the target profile.
private theorem not_witness_phantomHCom (cap : ℕ → ℕ) (t) (S) :
    ¬ Computational.Witness hcomPartyPort (hCom2RealNetPortOf hcomBackPort)
      (hCom2CostBoundedSource hcomBackPort) t
      (composeFamily hCom2Hybrid fun _ => phantomHCom) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _) S := fun w => by
  have h := w.close ∅ phantomReceiptEnv (phantomReceiptEnv_tests _ ∅) (fun _ => pure [])
    (ComputableInPolyTime.isPPTOn (.const []))
  simp only [Computational.sampled, eval_phantomHCom, eval_fHCom2Word_phantom, PMF.bind_const,
    Game.advantage_pure_true_left] at h
  exact Cslib.Crypto.not_negligible_const one_ne_zero (by simpa [Game.failProbability] using h)

end CslibFrontierTests.Crypto.HCom2WordRealizeTests

/-! ### Two-party authenticated GMW over `(fHCom2Word, fMulOTWord)` tests -/

namespace CslibFrontierTests.Crypto.UCAuthGMW2OfHCom2

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private abbrev RealQ := RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHCom2NetQ
private abbrev RealR := RoutedNetR AuthGMWOutput AuthGMW2OfHCom2NetR

private def cap (κ : ℕ) : ℕ := 2 * κ + 6

private theorem cap_computable : ComputableInPolyTime cap encUnary encNat := by
  unfold cap
  realize_ppt

private theorem cap_polynomiallyBounded : Cslib.PolynomiallyBounded cap := by
  unfold cap
  fun_prop

private abbrev dummy : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
    AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR RealQ RealR :=
  dummyAdversary 2 RealQ RealR

private def headEnv : Environment 2 (AuthGMWInput 2) AuthGMWOutput RealQ RealR :=
  fun _ z => pure (z.headD false)

private theorem headEnv_isPPT : headEnv.IsPPT (authGMWPartyPort 2) authGMW2OfHCom2RealNetPort := by
  have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by
    realize_ppt
  exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl

-- Wire-encoding pin for the four-layer routed network port, plus round-trip and distinctness across
-- session `0` (`comAndWordProtocol`) and session `1` (`fMulOTWord`).
private example :
    let qAbort : RealQ := .inr (.inl .abort)
    let qCom0 : RealQ := .inr (.inr (.inr (.sub 0 (.inr (.inl (.readProof 0 0))))))
    let rCom0 : RealR := .inr (.inr (.inr (.inr ⟨0, .inr (.inl .ack)⟩)))
    let rOT1 : RealR :=
      .inr (.inr (.inr (.inr ⟨1, .inr (.status ⟨true, false, false, false⟩)⟩)))
    authGMW2OfHCom2RealNetPort.query (.inr (.inr (.inr (.outer (.initR 0))))) =
        [true, true, true, false, false, false, false] ∧
      authGMW2OfHCom2RealNetPort.reply (.inr (.inr (.inr (.inl .ack)))) =
        [true, true, true, false, true] ∧
      (authGMW2OfHCom2RealNetPort.query qAbort).take 2 = [true, false] ∧
      (authGMW2OfHCom2RealNetPort.query qCom0).take 4 = [true, true, true, true] ∧
      authGMW2OfHCom2RealNetPort.queryDecoder.decode (authGMW2OfHCom2RealNetPort.query qCom0) =
        qCom0 ∧
      authGMW2OfHCom2RealNetPort.replyDecoder.decode (authGMW2OfHCom2RealNetPort.reply rCom0) =
        rCom0 ∧
      authGMW2OfHCom2RealNetPort.reply rCom0 ≠ authGMW2OfHCom2RealNetPort.reply rOT1 := by
  intro qAbort qCom0 rCom0 rOT1
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    authGMW2OfHCom2RealNetPort.queryDecoder.decode_enc qCom0,
    authGMW2OfHCom2RealNetPort.replyDecoder.decode_enc rCom0,
    authGMW2OfHCom2RealNetPort.reply.injective.ne fun h => ?_⟩
  cases Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))

-- Concrete positive sub-1 error bound at `κ = 20`, strict tightening when `0 ∈ C ↔ 1 ∈ C` (checked
-- at both `∅` and `{0, 1}`), and strict positivity at `cap = 0` (`authGMW2MulCap` is `6 * 0 + 1`).
private example (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput RealQ RealR) (z : List Bool) :
    let full := hComMulOfHCom2Err (authGMW2MulCap cap) 20
    let sym := (mulExtCap (authGMW2MulCap cap) 20 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 20
    full = 1007726 / 2097152 ∧
      0 < sym ∧ sym < full ∧ full < 1 ∧
      0 < hComMulOfHCom2Err (authGMW2MulCap fun _ => 0) 0 ∧
      advantage (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol
        dummy (authGMW2WordSimOfHCom2 cap) ∅ Z 20 z ≤ sym ∧
      advantage (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol
        dummy (authGMW2WordSimOfHCom2 cap) {0, 1} Z 20 z ≤ sym := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    advantage_authGMW2WordProtocolOfHCom2_dummy_le_of_iff cap (by decide) Z 20 z,
    advantage_authGMW2WordProtocolOfHCom2_dummy_le_of_iff cap (by decide) Z 20 z⟩ <;>
    norm_num [cap, hComMulOfHCom2Err, authGMW2MulCap, mulExtCap, mulSlotStride, mulCheckReps,
      mulOTLen]

-- Dummy eligibility, strict-PPT certificates, asymptotic emulation of both `fAuthGMWWord 2 cap` and
-- abstract `fAuthGMW 2 cap`, and `RuntimeBudget` concrete emulation with a growing sampler.
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let port := authGMW2OfHCom2RealNetPort
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (authGMW2OfHCom2Source port).Eligible port dummy ∧
      (authGMW2WordProtocolOfHCom2 cap).IsPPT
        (authGMWPartyPort 2) authGMW2OfHCom2CompNetPort ∧
      (authGMW2WordSimOfHCom2 cap).IsPPT (authGMWIdealNetPort 2) port ∧
      (compSim (authGMW2WordSimOfHCom2 cap) dummy).IsPPT (authGMWIdealNetPort 2) port ∧
      Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfHCom2Source control)
        (authGMW2Target Q R) (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfHCom2Source control)
        (authGMW2Target Q R) (authGMW2WordProtocolOfHCom2 cap) (fAuthGMW 2 cap).toProtocol ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled
          (exec (authGMW2WordProtocolOfHCom2 cap) dummy C headEnv) draw κ)
        (Computational.sampled
          (exec (fAuthGMWWord 2 cap).toProtocol (authGMW2WordSimOfHCom2 cap) C headEnv) draw κ)) ∧
      (∃ S, (authGMW2Target RealQ RealR).Eligible port S ∧
        Negligible (fun κ => Game.advantage
          (Computational.sampled
            (exec (authGMW2WordProtocolOfHCom2 cap) dummy C headEnv) draw κ)
          (Computational.sampled
            (exec (fAuthGMW 2 cap).toProtocol S C headEnv) draw κ))) ∧
      (∃ S, ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
          ∀ κ, (authGMW2OfHCom2RuntimeSource port).tester κ (budget κ) dummy C headEnv draw ∧
            Game.advantage
              (Computational.sampled
                (exec (authGMW2WordProtocolOfHCom2 cap) dummy C headEnv) draw κ)
              (Computational.sampled
                (exec (fAuthGMWWord 2 cap).toProtocol S C headEnv) draw κ) ≤
                hComMulOfHCom2Err (authGMW2MulCap cap) κ) := by
  intro port draw
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  have hElig := authGMW2OfHCom2Source_eligible_dummy
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule headEnv_isPPT hdraw (fun _ => 0) (.const 0)
  obtain ⟨Sabs, wAbs⟩ := authGMW2OfHCom2_emulatesOn_of_syncBarrier cap_computable
    cap_polynomiallyBounded port dummy hElig
  obtain ⟨Sconc, wConc⟩ := authGMW2OfHCom2_concreteEmulates_of_syncBarrier cap_computable
    port dummy hElig
  refine ⟨hElig,
    authGMW2WordProtocolOfHCom2_isPPT cap_computable,
    authGMW2WordSimOfHCom2_isPPT cap_computable,
    isPPT_compSim_authGMW2WordSimOfHCom2 cap_computable hElig.2,
    authGMW2OfHCom2_emulatesOn_fAuthGMWWord_of_syncBarrier cap_computable
      cap_polynomiallyBounded control,
    authGMW2OfHCom2_emulatesOn_of_syncBarrier cap_computable cap_polynomiallyBounded control,
    (authGMW2OfHCom2DummyWitness_of_syncBarrier cap_computable cap_polynomiallyBounded).close
      C headEnv ⟨headEnv_isPPT, trivial⟩ draw hdraw,
    ⟨Sabs, wAbs.eligible, wAbs.close C headEnv ⟨headEnv_isPPT, trivial⟩ draw hdraw⟩,
    ⟨Sconc, budget, hpoly, fun κ => ?_⟩⟩
  have ht : (authGMW2OfHCom2RuntimeSource port).tester κ (budget κ) dummy C headEnv draw :=
    ⟨trivial, Nat.zero_le _, hrun κ⟩
  exact ⟨ht, wConc.bound κ (budget κ) C headEnv draw ht⟩

-- Superpolynomial binary capacity `κ ↦ 2 ^ κ` retains strict-PPT certificates and concrete
-- emulation, while its error bound stays at least `1` and is therefore not negligible.
private example {Q R : Type} (control : WordPort Q R) :
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    (authGMW2WordProtocolOfHCom2 expCap).IsPPT
        (authGMWPartyPort 2) authGMW2OfHCom2CompNetPort ∧
      (authGMW2WordSimOfHCom2 expCap).IsPPT
        (authGMWIdealNetPort 2) authGMW2OfHCom2RealNetPort ∧
      Computational.ConcreteEmulates (authGMW2OfHCom2RuntimeSource control)
        (authGMW2RuntimeTarget control) (authGMW2WordProtocolOfHCom2 expCap)
        (fAuthGMWWord 2 expCap).toProtocol (fun _ b => b)
        (fun κ _ => hComMulOfHCom2Err (authGMW2MulCap expCap) κ) ∧
      ¬ Negligible (hComMulOfHCom2Err (authGMW2MulCap expCap)) := by
  intro expCap
  have hge (κ : ℕ) : (1 : ℝ≥0) ≤ hComMulOfHCom2Err (authGMW2MulCap expCap) κ := by
    have hmul : (2 : ℝ≥0) ^ κ ≤ (mulExtCap (authGMW2MulCap expCap) κ : ℝ≥0) := by
      exact_mod_cast (show 2 ^ κ ≤ mulExtCap (authGMW2MulCap expCap) κ by
        simp only [expCap, mulExtCap, authGMW2MulCap]; omega)
    calc (1 : ℝ≥0) = (2 : ℝ≥0) ^ κ * (2 : ℝ≥0)⁻¹ ^ κ := by
          rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      _ ≤ (mulExtCap (authGMW2MulCap expCap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ :=
          mul_le_mul_of_nonneg_right hmul zero_le
      _ ≤ _ := le_self_add
  exact ⟨authGMW2WordProtocolOfHCom2_isPPT .binary_two_pow,
    authGMW2WordSimOfHCom2_isPPT .binary_two_pow,
    authGMW2OfHCom2_concreteEmulates_of_syncBarrier .binary_two_pow control,
    fun h => not_negligible_const one_ne_zero (negligible_of_le h hge)⟩

-- Negative boundary: `authGMW2OfHCom2RuntimeSource` rejects zero-state environment and zero-state
-- sampler runtime budgets for every adversary, corruption set, environment, and sampler.
private example (κ : ℕ) {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R) (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R) (draw : Computational.Sampler) :
    ¬ (authGMW2OfHCom2RuntimeSource control).tester κ
        ⟨⟨1, 0, 1⟩, ⟨1, 1, 1⟩, 0, 0⟩ A C Z draw ∧
      ¬ (authGMW2OfHCom2RuntimeSource control).tester κ
        ⟨⟨1, 1, 1⟩, ⟨1, 0, 1⟩, 0, 0⟩ A C Z draw :=
  ⟨fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun,
    fun ⟨_, _, _, hdraw, _⟩ => Computational.not_withinSamplerControlTime_zero_states hdraw⟩

end CslibFrontierTests.Crypto.UCAuthGMW2OfHCom2

namespace CslibFrontierTests.Crypto.UCHComExecCutShared

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Encoding Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

private def bitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private theorem computable_hcomCommit_query {γ : Type} {encIn : γ ↪ List Bool}
    {id : γ → ℕ} {b : γ → Bool}
    (hid : ComputableInPolyTime id encIn encNat) (hb : ComputableInPolyTime b encIn encBool)
    (i : Fin 2) :
    ComputableInPolyTime (fun x => hcomPartyPort.query (i, HComInput.commit (id x) (b x)))
      encIn encBits := by
  have hi : ComputableInPolyTime (fun x => HComInput.commit (id x) (b x)) encIn encHComInput :=
    (ComputableInPolyTime.bitsCons (.const false) (hid.prod hb).encoding_comp).of_enc_eq
      fun _ => rfl
  exact ((ComputableInPolyTime.const i).prod hi).encoding_comp

private theorem computable_hcomQueryCommit_query {γ : Type} {encIn : γ ↪ List Bool}
    {id : γ → ℕ} (hid : ComputableInPolyTime id encIn encNat) (i : Fin 2) :
    ComputableInPolyTime (fun x => hcomPartyPort.query (i, HComInput.queryCommit (id x)))
      encIn encBits := by
  have hi : ComputableInPolyTime (fun x => HComInput.queryCommit (id x)) encIn encHComInput :=
    (ComputableInPolyTime.bitsAppend (.const [true, true, false]) hid.encoding_comp).of_enc_eq
      fun _ => rfl
  exact ((ComputableInPolyTime.const i).prod hi).encoding_comp

/-- Stateless adversary that issues zero network queries and answers every control word `w` by
`w ++ w`. -/
private def doublingAdv {In Out : Type} (NQ NR : Type) :
    ExecAdversary 2 In Out NQ NR (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT {In Out NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) :
    (doublingAdv NQ NR).IsPPT net bitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem doublingAdv_steady {In Out NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) :
    SteadyAdversaryAdmissible net bitsPort (doublingAdv NQ NR) where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT net
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Environment feeding each control reply back as the next control query for `κ + 1` rounds,
starting from `[true]`. -/
private def feedbackEnv {In Out : Type} :
    Environment 2 In Out (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w)) [true]
  pure true

private theorem feedbackEnv_isPPT {In Out : Type}
    {party : WordPort (Fin 2 × In) (Option Out)} : feedbackEnv.IsPPT party bitsPort := by
  let iE := WordInterface.exec party bitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits)
      (hlim.comp (.fst encEnvParam encBits))
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1)
    (by fun_prop) (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [feedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem two_pow_mul_le_of_repliesFitOn {In Out ιI : Type}
    {party : WordPort (Fin 2 × In) (Option Out)} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I (execSpec 2 In Out (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp
      (execSpec 2 In Out (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec party bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 In Out (List Bool) (List Bool)) (.inr u)) w >>=
          cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 2 In Out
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

private theorem not_adversaryCap_feedbackEnv {In Out NQ NR : Type}
    {party : WordPort (Fin 2 × In) (Option Out)} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap party net bitsPort S C feedbackEnv := by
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
  have h := two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

end CslibFrontierTests.Crypto.UCHComExecCutShared

/-!
## External Tests for `Profile.execCut` Hardening of `HCom.BitOTWordRealize` (#1212, #10521)

Exercises `HCom.BitOTExecCut` strictly through public exports:
* positive scaling witness at `cap κ = κ + 2` and `C = {0}` with an interactive environment
  querying both corrupt committer `0` (via the adversary) and honest verifier `1`, plus the growing
  sampler `1 ^ κ`, checking both witnesses, ideal/real `ExecCap` (via
  `Computational.Profile.tests_execCut_iff` and `execCap_hComBitOTWordProtocol_of_cost`),
  untruncated `isPPT_ideal_exec` / `isPPT_real_exec`, and `EmulatesOn` for arbitrary control ports;
* capacity-assumption-free checks for `adversaryRequestCostBounded_hComBitOTSimWord`, plus a
  state-level echoing witness showing `fHComWord 0 cap` is not globally `Machine.IsReplyBounded`;
* genuine separation (#10521): a steady doubling adversary `w ↦ w ++ w` and a feedback environment
  feeding replies back for `κ + 1` rounds are admitted by `hComBitOTSource` and `hComTarget`, yet
  rejected by `hComBitOTExecCutTarget` (via `2 ^ (κ + 1)` reply growth) and hence by
  `hComBitOTExecCutSource` via `carry`.
-/

namespace CslibFrontierTests.Crypto.UCHComBitOTExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Encoding Cslib.Probability
open UCHComExecCutShared
open Turing.MultiTapeTM
open scoped NNReal

private abbrev RealQ := RoutedNetQ 2 HComInput HComBitOTCompNetQ
private abbrev RealR := RoutedNetR HComOutput HComBitOTCompNetR

/-- Interactive environment submitting a commitment for corrupt committer `0` at slot `κ` via the
adversary and polling honest verifier `1` on `.queryCommit κ` and `.queryOpen [κ]`. -/
private def slotPollEnv : Environment 2 HComInput HComOutput RealQ RealR := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ RealQ RealR)
    (.inr (.inl ((0 : Fin 2), .commit κ (z.headD false))))
  let o₁ ← ProbOracleComp.query (spec := execSpec 2 _ _ RealQ RealR)
    (.inl ((1 : Fin 2), .queryCommit κ))
  let o₂ ← ProbOracleComp.query (spec := execSpec 2 _ _ RealQ RealR)
    (.inl ((1 : Fin 2), .queryOpen [κ]))
  pure (o₁.isSome || o₂.isSome || z.headD false)

private theorem computable_hcomQueryOpen_query {γ : Type} {encIn : γ ↪ List Bool}
    {id : γ → ℕ} (hid : ComputableInPolyTime id encIn encNat) :
    ComputableInPolyTime (fun x => hcomPartyPort.query ((1 : Fin 2), .queryOpen [id x]))
      encIn encBits := by
  have hl : ComputableInPolyTime (fun x => [id x]) encIn (encList encNat) := by realize_ppt
  have hi : ComputableInPolyTime (fun x => HComInput.queryOpen [id x]) encIn encHComInput :=
    (ComputableInPolyTime.bitsAppend (.const [true, true, true]) hl.encoding_comp).of_enc_eq
      fun _ => rfl
  exact ((ComputableInPolyTime.const (1 : Fin 2)).prod hi).encoding_comp

private theorem slotPollEnv_isPPT :
    slotPollEnv.IsPPT hcomPartyPort hComBitOTRoutedNetPort := by
  let iE := WordInterface.exec hcomPartyPort hComBitOTRoutedNetPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hid : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encNat := by
    realize_ppt
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (ComputableInPolyTime.bitsCons (.const false) (computable_hcomCommit_query hid hb 0)) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_hcomQueryCommit_query hid 1) hlim
  let fin (e : EnvParam) (w₁ w₂ : List Bool) : Bool :=
    (hcomPartyPort.replyDecoder.decode w₁).isSome ||
      (hcomPartyPort.replyDecoder.decode w₂).isSome || e.aux.headD false
  let qOpen (e : EnvParam) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inl (), hcomPartyPort.query ((1 : Fin 2), .queryOpen [e.secParam]))
  have hq₃ : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits qOpen :=
    IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
      (computable_hcomQueryOpen_query hid) hlim
  have _ := hcomPartyPort.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : (EnvParam × List Bool) × List Bool =>
      fin p.1.1 p.1.2 p.2) (encProd (encProd encEnvParam encBits) encBits) encBool := by
    realize_ppt [fin]
  have hq₃' : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => qOpen p.1) :=
    hq₃.preprocess (ComputableInPolyTime.fst encEnvParam encBits)
  have htail := hq₃'.bind_with (second := fun p w₂ => pure (fin p.1 p.2 w₂)) hfin.isOraclePPTOn
  exact (hq₁.seq (hq₂.bind_with
    (second := fun e w₁ => qOpen e >>= fun w₂ => pure (fin e w₁ w₂)) htail)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [slotPollEnv, qOpen, fin, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

private theorem slotPollEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort hComBitOTRoutedNetPort).requestCost
        (slotPollEnv κ z) (B (κ, z)) := by
  have hid : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits)
      encNat := by realize_ppt
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have _ := computable_hcomCommit_query hid hb 0
  have _ := computable_hcomQueryCommit_query hid 1
  have _ := computable_hcomQueryOpen_query hid
  exact ⟨fun p =>
      ((hcomPartyPort.query ((0 : Fin 2), .commit p.1 (p.2.headD false))).length + 1 + 1) +
      (((hcomPartyPort.query ((1 : Fin 2), .queryCommit p.1)).length + 1) +
      (((hcomPartyPort.query ((1 : Fin 2), .queryOpen [p.1])).length + 1) + 0)),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

-- Positive non-vacuity check at `cap κ = κ + 2`, `C = {0}`, interactive `slotPollEnv` querying
-- both corrupt committer `0` and honest verifier `1`, and growing sampler `1 ^ κ`.
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let D := dummyAdversary 2 RealQ RealR
    let C : Finset (Fin 2) := {0}
    let port := hComBitOTRoutedNetPort
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (hComBitOTExecCutSource port).Eligible port D ∧
    (hComBitOTExecCutSource port).Tests hcomPartyPort port D C slotPollEnv ∧
    (hComBitOTExecCutTarget cap port).Tests hcomPartyPort port (hComBitOTSimWord cap) C
      slotPollEnv ∧
    (hComBitOTExecCutTarget cap port).Tests hcomPartyPort port
      (compSim (hComBitOTSimWord cap) D) C slotPollEnv ∧
    Computational.ExecCap hcomPartyPort hcomBackPort port (fHComWord 0 cap).toProtocol
      (hComBitOTSimWord cap) C slotPollEnv ∧
    Computational.ExecCap hcomPartyPort hcomBackPort port (fHComWord 0 cap).toProtocol
      (compSim (hComBitOTSimWord cap) D) C slotPollEnv ∧
    Computational.ExecCap hcomPartyPort hComBitOTRealNetPort port
      (hComBitOTWordProtocol cap) D C slotPollEnv ∧
    IsPPT encBool (fun κ z => exec (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) C
      slotPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fHComWord 0 cap).toProtocol
      (compSim (hComBitOTSimWord cap) D) C slotPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (hComBitOTWordProtocol cap) D C slotPollEnv κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (hComBitOTWordProtocol cap) D C slotPollEnv) draw κ)
      (Computational.sampled (exec (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) C
        slotPollEnv) draw κ)) ∧
    ∀ κ, advantage (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol D
      (compSim (hComBitOTSimWord cap) D) C slotPollEnv κ (encUnary κ) ≤
        ((max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  intro cap D C port draw
  have hcap : ComputableInPolyTime cap encUnary encUnary := by realize_ppt
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  have hD : (hComBitOTExecCutSource port).Eligible port D := hComBitOTSource_eligible_dummy
  have hZ : (hComBitOTExecCutSource port).Tests hcomPartyPort port D C slotPollEnv :=
    ⟨slotPollEnv_isPPT, slotPollEnv_cost⟩
  have hdummy := hComBitOTWord_execCut_dummy_witness hcap
  have hadm := hComBitOTWord_execCut_admissible_witness hcap port hD
  exact ⟨hD, hZ, hdummy.carry C slotPollEnv hZ,
    hadm.carry C slotPollEnv hZ,
    ((Computational.Profile.tests_execCut_iff hcomPartyPort hcomBackPort port
      (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) C slotPollEnv).mp
      (hdummy.carry C slotPollEnv hZ)).2,
    ((Computational.Profile.tests_execCut_iff hcomPartyPort hcomBackPort port
      (fHComWord 0 cap).toProtocol (compSim (hComBitOTSimWord cap) D) C slotPollEnv).mp
      (hadm.carry C slotPollEnv hZ)).2,
    execCap_hComBitOTWordProtocol_of_cost hcap hD.1 hD.2.requestCostBounded C slotPollEnv
      slotPollEnv_cost,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex hcomIn)
      (fHComWord_isPPT 0 (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol hZ,
    isPPT_ideal_exec_hComBitOTWord_execCut hcap port hD C hZ,
    isPPT_real_exec_hComBitOTWord_execCut hcap port hD C hZ,
    hdummy.close C slotPollEnv hZ draw hdraw,
    fun κ => advantage_hComBitOTWord_compSim_le cap D C slotPollEnv κ (encUnary κ)⟩

-- Emulation into `hComBitOTExecCutTarget` over an arbitrary control port, plus
-- `Computational.Profile.tests_execCut_iff`.
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ + 2
    Computational.EmulatesOn hcomPartyPort control (hComBitOTExecCutSource control)
      (hComBitOTExecCutTarget cap control)
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol ∧
    AdversaryRequestCostBounded hComIdealNetPort hComBitOTRoutedNetPort
      (hComBitOTSimWord fun κ => 2 ^ κ) ∧
    (∀ S Z, (hComBitOTExecCutTarget cap control).Tests hcomPartyPort control S C Z ↔
      Z.IsPPT hcomPartyPort control ∧
        Computational.AdversaryCap hcomPartyPort hComIdealNetPort control S C Z ∧
        Computational.ProtocolCap hcomPartyPort hcomBackPort (fHComWord 0 cap).toProtocol S C Z) :=
  ⟨hComBitOTWord_emulatesOn_execCut_admissible (by realize_ppt) control,
    adversaryRequestCostBounded_hComBitOTSimWord _,
    fun S Z => Computational.Profile.tests_execCut_iff _ _ _ _ S C Z⟩

/-! ### Separation from the uncapped target (#10521) -/

-- Separation (#10521): `doublingAdv` is eligible in both profiles and `feedbackEnv` is admitted by
-- both uncapped profiles (`hComBitOTSource`, `hComTarget`), yet `hComBitOTExecCutTarget` rejects
-- the uncapped witness's simulator `compSim (hComBitOTSimWord cap) doublingAdv` with `feedbackEnv`,
-- and hence `hComBitOTExecCutSource` rejects `feedbackEnv` via `carry`. Also confirms `fHComWord`
-- itself is not globally `Machine.IsReplyBounded` because `.queryOpen ids` echoes `ids`.
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let C : Finset (Fin 2) := {0}
    let A := doublingAdv HComBitOTCompNetQ HComBitOTCompNetR
    let S := compSim (hComBitOTSimWord cap) A
    (hComBitOTExecCutSource bitsPort).Eligible bitsPort A ∧
    (hComBitOTSource bitsPort).Tests hcomPartyPort bitsPort A C feedbackEnv ∧
    Computational.Witness hcomPartyPort bitsPort (hComBitOTSource bitsPort)
      (hComTarget (List Bool) (List Bool))
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol A S ∧
    (hComTarget (List Bool) (List Bool)).Tests hcomPartyPort bitsPort S C feedbackEnv ∧
    ¬ (hComBitOTExecCutTarget cap bitsPort).Tests hcomPartyPort bitsPort S C feedbackEnv ∧
    ¬ (hComBitOTExecCutSource bitsPort).Tests hcomPartyPort bitsPort A C feedbackEnv ∧
    ¬ Machine.IsReplyBounded (fHComWord 0 cap).toProtocol WordInterface.empty
      (WordInterface.protocol hcomPartyPort hcomBackPort) := by
  intro cap C A S
  have hcap : ComputableInPolyTime cap encUnary encUnary := by realize_ppt
  have hA : (hComBitOTExecCutSource bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv_isPPT hComBitOTRoutedNetPort, doublingAdv_steady hComBitOTRoutedNetPort⟩
  have hrej : ¬ (hComBitOTExecCutTarget cap bitsPort).Tests hcomPartyPort bitsPort S C
      feedbackEnv := fun h =>
    not_adversaryCap_feedbackEnv C (fun κ w s => ⟨s, by
      simp only [S, A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩)
      ((Computational.Profile.tests_execCut_iff hcomPartyPort hcomBackPort bitsPort
        (fHComWord 0 cap).toProtocol S C feedbackEnv).mp h).2.1
  have hnoRB : ¬ Machine.IsReplyBounded (fHComWord 0 cap).toProtocol WordInterface.empty
      (WordInterface.protocol hcomPartyPort hcomBackPort) := by
    rintro ⟨bound, _, hbound⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let ids : List ℕ := List.replicate (bound p + 1) 0
    let st : HComWordState := { cap := cap 0, opened := [(ids, false)], openDelivered := [ids] }
    have hmem : (some (.openedLin ids false), st) ∈ OracleComp.support (ProbOracleComp.lowerWith
        WordInterface.empty 0
        ((((fHComWord 0 cap).toProtocol 0 ∅).handle (.inl (1, .queryOpen ids))).run st)) := by
      have hrun : (((fHComWord 0 cap).toProtocol 0 ∅).handle (.inl (1, .queryOpen ids))).run st =
          pure (some (.openedLin ids false), st) := by
        simp [fHComWord, IdealFunctionality.toProtocol, StateT.run, HComWordState.stepInput,
          HComWordState.stepReceiver, st]
      let res : protocolSpec 2 HComInput HComOutput HComBackdoor (Option HComOutput)
          (.inl (1, .queryOpen ids)) × ((fHComWord 0 cap).toProtocol 0 ∅).State :=
        (some (HComOutput.openedLin ids false), st)
      have hpure : res ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
          (pure res)) := by
        simp [OracleComp.support]
      exact (congrArg (fun m => res ∈ OracleComp.support
        (ProbOracleComp.lowerWith WordInterface.empty 0 m)) hrun).mpr hpure
    have hle := hbound p (.inl (1, .queryOpen ids)) st _ hmem
    have hlen : bound p + 1 ≤ (encList encNat ids).length := by
      exact (show bound p + 1 = ids.length by simp [ids]) ▸ length_le_length_encList encNat ids
    have hout : (encList encNat ids).length ≤
        (hcomPartyPort.reply (some (.openedLin ids false))).length := by
      change _ ≤ (encSilentOption encHComOutput (some (.openedLin ids false))).length
      enc_len [encHComOutput_apply, encHComOutput_toSum]
    change (hcomPartyPort.reply (some (.openedLin ids false))).length ≤ bound p at hle
    omega
  exact ⟨hA, ⟨feedbackEnv_isPPT, trivial⟩, hComBitOTWordWitness hcap bitsPort hA,
    ⟨feedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej ((hComBitOTWord_execCut_admissible_witness hcap bitsPort hA).carry C
      feedbackEnv h),
    hnoRB⟩

end CslibFrontierTests.Crypto.UCHComBitOTExecCut

/-! ### `HCom2/BitOTExecCut` Target Hardening & Separation Checks (`#1212` / `#10521`) -/

namespace CslibFrontierTests.Crypto.UCHCom2BitOTExecCut

open Cslib
open Cslib.OracleComp
open Cslib.Crypto.Protocols.UC
open Cslib.Probability
open UCHComExecCutShared
open Turing.MultiTapeTM
open scoped NNReal

private lemma hcap_add_two :
    ComputableInPolyTime (fun κ : ℕ => κ + 2) encUnary encUnary :=
  ComputableInPolyTime.unary_add' .id' (.const 2)

private def posAdv :
    ExecAdversary 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR
      (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := do
      let _ ← ProbOracleComp.query (spec := netSpec _ _) (.inl ((0 : Fin 2), .queryCommit 0))
      pure (w, PUnit.unit) }

private theorem posAdv_isPPT : posAdv.IsPPT hCom2BitOTRoutedNetPort bitsPort := by
  let iN := WordInterface.net hCom2BitOTRoutedNetPort
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hlim : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      x.1.replyBound) EArg encUnary := by
    unfold EArg encHandlerCall
    fun_prop
  have hreq : ComputableInPolyTime (fun _ : PPTParam 2 × (Unit × List Bool) × List Bool =>
      hCom2BitOTRoutedNetPort.query (.inl ((0 : Fin 2), .queryCommit 0))) EArg encBits :=
    .const _
  have hres : ComputableInPolyTime
      (fun p : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool =>
        (p.1.2.1.2, punitWordCodec.enc PUnit.unit)) (encProd EArg encBits)
      (encProd encBits encBits) := by
    unfold EArg encHandlerCall
    have h0 : ComputableInPolyTime (fun _ : (PPTParam 2 × (Unit × List Bool) × List Bool) ×
        List Bool => punitWordCodec.enc PUnit.unit) (encProd EArg encBits) encBits := .const _
    have hw : ComputableInPolyTime (fun p : (PPTParam 2 × (Unit × List Bool) × List Bool) ×
        List Bool => p.1.2.1.2) (encProd EArg encBits) encBits := by
      realize_ppt
    exact hw.prod h0
  have hq := (IsOraclePPTOn.query_take (Operation := iN.Channel) () hreq hlim).bind_with
    (second := fun (x : PPTParam 2 × (Unit × List Bool) × List Bool) (_ : List Bool) =>
      pure (x.2.1.2, punitWordCodec.enc PUnit.unit))
    (hres.isOraclePPTOn (Operation := iN.Channel))
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hq.congr fun x _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      simp only [wordHandle, posAdv, ProbOracleComp.lowerWith, iN, WordInterface.net]
      rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem posAdv_steady :
    SteadyAdversaryAdmissible hCom2BitOTRoutedNetPort bitsPort posAdv where
  steady := by
    obtain ⟨a⟩ := posAdv_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ =>
    (hCom2BitOTRoutedNetPort.query (.inl ((0 : Fin 2), .queryCommit 0))).length + 1,
    .const _, fun _ _ _ =>
      ((ProbOracleComp.isCostBounded_query
          (fun q => (hCom2BitOTRoutedNetPort.query q).length + 1)
          (.inl ((0 : Fin 2), .queryCommit 0))).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by dsimp; omega)⟩

/-- Interactive randomized environment over `bitsPort` that samples a random bit, exchanges a
control word with the adversary, commits and queries across both parties `0` and `1`, and reads a
zero-wire linear opening. -/
private noncomputable def posEnv :
    Environment 2 HComInput HComOutput (List Bool) (List Bool) := fun κ z => do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let c ← ProbOracleComp.query (spec := execSpec 2 HComInput HComOutput (List Bool) (List Bool))
    (.inr [b, z.headD false])
  let _ ← ProbOracleComp.query (spec := execSpec 2 HComInput HComOutput (List Bool) (List Bool))
    (.inl ((0 : Fin 2), .commit κ (c.headD b)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 HComInput HComOutput (List Bool) (List Bool))
    (.inl ((1 : Fin 2), .queryCommit κ))
  let _ ← ProbOracleComp.query (spec := execSpec 2 HComInput HComOutput (List Bool) (List Bool))
    (.inl ((1 : Fin 2), .commit (κ + 1) (!b)))
  let r ← ProbOracleComp.query (spec := execSpec 2 HComInput HComOutput (List Bool) (List Bool))
    (.inl ((0 : Fin 2), .openLin [0]))
  pure (z.headD false != r.isSome)

private lemma posEnv_step_isPPT :
    IsOraclePPTOn (Operation := (WordInterface.exec hcomPartyPort bitsPort).Channel)
      (encProd encEnvParam encBool) encBool fun p =>
      ProbOracleComp.lowerWith (WordInterface.exec hcomPartyPort bitsPort) p.1.replyBound (do
        let c ← ProbOracleComp.query
          (spec := execSpec 2 HComInput HComOutput (List Bool) (List Bool))
          (.inr [p.2, p.1.aux.headD false])
        let _ ← ProbOracleComp.query
          (spec := execSpec 2 HComInput HComOutput (List Bool) (List Bool))
          (.inl ((0 : Fin 2), .commit p.1.secParam (c.headD p.2)))
        let _ ← ProbOracleComp.query
          (spec := execSpec 2 HComInput HComOutput (List Bool) (List Bool))
          (.inl ((1 : Fin 2), .queryCommit p.1.secParam))
        let _ ← ProbOracleComp.query
          (spec := execSpec 2 HComInput HComOutput (List Bool) (List Bool))
          (.inl ((1 : Fin 2), .commit (p.1.secParam + 1) (!p.2)))
        let r ← ProbOracleComp.query
          (spec := execSpec 2 HComInput HComOutput (List Bool) (List Bool))
          (.inl ((0 : Fin 2), .openLin [0]))
        pure (p.1.aux.headD false != r.isSome)) := by
  let iE := WordInterface.exec hcomPartyPort bitsPort
  let P₁ := encProd encEnvParam encBool
  let P₂ := encProd P₁ encBits
  have hlim₁ : ComputableInPolyTime (fun p : EnvParam × Bool => p.1.replyBound) P₁ encUnary := by
    unfold P₁; fun_prop
  have hlim₂ : ComputableInPolyTime (fun q : (EnvParam × Bool) × List Bool => q.1.1.replyBound)
      P₂ encUnary := by
    unfold P₂ P₁; fun_prop
  have hctrl : ComputableInPolyTime (fun p : EnvParam × Bool => [p.2, p.1.aux.headD false])
      P₁ encBits := by
    unfold P₁; realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) hctrl hlim₁
  have hk₂ : ComputableInPolyTime (fun q : (EnvParam × Bool) × List Bool => q.1.1.secParam)
      P₂ encNat := by
    unfold P₂ P₁; realize_ppt
  have hc₂ : ComputableInPolyTime (fun q : (EnvParam × Bool) × List Bool =>
      q.2.headD q.1.2) P₂ encBool := by
    unfold P₂ P₁; realize_ppt
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_hcomCommit_query hk₂ hc₂ 0) hlim₂
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_hcomQueryCommit_query hk₂ 1) hlim₂
  have hk₄ : ComputableInPolyTime (fun q : (EnvParam × Bool) × List Bool => q.1.1.secParam + 1)
      P₂ encNat := by
    unfold P₂ P₁; realize_ppt
  have hb₄ : ComputableInPolyTime (fun q : (EnvParam × Bool) × List Bool => !q.1.2)
      P₂ encBool := by
    unfold P₂ P₁; realize_ppt
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_hcomCommit_query hk₄ hb₄ 1) hlim₂
  have hq₅ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (ComputableInPolyTime.const (hcomPartyPort.query ((0 : Fin 2), .openLin [0]))) hlim₂
  have _ := hcomPartyPort.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun q : ((EnvParam × Bool) × List Bool) × List Bool =>
      q.1.1.1.aux.headD false != (hcomPartyPort.replyDecoder.decode q.2).isSome)
      (encProd P₂ encBits) encBool := by
    unfold P₂ P₁; realize_ppt
  have htail := hq₂.seq (hq₃.seq (hq₄.seq
    (hq₅.bind_with
      (second := fun x (u : List Bool) =>
        pure (x.1.1.aux.headD false != (hcomPartyPort.replyDecoder.decode u).isSome))
      (hfin.isOraclePPTOn (Operation := iE.Channel)))))
  exact (hq₁.bind_with
    (second := fun (p : EnvParam × Bool) (c : List Bool) => do
      let _ ← List.take p.1.replyBound <$> ProbOracleComp.query
        (Sum.inl (), hcomPartyPort.query (0, HComInput.commit p.1.secParam (c.headD p.2)))
      let _ ← List.take p.1.replyBound <$> ProbOracleComp.query
        (Sum.inl (), hcomPartyPort.query (1, HComInput.queryCommit p.1.secParam))
      let _ ← List.take p.1.replyBound <$> ProbOracleComp.query
        (Sum.inl (), hcomPartyPort.query (1, HComInput.commit (p.1.secParam + 1) !p.2))
      let b ← List.take p.1.replyBound <$> ProbOracleComp.query
        (Sum.inl (), hcomPartyPort.query (0, HComInput.openLin [0]))
      pure (p.1.aux.headD false != (hcomPartyPort.replyDecoder.decode b).isSome))
    htail).congr fun p _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem posEnv_isPPT : posEnv.IsPPT hcomPartyPort bitsPort := by
  let iE := WordInterface.exec hcomPartyPort bitsPort
  have hs := ((isPPTOn_uniform_bool encEnvParam).isOraclePPTOn (Operation := iE.Channel)).bind_with
    (second := fun (e : EnvParam) (b : Bool) =>
      ProbOracleComp.lowerWith iE e.replyBound do
        let c ← ProbOracleComp.query (Sum.inr [b, e.aux.headD false])
        let _ ← ProbOracleComp.query
          (Sum.inl ((0 : Fin 2), HComInput.commit e.secParam (c.headD b)))
        let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), HComInput.queryCommit e.secParam))
        let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), HComInput.commit (e.secParam + 1) (!b)))
        let r ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), HComInput.openLin [0]))
        pure (e.aux.headD false != r.isSome))
    posEnv_step_isPPT
  refine hs.congr fun e _ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  simp only [posEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample]
  rfl

private theorem posEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort bitsPort).requestCost (posEnv κ z) (B (κ, z)) := by
  let B0 : ℕ :=
    (encBits [false, false]).length + (encBits [false, true]).length +
    (encBits [true, false]).length + (encBits [true, true]).length + 1
  let B : ℕ × List Bool → ℕ := fun p =>
    B0 +
    ((hcomPartyPort.query ((0 : Fin 2), .commit p.1 false)).length +
      (hcomPartyPort.query ((0 : Fin 2), .commit p.1 true)).length + 1) +
    ((hcomPartyPort.query ((1 : Fin 2), .queryCommit p.1)).length + 1) +
    ((hcomPartyPort.query ((1 : Fin 2), .commit (p.1 + 1) false)).length +
      (hcomPartyPort.query ((1 : Fin 2), .commit (p.1 + 1) true)).length + 1) +
    ((hcomPartyPort.query ((0 : Fin 2), .openLin [0])).length + 1) + 4
  have h1 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encNat := by
    realize_ppt
  have h2 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 1)
      (encProd encUnary encBits) encNat := by
    realize_ppt
  have _ := computable_hcomCommit_query h1 (.const false) 0
  have _ := computable_hcomCommit_query h1 (.const true) 0
  have _ := computable_hcomQueryCommit_query h1 1
  have _ := computable_hcomCommit_query h2 (.const false) 1
  have _ := computable_hcomCommit_query h2 (.const true) 1
  refine ⟨B, by unfold B B0; realize_ppt, fun κ z => ?_⟩
  rw [← Nat.zero_add (B (κ, z))]
  refine (ProbOracleComp.isCostBounded_sample _ (ProbComp.uniform Bool)).bind fun b => ?_
  let cfun := fun q : Fin 2 × HComInput ⊕ List Bool =>
    ((WordInterface.exec hcomPartyPort bitsPort).request q).length + 1
  let B1 := (hcomPartyPort.query ((0 : Fin 2), .commit κ false)).length +
    (hcomPartyPort.query ((0 : Fin 2), .commit κ true)).length + 1
  let B2 := (hcomPartyPort.query ((1 : Fin 2), .queryCommit κ)).length + 1
  let B3 := (hcomPartyPort.query ((1 : Fin 2), .commit (κ + 1) false)).length +
    (hcomPartyPort.query ((1 : Fin 2), .commit (κ + 1) true)).length + 1
  let B4 := (hcomPartyPort.query ((0 : Fin 2), .openLin [0])).length + 1
  have htail (c : List Bool) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cfun)
        (do
          let _ ← ProbOracleComp.query (spec := execSpec 2 HComInput HComOutput (List Bool)
            (List Bool)) (.inl ((0 : Fin 2), .commit κ (c.headD b)))
          let _ ← ProbOracleComp.query (spec := execSpec 2 HComInput HComOutput (List Bool)
            (List Bool)) (.inl ((1 : Fin 2), .queryCommit κ))
          let _ ← ProbOracleComp.query (spec := execSpec 2 HComInput HComOutput (List Bool)
            (List Bool)) (.inl ((1 : Fin 2), .commit (κ + 1) (!b)))
          let r ← ProbOracleComp.query (spec := execSpec 2 HComInput HComOutput (List Bool)
            (List Bool)) (.inl ((0 : Fin 2), .openLin [0]))
          pure (z.headD false != r.isSome))
        (B1 + (B2 + (B3 + (B4 + 0)))) := by
    refine ((ProbOracleComp.isCostBounded_query cfun _).bind fun _ =>
      (ProbOracleComp.isCostBounded_query cfun _).bind fun _ =>
      (ProbOracleComp.isCostBounded_query cfun _).bind fun _ =>
      (ProbOracleComp.isCostBounded_query cfun _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono ?_
    simp only [cfun, WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.elim_inl]
    cases c.headD b <;> cases !b <;> dsimp only [B1, B2, B3, B4] <;> omega
  refine ((ProbOracleComp.isCostBounded_query cfun _).bind htail).mono ?_
  simp only [cfun, WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.elim_inr,
    bitsPort]
  cases b <;> cases z.headD false <;> dsimp only [B, B0, B1, B2, B3, B4] <;> omega

private theorem hCom2BitOT_execCut_positive_of_corrupt (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let dummyAdv := dummyAdversary 2 (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ)
      (RoutedNetR HComOutput HCom2BitOTCompNetR)
    (hCom2BitOTExecCutSource hCom2BitOTRoutedNetPort).Eligible hCom2BitOTRoutedNetPort dummyAdv ∧
    Computational.Witness hcomPartyPort hCom2BitOTRoutedNetPort
      (hCom2BitOTExecCutSource hCom2BitOTRoutedNetPort)
      (hCom2BitOTExecCutTarget cap hCom2BitOTRoutedNetPort)
      (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol
      dummyAdv (hCom2BitOTSimWord cap) ∧
    (hCom2BitOTExecCutSource bitsPort).Eligible bitsPort posAdv ∧
    (hCom2BitOTExecCutSource bitsPort).Tests hcomPartyPort bitsPort posAdv C posEnv ∧
    (hCom2BitOTExecCutTarget cap bitsPort).Tests hcomPartyPort bitsPort
      (compSim (hCom2BitOTSimWord cap) posAdv) C posEnv ∧
    Computational.ExecCap hcomPartyPort (hCom2CompNetPortOf hComBitOTRealNetPort) bitsPort
      (hCom2BitOTWordProtocol cap) posAdv C posEnv ∧
    (∀ draw : Computational.Sampler, IsPPTOn encUnary encBits draw →
      Cslib.Crypto.Negligible (fun κ => Cslib.Crypto.Game.advantage
        (Computational.sampled (exec (hCom2BitOTWordProtocol cap) posAdv C posEnv) draw κ)
        (Computational.sampled
          (exec (fHCom2Word cap).toProtocol (compSim (hCom2BitOTSimWord cap) posAdv) C posEnv)
          draw κ))) ∧
    (∀ κ z, advantage (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol posAdv
      (compSim (hCom2BitOTSimWord cap) posAdv) C posEnv κ z ≤
      (2 * max (κ + 1) (2 * κ) : ℕ) * (2⁻¹ : ℝ≥0) ^ κ) ∧
    Probability.IsPPT encBool (fun κ z =>
      exec (fHCom2Word cap).toProtocol (compSim (hCom2BitOTSimWord cap) posAdv) C posEnv κ z) ∧
    Probability.IsPPT encBool (fun κ z =>
      exec (hCom2BitOTWordProtocol cap) posAdv C posEnv κ z) := by
  intro cap dummyAdv
  have hD : (hCom2BitOTExecCutSource hCom2BitOTRoutedNetPort).Eligible
      hCom2BitOTRoutedNetPort dummyAdv :=
    hCom2BitOTSource_eligible_dummy
  have hA : (hCom2BitOTExecCutSource bitsPort).Eligible bitsPort posAdv :=
    ⟨posAdv_isPPT, posAdv_steady⟩
  have hZ : (hCom2BitOTExecCutSource bitsPort).Tests hcomPartyPort bitsPort posAdv C posEnv :=
    ⟨posEnv_isPPT, posEnv_cost⟩
  have hDummy := hCom2BitOTWord_execCut_dummy_witness hcap_add_two
  have hW := hCom2BitOTWord_execCut_admissible_witness hcap_add_two bitsPort hA
  exact ⟨hD, hDummy, hA, hZ, hW.carry C posEnv hZ,
    execCap_hCom2BitOTWordProtocol_of_cost hcap_add_two hA.left hA.right.requestCostBounded
      C posEnv hZ.right,
    fun draw hdraw => hW.close C posEnv hZ draw hdraw,
    fun κ z => advantage_hCom2BitOTWord_compSim_le cap posAdv C posEnv κ z,
    isPPT_ideal_exec_hCom2BitOTWord_execCut hcap_add_two bitsPort hA C hZ,
    isPPT_real_exec_hCom2BitOTWord_execCut hcap_add_two bitsPort hA C hZ⟩

/-- Positive scaling checks (`cap κ = κ + 2`) across all corruption sets `∅`, `{0}`, `{1}`,
`{0, 1}`, dummy-adversary witness assertion, arbitrary `control` port emulation, and direct
capacity-assumption-free `AdversaryRequestCostBounded` checks on `hCom2BitOTSimWord`. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let dummyAdv := dummyAdversary 2 (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ)
      (RoutedNetR HComOutput HCom2BitOTCompNetR)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (∀ C ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))),
      Computational.Witness hcomPartyPort hCom2BitOTRoutedNetPort
        (hCom2BitOTExecCutSource hCom2BitOTRoutedNetPort)
        (hCom2BitOTExecCutTarget cap hCom2BitOTRoutedNetPort)
        (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol
        dummyAdv (hCom2BitOTSimWord cap) ∧
      (hCom2BitOTExecCutTarget cap bitsPort).Tests hcomPartyPort bitsPort
        (compSim (hCom2BitOTSimWord cap) posAdv) C posEnv ∧
      Cslib.Crypto.Negligible (fun κ => Cslib.Crypto.Game.advantage
        (Computational.sampled (exec (hCom2BitOTWordProtocol cap) posAdv C posEnv) draw κ)
        (Computational.sampled
          (exec (fHCom2Word cap).toProtocol (compSim (hCom2BitOTSimWord cap) posAdv) C posEnv)
          draw κ)) ∧
      Probability.IsPPT encBool (fun κ z =>
        exec (fHCom2Word cap).toProtocol (compSim (hCom2BitOTSimWord cap) posAdv) C posEnv κ z) ∧
      Probability.IsPPT encBool (fun κ z =>
        exec (hCom2BitOTWordProtocol cap) posAdv C posEnv κ z)) ∧
    AdversaryRequestCostBounded hCom2IdealNetPort hCom2BitOTRoutedNetPort
      (hCom2BitOTSimWord fun κ => 2 ^ κ) ∧
    (∀ cap' : ℕ → ℕ, AdversaryRequestCostBounded hCom2IdealNetPort hCom2BitOTRoutedNetPort
      (hCom2BitOTSimWord cap')) ∧
    (∀ {Q R : Type} (control : WordPort Q R),
      Computational.EmulatesOn hcomPartyPort control (hCom2BitOTExecCutSource control)
        (hCom2BitOTExecCutTarget cap control) (hCom2BitOTWordProtocol cap)
        (fHCom2Word cap).toProtocol) := by
  intro cap dummyAdv draw
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  refine ⟨fun C _ => ?_,
    adversaryRequestCostBounded_hCom2BitOTSimWord _,
    adversaryRequestCostBounded_hCom2BitOTSimWord,
    fun control => hCom2BitOTWord_emulatesOn_execCut_admissible hcap_add_two control⟩
  rcases hCom2BitOT_execCut_positive_of_corrupt C with
    ⟨_, hDum, _, _, hT, _, hClose, _, hI, hR⟩
  exact ⟨hDum, hT, hClose draw hdraw, hI, hR⟩

private theorem not_isReplyBounded_fHCom2Word (cap : ℕ → ℕ) :
    ¬ Machine.IsReplyBounded
      (fun κ set => routeCorrupt set ((fHCom2Word cap).toProtocol κ set))
      WordInterface.empty (WordInterface.protocol hcomPartyPort hCom2IdealNetPort) := by
  rintro ⟨bound, _, hbound⟩
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let ids : List ℕ := List.replicate (bound p + 1) 0
  let b0 : HComWordState :=
    { cap := 1, bits := [(0, false)], comDelivered := [0],
      opened := [(ids, false)], openDelivered := [ids], aborted := false }
  let st : HCom2WordState := { bank0 := b0, bank1 := HComWordState.init 0 }
  have hrun :
      (((routeCorrupt p.corrupted ((fHCom2Word cap).toProtocol p.secParam p.corrupted)).handle
        (.inl ((1 : Fin 2), .queryOpen ids))).run st) =
      pure ((some (.openedLin ids false), st) :
        protocolSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput HCom2Backdoor)
          (RoutedNetR HComOutput (Option HComOutput)) (.inl ((1 : Fin 2), .queryOpen ids)) ×
          (routeCorrupt p.corrupted
            ((fHCom2Word cap).toProtocol p.secParam p.corrupted)).State) := by
    simp [p, routeCorrupt, IdealFunctionality.toProtocol, fHCom2Word,
      HCom2WordState.stepInput, HCom2WordState.bank, HComWordState.stepReceiver,
      StateT.run, b0, st, ProbOracleComp.sample_pure]
  have hmem : (some (.openedLin ids false), st) ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (((routeCorrupt p.corrupted ((fHCom2Word cap).toProtocol p.secParam p.corrupted)).handle
          (.inl ((1 : Fin 2), .queryOpen ids))).run st)) := by
    rw [hrun]
    simp [ProbOracleComp.lowerWith_pure]
    rfl
  have hle := hbound p (.inl ((1 : Fin 2), .queryOpen ids)) st _ hmem
  have hlen : bound p + 1 ≤ (encList encNat ids).length := by
    exact (show bound p + 1 = ids.length by simp [ids]) ▸ length_le_length_encList encNat ids
  have hout : (encList encNat ids).length ≤
      (hcomPartyPort.reply (some (.openedLin ids false))).length := by
    change _ ≤ (encSilentOption encHComOutput (some (.openedLin ids false))).length
    enc_len [encHComOutput_apply, encHComOutput_toSum]
  change (hcomPartyPort.reply (some (.openedLin ids false))).length ≤ bound p at hle
  omega

/-- Separation (`#10521` / `#1212`) for `fHCom2Word`: `doublingAdv` + `feedbackEnv` are admitted
by `hCom2BitOTSource` and `hCom2Target`, rejected by `hCom2BitOTExecCutTarget`, and hence
rejected by `hCom2BitOTExecCutSource`; furthermore `(fHCom2Word cap).toProtocol` is not uniformly
reply-bounded without a `ProtocolCap`. -/
example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let C : Finset (Fin 2) := {0}
    let A := doublingAdv HCom2BitOTCompNetQ HCom2BitOTCompNetR
    let S := compSim (hCom2BitOTSimWord cap) A
    (hCom2BitOTExecCutSource bitsPort).Eligible bitsPort A ∧
    (hCom2BitOTSource bitsPort).Tests hcomPartyPort bitsPort A C feedbackEnv ∧
    Computational.Witness hcomPartyPort bitsPort (hCom2BitOTSource bitsPort)
      (hCom2Target (List Bool) (List Bool))
      (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol A S ∧
    (hCom2Target (List Bool) (List Bool)).Tests hcomPartyPort bitsPort S C feedbackEnv ∧
    ¬ (hCom2BitOTExecCutTarget cap bitsPort).Tests hcomPartyPort bitsPort S C feedbackEnv ∧
    ¬ (hCom2BitOTExecCutSource bitsPort).Tests hcomPartyPort bitsPort A C feedbackEnv ∧
    ¬ Machine.IsReplyBounded
      (fun κ set => routeCorrupt set ((fHCom2Word cap).toProtocol κ set))
      WordInterface.empty (WordInterface.protocol hcomPartyPort hCom2IdealNetPort) := by
  intro cap C A S
  have hA : (hCom2BitOTExecCutSource bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv_isPPT hCom2BitOTRoutedNetPort, doublingAdv_steady hCom2BitOTRoutedNetPort⟩
  have hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s') := by
    intro κ w s
    rcases s with ⟨s₁, s₂⟩
    exact ⟨(PUnit.unit, s₂), by
      simp only [S, A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom]
      rfl⟩
  have hrej : ¬ (hCom2BitOTExecCutTarget cap bitsPort).Tests hcomPartyPort bitsPort S C
      feedbackEnv :=
    fun h => not_adversaryCap_feedbackEnv C hS h.right.left
  exact ⟨hA, ⟨feedbackEnv_isPPT, trivial⟩,
    hCom2BitOTWord_admissibleWitness hcap_add_two bitsPort hA,
    ⟨feedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej
      ((hCom2BitOTWord_execCut_admissible_witness hcap_add_two bitsPort hA).carry C
        feedbackEnv h),
    not_isReplyBounded_fHCom2Word cap⟩

end CslibFrontierTests.Crypto.UCHCom2BitOTExecCut

/-!
## Uniform circuit-family two-party malicious GMW over bit OT alone (`#1212`, `#5285`, `#10521`)

External checks for `maliciousGMW2CircuitFamilyProtocolOfBitOT` on the growing circuit family
`andOrFamily`, whose `κ`-th member takes `κ + 1` bits from each party, returns their bitwise AND to
party `0` and their bitwise OR to party `1`, and has `2 * (κ + 1)` gates:

* strict-PPT certificates and both baseline emulation forms, with a five-call environment sending
  `κ`-dependent inputs to both parties and commands into the authenticated-GMW layer, and the
  growing sampler `1 ^ κ`, admitted for all four static corruption sets;
* a numeric `0 < err < 1` check at `Cset = {1}` and `κ = 80`, rejection of an insufficient call
  budget there, and a polynomial `RuntimeBudget` schedule for the same test;
* the execution-capped target: both `ExecCap` theorems, concrete and asymptotic emulation, and both
  closed-execution strict-PPT laws;
* separations: two `¬ EmulatesOn` statements for endpoints that release an output before both inputs
  have arrived, and an eligible doubling adversary that is not `Machine.IsReplyBounded` and whose
  feedback environment is admitted by the uncapped target but rejected by the execution-capped one.
-/

namespace CslibFrontierTests.Crypto.UCMaliciousGMW2CircuitFamilyOfBitOT

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Probability UCHComExecCutShared
open Turing.MultiTapeTM
open scoped NNReal

/-! ### A growing uniform circuit family -/

private abbrev width (κ : ℕ) : ℕ := κ + 1

private def andGates (w : ℕ) : (m : ℕ) → m ≤ w → Program Boolean.signature (2 * w) m
  | 0, _ => .empty
  | k + 1, hk => (andGates w k (Nat.le_of_succ_le hk)).gate
      ⟨.and, fun s => if s = 0 then .input ⟨k, by omega⟩ else .input ⟨w + k, by omega⟩⟩

private def andOrGates (w : ℕ) : (m : ℕ) → m ≤ w → Program Boolean.signature (2 * w) (w + m)
  | 0, _ => andGates w w le_rfl
  | k + 1, hk => (andOrGates w k (Nat.le_of_succ_le hk)).gate
      ⟨.or, fun s => if s = 0 then .input ⟨k, by omega⟩ else .input ⟨w + k, by omega⟩⟩

private theorem code_andGates (w : ℕ) : ∀ (m : ℕ) (hm : m ≤ w),
    (andGates w m hm).code = (List.range m).map fun j => (Boolean.Op.and, [j, w + j])
  | 0, _ => rfl
  | k + 1, hk => by
    rw [andGates, Program.code_gate, code_andGates w k (Nat.le_of_succ_le hk), List.range_succ,
      List.map_append, List.map_singleton]
    rfl

private theorem code_andOrGates (w : ℕ) : ∀ (m : ℕ) (hm : m ≤ w),
    (andOrGates w m hm).code = ((List.range w).map fun j => (Boolean.Op.and, [j, w + j])) ++
      (List.range m).map fun j => (Boolean.Op.or, [j, w + j])
  | 0, _ => by
    rw [andOrGates, List.range_zero, List.map_nil, List.append_nil]
    exact code_andGates w w le_rfl
  | k + 1, hk => by
    rw [andOrGates, Program.code_gate, code_andOrGates w k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    rfl

/-- Bitwise AND to party `0` and bitwise OR to party `1`, on `κ + 1`-bit inputs. -/
private def andOrFamily (κ : ℕ) :
    Circuit Boolean.signature (2 * width κ) (2 * width κ) where
  size := width κ + width κ
  program := andOrGates (width κ) (width κ) le_rfl
  outputs u := .gate ⟨u.val, by omega⟩

-- The family computes what its name says, on inputs `10` and `11`.
private example :
    circuitFamilyEval 2 2 2 (andOrFamily 1) ![[true, false], [true, true]] 0 = [true, false] ∧
      circuitFamilyEval 2 2 2 (andOrFamily 1) ![[true, false], [true, true]] 1 =
        [true, true] := by
  decide

private theorem computable_width : ComputableInPolyTime width encUnary encUnary :=
  ComputableInPolyTime.unary_add' .id' (.const 1)

private theorem computable_andOrFamily_code :
    ComputableInPolyTime (fun κ => (andOrFamily κ).code) encUnary Boolean.encCode := by
  have hgates (op : Boolean.Op) : ComputableInPolyTime
      (fun κ : ℕ => (List.range (width κ)).map fun j => (op, [j, width κ + j]))
      encUnary (encList Boolean.encGate) :=
    ComputableInPolyTime.listTabulate computable_width
      ((ComputableInPolyTime.const op).prod
        (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp (.snd _ _))
          (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' (computable_width.comp (.fst _ _)) (.snd _ _)))
              (.const []))))
  have hm : ComputableInPolyTime (fun κ : ℕ => 2 * width κ) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const 2) computable_width
  have houts : ComputableInPolyTime
      (fun κ : ℕ => (List.range (2 * width κ)).map fun u => 2 * width κ + u)
      encUnary (encList encNat) :=
    ComputableInPolyTime.listTabulate hm (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (hm.comp (.fst _ _)) (.snd _ _)))
  refine ((((ComputableInPolyTime.listAppend _).comp ((hgates .and).prod (hgates .or))).prod
    houts)).of_enc_eq fun κ => congrArg Boolean.encCode (Prod.ext ?_ ?_)
  · simp only [andOrFamily, Circuit.code, code_andOrGates, Function.comp_apply]
  · refine List.ext_getElem (by simp only [andOrFamily, Circuit.code, List.length_ofFn,
      List.length_map, List.length_range]) fun u _ _ => ?_
    simp only [andOrFamily, Circuit.code, List.getElem_ofFn, List.getElem_map,
      List.getElem_range, Wire.toNat_gate]

private noncomputable abbrev realPort := maliciousGMW2CircuitFamilyOfBitOTRealNetPort

private abbrev RealQ := RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetQ

private abbrev RealR :=
  RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetR

private abbrev proto := maliciousGMW2CircuitFamilyProtocolOfBitOT width width andOrFamily

private abbrev sim := maliciousGMW2CircuitFamilyDummySimOfBitOT width width andOrFamily

private abbrev andOrSFE := (fsfeCircuitFamily 2 width width andOrFamily).toProtocol

private abbrev dummy : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR RealQ RealR :=
  dummyAdversary 2 _ _

/-! ### A growing sampler and interactive environments -/

private def unaryDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem unaryDraw_isPPT : IsPPTOn encUnary encBits unaryDraw :=
  (ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn

/-- Sends the control queries `msgs`, polls party `0`, and reports whether an output arrived. -/
private def relayThenPoll {Q R : Type} (msgs : List (ℕ → Q)) (κ : ℕ) :
    ProbOracleComp (execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) Bool :=
  msgs.foldr (fun m rest => ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (m κ)) >>=
      fun _ => rest)
    (ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .query)) >>=
      fun o => pure (Option.isSome o))

/-- Submits a `κ + 1`-bit input for party `0` whose first bit comes from the auxiliary input, then
runs `relayThenPoll msgs`. -/
private def relayEnv {Q R : Type} (msgs : List (ℕ → Q)) :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun κ z =>
  ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), .input (z.headD false :: List.replicate κ true))) >>=
      fun _ => relayThenPoll msgs κ

private theorem relayEnv_isQueryBounded {Q R : Type} (msgs : List (ℕ → Q)) (κ : ℕ)
    (z : List Bool) :
    ProbOracleComp.IsQueryBounded (relayEnv (R := R) msgs κ z) (msgs.length + 2) := by
  have h : ProbOracleComp.IsQueryBounded (relayThenPoll (R := R) msgs κ) (msgs.length + 1) := by
    induction msgs with
    | nil => exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    | cons m msgs ih =>
      exact ((OracleComp.IsCostBounded.query _).bind fun _ => ih).mono (by
        simp only [Sum.elim_inr, List.length_cons]
        omega)
  exact ((OracleComp.IsCostBounded.query _).bind fun _ => h).mono (by
    simp only [Sum.elim_inr]
    omega)

private theorem computable_partyInput {α : Type} {enc : α ↪ List Bool} {val : α → List Bool}
    (hval : ComputableInPolyTime val enc encBits) (i : Fin 2) :
    ComputableInPolyTime (fun a => (i, SFEInput.input (val a))) enc
      (sfeFamilyPartyPort 2).query := by
  have h : ComputableInPolyTime (fun a => SFEInput.input (val a)) enc sfeFamilyInputPort.query :=
    ((ComputableInPolyTime.optionSome encBits).comp hval).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.const i).prod h

private theorem computable_input0 {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {z : α → List Bool}
    (hκ : ComputableInPolyTime κ enc encUnary) (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime (fun a => (sfeFamilyPartyPort 2).query
      ((0 : Fin 2), .input ((z a).headD false :: List.replicate (κ a) true))) enc encBits := by
  have hb : ComputableInPolyTime (fun a => (z a).headD false) enc encBool := by realize_ppt
  exact (computable_partyInput ((hb.encoding_comp.bitsAppend hκ.encoding_comp).of_enc_eq
    (g := fun a => (z a).headD false :: List.replicate (κ a) true) fun _ => rfl) 0).encoding_comp

private theorem relayEnv_isPPT {Q R : Type} {control : WordPort Q R} {msgs : List (ℕ → Q)}
    (hmsgs : ∀ m ∈ msgs, ComputableInPolyTime (fun κ => control.query (m κ)) encUnary encBits) :
    (relayEnv msgs).IsPPT (sfeFamilyPartyPort 2) control := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) control
  have hκ : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary := by
    fun_prop
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have h : IsOraclePPTOn encEnvParam encBool fun e : EnvParam =>
      ProbOracleComp.lowerWith iE e.replyBound (relayThenPoll (R := R) msgs e.secParam) := by
    induction msgs with
    | nil =>
      have _ := (sfeFamilyPartyPort 2).replyDecoder.computableInPolyTime
      have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
          ((sfeFamilyPartyPort 2).replyDecoder.decode p.2).isSome)
          (encProd encEnvParam encBits) encBool := by realize_ppt
      refine (iE.isOraclePPTOn_lowerWith_queryBind
        (q := fun _ : EnvParam => .inl ((0 : Fin 2), .query))
        (k := fun _ w => pure ((sfeFamilyPartyPort 2).replyDecoder.decode w).isSome)
        (.const (.inl () : iE.Channel))
        (.const ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query))) hlim
        (hfin.isOraclePPTOn.of_eq fun _ => by rw [ProbOracleComp.lowerWith_pure])).of_eq
          fun e => ?_
      refine congrArg (ProbOracleComp.lowerWith iE e.replyBound)
        (congrArg (ProbOracleComp.query _ >>= ·) (funext fun o => ?_))
      exact congrArg (fun r => pure (Option.isSome r))
        ((sfeFamilyPartyPort 2).replyDecoder.decode_enc o)
    | cons m msgs ih =>
      exact iE.isOraclePPTOn_lowerWith_queryIgnore (fun e : EnvParam => .inr (m e.secParam))
        (.const (.inr () : iE.Channel)) ((hmsgs m (.head _)).comp hκ) hlim
        (ih fun m' hm' => hmsgs m' (.tail _ hm'))
  exact iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun e : EnvParam => .inl ((0 : Fin 2), .input (e.aux.headD false ::
      List.replicate e.secParam true)))
    (.const (.inl () : iE.Channel)) (computable_input0 hκ (by fun_prop)) hlim h

private theorem relayEnv_hasPolyRequestCost {Q R : Type} {control : WordPort Q R}
    {msgs : List (ℕ → Q)}
    (hmsgs : ∀ m ∈ msgs, ComputableInPolyTime (fun κ => control.query (m κ)) encUnary encBits) :
    HasPolyRequestCost (sfeFamilyPartyPort 2) control (relayEnv msgs) := by
  have hκ := ComputableInPolyTime.fst encUnary encBits
  have h : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ p, OracleComp.IsCostBounded
        (WordInterface.exec (sfeFamilyPartyPort 2) control).requestCost
        (relayThenPoll (R := R) msgs p.1) (B p) := by
    induction msgs with
    | nil => exact ⟨fun _ => _, .const _, fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
    | cons m msgs ih =>
      obtain ⟨B, hB, hcost⟩ := ih fun m' hm' => hmsgs m' (.tail _ hm')
      have _ := (hmsgs m (.head _)).comp hκ
      exact ⟨fun p => (control.query (m p.1)).length + 1 + B p, by realize_ppt,
        fun p => (OracleComp.IsCostBounded.query _).bind fun _ => hcost p⟩
  obtain ⟨B, hB, hcost⟩ := h
  have _ := computable_input0 hκ (ComputableInPolyTime.snd encUnary encBits)
  exact ⟨fun p => ((sfeFamilyPartyPort 2).query ((0 : Fin 2),
      .input (p.2.headD false :: List.replicate p.1 true))).length + 1 + B p, by realize_ppt,
    fun κ z => (OracleComp.IsCostBounded.query _).bind fun _ => hcost (κ, z)⟩

/-- Through `dummyAdversary`: a `κ + 1`-bit input for party `1`, a command into the
authenticated-GMW layer opening wire `0` towards party `0`, and an abort of that layer. -/
private def realMsgs : List (ℕ → RealQ) :=
  [fun κ => .inl ((1 : Fin 2), .input (List.replicate (κ + 1) true)),
    fun _ => .inr (.inr (.inr (.inl (.startOpen 0 0 0)))),
    fun _ => .inr (.inr (.inr (.inl .abort)))]

private theorem realMsgs_computable : ∀ m ∈ realMsgs,
    ComputableInPolyTime (fun κ => realPort.query (m κ)) encUnary encBits := by
  intro m hm
  simp only [realMsgs, List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain rfl | rfl | rfl := hm
  · exact ((ComputableInPolyTime.sumInl (sfeFamilyPartyPort 2).query
      maliciousGMW2CircuitFamilyOfBitOTCompNetPort.query).comp (computable_partyInput
        ((ComputableInPolyTime.unary_add' .id' (.const 1)).encoding_comp) 1)).encoding_comp
  · exact .const _
  · exact .const _

private theorem relayEnv_tests (msgs : List (ℕ → RealQ))
    (hmsgs : ∀ m ∈ msgs, ComputableInPolyTime (fun κ => realPort.query (m κ)) encUnary encBits)
    (Cset : Finset (Fin 2)) :
    (maliciousGMW2CircuitFamilyOfBitOTSource realPort).Tests (sfeFamilyPartyPort 2) realPort dummy
        Cset (relayEnv msgs) ∧
      (maliciousGMW2CircuitFamilyOfBitOTExecCutSource realPort).Tests (sfeFamilyPartyPort 2)
        realPort dummy Cset (relayEnv msgs) :=
  ⟨⟨relayEnv_isPPT hmsgs, .inr ⟨.C (msgs.length + 2), fun κ z => by
      rw [absorbAdversary_dummy, Polynomial.eval_C]
      exact relayEnv_isQueryBounded msgs κ z⟩⟩,
    relayEnv_isPPT hmsgs, relayEnv_hasPolyRequestCost hmsgs⟩

private theorem relayEnv_close (msgs : List (ℕ → RealQ))
    (hmsgs : ∀ m ∈ msgs, ComputableInPolyTime (fun κ => realPort.query (m κ)) encUnary encBits)
    (Cset : Finset (Fin 2)) :
    Computational.Close (exec proto dummy Cset (relayEnv msgs))
      (exec andOrSFE sim Cset (relayEnv msgs)) :=
  (maliciousGMW2CircuitFamilyOfBitOT_dummy_witness_of_syncBarrier andOrFamily computable_width
    computable_andOrFamily_code).close Cset _ (relayEnv_tests msgs hmsgs Cset).1

/-! ### Baseline and execution-capped emulation -/

-- Certificates, both baseline emulation forms, and a negligible sampled advantage for every
-- corruption set.
private example (Cset : Finset (Fin 2)) {Q R : Type} (control : WordPort Q R) :
    proto.IsPPT (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfBitOTCompNetPort ∧
      sim.IsPPT (sfeFamilyIdealNetPort 2) realPort ∧
      (compSim sim dummy).IsPPT (sfeFamilyIdealNetPort 2) realPort ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) control
        (maliciousGMW2CircuitFamilyOfBitOTSource control) (maliciousGMWCircuitFamilyTarget 2 Q R)
        proto andOrSFE ∧
      Computational.ConcreteEmulates (maliciousGMW2CircuitFamilyOfBitOTCallSource control)
        (maliciousGMWCircuitFamilyCallTarget 2 control) proto andOrSFE (fun _ q => q)
        (maliciousGMW2CircuitFamilyOfBitOTErr width width andOrFamily) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec proto dummy Cset (relayEnv realMsgs)) unaryDraw κ)
        (Computational.sampled (exec andOrSFE sim Cset (relayEnv realMsgs)) unaryDraw κ)) :=
  have hw := computable_width
  have hC := computable_andOrFamily_code
  ⟨maliciousGMW2CircuitFamilyProtocolOfBitOT_isPPT _ hw hC,
    maliciousGMW2CircuitFamilyDummySimOfBitOT_isPPT _ hw hC,
    isPPT_compSim_maliciousGMW2CircuitFamilySimOfBitOT _ hw hC
      maliciousGMW2CircuitFamilyOfBitOTSource_eligible_dummy.2,
    maliciousGMW2CircuitFamilyOfBitOT_emulatesOn_of_syncBarrier _ hw hC control,
    maliciousGMW2CircuitFamilyOfBitOT_concreteEmulates_of_syncBarrier andOrFamily hw hC
      control,
    relayEnv_close realMsgs realMsgs_computable Cset unaryDraw unaryDraw_isPPT⟩

-- Execution-capped emulation: both `ExecCap` theorems, both closed-execution strict-PPT laws, and
-- closeness of the two executions, for every corruption set and with no separate call bound.
private example (Cset : Finset (Fin 2)) {Q R : Type} (control : WordPort Q R) :
    let Z : Environment 2 _ _ RealQ RealR := relayEnv realMsgs
    Computational.ExecCap (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfBitOTCompNetPort
        realPort proto dummy Cset Z ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) (sfeBackPort 2) realPort andOrSFE
        (compSim sim dummy) Cset Z ∧
      (maliciousGMWCircuitFamilyExecCutTarget 2 width width andOrFamily realPort).Tests
        (sfeFamilyPartyPort 2) realPort sim Cset Z ∧
      IsPPT encBool (fun κ z => exec proto dummy Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec andOrSFE (compSim sim dummy) Cset Z κ z) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) control
        (maliciousGMW2CircuitFamilyOfBitOTExecCutSource control)
        (maliciousGMWCircuitFamilyExecCutTarget 2 width width andOrFamily control)
        proto andOrSFE ∧
      Computational.ConcreteEmulates (maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource control)
        (maliciousGMWCircuitFamilyExecCutCallTarget 2 width width andOrFamily control)
        proto andOrSFE (fun _ q => q)
        (maliciousGMW2CircuitFamilyOfBitOTErr width width andOrFamily) ∧
      Computational.Close (exec proto dummy Cset Z) (exec andOrSFE sim Cset Z) :=
  have hw := computable_width
  have hC := computable_andOrFamily_code
  have hD := maliciousGMW2CircuitFamilyOfBitOTSource_eligible_dummy
  have ht := (relayEnv_tests _ realMsgs_computable Cset).2
  have hdummy := maliciousGMW2CircuitFamilyOfBitOT_execCut_dummy_witness_of_syncBarrier
    andOrFamily hw hC
  ⟨execCap_maliciousGMW2CircuitFamilyProtocolOfBitOT_of_cost _ hw hC hD.1
      hD.2.requestCostBounded Cset ht.2,
    execCap_fsfeCircuitFamily_of_cost 2 _ computable_width.polynomiallyBounded
      (isPPT_compSim_maliciousGMW2CircuitFamilySimOfBitOT _ hw hC hD.2) Cset ht.2,
    hdummy.carry Cset _ ht,
    isPPT_real_exec_maliciousGMW2CircuitFamilyOfBitOT_execCut _ hw hC hD.1
      hD.2.requestCostBounded Cset ht.1 ht.2,
    isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfBitOT_execCut _ hw hC realPort hD Cset ht,
    maliciousGMW2CircuitFamilyOfBitOT_emulatesOn_execCut_of_syncBarrier _ hw hC control,
    maliciousGMW2CircuitFamilyOfBitOT_execCut_concreteEmulates_of_syncBarrier andOrFamily hw hC
      control,
    hdummy.close Cset _ ht⟩

/-! ### Concrete error, call budgets, and runtime budgets -/

private theorem gmwCircuitFamilyCap_andOrFamily :
    gmwCircuitFamilyCap 2 width width andOrFamily 80 = 974 := by
  rw [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
    Circuit.length_code_fst]
  simp only [Circuit.code, List.length_ofFn, andOrFamily]
  rfl

private theorem err_andOrFamily_bounds :
    0 < maliciousGMW2CircuitFamilyOfBitOTErr width width andOrFamily 80 5 ∧
      maliciousGMW2CircuitFamilyOfBitOTErr width width andOrFamily 80 5 < 1 := by
  norm_num [maliciousGMW2CircuitFamilyOfBitOTErr, authGMW2OfBitOTTotalErr, authGMW2OfBitOTErr,
    authGMW2OfBitOTOTErr, hComMulOfBitOTErr, hComMulBitOTOTErr, hComMulBitOTSlotSimBudget,
    hComMulOfHCom2Err, hComMulOTErr, hComMulOTCalls, ucAbsorbBound, authGMW2MulCap, mulExtCap,
    mulSlotStride, mulCheckReps, mulOTLen, gmwCircuitFamilyCap_andOrFamily]

private theorem realMsgs_tester (κ : ℕ) :
    (maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource realPort).tester κ 5 dummy {1}
      (relayEnv realMsgs) unaryDraw :=
  ⟨(relayEnv_tests _ realMsgs_computable {1}).2, .inr fun z _ => by
    rw [absorbAdversary_dummy]
    exact relayEnv_isQueryBounded realMsgs κ z⟩

private theorem realMsgs_advantage_le (κ : ℕ) :
    Game.advantage (Computational.sampled (exec proto dummy {1} (relayEnv realMsgs)) unaryDraw κ)
        (Computational.sampled (exec andOrSFE (compSim sim dummy) {1} (relayEnv realMsgs))
          unaryDraw κ) ≤
      maliciousGMW2CircuitFamilyOfBitOTErr width width andOrFamily κ 5 := by
  have w := maliciousGMW2CircuitFamilyOfBitOT_execCut_concreteWitness_of_syncBarrier andOrFamily
    computable_width computable_andOrFamily_code realPort (A := dummy)
      maliciousGMW2CircuitFamilyOfBitOTSource_eligible_dummy
  refine w.bound κ 5 {1} (relayEnv realMsgs) unaryDraw ?_
  exact realMsgs_tester κ

-- At `Cset = {1}`, the five-call environment runs under one polynomial `RuntimeBudget` schedule and
-- is admitted by the execution-capped source; at `κ = 80` its advantage is below `1`.
private example :
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, Computational.WithinRuntime (sfeFamilyPartyPort 2) realPort κ (budget κ)
          (relayEnv realMsgs) unaryDraw) ∧
      Game.advantage
        (Computational.sampled (exec proto dummy {1} (relayEnv realMsgs)) unaryDraw 80)
        (Computational.sampled (exec andOrSFE (compSim sim dummy) {1} (relayEnv realMsgs))
          unaryDraw 80) < 1 := by
  obtain ⟨budget, hpoly, _, hrun⟩ := Computational.exists_polyRuntimeSchedule
    (relayEnv_isPPT realMsgs_computable) unaryDraw_isPPT (fun _ => 0) (.const 0)
  exact ⟨⟨budget, hpoly, hrun⟩, (realMsgs_advantage_le 80).trans_lt err_andOrFamily_bounds.2⟩

-- At `Cset = {1}`, the two-call environment is rejected at call index `1`, while `Cset = {0}`
-- accepts it even at call index `0`.
private example :
    let source := maliciousGMW2CircuitFamilyOfBitOTCallSource realPort
    ¬ source.tester 1 1 dummy {1} (relayEnv []) unaryDraw ∧
      source.tester 1 0 dummy {0} (relayEnv []) unaryDraw := by
  refine ⟨?_, .inl (.inl (by decide))⟩
  rintro (h | h)
  · revert h
    decide
  · have h0 := h (encUnary 1) (by simp [unaryDraw])
    rw [absorbAdversary_dummy] at h0
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h0).2 none
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h1).1 (by decide)

-- Every other corruption set needs no call bound: the bounds hold for arbitrary adversaries and
-- environments, and tighten to the committed-AND term when the parties share corruption status.
private example {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) :
    let cap := gmwCircuitFamilyCap 2 width width andOrFamily
    let andErr : ℝ≥0 := mulExtCap (authGMW2MulCap cap) κ * (2 : ℝ≥0)⁻¹ ^ κ
    advantage proto andOrSFE A (compSim sim A) ∅ Z κ z ≤ andErr ∧
      advantage proto andOrSFE A (compSim sim A) {0, 1} Z κ z ≤ andErr ∧
      advantage proto andOrSFE A (compSim sim A) {0} Z κ z ≤ authGMW2OfBitOTErr cap κ :=
  ⟨advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_iff _ _ _ A (by decide) Z κ z,
    advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_iff _ _ _ A (by decide) Z κ z,
    advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_exact _ _ _ A (by decide) Z κ z⟩

/-! ### Separations -/

/-- Broken endpoint answering every party query with the output `1`, before any input arrives. -/
private def eager {NQ NR : Type} (r : NR) :
    Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun
      | .inl _ => pure (some (.output [true]))
      | .inr _ => pure r }

private theorem eval_run_relayEnv_nil {Q R : Type}
    (M : Machine OracleSpec.empty (execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R))
    (κ : ℕ) (z : List Bool) (b : Bool)
    (h : ∀ s ∈ M.init.eval.support, ∃ (o₁ o₂ : Option (SFEOutput (List Bool))) (s₁ s₂ : M.State),
      Machine.closeEval ((M.handle (.inl ((0 : Fin 2),
        .input (z.headD false :: List.replicate κ true)))).run s) = PMF.pure (o₁, s₁) ∧
      Machine.closeEval ((M.handle (.inl ((0 : Fin 2), .query))).run s₁) = PMF.pure (o₂, s₂) ∧
      o₂.isSome = b) :
    (M.run (relayEnv [] κ z)).eval = PMF.pure b := by
  rw [Machine.eval_run_eq_bind_closeEval]
  refine (PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans (PMF.bind_const _ _)
  obtain ⟨o₁, o₂, s₁, s₂, h₁, h₂, rfl⟩ := h s hs
  rw [Machine.closeEval_runFrom, relayEnv, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, h₁, PMF.pure_bind, relayThenPoll, List.foldr_nil,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, h₂, PMF.pure_bind,
    ProbOracleComp.runWith_pure, PMF.pure_map]

/-- With both parties honest, `fsfeCircuitFamily` withholds party `0`'s output until party `1` has
an input, against every simulator. -/
private theorem exec_andOrSFE_poll {Q R : Type}
    (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R) (κ : ℕ) (z : List Bool) :
    (exec andOrSFE S ∅ (relayEnv []) κ z).eval = PMF.pure false := by
  let M := execMachine andOrSFE S κ ∅
  let mkSt (sA : (S κ ∅).State) (sF : SFEFamilyState 2) : M.State := (sA, sF)
  have hinit : M.init.eval = (S κ ∅).init.eval.map fun sA => mkSt sA { secParam := κ } := by
    simp only [M, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, andOrSFE, fsfeCircuitFamily, IdealFunctionality.toProtocol,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map]
    rfl
  have hstep (x : SFEInput (List Bool)) (sA : (S κ ∅).State) (sF : SFEFamilyState 2) :
      Machine.closeEval ((M.handle (.inl ((0 : Fin 2), x))).run (mkSt sA sF)) =
        PMF.pure ((SFEFamilyState.input width width andOrFamily 0 x sF).1,
          mkSt sA (SFEFamilyState.input width width andOrFamily 0 x sF).2) := by
    simp only [M, mkSt, execMachine, Machine.closeEval, Machine.comp, liftAdversary,
      Machine.liftRight, corruptRouter, andOrSFE, fsfeCircuitFamily,
      IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure]
    rfl
  refine eval_run_relayEnv_nil M κ z false fun s hs => ?_
  rw [hinit, PMF.mem_support_map_iff] at hs
  obtain ⟨sA, _, rfl⟩ := hs
  refine ⟨_, _, _, _, hstep _ sA _, hstep .query sA _, ?_⟩
  rw [SFEFamilyState.input_query_of_not_allSubmitted (j := 1)]
  · rfl
  · simp [SFEFamilyState.input, SFEState.input]
  · simp [SFEFamilyState.input, SFEState.input]

/-- With both parties honest, `eager` always releases party `0`'s output. -/
private theorem exec_eager_poll {NQ NR Q R : Type} (r : NR)
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (eager r) A ∅ (relayEnv []) κ z).eval = PMF.pure true :=
  eval_run_relayEnv_nil (execMachine (eager r) A κ ∅) κ z true fun s _ =>
    ⟨_, _, s, s, rfl, rfl, rfl⟩

private theorem not_close_of_eval {x y : Computational.Run}
    (hx : ∀ κ z, (x κ z).eval = PMF.pure true) (hy : ∀ κ z, (y κ z).eval = PMF.pure false) :
    ¬ Computational.Close x y := fun h => by
  have hlim := h unaryDraw unaryDraw_isPPT 0
  simp [Computational.sampled, hx, hy, Game.succProbability] at hlim

-- Under the same source and target profiles, uncapped and execution-capped, a broken real protocol
-- does not emulate `fsfeCircuitFamily`, and `maliciousGMW2CircuitFamilyProtocolOfBitOT` does not
-- emulate a broken ideal endpoint.
private example :
    let source := maliciousGMW2CircuitFamilyOfBitOTSource realPort
    let capped := maliciousGMW2CircuitFamilyOfBitOTExecCutSource realPort
    let target := maliciousGMWCircuitFamilyTarget 2 RealQ RealR
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) realPort source target
        (eager (.inl ())) andOrSFE ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) realPort source target
        proto (eager .ack) ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) realPort capped
        (maliciousGMWCircuitFamilyExecCutTarget 2 width width andOrFamily realPort)
        (eager (.inl ())) andOrSFE := by
  intro source capped target
  have hD := maliciousGMW2CircuitFamilyOfBitOTSource_eligible_dummy
  have ht := relayEnv_tests [] (fun _ h => absurd h List.not_mem_nil) ∅
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h dummy hD
    exact not_close_of_eval (exec_eager_poll _ dummy) (exec_andOrSFE_poll S) (w.close ∅ _ ht.1)
  · obtain ⟨S, w⟩ := h dummy hD
    exact not_close_of_eval (exec_eager_poll _ S) (exec_andOrSFE_poll _)
      ((w.close ∅ _ ht.1).symm.trans
        (relayEnv_close [] (fun _ h => absurd h List.not_mem_nil) ∅))
  · obtain ⟨S, w⟩ := h dummy hD
    exact not_close_of_eval (exec_eager_poll _ dummy) (exec_andOrSFE_poll S) (w.close ∅ _ ht.2)

-- `doublingAdv` (`w ↦ w ++ w`) is eligible but not globally reply-bounded. With `feedbackEnv` it is
-- a valid test for the uncapped source and target at every corruption set, while the
-- execution-capped target rejects the composed simulator and the execution-capped source therefore
-- rejects `feedbackEnv`.
private example (Cset : Finset (Fin 2)) :
    let A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR _ _ :=
        doublingAdv _ _
    (maliciousGMW2CircuitFamilyOfBitOTExecCutSource bitsPort).Eligible bitsPort A ∧
      ¬ Machine.IsReplyBounded A (WordInterface.net realPort) (WordInterface.net bitsPort) ∧
      (maliciousGMW2CircuitFamilyOfBitOTSource bitsPort).Tests (sfeFamilyPartyPort 2) bitsPort A
        Cset feedbackEnv ∧
      (maliciousGMWCircuitFamilyTarget 2 _ _).Tests (sfeFamilyPartyPort 2) bitsPort
        (compSim sim A) Cset feedbackEnv ∧
      ¬ (maliciousGMWCircuitFamilyExecCutTarget 2 width width andOrFamily bitsPort).Tests
        (sfeFamilyPartyPort 2) bitsPort (compSim sim A) Cset feedbackEnv ∧
      ¬ (maliciousGMW2CircuitFamilyOfBitOTExecCutSource bitsPort).Tests (sfeFamilyPartyPort 2)
        bitsPort A Cset feedbackEnv := by
  intro A
  have hA : (maliciousGMW2CircuitFamilyOfBitOTExecCutSource bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv_isPPT realPort, doublingAdv_steady realPort⟩
  have hpoly : (absorbAdversary Cset A feedbackEnv).PolyBounded
      (absorbPoly (Polynomial.X + 1) 0) :=
    absorbAdversary_polyBounded Cset (fun _ _ => by
      rw [Polynomial.eval_zero]
      exact ⟨.pure _ 0, fun _ _ => .pure _ 0⟩) fun κ _ => by
        rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        exact ((OracleComp.IsCostBounded.iterate (cost := fun _ => 1) (c := 1)
          (step := fun w => ProbOracleComp.query (spec := execSpec 2 (SFEInput (List Bool))
            (SFEOutput (List Bool)) (List Bool) (List Bool)) (.inr w))
          (fun _ => OracleComp.IsCostBounded.query _) (κ + 1) [true]).bind
            fun _ => .pure _ 0).mono (by omega)
  have hrej : ¬ (maliciousGMWCircuitFamilyExecCutTarget 2 width width andOrFamily bitsPort).Tests
      (sfeFamilyPartyPort 2) bitsPort (compSim sim A) Cset feedbackEnv :=
    fun h => not_adversaryCap_feedbackEnv (S := compSim sim A) Cset (fun κ w s => by
      rcases s with ⟨s₁, s₂⟩
      exact ⟨(PUnit.unit, s₂), by
        simp only [A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom]
        rfl⟩) h.2.1
  refine ⟨hA, ?_, ⟨feedbackEnv_isPPT, .inr ⟨_, fun κ z => (hpoly κ z).of_le fun q => by
      cases q <;> simp⟩⟩, ⟨feedbackEnv_isPPT, trivial⟩, hrej, fun h => hrej
        ((maliciousGMW2CircuitFamilyOfBitOT_execCut_witness_of_syncBarrier _ computable_width
          computable_andOrFamily_code bitsPort hA).carry Cset feedbackEnv h)⟩
  rintro ⟨bound, _, hbound⟩
  let w := List.replicate (bound ⟨0, 0, ∅⟩ + 1) true
  have h := hbound ⟨0, 0, ∅⟩ w PUnit.unit (w ++ w, PUnit.unit) (by
    simp only [A, doublingAdv, StateT.run, ProbOracleComp.lowerWith_pure]
    exact Set.mem_singleton_self _)
  change (w ++ w).length ≤ _ at h
  simp only [w, List.length_append, List.length_replicate] at h
  omega

end CslibFrontierTests.Crypto.UCMaliciousGMW2CircuitFamilyOfBitOT

/-!
## External Tests for `Profile.execCut` Hardening of `ComAnd.WordRealize` (`#1212`, `#10521`)

Covers all public declarations of `ComAnd.WordExecCut` without privileged imports:
* scaling `(κ, z)`-dependent interactive environments (`scaleEnv`) whose request cost grows without
  bound in both `κ` and `z.length`, exercised across `comAndRealNetPort`, `comAndIdealNetPort`, and
  `bitsPort`;
* positive asymptotic (`Witness`, `EmulatesOn` for both `fHComAndWord` and `fHComAnd`) and
  `RuntimeBudget`-indexed concrete (`ConcreteWitness`, `ConcreteEmulates`) checks across all static
  corruption sets `C : Finset (Fin 2)` at `cap κ = κ + 3` and `cap κ = 0`, plus zero-state
  `RuntimeBudget` rejection and a strict `< 16⁻¹` concrete bound at `κ = 8`;
* minimal-hypothesis capacity checks: super-polynomial `cap κ = 2 ^ κ` (proved not
  `PolynomiallyBounded`) for concrete emulation and both closed `IsPPT` output laws, plus
  arbitrary `cap : ℕ → ℕ` (including `2 ^ (2 ^ κ)`) for `protocolCap_fHComAnd_of_cost`,
  `protocolCap_fHComAndWord_of_cost`, `execCap_fHComAndWord_of_cost`, and
  `execCap_fHComAndWord_compSim_of_cost`;
* stateful non-steady adversary (`stashAdv`) proved to fail `SteadyAdversaryAdmissible` (and
  `comAndWordExecCutSource` eligibility) yet accepted by all `ExecCap` and both closed `IsPPT`
  output-law theorems (including composing two non-steady machines at arbitrary `cap`);
* `#10521` echo-doubling separation (`doublingAdv` + `feedbackEnv` from `UCHComExecCutShared`),
  `RuntimeBudget` profile separation, non-`Machine.IsReplyBounded` of `fHComAndWord`, and
  refutation of a broken always-aborting protocol.
-/

namespace CslibFrontierTests.Crypto.UCComAndWordExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Encoding Cslib.Probability
open Turing.MultiTapeTM UCHComExecCutShared
open scoped NNReal

private abbrev RealQ := RoutedNetQ 2 HComAndInput ComAndFullNetQ
private abbrev RealR := RoutedNetR HComAndOutput ComAndFullNetR
private abbrev IdealQ := RoutedNetQ 2 HComAndInput HComAndBackdoor
private abbrev IdealR := RoutedNetR HComAndOutput (Option HComAndOutput)

private def linCap (κ : ℕ) : ℕ := κ + 3
private def expCap (κ : ℕ) : ℕ := 2 ^ κ
private def unaryDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem computable_linCap : ComputableInPolyTime linCap encUnary encNat :=
  ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' .id' (.const 3))

private theorem poly_linCap : PolynomiallyBounded linCap :=
  PolynomiallyBounded.id.add (.const 3)

private theorem unaryDraw_isPPT : IsPPTOn encUnary encBits unaryDraw :=
  (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn

private theorem computable_andCommit_query {γ : Type} {encIn : γ ↪ List Bool}
    {id : γ → ℕ} {b : γ → Bool}
    (hid : ComputableInPolyTime id encIn encNat) (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => hcomAndPartyPort.query ((0 : Fin 2), .commit (id x) (b x)))
      encIn encBits :=
  ((ComputableInPolyTime.const (0 : Fin 2)).prod (by realize_ppt)).encoding_comp

private theorem computable_andQueryAnd_query {γ : Type} {encIn : γ ↪ List Bool}
    {id : γ → ℕ} (hid : ComputableInPolyTime id encIn encNat) :
    ComputableInPolyTime (fun x => hcomAndPartyPort.query ((1 : Fin 2), .queryAnd 0 1 (id x)))
      encIn encBits :=
  ((ComputableInPolyTime.const (1 : Fin 2)).prod (by realize_ppt)).encoding_comp

/-- Interactive `(κ, z)`-dependent environment sending a caller-supplied control query `mkCtrl κ z`,
committing `z.headD false` at slot `κ` as party `0`, and polling `queryAnd 0 1 κ` as party `1`. -/
private def scaleEnv {Q R : Type} (mkCtrl : ℕ → List Bool → Q) :
    Environment 2 HComAndInput HComAndOutput Q R := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 HComAndInput HComAndOutput Q R)
    (.inr (mkCtrl κ z))
  let _ ← ProbOracleComp.query (spec := execSpec 2 HComAndInput HComAndOutput Q R)
    (.inl ((0 : Fin 2), .commit κ (z.headD false)))
  let r ← ProbOracleComp.query (spec := execSpec 2 HComAndInput HComAndOutput Q R)
    (.inl ((1 : Fin 2), .queryAnd 0 1 κ))
  pure (r.isSome || z.headD false)

private theorem scaleEnv_isPPT {Q R : Type} (control : WordPort Q R)
    {mkCtrl : ℕ → List Bool → Q}
    (hctrl : ComputableInPolyTime (fun p : ℕ × List Bool => control.query (mkCtrl p.1 p.2))
      (encProd encUnary encBits) encBits) :
    (scaleEnv (R := R) mkCtrl).IsPPT hcomAndPartyPort control := by
  let iE := WordInterface.exec hcomAndPartyPort control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hpair : ComputableInPolyTime (fun e : EnvParam => (e.secParam, e.aux))
      encEnvParam (encProd encUnary encBits) := by realize_ppt
  have hid : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encNat := by
    realize_ppt
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) (hctrl.comp hpair) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_andCommit_query hid hb) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_andQueryAnd_query hid) hlim
  have _ := hcomAndPartyPort.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      (hcomAndPartyPort.replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.bind_with
    (second := fun e w => pure ((hcomAndPartyPort.replyDecoder.decode w).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [scaleEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

private theorem scaleEnv_cost {Q R : Type} (control : WordPort Q R)
    {mkCtrl : ℕ → List Bool → Q}
    (hctrl : ComputableInPolyTime (fun p : ℕ × List Bool => control.query (mkCtrl p.1 p.2))
      (encProd encUnary encBits) encBits) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomAndPartyPort control).requestCost
        (scaleEnv (R := R) mkCtrl κ z) (B (κ, z)) := by
  have hid : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encNat := by realize_ppt
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have _ := computable_andCommit_query hid hb
  have _ := computable_andQueryAnd_query hid
  exact ⟨fun p =>
      ((control.query (mkCtrl p.1 p.2)).length + 1) +
      (((hcomAndPartyPort.query ((0 : Fin 2), .commit p.1 (p.2.headD false))).length + 1) +
      (((hcomAndPartyPort.query ((1 : Fin 2), .queryAnd 0 1 p.1)).length + 1) + 0)),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private def bitsCtrl (κ : ℕ) (z : List Bool) : List Bool := encUnary κ ++ z

private def realCtrl (κ : ℕ) (z : List Bool) : RealQ :=
  .inr (.inl (.deliverChallenge 0 κ (encUnary κ ++ z)))

private def idealCtrl (κ : ℕ) (z : List Bool) : IdealQ :=
  .inr (.queryAnd 0 (κ + z.length))

private theorem computable_bitsCtrl :
    ComputableInPolyTime (fun p : ℕ × List Bool => bitsPort.query (bitsCtrl p.1 p.2))
      (encProd encUnary encBits) encBits :=
  (ComputableInPolyTime.fst encUnary encBits).encoding_comp.bitsAppend
    (ComputableInPolyTime.snd encUnary encBits)

private theorem computable_realCtrl :
    ComputableInPolyTime (fun p : ℕ × List Bool => comAndRealNetPort.query (realCtrl p.1 p.2))
      (encProd encUnary encBits) encBits := by
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool => encUnary p.1 ++ p.2)
      (encProd encUnary encBits) encBits := computable_bitsCtrl
  have hq : ComputableInPolyTime (fun p : ℕ × List Bool => realCtrl p.1 p.2)
      (encProd encUnary encBits) comAndRealNetPort.query := by
    realize_ppt [realCtrl, comAndRealNetPort, comAndFullNetPort, comAndNetPort]
  exact hq.encoding_comp

private theorem computable_idealCtrl :
    ComputableInPolyTime (fun p : ℕ × List Bool => comAndIdealNetPort.query (idealCtrl p.1 p.2))
      (encProd encUnary encBits) encBits := by
  have hq : ComputableInPolyTime (fun p : ℕ × List Bool => idealCtrl p.1 p.2)
      (encProd encUnary encBits) comAndIdealNetPort.query := by
    realize_ppt [idealCtrl, comAndIdealNetPort, hcomAndBackPort]
  exact hq.encoding_comp

/-- Non-constant scaling check: `scaleEnv bitsCtrl` and `scaleEnv realCtrl` exceed every constant
request-cost budget `B` in `κ` alone and in `z.length` alone. -/
private example (B : ℕ) :
    ¬ OracleComp.IsCostBounded (WordInterface.exec hcomAndPartyPort bitsPort).requestCost
        (scaleEnv (R := List Bool) bitsCtrl B []) B ∧
      ¬ OracleComp.IsCostBounded (WordInterface.exec hcomAndPartyPort bitsPort).requestCost
        (scaleEnv (R := List Bool) bitsCtrl 0 (List.replicate B true)) B ∧
      ¬ OracleComp.IsCostBounded (WordInterface.exec hcomAndPartyPort comAndRealNetPort).requestCost
        (scaleEnv (R := RealR) realCtrl B []) B ∧
      ¬ OracleComp.IsCostBounded (WordInterface.exec hcomAndPartyPort comAndRealNetPort).requestCost
        (scaleEnv (R := RealR) realCtrl 0 (List.replicate B true)) B := by
  have hbits (κ : ℕ) (z : List Bool) (h : B ≤ κ + z.length) :
      ¬ OracleComp.IsCostBounded (WordInterface.exec hcomAndPartyPort bitsPort).requestCost
        (scaleEnv (R := List Bool) bitsCtrl κ z) B := fun hc => by
    have hle := (OracleComp.IsCostBounded.liftBind_iff.mp hc).1
    change (encUnary κ ++ z).length + 1 ≤ B at hle
    simp only [List.length_append, encUnary_apply, List.length_replicate] at hle
    omega
  have hreal (κ : ℕ) (z : List Bool) (h : B ≤ κ + z.length) :
      ¬ OracleComp.IsCostBounded (WordInterface.exec hcomAndPartyPort comAndRealNetPort).requestCost
        (scaleEnv (R := RealR) realCtrl κ z) B := fun hc => by
    have hle := (OracleComp.IsCostBounded.liftBind_iff.mp hc).1
    have hlen : (encUnary κ ++ z).length ≤ (comAndRealNetPort.query (realCtrl κ z)).length := by
      change _ ≤ (encSum _ (encSum encComAndNetQ _) _).length
      enc_len [realCtrl, encComAndNetQ_apply, encComAndNetQ_toSum]
    change (comAndRealNetPort.query (realCtrl κ z)).length + 1 ≤ B at hle
    simp only [List.length_append, encUnary_apply, List.length_replicate] at hlen
    omega
  exact ⟨hbits B [] (by simp), hbits 0 _ (by simp), hreal B [] (by simp), hreal 0 _ (by simp)⟩

/-- Positive asymptotic checks at `linCap κ = κ + 3` and `cap = 0`
across every static corruption set `C : Finset (Fin 2)` and arbitrary control port `control`. -/
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 RealQ RealR
    let Z := scaleEnv (R := RealR) realCtrl
    let A := doublingAdv (In := HComAndInput) (Out := HComAndOutput) ComAndFullNetQ ComAndFullNetR
    let Zb := scaleEnv (R := List Bool) bitsCtrl
    (comAndWordExecCutSource comAndRealNetPort).Eligible comAndRealNetPort D ∧
      (comAndWordExecCutTarget linCap comAndRealNetPort).Tests hcomAndPartyPort comAndRealNetPort
        (comAndSimWord linCap) C Z ∧
      (comAndWordExecCutTarget linCap bitsPort).Tests hcomAndPartyPort bitsPort
        (compSim (comAndSimWord linCap) A) C Zb ∧
      IsPPT encBool (fun κ z =>
        exec (fHComAndWord linCap).toProtocol (comAndSimWord linCap) C Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (fHComAndWord linCap).toProtocol (compSim (comAndSimWord linCap) A) C Zb κ z) ∧
      IsPPT encBool (fun κ z => exec (comAndWordProtocol linCap) A C Zb κ z) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (comAndWordProtocol linCap) D C Z) unaryDraw κ)
        (Computational.sampled (exec (fHComAndWord linCap).toProtocol
          (comAndSimWord linCap) C Z) unaryDraw κ)) ∧
      Computational.EmulatesOn hcomAndPartyPort control (comAndWordExecCutSource control)
        (comAndWordExecCutTarget linCap control) (comAndWordProtocol linCap)
        (fHComAndWord linCap).toProtocol ∧
      Computational.EmulatesOn hcomAndPartyPort control (comAndWordExecCutSource control)
        (Computational.Profile.execCut hcomAndPartyPort hcomAndBackPort control
          (fHComAnd linCap).toProtocol)
        (comAndWordProtocol linCap) (fHComAnd linCap).toProtocol ∧
      Computational.EmulatesOn hcomAndPartyPort control (comAndWordExecCutSource control)
        (comAndWordExecCutTarget (fun _ => 0) control) (comAndWordProtocol fun _ => 0)
        (fHComAndWord fun _ => 0).toProtocol := by
  intro D Z A Zb
  have hD := comAndWordExecCutSource_eligible_dummy
  have hZ : (comAndWordExecCutSource comAndRealNetPort).Tests hcomAndPartyPort comAndRealNetPort
      D C Z := ⟨scaleEnv_isPPT _ computable_realCtrl, scaleEnv_cost _ computable_realCtrl⟩
  have hA : (comAndWordExecCutSource bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv_isPPT comAndRealNetPort, doublingAdv_steady comAndRealNetPort⟩
  have hZb : (comAndWordExecCutSource bitsPort).Tests hcomAndPartyPort bitsPort A C Zb :=
    ⟨scaleEnv_isPPT _ computable_bitsCtrl, scaleEnv_cost _ computable_bitsCtrl⟩
  have wD := comAndWord_execCut_dummy_witness computable_linCap poly_linCap
  have wA := comAndWord_execCut_admissible_witness computable_linCap poly_linCap bitsPort hA
  exact ⟨hD, wD.carry C Z hZ, wA.carry C Zb hZb,
    wD.isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex
        (WordPort.ofDecoder hcomAndInputDecoder hcomAndOutputDecoder))
      (fHComAndWord_isPPT computable_linCap).toProtocol hZ,
    isPPT_ideal_exec_comAndWord_execCut computable_linCap bitsPort hA.1 hA.2.requestCostBounded
      C hZb.1 hZb.2,
    isPPT_real_exec_comAndWord_execCut computable_linCap bitsPort hA.1 hA.2.requestCostBounded
      C hZb.1 hZb.2,
    wD.close C Z hZ unaryDraw unaryDraw_isPPT,
    comAndWord_emulatesOn_execCut_admissible computable_linCap poly_linCap control,
    comAndWord_emulatesOn_execCut_fHComAnd_admissible computable_linCap poly_linCap control,
    comAndWord_emulatesOn_execCut_admissible (.const 0) (.const 0) control⟩

/-- `RuntimeBudget`-indexed concrete emulation, polynomial schedule extraction, strict `< 16⁻¹`
bound at `κ = 8`, `cap = 0` concrete emulation, and zero-state rejection. -/
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 RealQ RealR
    let Z := scaleEnv (R := RealR) realCtrl
    let zeroB : Computational.RuntimeBudget := ⟨⟨1, 0, 10⟩, ⟨1, 1, 10⟩, 0, 0⟩
    Computational.ConcreteEmulates (comAndWordExecCutRuntimeSource control)
        (comAndWordExecCutRuntimeTarget linCap control) (comAndWordProtocol linCap)
        (fHComAndWord linCap).toProtocol (fun _ b => b)
        (fun κ _ => (linCap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
      Computational.ConcreteEmulates (comAndWordExecCutRuntimeSource control)
        (comAndWordExecCutRuntimeTarget (fun _ => 0) control) (comAndWordProtocol fun _ => 0)
        (fHComAndWord fun _ => 0).toProtocol (fun _ b => b)
        (fun κ _ => ((0 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
      ¬ (comAndWordExecCutRuntimeSource comAndRealNetPort).tester 0 zeroB D C Z unaryDraw ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, (comAndWordExecCutRuntimeSource comAndRealNetPort).tester κ (budget κ)
            D C Z unaryDraw ∧
          (comAndWordExecCutRuntimeTarget linCap comAndRealNetPort).tester κ (budget κ)
            (compSim (comAndSimWord linCap) D) C Z unaryDraw ∧
          Game.advantage (Computational.sampled (exec (comAndWordProtocol linCap) D C Z)
              unaryDraw κ)
            (Computational.sampled (exec (fHComAndWord linCap).toProtocol
              (compSim (comAndSimWord linCap) D) C Z) unaryDraw κ) ≤
            (linCap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
        Game.advantage (Computational.sampled (exec (comAndWordProtocol linCap) D C Z) unaryDraw 8)
          (Computational.sampled (exec (fHComAndWord linCap).toProtocol
            (compSim (comAndSimWord linCap) D) C Z) unaryDraw 8) < (16 : ℝ≥0)⁻¹) := by
  intro D Z zeroB
  have hZ := scaleEnv_isPPT comAndRealNetPort computable_realCtrl
  have hcost := scaleEnv_cost comAndRealNetPort computable_realCtrl
  obtain ⟨budget, hpoly, hle, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ unaryDraw_isPPT (fun _ => 0) (.const 0)
  have wC := comAndWord_execCut_concreteWitness computable_linCap comAndRealNetPort
    comAndWordExecCutSource_eligible_dummy
  have hlt : (linCap 8 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 8 < (16 : ℝ≥0)⁻¹ := by
    dsimp only [linCap]
    norm_num
  exact ⟨comAndWord_execCut_concreteEmulates computable_linCap control,
    comAndWord_execCut_concreteEmulates (.const 0) control,
    fun ⟨_, _, hrt, _⟩ => Computational.not_withinEnvControlTime_zero_states hrt,
    ⟨budget, hpoly, fun κ =>
      let ht := ⟨hcost, hle κ, hrun κ⟩
      ⟨ht, wC.carry κ (budget κ) C Z unaryDraw ht, wC.bound κ (budget κ) C Z unaryDraw ht⟩,
      (wC.bound 8 (budget 8) C Z unaryDraw ⟨hcost, hle 8, hrun 8⟩).trans_lt hlt⟩⟩

/-- Stateful adversary returning its previously stored word and saving the encoded network reply to
a fixed query `q` across activations (strict PPT and `AdversaryRequestCostBounded`, yet failing
`SteadyAdversaryAdmissible` whenever the reply type is infinite). -/
private def stashAdv {Q R : Type} (net : WordPort Q R) (q : Q) :
    Adversary 2 (List Bool) (List Bool) Q R := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, net.reply r)) <$> queryNet q }

private theorem stashAdv_isPPT {Q R : Type} (net : WordPort Q R) (q : Q) :
    (stashAdv net q).IsPPT net bitsPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net bitsPort).Channel)
    encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := 2)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg) (query := fun _ => q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by
      unfold EArg encHandlerCall
      fun_prop)
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun _ => ?_
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hbound.comp
              (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
            preserve := fun p _ _ y hy => ?_ }⟩
  · dsimp only [wordHandle, stashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · dsimp only [wordHandle, stashAdv, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q hr
    have hb := hle p q u
    rw [List.take_of_length_le hu] at hb
    exact hb.trans (Nat.le_add_left _ _)

private theorem stashAdv_cost {Q R : Type} (net : WordPort Q R) (q : Q) :
    AdversaryRequestCostBounded net bitsPort (stashAdv net q) :=
  ⟨fun _ _ => (net.query q).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_stashAdv {Q R : Type} (net : WordPort Q R) (q : Q) {r : ℕ → R}
    (hr : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net bitsPort (stashAdv net q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (stashAdv net q 0 ∅).State := ([] : List Bool)
  let st (k : ℕ) : (stashAdv net q 0 ∅).State := net.reply (r k)
  let req : (WordInterface.net bitsPort).Channel × List Bool := ((), [])
  let L := ((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []
  have hfin : {w : List Bool | w.length ≤ L}.Finite :=
    ((Finset.range (L + 1)).finite_toSet.biUnion fun n _ =>
      Set.finite_range fun f : Fin n → Bool => List.ofFn f).subset fun w hw =>
      Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))
        ⟨fun i => w[i.val], List.ext_getElem (by simp) fun _ _ _ => by simp⟩
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun a b h => hr (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_) hfin
  let lim := (net.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle (stashAdv net q) (WordInterface.net net) (WordInterface.net bitsPort)
        cert.codec ⟨0, lim, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [stashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net net).mem_support_lowerWith_query q (r k) lim le_rfl, rfl⟩
  exact (cert.preserve ⟨0, lim, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ lim []) _)

/-- Minimal-hypothesis non-steady adversary and super-polynomial `expCap κ = 2 ^ κ` check:
`stashAdv` fails `SteadyAdversaryAdmissible` and `comAndWordExecCutSource` eligibility, and `expCap`
fails `PolynomiallyBounded`, yet ideal `ExecCap`, `RuntimeBudget` concrete emulation (for
eligible adversaries), and both closed `IsPPT` output laws hold across every `C`. -/
private example (C : Finset (Fin 2)) :
    let q₀ : RealQ := .inl ((0 : Fin 2), .queryCommit 0)
    let A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR
      (List Bool) (List Bool) := stashAdv comAndRealNetPort q₀
    let Z := scaleEnv (R := List Bool) bitsCtrl
    ¬ PolynomiallyBounded expCap ∧
      ¬ SteadyAdversaryAdmissible comAndRealNetPort bitsPort A ∧
      ¬ (comAndWordExecCutSource bitsPort).Eligible bitsPort A ∧
      Computational.ExecCap hcomAndPartyPort hcomAndBackPort bitsPort
        (fHComAndWord expCap).toProtocol (compSim (comAndSimWord expCap) A) C Z ∧
      IsPPT encBool (fun κ z =>
        exec (fHComAndWord expCap).toProtocol (compSim (comAndSimWord expCap) A) C Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (fHComAnd expCap).toProtocol (compSim (comAndSimWord expCap) A) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (comAndWordProtocol expCap) A C Z κ z) ∧
      Computational.ConcreteEmulates (comAndWordExecCutRuntimeSource bitsPort)
        (comAndWordExecCutRuntimeTarget expCap bitsPort) (comAndWordProtocol expCap)
        (fHComAndWord expCap).toProtocol (fun _ b => b)
        (fun κ _ => (expCap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  intro q₀ A Z
  have hexp : ComputableInPolyTime expCap encUnary encNat := .binary_two_pow
  have hnotPoly : ¬ PolynomiallyBounded expCap := fun hp => by
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hp
    obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
      (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
    have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
    exact absurd (hcd κ) (not_le.mpr hκ)
  have hA := stashAdv_isPPT comAndRealNetPort q₀
  have hAc := stashAdv_cost comAndRealNetPort q₀
  have hns : ¬ SteadyAdversaryAdmissible comAndRealNetPort bitsPort A :=
    not_steady_stashAdv comAndRealNetPort q₀ (r := fun k => .inl (some (.committed k)))
      fun _ _ h => by simpa using h
  have hZ := scaleEnv_isPPT bitsPort computable_bitsCtrl
  have hcost := scaleEnv_cost bitsPort computable_bitsCtrl
  have hI := isPPT_ideal_exec_comAndWord_execCut hexp bitsPort hA hAc C hZ hcost
  exact ⟨hnotPoly, hns, fun h => hns h.2,
    execCap_fHComAndWord_compSim_of_cost expCap (comAndSimWord_isPPT hexp)
      (steadyAdversaryAdmissible_comAndSimWord hexp).requestCostBounded hA hAc C Z hcost,
    hI, hI.congr fun κ z => eval_exec_fHComAndWord_eq expCap _ C Z κ z,
    isPPT_real_exec_comAndWord_execCut hexp bitsPort hA hAc C hZ hcost,
    comAndWord_execCut_concreteEmulates hexp bitsPort⟩

/-- Capacity-independent ideal-side `ProtocolCap` and `ExecCap` checks for arbitrary `cap : ℕ → ℕ`
(including doubly exponential `2 ^ (2 ^ κ)`), with non-steady simulator `S` and non-steady outer
adversary `A` (neither satisfying `SteadyAdversaryAdmissible`). -/
private example (cap : ℕ → ℕ) (C : Finset (Fin 2)) :
    let qI : IdealQ := .inl ((0 : Fin 2), .queryCommit 0)
    let S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (List Bool) (List Bool) := stashAdv comAndIdealNetPort qI
    let A : Adversary 2 (List Bool) (List Bool) (List Bool) (List Bool) := stashAdv bitsPort []
    let DI := dummyAdversary 2 IdealQ IdealR
    let ZI := scaleEnv (R := IdealR) idealCtrl
    let Zb := scaleEnv (R := List Bool) bitsCtrl
    ¬ SteadyAdversaryAdmissible comAndIdealNetPort bitsPort S ∧
      ¬ SteadyAdversaryAdmissible bitsPort bitsPort A ∧
      Computational.ProtocolCap hcomAndPartyPort hcomAndBackPort
        (fHComAnd cap).toProtocol DI C ZI ∧
      Computational.ProtocolCap hcomAndPartyPort hcomAndBackPort
        (fHComAndWord cap).toProtocol DI C ZI ∧
      Computational.ExecCap hcomAndPartyPort hcomAndBackPort bitsPort
        (fHComAndWord cap).toProtocol S C Zb ∧
      Computational.ExecCap hcomAndPartyPort hcomAndBackPort bitsPort
        (fHComAndWord cap).toProtocol (compSim S A) C Zb ∧
      Computational.ExecCap hcomAndPartyPort hcomAndBackPort bitsPort
        (fHComAndWord fun κ => 2 ^ (2 ^ κ)).toProtocol (compSim S A) C Zb := by
  intro qI S A DI ZI Zb
  have hZI : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomAndPartyPort comAndIdealNetPort).requestCost
        (absorbAdversary C DI ZI κ z) (B (κ, z)) := by
    simpa only [DI, absorbAdversary_dummy] using
      scaleEnv_cost comAndIdealNetPort computable_idealCtrl
  have hZb := scaleEnv_cost bitsPort computable_bitsCtrl
  exact ⟨not_steady_stashAdv comAndIdealNetPort qI (r := fun k => .inl (some (.committed k)))
      fun _ _ h => by simpa using h,
    not_steady_stashAdv bitsPort [] (r := fun k => List.replicate k true)
      fun a b h => by simpa using congrArg List.length h,
    protocolCap_fHComAnd_of_cost cap C ZI hZI,
    protocolCap_fHComAndWord_of_cost cap C ZI hZI,
    execCap_fHComAndWord_of_cost cap (stashAdv_isPPT _ qI) (stashAdv_cost _ qI) C Zb hZb,
    execCap_fHComAndWord_compSim_of_cost cap (stashAdv_isPPT _ qI) (stashAdv_cost _ qI)
      (stashAdv_isPPT _ []) (stashAdv_cost _ []) C Zb hZb,
    execCap_fHComAndWord_compSim_of_cost _ (stashAdv_isPPT _ qI) (stashAdv_cost _ qI)
      (stashAdv_isPPT _ []) (stashAdv_cost _ []) C Zb hZb⟩

/-- `#10521` echo-doubling separation across every static corruption set `C`: `doublingAdv` is
eligible and `feedbackEnv` is admitted by uncapped `comAndSource`, `comAndTarget`, and
`comAndRuntimeSource`, yet rejected by `comAndWordExecCutTarget`, `comAndWordExecCutSource`,
`comAndWordExecCutRuntimeSource`, and `comAndWordExecCutRuntimeTarget`, and no `Witness` carries
`compSim (comAndSimWord linCap) doublingAdv` from uncapped `comAndSource` to
`comAndWordExecCutTarget`. -/
private example (C : Finset (Fin 2)) :
    let A := doublingAdv (In := HComAndInput) (Out := HComAndOutput) ComAndFullNetQ ComAndFullNetR
    let S := compSim (comAndSimWord linCap) A
    (comAndWordExecCutSource bitsPort).Eligible bitsPort A ∧
      (comAndSource bitsPort).Tests hcomAndPartyPort bitsPort A C feedbackEnv ∧
      Computational.Witness hcomAndPartyPort bitsPort (comAndSource bitsPort)
        (comAndTarget (List Bool) (List Bool))
        (comAndWordProtocol linCap) (fHComAndWord linCap).toProtocol A S ∧
      (comAndTarget (List Bool) (List Bool)).Tests hcomAndPartyPort bitsPort S C feedbackEnv ∧
      ¬ Computational.AdversaryCap hcomAndPartyPort comAndIdealNetPort bitsPort S C feedbackEnv ∧
      ¬ (comAndWordExecCutTarget linCap bitsPort).Tests hcomAndPartyPort bitsPort S C feedbackEnv ∧
      ¬ (comAndWordExecCutSource bitsPort).Tests hcomAndPartyPort bitsPort A C feedbackEnv ∧
      ¬ Computational.Witness hcomAndPartyPort bitsPort (comAndSource bitsPort)
        (comAndWordExecCutTarget linCap bitsPort)
        (comAndWordProtocol linCap) (fHComAndWord linCap).toProtocol A S ∧
      (∃ b : Computational.RuntimeBudget,
        (comAndRuntimeSource bitsPort).tester 0 b A C feedbackEnv unaryDraw ∧
        ¬ (comAndWordExecCutRuntimeSource bitsPort).tester 0 b A C feedbackEnv unaryDraw ∧
        ¬ (comAndWordExecCutRuntimeTarget linCap bitsPort).tester 0 b S C
          feedbackEnv unaryDraw) := by
  intro A S
  have hA : (comAndWordExecCutSource bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv_isPPT comAndRealNetPort, doublingAdv_steady comAndRealNetPort⟩
  have hfb : (feedbackEnv (In := HComAndInput) (Out := HComAndOutput)).IsPPT
      hcomAndPartyPort bitsPort := feedbackEnv_isPPT
  have hnoCap : ¬ Computational.AdversaryCap hcomAndPartyPort comAndIdealNetPort bitsPort
      S C feedbackEnv :=
    not_adversaryCap_feedbackEnv C fun _ w ⟨_, s₂⟩ => ⟨(PUnit.unit, s₂), by
      simp only [S, A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom]
      rfl⟩
  have hrejT : ¬ (comAndWordExecCutTarget linCap bitsPort).Tests hcomAndPartyPort bitsPort
      S C feedbackEnv := fun h =>
    hnoCap ((Computational.Profile.tests_execCut_iff hcomAndPartyPort hcomAndBackPort bitsPort
      (fHComAndWord linCap).toProtocol S C feedbackEnv).mp h).2.1
  have hrejS : ¬ (comAndWordExecCutSource bitsPort).Tests hcomAndPartyPort bitsPort
      A C feedbackEnv := fun h =>
    hrejT ((comAndWord_execCut_admissible_witness computable_linCap poly_linCap bitsPort hA).carry
      C feedbackEnv h)
  obtain ⟨budget, _, hle, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hfb unaryDraw_isPPT (fun _ => 0) (.const 0)
  exact ⟨hA, ⟨hfb, trivial⟩, comAndWordWitness computable_linCap poly_linCap bitsPort hA,
    ⟨hfb, trivial⟩, hnoCap, hrejT, hrejS, fun w => hrejT (w.carry C feedbackEnv ⟨hfb, trivial⟩),
    ⟨budget 0, ⟨trivial, hle 0, hrun 0⟩, fun h => hrejS ⟨hfb, h.1⟩, fun h => hnoCap h.1.1⟩⟩

/-- `fHComAndWord linCap` is not globally `Machine.IsReplyBounded` (proved without unfolding
`fHComAndWord`, via `eval_exec_fHComAndWord_eq` and an echoing `queryOpen` of length
`bound ⟨0, 0, ∅⟩ + 1`), confirming why `comAndWordExecCutTarget` retains `ProtocolCap`. -/
private example :
    ¬ Machine.IsReplyBounded (fHComAndWord linCap).toProtocol WordInterface.empty
      (WordInterface.protocol hcomAndPartyPort hcomAndBackPort) := by
  intro hRB
  obtain ⟨bound, _, hbound⟩ := hRB.routeCorrupt
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let ids : List ℕ := List.replicate (bound p + 1) 0
  let v : Bool := xorBits (Function.update (fun _ => none) 0 (some false)) ids
  let bq : HComAndBackdoor := .hcom ⟨0, .queryOpen ids⟩
  let qOpen : (Fin 2 × HComAndInput) ⊕ IdealQ := .inr (.inr bq)
  let env : Environment 2 HComAndInput HComAndOutput IdealQ IdealR := fun _ _ =>
    ProbOracleComp.query (.inl ((0 : Fin 2), .commit 0 false)) >>= fun _ =>
      ProbOracleComp.query (.inl ((0 : Fin 2), .openLin ids)) >>= fun _ =>
        ProbOracleComp.query qOpen >>= fun r => pure (decide (r = .inr (some (.openedLin ids v))))
  have hall : ids.all (fun id => (Function.update (fun _ : ℕ => (none : Option Bool)) 0
      (some false) id).isSome) = true :=
    List.all_eq_true.mpr fun _ hx => by simp [List.eq_of_mem_replicate hx]
  have htrue : (exec (fHComAnd linCap).toProtocol (dummyAdversary 2 IdealQ IdealR) ∅ env 0
      []).eval = PMF.pure true := by
    let M := corruptRouter ∅ ((fHComAnd linCap).toProtocol 0 ∅)
    let s₀ := HComAndState.init (linCap 0)
    let s₁ := (s₀.stepInput 0 (.commit 0 false)).2
    let s₂ := (s₁.stepInput 0 (.openLin ids)).2
    have hinit : (corruptRouter ∅ ((fHComAnd linCap).toProtocol 0 ∅)).init.eval = PMF.pure s₀ := by
      simp [corruptRouter, IdealFunctionality.toProtocol, fHComAnd, s₀]
    have h3 : (s₂.stepBackdoor bq).1 = some (.openedLin ids v) := by
      simp [bq, s₂, s₁, s₀, v, HComAndState.init, HCom2State.init, HComAndState.stepInput,
        HComAndState.stepBackdoor, HCom2State.stepInput, HCom2State.stepBackdoor,
        HComState.stepSender, HComState.stepBackdoor, HComState.allCommitted, linCap, hall,
        HComOutput.toAnd]
    have hin (s : HComAndState) (x : HComAndInput) : Machine.closeEval
        ((M.handle (.inl (0, x))).run s) = PMF.pure ((s.stepInput 0 x).1, (s.stepInput 0 x).2) := by
      simp [M, corruptRouter, IdealFunctionality.toProtocol, fHComAnd, StateT.run]
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hinit]
    refine (PMF.pure_bind s₀ _).trans ((congrArg (PMF.map Prod.fst)
      (show _ = PMF.pure (true, ((s₂.stepBackdoor bq).2 : M.State)) from ?_)).trans (by simp))
    refine Eq.trans (Machine.closeEval_runFrom_query_pure M (.inl (0, .commit 0 false)) s₀ _ s₁ _
      (hin s₀ _)) ?_
    refine Eq.trans (Machine.closeEval_runFrom_query_pure M (.inl (0, .openLin ids)) s₁ _ s₂ _
      (hin s₁ _)) ?_
    refine Eq.trans (Machine.closeEval_runFrom_query_pure M qOpen s₂ (.inr (s₂.stepBackdoor bq).1)
      (s₂.stepBackdoor bq).2 _ (by
        simp [M, corruptRouter, IdealFunctionality.toProtocol, fHComAnd, StateT.run, Functor.map,
          StateT.map, qOpen])) ?_
    refine (congrArg Machine.closeEval (M.runFrom_pure _ _)).trans ?_
    simp only [Machine.closeEval_pure, h3, decide_true]
    rfl
  have hmem : true ∈ ((corruptRouter ∅ ((fHComAndWord linCap).toProtocol 0 ∅)).run
      (env 0 [])).eval.support := by
    rw [← exec_dummyAdversary, eval_exec_fHComAndWord_eq, htrue, PMF.mem_support_pure_iff]
  simp only [Machine.eval_run_eq_bind_closeEval, Machine.closeEval_runFrom, env,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hmem
  rcases hmem with ⟨_, _, ⟨_, _⟩, ⟨⟨_, _⟩, _, ⟨_, s₂⟩, _, ⟨r, s₃⟩, hr, ⟨⟩⟩, hfst⟩
  obtain rfl := of_decide_eq_true hfst
  have hle := hbound p qOpen s₂ (_, s₃) (mem_support_lowerWith_empty_of_mem_closeProgram 0 _ hr)
  have hlen : bound p + 1 ≤ (encList encNat ids).length :=
    (show bound p + 1 = ids.length by simp [ids]) ▸ length_le_length_encList encNat ids
  have hout : (encList encNat ids).length ≤
      (true :: encSilentOption encHComAndOutput (some (.openedLin ids v))).length := by
    enc_len [encSilentOption_some, encHComAndOutput_apply, encHComAndOutput_toSum]
  change (true :: encSilentOption encHComAndOutput (some (.openedLin ids v))).length ≤ _ at hle
  omega

/-- Non-vacuity refutation: a broken protocol that answers every party query with `some .aborted`
does not emulate `(fHComAndWord linCap).toProtocol` from `comAndWordExecCutSource` into
`comAndWordExecCutTarget`. -/
private example :
    let broken : Protocol 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR := fun _ _ =>
      { State := Unit
        init := pure ()
        handle := fun
          | .inl _ => pure (some .aborted)
          | .inr _ => pure (.inl .ack) }
    ¬ Computational.EmulatesOn hcomAndPartyPort comAndRealNetPort
      (comAndWordExecCutSource comAndRealNetPort)
      (comAndWordExecCutTarget linCap comAndRealNetPort)
      broken (fHComAndWord linCap).toProtocol := by
  intro broken hem
  obtain ⟨S, w⟩ := hem _ comAndWordExecCutSource_eligible_dummy
  let poll : Environment 2 HComAndInput HComAndOutput RealQ RealR := fun _ _ => do
    let r ← ProbOracleComp.query (spec := execSpec 2 HComAndInput HComAndOutput RealQ RealR)
      (.inl ((1 : Fin 2), .queryCommit 0))
    pure r.isSome
  have hpollPPT : poll.IsPPT hcomAndPartyPort comAndRealNetPort := by
    let iE := WordInterface.exec hcomAndPartyPort comAndRealNetPort
    have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
      (ComputableInPolyTime.const (hcomAndPartyPort.query ((1 : Fin 2), .queryCommit 0)))
      (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by
        fun_prop)
    have _ := hcomAndPartyPort.replyDecoder.computableInPolyTime
    exact (hq.map (f := fun u => (hcomAndPartyPort.replyDecoder.decode u).isSome)
      (by realize_ppt)).congr fun _ _ o t =>
        congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
          simp only [poll, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
            map_eq_bind_pure_comp, Function.comp_def, iE, WordInterface.exec,
            WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.elim_inl]
          rfl)
  have hpollCost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomAndPartyPort comAndRealNetPort).requestCost
        (poll κ z) (B (κ, z)) :=
    ⟨fun _ => (hcomAndPartyPort.query ((1 : Fin 2), .queryCommit 0)).length + 1 + 0,
      .const _, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  have hreal (κ : ℕ) (z : List Bool) :
      (exec broken (dummyAdversary 2 RealQ RealR) ∅ poll κ z).eval = PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    simp [corruptRouter, broken, poll, StateT.run_pure]
  have hideal (κ : ℕ) (z : List Bool) :
      (exec (fHComAndWord linCap).toProtocol S ∅ poll κ z).eval = PMF.pure false := by
    have hinit : (execMachine (fHComAnd linCap).toProtocol S κ ∅).init.eval =
        (S κ ∅).init.eval.bind fun a => PMF.pure (a, HComAndState.init (linCap κ)) := by
      simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fHComAnd, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind]
    rw [eval_exec_fHComAndWord_eq, exec, Machine.eval_run_eq_bind_closeEval, hinit]
    refine (PMF.bind_bind _ _ _).trans ((PMF.bind_congr_on_support _ _ _ fun sA _ =>
      (PMF.pure_bind (sA, HComAndState.init (linCap κ)) _).trans ?_).trans (PMF.bind_const _ _))
    simp [poll, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fHComAnd, HComAndState.init, HCom2State.init,
      HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver, StateT.run,
      StateT.lift, Machine.liftRightProgram, Equiv.prodAssoc, DFunLike.coe, EquivLike.coe]
  exact UCMaliciousGMW2CircuitFamilyOfBitOT.not_close_of_eval hreal hideal
    (w.close ∅ poll ⟨hpollPPT, hpollCost⟩)

end CslibFrontierTests.Crypto.UCComAndWordExecCut

/-!
## Multi-party commitment over broadcast and bit OT (`#1212`, `#10521`)

Covers `MultiHComWordOfBCBitOT` and its `ExecCut` companion:
* port round trips for the scheduling network, the broadcast slot, and a bit-OT slot;
* the slot-`0`-generic lemmas at a slot-`0` protocol other than the ideal broadcast;
* explicit error values at `κ = 20` for two and three parties, and exact simulation at `n = 0`,
  `C = ∅`, and `C = Finset.univ`;
* an interactive `(κ, z)`-dependent environment that satisfies all hypotheses of the
  execution-capped results for `n = 1, 2, 3` and every corruption set;
* a non-steady adversary that the source rejects while both execution caps and both strict-PPT
  output laws still hold;
* a test that the uncapped profiles accept and the execution-capped ones reject;
* a broken protocol that refutes the emulation statement.
-/

namespace CslibFrontierTests.Crypto.UCMultiHComWordOfBCBitOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC Cslib.Encoding
open Cslib.Probability Turing.MultiTapeTM UCHComExecCutShared
open UCComAndWordExecCut (stashAdv stashAdv_isPPT stashAdv_cost not_steady_stashAdv unaryDraw
  unaryDraw_isPPT bitsCtrl computable_bitsCtrl)
open scoped NNReal

private def mhCap (κ : ℕ) : ℕ := κ + 1

private theorem mhCap_polyTime : ComputableInPolyTime mhCap encUnary encUnary := by
  realize_ppt [mhCap]

-- The protocol and both simulators are computable.
private def proto3 := multiHComWordProtocolOfBCBitOT 3 mhCap
private def sim3 := multiHComWordSimOfBCBitOT 3 mhCap
private def slotSim3 := multiHComPairSlotSimOfBitOT 3 mhCap Unit Unit

private abbrev RQ := MultiHComOfBCBitOTRealQ
private abbrev RR := MultiHComOfBCBitOTRealR

/-- Sends the bit `b` in broadcast session `⟨0, i⟩` of slot `0`, as corrupted sender `i`. -/
private def bcSend {n : ℕ} (i : Fin n) (b : Bool) : RQ n :=
  .inr (.sub 0 (.inr (⟨0, i⟩, .corruptBroadcast (some [b]))))

/-- Starts the committer setup of the bit-OT commitment protocol in session `0` of pair `{a, b}`. -/
private def otStart {n : ℕ} (a b : Fin n) (h : a ≠ b := by decide) : RQ n :=
  .inr (.sub (findPair a b h).succ (.inr (.sub 0 (.inr (.outer .startCommitterSetup)))))

/-- Queries to the scheduling network, to the broadcast slot, and to a bit-OT slot survive the port
round trip, also at `n = 1`, where only slot `0` exists. -/
private example :
    (multiHComOfBCBitOTRealNetPort 1).queryDecoder.decode
        ((multiHComOfBCBitOTRealNetPort 1).query (.inr (.outer (.step (.abort 0))))) =
        .inr (.outer (.step (.abort 0))) ∧
      (multiHComOfBCBitOTRealNetPort 1).queryDecoder.decode
        ((multiHComOfBCBitOTRealNetPort 1).query (bcSend 0 true)) = bcSend 0 true ∧
      (multiHComOfBCBitOTRealNetPort 3).queryDecoder.decode
        ((multiHComOfBCBitOTRealNetPort 3).query (otStart 1 2)) = otStart 1 2 :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _⟩

/-- Every query and reply on the backdoor port of every slot survives the round trip. -/
private example (j : Fin (pairCount 3 + 1)) (q : MultiHComOfBCBitOTSubBackQ 3 j)
    (r : MultiHComOfBCBitOTSubBackR 3 j) :
    (multiHComOfBCBitOTSubBackPort 3 j).queryDecoder.decode
        ((multiHComOfBCBitOTSubBackPort 3 j).query q) = q ∧
      (multiHComOfBCBitOTSubBackPort 3 j).replyDecoder.decode
        ((multiHComOfBCBitOTSubBackPort 3 j).reply r) = r :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _⟩

/-! ### Error bounds -/

/-- The number of crossing pairs, computed for three parties and compared with the formula. -/
private example :
    (Finset.univ.filter fun e : Fin (pairCount 3) =>
        ¬(pair0 e ∈ ({1} : Finset (Fin 3)) ↔ pair1 e ∈ ({1} : Finset (Fin 3)))).card = 2 ∧
      (∀ C : Finset (Fin 3), C.card * (3 - C.card) ≤ 2) ∧
      ∀ κ, multiHComErr 3 mhCap {1} κ + ((2 * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ κ ≤ multiHComWordOfBitOTErr 3 mhCap κ :=
  ⟨card_crossing_pairs_eq {1}, by decide,
    fun κ => multiHComErr_add_crossing_le_global 3 mhCap {1} κ⟩

/-- The slot-`0`-generic lemmas apply to an arbitrary protocol in slot `0`. The replacement is exact
when both endpoints of every pair have the same corruption status, and costs at most `80 / 2 ^ 20`
at `κ = 20` for two parties. A single honest pair costs nothing. -/
private example (π₂ : Protocol 2 (MultiBCInput 2) (BroadcastOutput (List Bool)) Unit Unit)
    (π₃ : Protocol 3 (MultiBCInput 3) (BroadcastOutput (List Bool)) Unit Unit)
    (Z₂) (Z₃) (D) (z : List Bool) :
    advantage
        (composeHetFamily (multiHComHybridWordOfBC 2 mhCap) (singleSlotProto
          (SubIn := MultiHComBCSubIn 2) (SubOut := MultiHComBCSubOut 2) π₂
          (multiHComPairSubsOfBitOT 2 mhCap)))
        (composeHetFamily (multiHComHybridWordOfBC 2 mhCap) (singleSlotProto
          (SubIn := MultiHComBCSubIn 2) (SubOut := MultiHComBCSubOut 2) π₂
          (multiHComPairSubsWord 2 mhCap)))
        (dummyAdversary 2 _ _) (multiHComPairSlotSimOfBitOT 2 mhCap Unit Unit) {0} Z₂ 20 z ≤
        80 / 2 ^ 20 ∧
      advantage
        (composeHetFamily (multiHComHybridWordOfBC 3 mhCap) (singleSlotProto
          (SubIn := MultiHComBCSubIn 3) (SubOut := MultiHComBCSubOut 3) π₃
          (multiHComPairSubsOfBitOT 3 mhCap)))
        (composeHetFamily (multiHComHybridWordOfBC 3 mhCap) (singleSlotProto
          (SubIn := MultiHComBCSubIn 3) (SubOut := MultiHComBCSubOut 3) π₃
          (multiHComPairSubsWord 3 mhCap)))
        (dummyAdversary 3 _ _) slotSim3 Finset.univ Z₃ 20 z = 0 ∧
      advantage (multiHComPairSubsOfBitOT 3 mhCap (findPair 1 2 (by decide)))
        (multiHComPairSubsWord 3 mhCap (findPair 1 2 (by decide))) (dummyAdversary 3 _ _)
        (multiHComPairSimOfBitOT 3 mhCap (findPair 1 2 (by decide))) {0} D 20 z = 0 := by
  refine ⟨(advantage_composeHetFamily_multiHComPairSubsOfBitOT_le mhCap π₂ {0} Z₂ 20 z).trans ?_,
    nonpos_iff_eq_zero.mp ((advantage_composeHetFamily_multiHComPairSubsOfBitOT_le mhCap π₃
      Finset.univ Z₃ 20 z).trans_eq (by simp)),
    nonpos_iff_eq_zero.mp ((advantage_multiHComPairOfBitOT_le mhCap {0} _ D 20 z).trans_eq
      (ite_eq_right (by decide)))⟩
  norm_num

/-- The certificates of the slot-`0`-generic lemmas, for a steady simulator over an arbitrary
slot-`0` port and for the broadcast functionality with longer payloads in slot `0`. -/
private example {NQ₀ NR₀ : Type} (back₀ : WordPort NQ₀ NR₀) :=
  And.intro (steadyAdversaryAdmissible_multiHComPairSlotSimOfBitOT 3 mhCap_polyTime back₀)
    (isPPT_composeHetFamily_multiHComPairSubsOfBitOT 1 mhCap_polyTime
      (multiHComBCSubFamily_isPPT 1 (cap := fun _ => 5) (.const 5) 0))

/-- Explicit pointwise bounds at `κ = 20`. For `n = 2`, `C = {0}` only the single crossing pair
contributes; for `n = 3`, `C = {0}` both error terms do, and for `C = {0, 1}`, beyond the
honest-majority threshold, only the two crossing pairs do. -/
private example {Q R : Type} (z : List Bool)
    (A₂ : ExecAdversary 2 (MultiHComInput 2) (MultiHComOutput 2)
      (MultiHComOfBCBitOTCompNetQ 2) (MultiHComOfBCBitOTCompNetR 2) Q R)
    (Z₂ : Environment 2 (MultiHComInput 2) (MultiHComOutput 2) Q R)
    (A₃ : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComOfBCBitOTCompNetQ 3) (MultiHComOfBCBitOTCompNetR 3) Q R)
    (Z₃ : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) Q R) :
    advantage (multiHComWordProtocolOfBCBitOT 2 mhCap) (fMultiHComWord 2 mhCap).toProtocol A₂
        (compSim (multiHComWordSimOfBCBitOT 2 mhCap) A₂) {0} Z₂ 20 z ≤ 80 / 2 ^ 20 ∧
      advantage proto3 (fMultiHComWord 3 mhCap).toProtocol A₃ (compSim sim3 A₃) {0} Z₃ 20 z ≤
        341 / 2 ^ 21 ∧
      advantage proto3 (fMultiHComWord 3 mhCap).toProtocol A₃ (compSim sim3 A₃) {0, 1} Z₃ 20 z ≤
        160 / 2 ^ 20 := by
  refine ⟨(advantage_multiHComWordOfBCBitOT_compSim_le mhCap A₂ {0} Z₂ 20 z).trans ?_,
    (advantage_multiHComWordOfBCBitOT_compSim_le mhCap A₃ {0} Z₃ 20 z).trans ?_,
    (advantage_multiHComWordOfBCBitOT_compSim_le mhCap A₃ {0, 1} Z₃ 20 z).trans ?_⟩
  · rw [multiHComErr_of_le_two le_rfl]
    norm_num
  · have hc : (Finset.univ \ ({0} : Finset (Fin 3))).card = 2 := by decide
    simp only [multiHComErr, hc, Finset.card_singleton, mhCap]
    norm_num
  · have hc : (Finset.univ \ ({0, 1} : Finset (Fin 3))).card = 1 := by decide
    have hc' : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    simp only [multiHComErr, hc, hc', mhCap]
    norm_num

/-- Exact simulation at `n = 0`, and for `C = ∅` and `C = Finset.univ` at `n = 3`. -/
private example (κ : ℕ) (z : List Bool)
    (Z₀ : Environment 0 (MultiHComInput 0) (MultiHComOutput 0) (RQ 0) (RR 0))
    (Z₃ : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) (RQ 3) (RR 3)) :=
  And.intro (eval_exec_multiHComWordOfBCBitOT_dummy_eq mhCap (.inl rfl) Z₀ κ z) <|
    And.intro (eval_exec_multiHComWordOfBCBitOT_dummy_eq mhCap (.inl rfl) Z₃ κ z)
      (eval_exec_multiHComWordOfBCBitOT_dummy_eq mhCap (.inr rfl) Z₃ κ z)

/-! ### A `(κ, z)`-dependent interactive environment -/

/-- Party `i` asks whether slot `κ` of party `j` is committed. -/
private def probeEnv (n : ℕ) (i j : Fin n) {Q R : Type} :
    Environment n (MultiHComInput n) (MultiHComOutput n) Q R := fun κ _ =>
  queryParty i (.queryCommit j κ) >>= fun r => pure r.isSome

/-- Party `i` commits to the bit `z.headD false` at slot `κ`, the adversary receives the control
queries `mk κ z`, `q₁`, and `q₂`, and `probeEnv n i i` decides the output. -/
private def commitProbeEnv (n : ℕ) (i : Fin n) {Q R : Type} (mk : ℕ → List Bool → Q) (q₁ q₂ : Q) :
    Environment n (MultiHComInput n) (MultiHComOutput n) Q R := fun κ z =>
  queryParty i (.commit κ (z.headD false)) >>= fun _ =>
    queryAdv (mk κ z) >>= fun _ =>
      queryAdv q₁ >>= fun _ =>
        queryAdv q₂ >>= fun _ => probeEnv n i i κ z

private theorem computable_queries (n : ℕ) [NeZero n] (i j : Fin n) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {z : α → List Bool}
    (hκ : ComputableInPolyTime κ enc encUnary) (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime
        (fun a => (multiHComPartyPort n).query (i, .commit (κ a) ((z a).headD false)))
        enc encBits ∧
      ComputableInPolyTime (fun a => (multiHComPartyPort n).query (i, .queryCommit j (κ a)))
        enc encBits := by
  have hi := ComputableInPolyTime.const (encIn := enc) (encOut := encFinEnum (Fin n)) i
  have hκ' := ComputableInPolyTime.unary_to_binary.comp hκ
  exact ⟨(hi.prod (computable_multiHComInput_commit hκ'
      ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        hz))).encoding_comp,
    (hi.prod (computable_multiHComInput_queryCommit (.const j) hκ')).encoding_comp⟩

private theorem isPPT_probeEnv (n : ℕ) [NeZero n] (i j : Fin n) {Q R : Type}
    (port : WordPort Q R) : (probeEnv n i j).IsPPT (multiHComPartyPort n) port := by
  let iface := WordInterface.exec (multiHComPartyPort n) port
  have hprobe := (computable_queries n i j
    (show ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary by
      realize_ppt)
    (show ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits by realize_ppt)).2
  have _ := (multiHComPartyPort n).replyDecoder.computableInPolyTime
  exact (iface.isOraclePPTOn_lowerWith_queryBind
    (q := fun e : EnvParam => Sum.inl (i, .queryCommit j e.secParam))
    (k := fun _ w => pure ((multiHComPartyPort n).replyDecoder.decode w).isSome)
    (.const (encOut := encFinite iface.Channel) (.inl ())) hprobe (by realize_ppt)
    (iface.isOraclePPTOn_lowerWith_pure (by realize_ppt))).of_eq fun e =>
      congrArg (ProbOracleComp.lowerWith iface e.replyBound) <| bind_congr fun r =>
        congrArg (fun r' : Option (MultiHComOutput n) => pure r'.isSome)
          ((multiHComPartyPort n).replyDecoder.decode_enc r)

private theorem hasPolyRequestCost_probeEnv (n : ℕ) [NeZero n] (i j : Fin n) {Q R : Type}
    (port : WordPort Q R) : HasPolyRequestCost (multiHComPartyPort n) port (probeEnv n i j) := by
  have _ := (computable_queries n i j
    (ComputableInPolyTime.fst encUnary encBits) (.snd encUnary encBits)).2
  exact ⟨fun p => ((multiHComPartyPort n).query (i, .queryCommit j p.1)).length + 1 + 0,
    by realize_ppt, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

section CommitProbe

variable (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type} (port : WordPort Q R)
  {mk : ℕ → List Bool → Q} (q₁ q₂ : Q)
  (hmk : ComputableInPolyTime (fun p : ℕ × List Bool => port.query (mk p.1 p.2))
    (encProd encUnary encBits) encBits)

include hmk

private theorem isPPT_commitProbeEnv :
    (commitProbeEnv n i mk q₁ q₂).IsPPT (multiHComPartyPort n) port := by
  let iface := WordInterface.exec (multiHComPartyPort n) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hcommit := (computable_queries n i i
    (show ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary by
      realize_ppt)
    (show ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits by realize_ppt)).1
  have hctrl := hmk.comp (show ComputableInPolyTime (fun e : EnvParam => (e.secParam, e.aux))
    encEnvParam (encProd encUnary encBits) by realize_ppt)
  exact iface.isOraclePPTOn_lowerWith_queryIgnore
    (fun e : EnvParam => Sum.inl (i, .commit e.secParam (e.aux.headD false)))
    (.const (encOut := encFinite iface.Channel) (.inl ())) hcommit hlim
    (iface.isOraclePPTOn_lowerWith_queryIgnore (fun e => Sum.inr (mk e.secParam e.aux))
      (.const (encOut := encFinite iface.Channel) (.inr ())) hctrl hlim
      (iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => Sum.inr q₁)
        (.const (encOut := encFinite iface.Channel) (.inr ())) (.const _) hlim
        (iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => Sum.inr q₂)
          (.const (encOut := encFinite iface.Channel) (.inr ())) (.const _) hlim
          (isPPT_probeEnv n i i port))))

private theorem hasPolyRequestCost_commitProbeEnv :
    HasPolyRequestCost (multiHComPartyPort n) port (commitProbeEnv n i mk q₁ q₂) := by
  obtain ⟨B, hB, hle⟩ := hasPolyRequestCost_probeEnv n i i port
  have _ := (computable_queries n i i
    (ComputableInPolyTime.fst encUnary encBits) (.snd encUnary encBits)).1
  exact ⟨fun p => ((multiHComPartyPort n).query (i, .commit p.1 (p.2.headD false))).length + 1 +
      ((port.query (mk p.1 p.2)).length + 1 +
        ((port.query q₁).length + 1 + ((port.query q₂).length + 1 + B p))),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => hle κ z⟩

end CommitProbe

/-- Commitment to `z.headD false` at slot `κ` on behalf of party `i`, through the adversary. -/
private def realCtrl {n : ℕ} (i : Fin n) (κ : ℕ) (z : List Bool) : RQ n :=
  .inl (i, .commit κ (z.headD false))

private theorem computable_realCtrl (n : ℕ) [NeZero n] (i : Fin n) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => (multiHComOfBCBitOTRealNetPort n).query (realCtrl i p.1 p.2))
      (encProd encUnary encBits) encBits :=
  ComputableInPolyTime.bitsCons (.const false) (computable_queries n i i
    (ComputableInPolyTime.fst encUnary encBits) (.snd encUnary encBits)).1

/-! ### Joint satisfiability of the hypotheses and conclusions -/

/-- All hypotheses of the execution-capped results hold together for `dummyAdversary` and an
interactive environment, for every corruption set, and so do their conclusions: target acceptance,
both execution caps, both closed output laws, negligible advantage of both simulators, and a
polynomial runtime budget at which the concrete bound is below `1`. -/
private theorem execCut_closeout (n : ℕ) [NeZero n] (i : Fin n) (q₂ : RQ n) (C : Finset (Fin n))
    (hlt : multiHComWordOfBitOTErr n mhCap 20 < 1) :
    let party := multiHComPartyPort n
    let port := multiHComOfBCBitOTRealNetPort n
    let D := dummyAdversary n (RQ n) (RR n)
    let S := multiHComWordSimOfBCBitOT n mhCap
    let π := multiHComWordProtocolOfBCBitOT n mhCap
    let φ := (fMultiHComWord n mhCap).toProtocol
    let Z := commitProbeEnv n i (R := RR n) (realCtrl i) (bcSend i true) q₂
    (multiHComOfBCBitOTExecCutSource n port).Tests party port D C Z ∧
      (multiHComExecCutTarget n mhCap port).Tests party port S C Z ∧
      (multiHComExecCutTarget n mhCap port).Tests party port (compSim S D) C Z ∧
      Computational.ExecCap party (multiHComOfBCBitOTCompNetPort n) port π D C Z ∧
      IsPPT encBool (fun κ z => exec φ (compSim S D) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec π D C Z κ z) ∧
      Negligible (fun κ => Game.advantage (Computational.sampled (exec π D C Z) unaryDraw κ)
        (Computational.sampled (exec φ S C Z) unaryDraw κ)) ∧
      Negligible (fun κ => Game.advantage (Computational.sampled (exec π D C Z) unaryDraw κ)
        (Computational.sampled (exec φ (compSim S D) C Z) unaryDraw κ)) ∧
      ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, (multiHComExecCutRuntimeTarget n mhCap port).tester
          κ (budget κ) (compSim S D) C Z unaryDraw) ∧
        Game.advantage (Computational.sampled (exec π D C Z) unaryDraw 20)
          (Computational.sampled (exec φ (compSim S D) C Z) unaryDraw 20) < 1 := by
  intro party port D S π φ Z
  have hD := multiHComOfBCBitOTSource_eligible_dummy n
  have hZ : Z.IsPPT party port := isPPT_commitProbeEnv n i port _ q₂ (computable_realCtrl n i)
  have hcost : HasPolyRequestCost party port Z :=
    hasPolyRequestCost_commitProbeEnv n i port _ q₂ (computable_realCtrl n i)
  have hT : (multiHComOfBCBitOTExecCutSource n port).Tests party port D C Z :=
    ⟨hZ, trivial, hcost⟩
  have hdw := multiHComWordOfBCBitOT_execCut_dummy_witness_of_syncAbort n mhCap_polyTime
  have hgw := multiHComWordOfBCBitOT_execCut_admissible_witness_of_syncAbort n mhCap_polyTime
    port hD
  have hcw := multiHComWordOfBCBitOT_execCut_concreteWitness_of_syncAbort n mhCap_polyTime port hD
  obtain ⟨budget, hbudget, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ unaryDraw_isPPT (fun _ => 0) (.const 0)
  have hB (κ : ℕ) : (multiHComOfBCBitOTExecCutRuntimeSource n port).tester
      κ (budget κ) D C Z unaryDraw := ⟨⟨trivial, hcost⟩, Nat.zero_le _, hrun κ⟩
  exact ⟨hT, hdw.carry C Z hT, hgw.carry C Z hT,
    execCap_multiHComWordProtocolOfBCBitOT_of_cost n mhCap_polyTime hD.1 hD.2.requestCostBounded
      C Z hcost,
    isPPT_ideal_exec_multiHComWordOfBCBitOT_of_cost n mhCap_polyTime hD.1
      hD.2.requestCostBounded C hZ hcost,
    isPPT_real_exec_multiHComWordOfBCBitOT_of_cost n mhCap_polyTime hD.1
      hD.2.requestCostBounded C hZ hcost,
    hdw.close C Z hT unaryDraw unaryDraw_isPPT, hgw.close C Z hT unaryDraw unaryDraw_isPPT,
    budget, hbudget, fun κ => hcw.carry κ (budget κ) C Z unaryDraw (hB κ),
    (hcw.bound 20 (budget 20) C Z unaryDraw (hB 20)).trans_lt hlt⟩

private theorem err_lt_one {n : ℕ} (hn : n * 21 + pairCount n * 160 < 2 ^ 21) :
    multiHComWordOfBitOTErr n mhCap 20 < 1 := by
  have h : multiHComWordOfBitOTErr n mhCap 20 =
      ((n * 21 + pairCount n * 160 : ℕ) : ℝ≥0) / 2 ^ 21 := by
    simp only [multiHComWordOfBitOTErr, mhCap]
    push_cast
    norm_num
    ring
  rw [h, div_lt_one (by positivity)]
  exact_mod_cast hn

-- `n = 1` has no pairs. For `n ≥ 2` the environment drives the broadcast slot and a bit-OT slot.
-- Every corruption set is covered, including a dishonest majority.
private example (C₁ : Finset (Fin 1)) (C₂ : Finset (Fin 2)) (C₃ : Finset (Fin 3)) :=
  And.intro (execCut_closeout 1 0 (bcSend 0 false) C₁ (err_lt_one (by decide))) <|
    And.intro (execCut_closeout 2 0 (otStart 0 1) C₂ (err_lt_one (by decide)))
      (execCut_closeout 3 2 (otStart 0 2) C₃ (err_lt_one (by decide)))

/-- Certificates, and the uncapped witnesses at the same environment, for every corruption set:
negligible advantage, and a runtime budget at which the concrete bound is below `1`. -/
private theorem uncapped_closeout (n : ℕ) [NeZero n] (i : Fin n) (q₂ : RQ n) (C : Finset (Fin n))
    (hlt : multiHComWordOfBitOTErr n mhCap 20 < 1) :
    let party := multiHComPartyPort n
    let port := multiHComOfBCBitOTRealNetPort n
    let D := dummyAdversary n (RQ n) (RR n)
    let S := multiHComWordSimOfBCBitOT n mhCap
    let π := multiHComWordProtocolOfBCBitOT n mhCap
    let φ := (fMultiHComWord n mhCap).toProtocol
    let Z := commitProbeEnv n i (R := RR n) (realCtrl i) (bcSend i true) q₂
    π.IsPPT party (multiHComOfBCBitOTCompNetPort n) ∧
      SteadyAdversaryAdmissible (multiHComIdealNetPort n) port S ∧
      S.IsPPT (multiHComIdealNetPort n) port ∧
      (compSim S D).IsPPT (multiHComIdealNetPort n) port ∧
      Negligible (fun κ => Game.advantage (Computational.sampled (exec π D C Z) unaryDraw κ)
        (Computational.sampled (exec φ S C Z) unaryDraw κ)) ∧
      ∃ b : Computational.RuntimeBudget,
        (multiHComOfBCBitOTRuntimeSource n port).tester 20 b D C Z unaryDraw ∧
        Game.advantage (Computational.sampled (exec π D C Z) unaryDraw 20)
          (Computational.sampled (exec φ (compSim S D) C Z) unaryDraw 20) < 1 := by
  intro party port D S π φ Z
  have hD := multiHComOfBCBitOTSource_eligible_dummy n
  have hZ : Z.IsPPT party port := isPPT_commitProbeEnv n i port _ q₂ (computable_realCtrl n i)
  obtain ⟨budget, _, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ unaryDraw_isPPT (fun _ => 0) (.const 0)
  have hB : (multiHComOfBCBitOTRuntimeSource n port).tester 20 (budget 20) D C Z unaryDraw :=
    ⟨trivial, Nat.zero_le _, hrun 20⟩
  have hdw := multiHComWordOfBCBitOT_dummyWitness_of_syncAbort n mhCap_polyTime
  have hcw := multiHComWordOfBCBitOT_concreteWitness_of_syncAbort n mhCap_polyTime port hD
  exact ⟨multiHComWordProtocolOfBCBitOT_isPPT n mhCap_polyTime,
    steadyAdversaryAdmissible_multiHComWordSimOfBCBitOT n mhCap_polyTime,
    multiHComWordSimOfBCBitOT_isPPT n mhCap_polyTime,
    isPPT_compSim_multiHComWordSimOfBCBitOT n mhCap_polyTime hD.2,
    hdw.close C Z ⟨hZ, trivial⟩ unaryDraw unaryDraw_isPPT,
    budget 20, hB, (hcw.bound 20 (budget 20) C Z unaryDraw hB).trans_lt hlt⟩

private example (C : Finset (Fin 3)) :=
  uncapped_closeout 3 2 (otStart 0 2) C (err_lt_one (by decide))

/-- Emulation into the uncapped and the execution-capped target over an arbitrary control port, also
at capacity `0`. -/
private example {Q R : Type} (control : WordPort Q R) :=
  And.intro (multiHComWordOfBCBitOT_emulatesOn_admissible_of_syncAbort 3 mhCap_polyTime control) <|
  And.intro (multiHComWordOfBCBitOT_concreteEmulates_of_syncAbort 3 mhCap_polyTime control) <|
  And.intro (multiHComWordOfBCBitOT_emulatesOn_execCut_admissible_of_syncAbort 1
    (cap := fun _ => 0) (.const 0) control)
    (multiHComWordOfBCBitOT_execCut_concreteEmulates_of_syncAbort 2 mhCap_polyTime control)

/-! ### Adversary and environment restrictions -/

/-- `stashAdv` is not `SteadyAdversaryAdmissible`, so the emulation theorems do not cover it. Both
execution caps and both strict-PPT output laws still hold, for every corruption set. -/
private example (C : Finset (Fin 2)) :
    let port := multiHComOfBCBitOTRealNetPort 2
    let A : ExecAdversary 2 (MultiHComInput 2) (MultiHComOutput 2) (MultiHComOfBCBitOTCompNetQ 2)
      (MultiHComOfBCBitOTCompNetR 2) (List Bool) (List Bool) :=
        stashAdv port (.inl (0, .queryCommit 1 0))
    let Z := commitProbeEnv 2 0 (R := List Bool) bitsCtrl [true] []
    ¬ SteadyAdversaryAdmissible port bitsPort A ∧
      ¬ (multiHComOfBCBitOTExecCutSource 2 bitsPort).Eligible bitsPort A ∧
      Computational.ExecCap (multiHComPartyPort 2) (multiHComOfBCBitOTCompNetPort 2) bitsPort
        (multiHComWordProtocolOfBCBitOT 2 mhCap) A C Z ∧
      Computational.ExecCap (multiHComPartyPort 2) (multiHComBackPort 2) bitsPort
        (fMultiHComWord 2 mhCap).toProtocol (compSim (multiHComWordSimOfBCBitOT 2 mhCap) A) C Z ∧
      IsPPT encBool (fun κ z => exec (fMultiHComWord 2 mhCap).toProtocol
        (compSim (multiHComWordSimOfBCBitOT 2 mhCap) A) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBCBitOT 2 mhCap) A C Z κ z) := by
  intro port A Z
  have hns : ¬ SteadyAdversaryAdmissible port bitsPort A :=
    not_steady_stashAdv port _ (r := fun k => .inl (some (.committed 1 k)))
      fun _ _ h => by simpa using h
  have hA := stashAdv_isPPT port (.inl (0, .queryCommit 1 0))
  have hAc := stashAdv_cost port (.inl (0, .queryCommit 1 0))
  have hS := multiHComWordSimOfBCBitOT_isPPT 2 mhCap_polyTime
  have hSc := (steadyAdversaryAdmissible_multiHComWordSimOfBCBitOT 2
    mhCap_polyTime).requestCostBounded
  have hZ := isPPT_commitProbeEnv 2 0 bitsPort [true] [] computable_bitsCtrl
  have hcost := hasPolyRequestCost_commitProbeEnv 2 0 bitsPort [true] [] computable_bitsCtrl
  have hidealCap : Computational.ExecCap (multiHComPartyPort 2) (multiHComBackPort 2) bitsPort
      (fMultiHComWord 2 mhCap).toProtocol (compSim (multiHComWordSimOfBCBitOT 2 mhCap) A) C Z :=
    ⟨Computational.adversaryCap_compSim_of_cost (multiHComPartyPort 2) port
        (multiHComIdealNetPort 2) bitsPort hS hA hAc C Z hcost,
      protocolCap_fMultiHComWord_of_cost 2 mhCap C Z <| by
        rw [absorbAdversary_compSim]
        exact hasPolyRequestCost_absorbAdversary (multiHComPartyPort 2) (multiHComIdealNetPort 2)
          port hSc C _ (hasPolyRequestCost_absorbAdversary (multiHComPartyPort 2) port bitsPort
            hAc C Z hcost)⟩
  exact ⟨hns, fun h => hns h.2,
    execCap_multiHComWordProtocolOfBCBitOT_of_cost 2 mhCap_polyTime hA hAc C Z hcost,
    hidealCap,
    isPPT_ideal_exec_multiHComWordOfBCBitOT_of_cost 2 mhCap_polyTime hA hAc C hZ hcost,
    isPPT_real_exec_multiHComWordOfBCBitOT_of_cost 2 mhCap_polyTime hA hAc C hZ hcost⟩

/-- The ideal output law for an arbitrary simulator also covers the simulator of the
broadcast-hybrid protocol, at the capacity `2 ^ κ` that the bit-OT results exclude, against the same
non-steady adversary. -/
private example (C : Finset (Fin 2)) :
    let port := multiHComBCRealNetPort 2
    let A : ExecAdversary 2 (MultiHComInput 2) (MultiHComOutput 2) (MultiHComBCCompNetQ 2)
      (MultiHComBCCompNetR 2) (List Bool) (List Bool) :=
        stashAdv port (.inl (0, .queryCommit 1 0))
    IsPPT encBool (fun κ z => exec (fMultiHComWord 2 fun κ => 2 ^ κ).toProtocol
      (compSim (multiHComSimWordOfBC 2 fun κ => 2 ^ κ) A) C
        (commitProbeEnv 2 0 (R := List Bool) bitsCtrl [true] []) κ z) :=
  isPPT_ideal_exec_fMultiHComWord_compSim_of_cost 2 .binary_two_pow
    (multiHComSimWordOfBC_isPPT 2 .binary_two_pow)
    (steadyAdversaryAdmissible_multiHComSimWordOfBC 2 .binary_two_pow).requestCostBounded
    (stashAdv_isPPT _ _) (stashAdv_cost _ _) C
    (isPPT_commitProbeEnv 2 0 bitsPort [true] [] computable_bitsCtrl)
    (hasPolyRequestCost_commitProbeEnv 2 0 bitsPort [true] [] computable_bitsCtrl)

/-- The execution-capped target rejects a test that the uncapped one accepts (`#10521`).
`doublingAdv` answers `w` by `w ++ w`, and `feedbackEnv` feeds replies back `κ + 1` times. The
uncapped source and target accept this test, for every corruption set. The execution-capped target
rejects the simulator, so the execution-capped source must reject the environment. -/
private example (C : Finset (Fin 2)) :
    let party := multiHComPartyPort 2
    let A : ExecAdversary 2 (MultiHComInput 2) (MultiHComOutput 2) (MultiHComOfBCBitOTCompNetQ 2)
      (MultiHComOfBCBitOTCompNetR 2) (List Bool) (List Bool) := doublingAdv _ _
    let S := compSim (multiHComWordSimOfBCBitOT 2 mhCap) A
    (multiHComOfBCBitOTExecCutSource 2 bitsPort).Eligible bitsPort A ∧
      (multiHComOfBCBitOTSource 2 bitsPort).Tests party bitsPort A C feedbackEnv ∧
      (multiHComTarget 2 (List Bool) (List Bool)).Tests party bitsPort S C feedbackEnv ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled
          (exec (multiHComWordProtocolOfBCBitOT 2 mhCap) A C feedbackEnv) unaryDraw κ)
        (Computational.sampled
          (exec (fMultiHComWord 2 mhCap).toProtocol S C feedbackEnv) unaryDraw κ)) ∧
      ¬ (multiHComExecCutTarget 2 mhCap bitsPort).Tests party bitsPort S C feedbackEnv ∧
      ¬ (multiHComOfBCBitOTExecCutSource 2 bitsPort).Tests party bitsPort A C feedbackEnv := by
  intro party A S
  have hA : (multiHComOfBCBitOTExecCutSource 2 bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv_isPPT (multiHComOfBCBitOTRealNetPort 2),
      doublingAdv_steady (multiHComOfBCBitOTRealNetPort 2)⟩
  have hT : (multiHComOfBCBitOTSource 2 bitsPort).Tests party bitsPort A C feedbackEnv :=
    ⟨feedbackEnv_isPPT, trivial⟩
  have w := multiHComWordOfBCBitOT_admissibleWitness_of_syncAbort 2 mhCap_polyTime bitsPort hA
  have hcap : ¬ Computational.AdversaryCap party (multiHComIdealNetPort 2) bitsPort S C
      feedbackEnv :=
    not_adversaryCap_feedbackEnv C fun _ w ⟨_, s₂⟩ => ⟨(PUnit.unit, s₂), by
      simp only [S, A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom]
      rfl⟩
  have hrej : ¬ (multiHComExecCutTarget 2 mhCap bitsPort).Tests party bitsPort S C feedbackEnv :=
    fun h => hcap ((Computational.Profile.tests_execCut_iff party (multiHComBackPort 2) bitsPort
      (fMultiHComWord 2 mhCap).toProtocol S C feedbackEnv).mp h).2.1
  exact ⟨hA, hT, w.carry C _ hT, w.close C _ hT unaryDraw unaryDraw_isPPT, hrej, fun h =>
    hrej ((multiHComWordOfBCBitOT_execCut_admissible_witness_of_syncAbort 2 mhCap_polyTime bitsPort
      hA).carry C _ h)⟩

/-! ### The emulation statements are refutable -/

/-- Broken protocol that reports slot `κ` of party `0` as committed, although nobody committed. -/
private def forge3 : Protocol 3 (MultiHComInput 3) (MultiHComOutput 3)
    (MultiHComOfBCBitOTCompNetQ 3) (MultiHComOfBCBitOTCompNetR 3) := fun κ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => pure (some (.committed 0 κ))
      | .inr _ => pure (.inl .ack) }

private theorem eval_probeEnv_forge3 (κ : ℕ) (z : List Bool) :
    (exec forge3 (dummyAdversary 3 _ _) {0} (probeEnv 3 1 0) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  simp [corruptRouter, forge3, probeEnv, StateT.run_pure]

private theorem eval_probeEnv_ideal
    (S : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComBackdoor 3) (Option (MultiHComOutput 3)) (RQ 3) (RR 3)) (κ : ℕ) (z : List Bool) :
    (exec (fMultiHComWord 3 mhCap).toProtocol S {0} (probeEnv 3 1 0) κ z).eval =
      PMF.pure false := by
  let M := execMachine (fMultiHComWord 3 mhCap).toProtocol S κ {0}
  let s₀ : MultiHComWordState :=
    MultiHComWordState.init (mhCap κ) (decide ({0} : Finset (Fin 3)).Nonempty)
  let mk (sA : (S κ {0}).State) : M.State := (sA, s₀)
  have hinit : M.init.eval = (S κ {0}).init.eval.map mk := by
    change (pure s₀ >>= fun sP => (S κ {0}).init >>= fun sA => pure (sA, sP)).eval = _
    rw [pure_bind, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  have hs (sA) : (M.handle (.inl (1, .queryCommit 0 κ))).run (mk sA) = pure (none, mk sA) := by
    refine (execMachine_handle_inl_of_notMem (fMultiHComWord 3 mhCap).toProtocol S κ {0}
      (by decide) (.queryCommit 0 κ) (mk sA)).trans ?_
    change (fun p : Option (MultiHComOutput 3) × MultiHComWordState => (p.1, (sA, p.2))) <$>
      ProbOracleComp.sample (pure (s₀.stepInput 1 (.queryCommit 0 κ))) = _
    rw [show s₀.stepInput 1 (.queryCommit 0 κ) = (none, s₀) by
      simp [MultiHComWordState.stepInput, MultiHComWordState.init, s₀],
      ProbOracleComp.sample_pure, map_pure]
    rfl
  change (M.run (probeEnv 3 1 0 κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
  refine Eq.trans (congrArg (PMF.bind (S κ {0}).init.eval) (funext fun sA => ?_))
    (PMF.bind_const _ _)
  dsimp only [Function.comp_apply, probeEnv, queryParty]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- No simulator makes `forge3` emulate `fMultiHComWord 3 mhCap`, into the uncapped or into the
execution-capped target: the admitted environment `probeEnv 3 1 0` distinguishes them. -/
private example :
    let party := multiHComPartyPort 3
    let port := multiHComOfBCBitOTRealNetPort 3
    let φ := (fMultiHComWord 3 mhCap).toProtocol
    ¬ Computational.EmulatesOn party port (multiHComOfBCBitOTSource 3 port)
        (multiHComTarget 3 _ _) forge3 φ ∧
      ¬ Computational.EmulatesOn party port (multiHComOfBCBitOTExecCutSource 3 port)
        (multiHComExecCutTarget 3 mhCap port) forge3 φ := by
  intro party port φ
  have hD := multiHComOfBCBitOTSource_eligible_dummy 3
  have hZ := isPPT_probeEnv 3 1 0 port
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨S, w⟩ := h _ hD <;>
    refine UCMaliciousGMW2CircuitFamilyOfBitOT.not_close_of_eval eval_probeEnv_forge3
      (eval_probeEnv_ideal S) (w.close {0} (probeEnv 3 1 0) ?_)
  · exact ⟨hZ, trivial⟩
  · exact ⟨hZ, trivial, hasPolyRequestCost_probeEnv 3 1 0 port⟩

end CslibFrontierTests.Crypto.UCMultiHComWordOfBCBitOT
