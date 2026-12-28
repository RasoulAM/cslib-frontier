/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.PolyTimeHelpers
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.Growth
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificates for `hComHybrid0Word` and `hComProtocol0Word`

This module proves that the word-state `fotFixedLen`-hybrid XOR-homomorphic commitment protocol
`hComHybrid0Word cap` (`DynHybridProtocol.IsPPT`) and its association-list dynamic-SID composition
`hComProtocol0Word cap` (`Protocol.IsPPT`, #1212) are uniform strict PPT whenever the capacity `cap`
is computable in polynomial time from unary `κ` to unary. The capacity is unary because the
committer samples `4 * κ + 1` strings of `cap κ + κ` bits, so a capacity that is only computable in
binary could be exponential in `κ`.

The six handlers without subroutine calls and the party port are polynomial-time functions of the
state. The three setup handlers issue up to `4 * κ` calls each; every loop is rewritten as one
traversal of `0, …, 4 * κ - 1` that collects the replies, followed by a deterministic step on the
collected list. The hybrid certificate uses the state decoder `hComHybridWordStateDecoder` and the
state growth `length_hComHybrid0Word_handle_le`.

For `hComProtocol0Word cap`, neither `composeDynWord_isPPT_of_replyBounded` nor
`composeDynWord_isPPT_of_stepPolyBounded` applies directly: off-trace `FixedLenOTState` values may
hold un-normalized sender strings of arbitrary length, and `sendSetupChallenge` stores the `4 * κ`
delivered OT strings in `receiver.chal`. Because `receiver.chal` is written at most once and
`fotFixedLen_exists_stepPolyBounded` gives degree-`0` per-step bounds (`StepPolyBounded _ 11 0`),
the composed certificate pads the joint state word with `128 * κ * |tbl|` zero bits while
`receiver.chal` is `none`, paying for the single copy via `length_hComHybrid0Word_handle_chal_le`.

## Main results

* `Cslib.Crypto.Protocols.UC.hComHybrid0Word_isPPT`: strict PPT of `hComHybrid0Word cap` over
  `hcomPartyPort`, `hComNetPort`, and the string-OT party port `fotFixedLenPartyPort`, with binary
  session identifiers.
* `Cslib.Crypto.Protocols.UC.hComProtocol0Word_isPPT`: strict PPT of the composed protocol
  `hComProtocol0Word cap` over `hcomPartyPort` and `hComCompNetPort`.

## Scope and guarantees

Both certificates concern this library's two-party, static-corruption, pull-based word-port UC
model, over ideal `fotFixedLen (hComOTLen cap)` sessions stored in a finite association list via
`composeDynWord` (the function-state `composeDyn` counterpart has uncountable state
`ℕ → Option FixedLenOTState` and admits no `WordCodec`). `Machine.IsReplyBounded` fails for
`hComHybrid0Word cap`, because a reply can repeat a queried or stored list of any length;
`length_hComHybrid0Word_reply_le` bounds each reply by the updated state and the query instead. No
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HCom

open Turing.MultiTapeTM Cslib.BitString Cslib.Probability

/-! ### Setup-check and opening-check arithmetic -/

variable {γ : Type} {encIn : γ ↪ List Bool}

@[local fun_prop]
private theorem computable_getD_words {v : γ → List (List Bool)} {i : γ → ℕ}
    (hv : ComputableInPolyTime v encIn (encList encBits))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (v x).getD (i x) []) encIn encBits := by
  realize_ppt

private theorem getD_eq_xorList (v : List Bool) (id : ℕ) : v.getD id false = xorList v [id] := by
  simp only [xorList, List.foldl_cons, List.foldl_nil, Bool.false_xor]

/-! ### Party-port and deterministic network transitions -/

/-- Activation parameters and state read by every handler of `hComHybrid0Word`. -/
private structure StepCtx : Type where
  /-- Security parameter `κ`. -/
  secParam : ℕ
  /-- Slot capacity `cap κ`. -/
  capVal : ℕ
  /-- Prefix length read from each `fotFixedLen` reply. -/
  replyBound : ℕ
  /-- Statically corrupted parties. -/
  corrupted : Finset (Fin 2)
  /-- Word state before the activation. -/
  state : HComHybridWordState

noncomputable section

private enc_structure encStepCtx : StepCtx where
  secParam : encUnary,
  capVal : encUnary,
  replyBound : encUnary,
  corrupted : (encFinite (Finset (Fin 2))),
  state : encHComHybridWordState

private abbrev encNetOut : (HComNetR × HComHybridWordState) ↪ List Bool :=
  encProd encHComNetR encHComHybridWordState

@[local fun_prop]
private theorem computable_mkSetupResp {c κ : γ → ℕ}
    {r : γ → List Bool} {m0s es : γ → List (List Bool)}
    (hc : ComputableInPolyTime c encIn encUnary) (hκ : ComputableInPolyTime κ encIn encUnary)
    (hr : ComputableInPolyTime r encIn encBits)
    (hm : ComputableInPolyTime m0s encIn (encList encBits))
    (he : ComputableInPolyTime es encIn (encList encBits)) :
    ComputableInPolyTime (fun x => mkSetupResp (c x) (κ x) (r x) (m0s x) (es x))
      encIn encSetupResp := by
  have hmap (x : γ) : mkSetupResp (c x) (κ x) (r x) (m0s x) (es x) =
      { ys := (List.range (κ x)).map fun t => checkVal (c x) t ((es x).getD t []) (r x)
        tags := (List.range (κ x)).map fun t => (List.range (4 * κ x)).map fun j =>
          checkVal (c x) t ((es x).getD t []) ((m0s x).getD j []) } := by
    simp only [List.map_range_eq_ofFn]
    rfl
  simp only [hmap]
  realize_ppt

@[local fun_prop]
private theorem computable_mkOpenTag {κ : γ → ℕ}
    {m0s : γ → List (List Bool)} {ids : γ → List ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hm : ComputableInPolyTime m0s encIn (encList encBits))
    (hi : ComputableInPolyTime ids encIn (encList encNat)) :
    ComputableInPolyTime (fun x => mkOpenTag (κ x) (m0s x) (ids x)) encIn encBits := by
  have hmap (x : γ) : mkOpenTag (κ x) (m0s x) (ids x) =
      (List.range (4 * κ x)).map fun j => xorList ((m0s x).getD j []) (ids x) := by
    rw [List.map_range_eq_ofFn]
    rfl
  simp only [hmap]
  realize_ppt

@[local fun_prop]
private theorem computable_stepInput {c : γ → ℕ} {x : γ → HComInput}
    {st : γ → HComSenderWordState}
    (hc : ComputableInPolyTime c encIn encUnary) (hx : ComputableInPolyTime x encIn encHComInput)
    (hst : ComputableInPolyTime st encIn encHComSenderWordState) :
    ComputableInPolyTime (fun a => (st a).stepInput (c a) (x a))
      encIn encHComSenderWordState := by
  have hbase : ComputableInPolyTime
      (fun p : (ℕ × HComSenderWordState) × HComInput => p.1.2.stepInput p.1.1 p.2)
      (encProd (encProd encUnary encHComSenderWordState) encHComInput)
      encHComSenderWordState := by
    refine (encHComInput_elim_polyTime
      (g0 := fun p : (ℕ × HComSenderWordState) × (ℕ × Bool) =>
        p.1.2.stepInput p.1.1 (.commit p.2.1 p.2.2))
      (g1 := fun p : (ℕ × HComSenderWordState) × List ℕ => p.1.2.stepInput p.1.1 (.openLin p.2))
      (g2 := fun p : (ℕ × HComSenderWordState) × ℕ => p.1.2.stepInput p.1.1 (.queryCommit p.2))
      (g3 := fun p : (ℕ × HComSenderWordState) × List ℕ => p.1.2.stepInput p.1.1 (.queryOpen p.2))
      ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
    all_goals realize_ppt [HComSenderWordState.stepInput]
  exact hbase.comp ((hc.prod hst).prod hx)

@[local fun_prop]
private theorem computable_poll {x : γ → HComInput} {st : γ → HComReceiverWordState}
    (hx : ComputableInPolyTime x encIn encHComInput)
    (hst : ComputableInPolyTime st encIn encHComReceiverWordState) :
    ComputableInPolyTime (fun a => (st a).poll (x a)) encIn (encSilentOption encHComOutput) := by
  have hbase : ComputableInPolyTime
      (fun p : HComReceiverWordState × HComInput => p.1.poll p.2)
      (encProd encHComReceiverWordState encHComInput) (encSilentOption encHComOutput) := by
    refine (encHComInput_elim_polyTime
      (g0 := fun p : HComReceiverWordState × (ℕ × Bool) => p.1.poll (.commit p.2.1 p.2.2))
      (g1 := fun p : HComReceiverWordState × List ℕ => p.1.poll (.openLin p.2))
      (g2 := fun p : HComReceiverWordState × ℕ => p.1.poll (.queryCommit p.2))
      (g3 := fun p : HComReceiverWordState × List ℕ => p.1.poll (.queryOpen p.2))
      ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
    all_goals realize_ppt [HComReceiverWordState.poll]
  exact hbase.comp (hst.prod hx)

private theorem computable_netSendSetupResponse : ComputableInPolyTime
    (fun p : StepCtx × List (List Bool) =>
      p.1.state.netSendSetupResponse p.1.capVal p.1.secParam p.1.corrupted p.2)
    (encProd encStepCtx (encList encBits)) encNetOut := by
  realize_ppt [HComHybridWordState.netSendSetupResponse]

private theorem computable_netVerifySetup : ComputableInPolyTime
    (fun p : StepCtx × SetupResp =>
      p.1.state.netVerifySetup p.1.capVal p.1.secParam p.1.corrupted p.2)
    (encProd encStepCtx encSetupResp) encNetOut := by
  realize_ppt [HComHybridWordState.netVerifySetup]

private theorem computable_netSendCommit : ComputableInPolyTime
    (fun p : StepCtx × ℕ => p.1.state.netSendCommit p.1.corrupted p.2)
    (encProd encStepCtx encNat) encNetOut := by
  simp only [HComHybridWordState.netSendCommit, getD_eq_xorList]
  realize_ppt

private theorem computable_netRecvCommit : ComputableInPolyTime
    (fun p : StepCtx × (ℕ × Bool) =>
      p.1.state.netRecvCommit p.1.capVal p.1.corrupted p.2.1 p.2.2)
    (encProd encStepCtx (encProd encNat encBool)) encNetOut := by
  realize_ppt [HComHybridWordState.netRecvCommit]

private theorem computable_netSendOpen : ComputableInPolyTime
    (fun p : StepCtx × List ℕ => p.1.state.netSendOpen p.1.secParam p.1.corrupted p.2)
    (encProd encStepCtx (encList encNat)) encNetOut := by
  realize_ppt [HComHybridWordState.netSendOpen]

private theorem computable_netRecvOpen : ComputableInPolyTime
    (fun p : StepCtx × (List ℕ × Bool × List Bool) =>
      p.1.state.netRecvOpen p.1.secParam p.1.corrupted p.2.1 p.2.2.1 p.2.2.2)
    (encProd encStepCtx (encProd (encList encNat) (encProd encBool encBits))) encNetOut := by
  realize_ppt [HComHybridWordState.netRecvOpen]

/-! ### Subroutine-call loops -/

private abbrev otDynPort :
    WordPort (DynSessionCall ℕ 2 (OTInput (List Bool))) (Option (OTOutput (List Bool))) :=
  WordPort.dynParty Decoder.nat fotFixedLenPartyPort

private abbrev otIface : WordInterface StringOTDynSpec := WordInterface.net otDynPort

private abbrev callOT (q : DynSessionCall ℕ 2 (OTInput (List Bool))) :
    ProbOracleComp StringOTDynSpec (Option (OTOutput (List Bool))) :=
  ProbOracleComp.query (spec := StringOTDynSpec) q

/-- Issue the calls `q 0, …, q (k - 1)` in order and collect the replies. -/
private def callAll (k : ℕ) (q : ℕ → DynSessionCall ℕ 2 (OTInput (List Bool))) :
    ProbOracleComp StringOTDynSpec (List (Option (OTOutput (List Bool)))) :=
  (List.range k).mapM fun j => callOT (q j)

private theorem callAll_succ (k : ℕ) (q : ℕ → DynSessionCall ℕ 2 (OTInput (List Bool))) :
    callAll (k + 1) q = callAll k q >>= fun os =>
      callOT (q k) >>= fun o => pure (os ++ [o]) := by
  simp only [callAll, List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil,
    bind_assoc, pure_bind]

private theorem sendStringOTLoop_eq (L : ℕ) (r : List Bool) (m0s : List (List Bool)) (k : ℕ) :
    sendStringOTLoop L r m0s k = callAll k (fun j =>
      ⟨j, 0, .send ⟨m0s.getD j [], listXor L [m0s.getD j [], r]⟩⟩) >>= fun _ => pure () := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sendStringOTLoop, ih, callAll_succ, bind_assoc, pure_bind]
    rfl

private theorem chooseStringOTLoop_eq (delta : List Bool) (k : ℕ) :
    chooseStringOTLoop delta k =
      callAll k (fun j => ⟨j, 1, .choose (delta.getD j false)⟩) >>= fun _ => pure () := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [chooseStringOTLoop, ih, callAll_succ, bind_assoc, pure_bind]
    rfl

private def replyAborted (o : Option (OTOutput (List Bool))) : Bool :=
  o.elim false fun a => (otOutputEquiv (List Bool) a).isNone

private def replyDelivered (o : Option (OTOutput (List Bool))) : Bool :=
  o.elim false fun a => (otOutputEquiv (List Bool) a).isSome

private def replyPayload (o : Option (OTOutput (List Bool))) : List Bool :=
  o.elim [] fun a => (otOutputEquiv (List Bool) a).getD []

/-- Poll result determined by the collected replies, with `.aborted` taking priority. -/
private def pollOutcome (os : List (Option (OTOutput (List Bool)))) : StringOTPollResult :=
  if os.any replyAborted then .aborted
  else if os.all replyDelivered then .ready (os.map replyPayload) else .pending

private theorem pollStringOTLoop_eq (k : ℕ) :
    pollStringOTLoop k =
      callAll k (fun j => ⟨j, 1, .query⟩) >>= fun os => pure (pollOutcome os) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pollStringOTLoop, ih, callAll_succ, bind_assoc, pure_bind]
    refine congrArg _ (funext fun os => congrArg _ (funext fun o => congrArg pure ?_))
    change Option (OTOutput (List Bool)) at o
    have hs : pollOutcome (os ++ [o]) = if os.any replyAborted || replyAborted o then .aborted
        else if os.all replyDelivered && replyDelivered o then
          .ready (os.map replyPayload ++ [replyPayload o]) else .pending := by
      simp only [pollOutcome, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
        List.all_append, List.all_cons, List.all_nil, Bool.and_true, List.map_append,
        List.map_cons, List.map_nil]
    rw [hs, pollOutcome]
    rcases o with _ | m | _ <;> cases os.any replyAborted <;> cases os.all replyDelivered <;> rfl

@[local fun_prop]
private theorem computable_otOutputEquiv :
    ComputableInPolyTime (otOutputEquiv (List Bool)) encOTBitsOutput (encSilentOption encBits) :=
  .of_eq fun _ => rfl

private theorem computable_replyAborted :
    ComputableInPolyTime replyAborted (encSilentOption encOTBitsOutput) encBool := by
  realize_ppt [replyAborted]

private theorem computable_replyDelivered :
    ComputableInPolyTime replyDelivered (encSilentOption encOTBitsOutput) encBool := by
  realize_ppt [replyDelivered]

private theorem computable_replyPayload :
    ComputableInPolyTime replyPayload (encSilentOption encOTBitsOutput) encBits := by
  realize_ppt [replyPayload]

private theorem oppt_callAll {k lim : γ → ℕ}
    {q : γ → ℕ → DynSessionCall ℕ 2 (OTInput (List Bool))}
    (hk : ComputableInPolyTime k encIn encUnary) (hlim : ComputableInPolyTime lim encIn encUnary)
    (hq : ComputableInPolyTime (fun p : γ × ℕ => q p.1 p.2) (encProd encIn encUnary)
      otDynPort.query) :
    IsOraclePPTOn encIn (encList (encSilentOption encOTBitsOutput)) fun a =>
      ProbOracleComp.lowerWith otIface (lim a) (callAll (k a) (q a)) := by
  simp only [callAll, ProbOracleComp.lowerWith, ProbOracleComp.simulate_mapM]
  exact IsOraclePPTOn.mapMWith (ComputableInPolyTime.range.comp hk)
    (otDynPort.isOraclePPTOn_netCall hq (hlim.comp (.fst _ _)))

private theorem computable_call {j : γ → ℕ} (i : Fin 2) {x : γ → OTInput (List Bool)}
    (hj : ComputableInPolyTime j encIn encUnary)
    (hx : ComputableInPolyTime x encIn encOTBitsInput) :
    ComputableInPolyTime
      (fun a => (⟨j a, i, x a⟩ : DynSessionCall ℕ 2 (OTInput (List Bool)))) encIn
      otDynPort.query :=
  ((ComputableInPolyTime.unary_to_binary.comp hj).prod
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) i).prod hx)).of_enc_eq fun _ => rfl

/-! ### Sampling and polling handlers -/

private theorem oppt_pure {f : StepCtx → HComNetR × HComHybridWordState}
    (hf : ComputableInPolyTime f encStepCtx encNetOut) :
    IsOraclePPTOn encStepCtx encNetOut fun x =>
      ProbOracleComp.lowerWith otIface x.replyBound (pure (f x)) :=
  otIface.isOraclePPTOn_lowerWith_pure hf

private theorem oppt_netStartCommitterSetup :
    IsOraclePPTOn encStepCtx encNetOut fun x => ProbOracleComp.lowerWith otIface x.replyBound
      (x.state.netStartCommitterSetup x.capVal x.secParam x.corrupted) := by
  simp only [HComHybridWordState.netStartCommitterSetup, sendStringOTLoop_eq, bind_assoc,
    pure_bind]
  refine otIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) (oppt_pure (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_sampleBind
    (ComputableInPolyTime.uniformBits (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_sampleBind
    ((ComputableInPolyTime.uniformBits (by realize_ppt)).replicate
      (by realize_ppt [hComOTCount])) ?_
  refine otIface.isOraclePPTOn_lowerWith_bind
    (oppt_callAll (by realize_ppt [hComOTCount]) (by realize_ppt) ?_)
    (otIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine computable_call 0 (by realize_ppt) ?_
  have hmsgs : ComputableInPolyTime
      (fun p : ((StepCtx × List Bool) × List (List Bool)) × ℕ =>
        (⟨p.1.2.getD p.2 [], listXor (p.1.1.1.capVal + p.1.1.1.secParam)
          [p.1.2.getD p.2 [], p.1.1.2]⟩ : OTMessages (List Bool)))
      (encProd (encProd (encProd encStepCtx encBits) (encList encBits)) encUnary)
      encOTBitsMsgs := by
    realize_ppt
  exact ((ComputableInPolyTime.sumInl encOTBitsMsgs (encSilentOption encBool)).comp
    hmsgs).of_enc_eq fun _ => rfl

private theorem oppt_netStartVerifierSetup :
    IsOraclePPTOn encStepCtx encNetOut fun x => ProbOracleComp.lowerWith otIface x.replyBound
      (x.state.netStartVerifierSetup x.secParam x.corrupted) := by
  simp only [HComHybridWordState.netStartVerifierSetup, chooseStringOTLoop_eq, bind_assoc,
    pure_bind]
  refine otIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) (oppt_pure (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_sampleBind
    (ComputableInPolyTime.uniformBits (by realize_ppt [hComOTCount])) ?_
  refine otIface.isOraclePPTOn_lowerWith_bind
    (oppt_callAll (by realize_ppt [hComOTCount]) (by realize_ppt) ?_)
    (otIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine computable_call 1 (by realize_ppt) ?_
  have hbit : ComputableInPolyTime
      (fun p : (StepCtx × List Bool) × ℕ => some (p.1.2.getD p.2 false))
      (encProd (encProd encStepCtx encBits) encUnary) (encSilentOption encBool) := by
    realize_ppt
  exact ((ComputableInPolyTime.sumInr encOTBitsMsgs (encSilentOption encBool)).comp
    hbit).of_enc_eq fun _ => rfl

private theorem netSendSetupChallenge_eq (c κ : ℕ) (C : Finset (Fin 2)) (s : HComHybridWordState) :
    s.netSendSetupChallenge c κ C =
      if (1 : Fin 2) ∈ C then pure (.challenge none, s)
      else s.receiver.chal.elim
        (if s.receiver.aborted || s.receiver.delta.isNone then pure (.challenge none, s)
        else callAll (hComOTCount κ) (fun j => ⟨j, 1, .query⟩) >>= fun os =>
          if os.any replyAborted then
            pure (.challenge none, { s with receiver := { s.receiver with aborted := true } })
          else if os.all replyDelivered then
            ProbOracleComp.sample (OracleComp.replicate κ (uniformBits c)) >>= fun es =>
              pure (.challenge (some es),
                { s with receiver := { s.receiver with chal := some (os.map replyPayload, es) } })
          else pure (.challenge none, s))
        fun q => pure (.challenge (some q.2), s) := by
  simp only [HComHybridWordState.netSendSetupChallenge, pollStringOTLoop_eq, bind_assoc,
    pure_bind]
  refine if_congr Iff.rfl rfl ?_
  rcases s.receiver.chal with _ | ⟨_, _⟩
  · refine if_congr Iff.rfl rfl (congrArg _ (funext fun os => ?_))
    simp only [pollOutcome]
    split_ifs <;> rfl
  · rfl

private theorem oppt_netSendSetupChallenge :
    IsOraclePPTOn encStepCtx encNetOut fun x => ProbOracleComp.lowerWith otIface x.replyBound
      (x.state.netSendSetupChallenge x.capVal x.secParam x.corrupted) := by
  have ha := computable_replyAborted
  have hd := computable_replyDelivered
  have hp := computable_replyPayload
  simp only [netSendSetupChallenge_eq]
  refine otIface.isOraclePPTOn_lowerWith_ite (by realize_ppt) (oppt_pure (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_optionCases (encProd (encList encBits) (encList encBits))
    (o := fun x : StepCtx => x.state.receiver.chal) (by realize_ppt)
    (otIface.isOraclePPTOn_lowerWith_pure (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) (oppt_pure (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_bind
    (oppt_callAll (by realize_ppt [hComOTCount]) (by realize_ppt)
      (computable_call 1 (by realize_ppt) (.const OTInput.query))) ?_
  refine otIface.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (otIface.isOraclePPTOn_lowerWith_pure (by realize_ppt)) ?_
  refine otIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_
    (otIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  exact otIface.isOraclePPTOn_lowerWith_sampleBind
    ((ComputableInPolyTime.uniformBits (by realize_ppt)).replicate (by realize_ppt))
    (otIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))

/-! ### Dispatch over outer network queries -/

/-- Deterministic network transitions; the three queries with oracle calls are left inert. -/
private def pureStep (x : StepCtx) : HComNetQ → HComNetR × HComHybridWordState
  | .startCommitterSetup | .startVerifierSetup | .sendSetupChallenge => (.ack, x.state)
  | .sendSetupResponse es => x.state.netSendSetupResponse x.capVal x.secParam x.corrupted es
  | .verifySetup resp => x.state.netVerifySetup x.capVal x.secParam x.corrupted resp
  | .sendCommit id => x.state.netSendCommit x.corrupted id
  | .recvCommit id d => x.state.netRecvCommit x.capVal x.corrupted id d
  | .sendOpen ids => x.state.netSendOpen x.secParam x.corrupted ids
  | .recvOpen ids y tag => x.state.netRecvOpen x.secParam x.corrupted ids y tag

private theorem computable_pureStep : ComputableInPolyTime
    (fun p : StepCtx × HComNetQ => pureStep p.1 p.2) (encProd encStepCtx encHComNetQ) encNetOut :=
  have hstay : ComputableInPolyTime (fun p : StepCtx × Unit => (HComNetR.ack, p.1.state))
      (encProd encStepCtx encUnit) encNetOut := by realize_ppt
  (encHComNetQ_elim_polyTime hstay hstay hstay computable_netSendSetupResponse
    computable_netVerifySetup computable_netSendCommit computable_netRecvCommit
    computable_netSendOpen computable_netRecvOpen).of_enc_eq fun ⟨_, q⟩ => by cases q <;> rfl

/-- Handler selected by a network query; `3` stands for every deterministic transition. -/
private def netTag : HComNetQ → Fin 4
  | .startCommitterSetup => 0
  | .startVerifierSetup => 1
  | .sendSetupChallenge => 2
  | _ => 3

private theorem computable_netTag :
    ComputableInPolyTime netTag encHComNetQ (encFinEnum (Fin 4)) := by
  have h := encHComNetQ_elim_polyTime (encP := encUnit) (encE := encFinEnum (Fin 4))
    (g0 := fun _ => 0) (g1 := fun _ => 1) (g2 := fun _ => 2) (g3 := fun _ => 3) (g4 := fun _ => 3)
    (g5 := fun _ => 3) (g6 := fun _ => 3) (g7 := fun _ => 3) (g8 := fun _ => 3)
    (.const _) (.const _) (.const _) (.const _) (.const _) (.const _) (.const _) (.const _)
    (.const _)
  exact (h.comp ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun q => by
    cases q <;> rfl

private def netBranch (tag : Fin 4) (x : StepCtx × HComNetQ) :
    ProbOracleComp StringOTDynSpec (HComNetR × HComHybridWordState) :=
  match tag with
  | 0 => x.1.state.netStartCommitterSetup x.1.capVal x.1.secParam x.1.corrupted
  | 1 => x.1.state.netStartVerifierSetup x.1.secParam x.1.corrupted
  | 2 => x.1.state.netSendSetupChallenge x.1.capVal x.1.secParam x.1.corrupted
  | 3 => pure (pureStep x.1 x.2)

private theorem oppt_netHandle {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) encHComHybridWordState) hComNetPort.query)
      (encProd hComNetPort.reply encHComHybridWordState)
      fun x : (PPTParam 2 × HComHybridWordState) × HComNetQ =>
        ProbOracleComp.lowerWith otIface x.1.1.replyBound
          (x.1.2.netHandle (cap x.1.1.secParam) x.1.1.secParam x.1.1.corrupted x.2) := by
  have hbranch (tag : Fin 4) : IsOraclePPTOn (encProd encStepCtx encHComNetQ) encNetOut
      fun x => ProbOracleComp.lowerWith otIface x.1.replyBound (netBranch tag x) := by
    fin_cases tag
    · exact oppt_netStartCommitterSetup.preprocess (.fst _ _)
    · exact oppt_netStartVerifierSetup.preprocess (.fst _ _)
    · exact oppt_netSendSetupChallenge.preprocess (.fst _ _)
    · exact otIface.isOraclePPTOn_lowerWith_pure computable_pureStep
  have htag := computable_netTag
  have hdisp := IsOraclePPTOn.finite_cases (tag := fun x : StepCtx × HComNetQ => netTag x.2)
    (htag.comp (.snd _ _)) hbranch
  have hprep : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComHybridWordState) × HComNetQ =>
        ((⟨x.1.1.secParam, cap x.1.1.secParam, x.1.1.replyBound, x.1.1.corrupted, x.1.2⟩ :
          StepCtx), x.2))
      (encProd (encProd (encPPTParam 2) encHComHybridWordState) encHComNetQ)
      (encProd encStepCtx encHComNetQ) := by
    realize_ppt
  exact (hdisp.preprocess hprep).congr fun ⟨⟨_, _⟩, q⟩ _ _ _ => by cases q <;> rfl

end

end Cslib.Crypto.Protocols.UC.HCom

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability HCom

/-! ### Strict-PPT certificate for `hComHybrid0Word` -/

private theorem stepParty_eq_ite (c : ℕ) (C : Finset (Fin 2)) (q : Fin 2 × HComInput)
    (s : HComHybridWordState) :
    s.stepParty c C q.1 q.2 = if q.1 ∈ C then (none, s) else s.stepParty c ∅ q.1 q.2 := by
  rcases q with ⟨i, x⟩
  fin_cases i <;> simp only [HComHybridWordState.stepParty] <;> split_ifs <;> simp_all

private theorem computable_stepParty {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime
      (fun x : (PPTParam 2 × HComHybridWordState) × (Fin 2 × HComInput) =>
        if x.2.1 ∈ x.1.1.corrupted then (none, x.1.2)
        else x.1.2.stepParty (cap x.1.1.secParam) ∅ x.2.1 x.2.2)
      (encProd (encProd (encPPTParam 2) encHComHybridWordState) hcomPartyPort.query)
      (encProd hcomPartyPort.reply encHComHybridWordState) := by
  change ComputableInPolyTime _
    (encProd (encProd (encPPTParam 2) encHComHybridWordState)
      (encProd (encFinEnum (Fin 2)) encHComInput))
    (encProd (encSilentOption encHComOutput) encHComHybridWordState)
  simp only [HComHybridWordState.stepParty, Finset.notMem_empty, ↓reduceIte]
  let encIn := encProd (encProd (encPPTParam 2) encHComHybridWordState)
    (encProd (encFinEnum (Fin 2)) encHComInput)
  have hsend := computable_stepInput (encIn := encIn) (c := fun x => cap x.1.1.secParam)
    (x := fun x => x.2.2) (st := fun x => x.1.2.sender)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hpoll := computable_poll (encIn := encIn) (x := fun x => x.2.2)
    (st := fun x => x.1.2.receiver) (by realize_ppt) (by realize_ppt)
  realize_ppt

private theorem delivered_length_le (q : DynSessionCall ℕ 2 (OTInput (List Bool))) {lim : ℕ}
    (u : List Bool) (hu : u.length ≤ lim) (m : List Bool)
    (hm : otIface.decodeReply q u = some (.delivered m)) : m.length ≤ lim := by
  change (if u.isEmpty then none else some (otBitsOutputDecoder.decode u.tail)) =
    some (.delivered m) at hm
  rcases u with _ | ⟨_, _ | ⟨_, t⟩⟩
  · simp at hm
  · simp [otBitsOutputDecoder, Decoder.mapEquiv, Decoder.map, Decoder.option, otOutputEquiv] at hm
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
      Option.some.injEq, otBitsOutputDecoder, Decoder.mapEquiv, Decoder.map, Decoder.option,
      Decoder.bits, id_eq, otOutputEquiv, Equiv.coe_fn_symm_mk, OTOutput.delivered.injEq] at hm
    subst hm
    simp only [List.length_cons] at hu
    omega

private noncomputable def hComHybrid0WordCertificate {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    PPTCertificate (hComHybrid0Word cap) otIface
      (WordInterface.protocol hcomPartyPort hComNetPort) :=
  let b (p : PPTParam 2) : ℕ :=
    64 * ((p.secParam + 1) * (cap p.secParam + p.secParam + p.replyBound + 1))
  have hb : PolyBounded (fun p => (encPPTParam 2 p).length) b :=
    (show ComputableInPolyTime b (encPPTParam 2) encUnary by
      dsimp only [b]
      realize_ppt).polyBounded_length.mono fun p => by simp
  .ofDecoder hComHybridWordStateDecoder hcomPartyPort hComNetPort {}
    (fun κ C => (hComHybrid0Word cap κ C).handle)
    (fun κ q s => s.stepParty (cap κ) ∅ q.1 q.2) 16 b hb
    (fun κ C q s => (congrArg pure (stepParty_eq_ite (cap κ) C q s)).trans (apply_ite pure _ _ _))
    (computable_stepParty hcap) (oppt_netHandle hcap)
    (fun p q s => by
      rw [← Nat.add_assoc]
      exact length_hComHybrid0Word_handle_le cap p.secParam ∅ _
        (fun q u hu => delivered_length_le q u hu) (.inl q) s
        ((OracleComp.supportWith_pure _ _).ge rfl))
    (fun p q s y hy => by
      rw [← Nat.add_assoc]
      exact length_hComHybrid0Word_handle_le cap p.secParam p.corrupted _
        (fun q u hu => delivered_length_le q u hu) (.inr q) s hy)

/-- **Strict PPT of the word-state hybrid commitment protocol:** in the two-party word-port UC
model over `hcomPartyPort`, `hComNetPort`, and the string-OT party port `fotFixedLenPartyPort`,
`hComHybrid0Word cap` is uniform strict PPT whenever `cap` is computable in polynomial time from
unary `κ` to unary. -/
theorem hComHybrid0Word_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (hComHybrid0Word cap).IsPPT Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort :=
  ⟨hComHybrid0WordCertificate hcap⟩

/-! ### Strict-PPT certificate for `hComProtocol0Word` -/

section ComposedPPT

private noncomputable abbrev otRoutedIface :=
  WordInterface.protocol fotFixedLenPartyPort fotFixedLenIdealNetPort

private noncomputable abbrev otSessIface :=
  WordInterface.dynSession Decoder.nat otRoutedIface

private noncomputable abbrev hComProtoIface :=
  WordInterface.protocol hcomPartyPort hComCompNetPort

private abbrev otRouterFamily (len : ℕ → ℕ) :=
  fun κ C => dynSessionRouterWord (SID := ℕ) C ((fotFixedLen len).toProtocol κ C)

private abbrev hComWrapFamily (cap : ℕ → ℕ) :=
  fun κ C => dynHybridWrap
    (NQ := RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (NR := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)
    (hComHybrid0Word cap κ C)

private noncomputable def protoReqLen (w : List Bool) : ℕ :=
  (hcomPartyPort.query (hcomPartyPort.queryDecoder.decode w)).length +
    (hComCompNetPort.query (hComCompNetPort.queryDecoder.decode w)).length

private theorem request_decodeQuery_le_protoReqLen (ch : hComProtoIface.Channel) (w : List Bool) :
    (hComProtoIface.request (hComProtoIface.decodeQuery ch w)).length ≤ protoReqLen w := by
  rcases ch with ⟨⟩ | ⟨⟩
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _

private theorem computable_protoReqLen :
    ComputableInPolyTime protoReqLen encBits encUnary := by
  have _ := hcomPartyPort.queryDecoder.computableInPolyTime
  have _ := hComCompNetPort.queryDecoder.computableInPolyTime
  unfold protoReqLen
  realize_ppt

/-- Append `128 * κ * |tblWord|` zero bits while the decoded hybrid state still has
`receiver.chal = none`, paying upfront for the single copy of the `4 * κ` delivered OT strings. -/
private def padJointWord (κ : ℕ) (pairWord : List Bool) : List Bool :=
  let s := hComHybridWordStateDecoder.decode (undelimit pairWord)
  let pad := if s.receiver.chal.isNone then 128 * κ * (dropDelimited pairWord).length else 0
  encProd encBits encBits (pairWord, List.replicate pad false)

private theorem computable_padJointWord :
    ComputableInPolyTime (fun x : ℕ × List Bool => padJointWord x.1 x.2)
      (encProd encUnary encBits) encBits := by
  have _ := hComHybridWordStateDecoder.computableInPolyTime
  unfold padJointWord
  realize_ppt

private def paddedJointCodec (κ : ℕ) {T : Type} (cT : WordCodec T) :
    WordCodec (HComHybridWordState × T) :=
  let base := (WordCodec.ofDecoder hComHybridWordStateDecoder).prod cT
  { enc := ⟨fun st => padJointWord κ (base.enc st), fun _ _ h => by
      have hu := congrArg undelimit h
      simp only [padJointWord, encProd_apply, encBits_apply, undelimit_delimit_append] at hu
      exact base.enc.injective hu⟩
    decode w := base.decode (undelimit w)
    decode_enc st := by
      change base.decode (undelimit (padJointWord κ (base.enc st))) = st
      simp only [padJointWord, encProd_apply, encBits_apply, undelimit_delimit_append,
        base.decode_enc] }

private theorem length_paddedJointCodec (κ : ℕ) {T : Type} (cT : WordCodec T)
    (s : HComHybridWordState) (tbl : T) :
    ((paddedJointCodec κ cT).enc (s, tbl)).length =
      4 * ((encHComHybridWordState s).length +
        if s.receiver.chal.isNone then 32 * κ * (cT.enc tbl).length else 0) +
      2 * (cT.enc tbl).length + 3 := by
  change (padJointWord κ (encProd encHComHybridWordState cT.enc (s, tbl))).length = _
  dsimp only [padJointWord]
  rw [Cslib.Encoding.length_encProd, encBits_apply, encBits_apply, List.length_replicate]
  have hu : undelimit (encProd encHComHybridWordState cT.enc (s, tbl)) =
      encHComHybridWordState s := by simp [encProd_apply, undelimit_delimit_append]
  have hd : dropDelimited (encProd encHComHybridWordState cT.enc (s, tbl)) = cT.enc tbl := by
    simp [encProd_apply, dropDelimited_delimit_append]
  rw [hu, hd, hComHybridWordStateDecoder.decode_enc, Cslib.Encoding.length_encProd]
  split_ifs <;> ring

private theorem queriesSatisfy_callAll {m : ℕ} (k : ℕ) (hk : k ≤ m)
    (q : ℕ → DynSessionCall ℕ 2 (OTInput (List Bool))) (hq : ∀ j < k, (q j).sid = j) :
    (callAll k q).QueriesSatisfy fun c => c.sid < m := by
  induction k with
  | zero => exact .pure _
  | succ k ih =>
    rw [callAll_succ]
    refine (ih (Nat.le_of_succ_le hk) fun j hj => hq j (Nat.lt_succ_of_lt hj)).bind fun _ => ?_
    have hsid : (q k).sid < m := (hq k (Nat.lt_succ_self k)).symm ▸ Nat.lt_of_succ_le hk
    exact (ProbOracleComp.QueriesSatisfy.query
      (p := fun c : DynSessionCall ℕ 2 (OTInput (List Bool)) => c.sid < m)
      (q := q k) hsid).bind fun _ => .pure _

/-- Every string-OT subroutine query emitted by one activation of `hComHybrid0Word cap` has
session identifier strictly below `4 * κ`. -/
theorem queriesSatisfy_hComHybrid0Word (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComInput) ⊕ HComNetQ) (s : HComHybridWordState) :
    (((hComHybrid0Word cap κ C).handle q).run s).QueriesSatisfy fun c => c.sid < 4 * κ := by
  rcases q with ⟨_, _⟩ | nq
  · exact .pure _
  · cases nq with
    | startCommitterSetup =>
      simp only [hComHybrid0Word, StateT.run, HComHybridWordState.netHandle,
        HComHybridWordState.netStartCommitterSetup, sendStringOTLoop_eq, bind_assoc, pure_bind]
      split_ifs
      · exact .pure _
      · exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ =>
          (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ =>
            (queriesSatisfy_callAll (4 * κ) le_rfl _ fun _ _ => rfl).bind fun _ => .pure _
    | startVerifierSetup =>
      simp only [hComHybrid0Word, StateT.run, HComHybridWordState.netHandle,
        HComHybridWordState.netStartVerifierSetup, chooseStringOTLoop_eq, bind_assoc, pure_bind]
      split_ifs
      · exact .pure _
      · exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ =>
          (queriesSatisfy_callAll (4 * κ) le_rfl _ fun _ _ => rfl).bind fun _ => .pure _
    | sendSetupChallenge =>
      simp only [hComHybrid0Word, StateT.run, HComHybridWordState.netHandle,
        netSendSetupChallenge_eq]
      cases s.receiver.chal <;> dsimp only [Option.elim_none, Option.elim_some] <;> split_ifs <;>
        try exact .pure _
      refine (queriesSatisfy_callAll (4 * κ) le_rfl _ fun _ _ => rfl).bind fun _ => ?_
      split_ifs
      · exact .pure _
      · exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => .pure _
      · exact .pure _
    | _ => exact .pure _

private theorem queriesSatisfy_liftDynParty {α : Type} {S : ℕ}
    {prog : ProbOracleComp StringOTDynSpec α}
    (hp : prog.QueriesSatisfy fun c => (encNat c.sid).length ≤ S) :
    (liftDynParty (NQ := RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (NR := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) prog).QueriesSatisfy
      fun q => (encNat q.1).length ≤ S := by
  induction prog with
  | pure _ => exact .pure _
  | liftBind op cont ih =>
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hp
    cases op with
    | inl k =>
      change (OracleComp.query (Sum.inl k) >>= fun u => liftDynParty (cont u)).QueriesSatisfy _
      exact (OracleComp.QueriesSatisfy.query trivial).bind fun u => ih u (hp.2 u)
    | inr c =>
      change (ProbOracleComp.query (c.sid, Sum.inl (c.party, c.input)) >>=
        fun r => liftDynParty (cont r)).QueriesSatisfy _
      exact (ProbOracleComp.QueriesSatisfy.query
        (p := fun q : ℕ × ((Fin 2 × OTInput (List Bool)) ⊕
          RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) => (encNat q.1).length ≤ S)
        (q := (c.sid, Sum.inl (c.party, c.input))) hp.1).bind fun r => ih r (hp.2 r)

private theorem queriesSatisfy_hComWrap (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (ch : hComProtoIface.Channel) (w : List Bool) (s : HComHybridWordState) :
    (((hComWrapFamily cap κ C).handle (hComProtoIface.decodeQuery ch w)).run s).QueriesSatisfy
      fun q => (encNat q.1).length ≤ 4 * κ + protoReqLen w := by
  have hreq := request_decodeQuery_le_protoReqLen ch w
  have hlt (c : DynSessionCall ℕ 2 (OTInput (List Bool))) (hc : c.sid < 4 * κ) :
      (encNat c.sid).length ≤ 4 * κ + protoReqLen w :=
    (length_encNat_le_of_lt_two_pow (hc.trans Nat.lt_two_pow_self)).trans (Nat.le_add_right _ _)
  generalize hComProtoIface.decodeQuery ch w = q at hreq ⊢
  rcases q with pq | nq | ⟨sid, rq⟩
  · exact queriesSatisfy_liftDynParty
      ((queriesSatisfy_hComHybrid0Word cap κ C (.inl pq) s).mono hlt)
  · refine queriesSatisfy_liftDynParty ?_
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact ((queriesSatisfy_hComHybrid0Word cap κ C (.inr nq) s).mono hlt).bind fun _ => .pure _
  · have hsid : (encNat sid).length ≤ (hComCompNetPort.query (.sub sid rq)).length := by
      change _ ≤ (true :: encProd encNat fotFixedLenIdealNetPort.query (sid, rq)).length
      enc_len
    dsimp only [hComWrapFamily, dynHybridWrap, hybridWrapWith, DynNetQ.split, StateT.run,
      StateT.lift]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact (ProbOracleComp.QueriesSatisfy.query
      (p := fun q : ℕ × ((Fin 2 × OTInput (List Bool)) ⊕
        RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) =>
          (encNat q.1).length ≤ 4 * κ + protoReqLen w)
      (q := (sid, Sum.inr rq))
      (hsid.trans (hreq.trans (Nat.le_add_left _ _)))).bind fun _ => .pure _

private theorem step_corruptRouter_fotFixedLen {len : ℕ → ℕ}
    {certOT : PPTCertificate (fotFixedLen len).toProtocol WordInterface.empty
      (WordInterface.protocol fotFixedLenPartyPort fotBoolBackPort)}
    (hOT : StepPolyBounded certOT 11 0) (p : PPTParam 2)
    (e : (Fin 2 × OTInput (List Bool)) ⊕ RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (st : ((fotFixedLen len).toProtocol p.secParam p.corrupted).State)
    {y : protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) e ×
      ((fotFixedLen len).toProtocol p.secParam p.corrupted).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((corruptRouter p.corrupted ((fotFixedLen len).toProtocol p.secParam p.corrupted)).handle
        e).run st))) :
    (otRoutedIface.reply e y.1).length ≤
        ((certOT.codec p.secParam p.corrupted).enc st).length + 12 ∧
      ((certOT.codec p.secParam p.corrupted).enc y.2).length ≤
        ((certOT.codec p.secParam p.corrupted).enc st).length + 11 := by
  have hnone : (fotFixedLenPartyPort.reply none).length = 0 :=
    length_fotFixedLenPartyPort_reply none
  rcases e with ⟨i, x⟩ | ⟨i, x⟩ | bq
  · by_cases hi : i ∈ p.corrupted
    · rw [corruptRouter_handle_inl_of_mem _ _ hi] at hy
      cases WordInterface.eq_of_mem_lowerWith_pure hy
      exact ⟨by
        change (fotFixedLenPartyPort.reply none).length ≤ _
        omega, Nat.le_add_right _ _⟩
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi] at hy
      have h := hOT p (.inl (i, x)) st y hy
      simp only [pow_zero, mul_one] at h
      exact ⟨h.1.trans (Nat.add_le_add_left (by omega) _), h.2⟩
  · by_cases hi : i ∈ p.corrupted
    · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi] at hy
      obtain ⟨z, hz, rfl⟩ := mem_support_lowerWith_stateMap
        (f := Sum.inl (β := OTBackdoorReply))
        (m := ((fotFixedLen len).toProtocol p.secParam p.corrupted).handle (.inl (i, x)))
        (s := st) (y := y) hy
      have h := hOT p (.inl (i, x)) st z hz
      simp only [pow_zero, mul_one] at h
      exact ⟨by
        change (false :: fotFixedLenPartyPort.reply z.1).length ≤ _
        simp only [List.length_cons]
        exact Nat.succ_le_succ h.1, h.2⟩
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi] at hy
      cases WordInterface.eq_of_mem_lowerWith_pure hy
      exact ⟨by
        change (false :: fotFixedLenPartyPort.reply none).length ≤ _
        simp only [List.length_cons]
        omega, Nat.le_add_right _ _⟩
  · rw [corruptRouter_handle_inr_inr] at hy
    obtain ⟨z, hz, rfl⟩ := mem_support_lowerWith_stateMap
      (f := Sum.inr (α := Option (OTOutput (List Bool))))
      (m := ((fotFixedLen len).toProtocol p.secParam p.corrupted).handle (.inr bq))
      (s := st) (y := y) hy
    have h := hOT p (.inr bq) st z hz
    simp only [pow_zero, mul_one] at h
    exact ⟨by
      change (true :: fotBoolBackPort.reply z.1).length ≤ _
      simp only [List.length_cons]
      exact Nat.succ_le_succ h.1, h.2⟩

private theorem step_otRouter {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {len : ℕ → ℕ}
    {certOT : PPTCertificate (fotFixedLen len).toProtocol WordInterface.empty
      (WordInterface.protocol fotFixedLenPartyPort fotBoolBackPort)}
    (hOT : StepPolyBounded certOT 11 0) (p : PPTParam 2) {initB S : ℕ}
    (hinit : ((certOT.codec p.secParam p.corrupted).enc { msgLen := len p.secParam }).length ≤
      initB)
    (q : SID × ((Fin 2 × OTInput (List Bool)) ⊕ RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
    (tbl : List (SID × (corruptRouter p.corrupted
      ((fotFixedLen len).toProtocol p.secParam p.corrupted)).State))
    (y : protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) q.2 ×
      List (SID × (corruptRouter p.corrupted
        ((fotFixedLen len).toProtocol p.secParam p.corrupted)).State))
    (hsid : (encSID q.1).length ≤ S)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((dynSessionRouterWord (SID := SID) p.corrupted
        ((fotFixedLen len).toProtocol p.secParam p.corrupted)).handle q).run tbl))) :
    let cT := assocTableCodec dSID (certOT.codec p.secParam p.corrupted)
    let G := 4 * S + 2 * initB + 25
    ((WordInterface.dynSession dSID otRoutedIface).reply q y.1).length ≤ (cT.enc tbl).length + G ∧
      (cT.enc y.2).length ≤ (cT.enc tbl).length + G := by
  rcases q with ⟨sid, e⟩
  dsimp only at hsid
  dsimp only [dynSessionRouterWord, parFinLazyWord, StateT.run] at hy
  let M := corruptRouter p.corrupted ((fotFixedLen len).toProtocol p.secParam p.corrupted)
  let sc : WordCodec M.State := certOT.codec p.secParam p.corrupted
  let st0 : M.State := ({ msgLen := len p.secParam } : FixedLenOTState)
  have hinit' : (sc.enc st0).length ≤ initB := hinit
  obtain ⟨st, hst, hrest⟩ : ∃ st : M.State,
      (tbl.lookup sid = some st ∨ (tbl.lookup sid = none ∧ st = st0)) ∧
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        ((M.handle e).run st >>=
          fun x => pure (x.1, Cslib.ForMathlib.List.upsertAssoc sid x.2 tbl))) := by
    cases hlk : tbl.lookup sid with
    | some st =>
      rw [hlk] at hy
      simp only [pure_bind] at hy
      exact ⟨st, .inl rfl, hy⟩
    | none =>
      have hinitM : (corruptRouter p.corrupted
          ((fotFixedLen len).toProtocol p.secParam p.corrupted)).init = pure st0 := rfl
      rw [hlk, hinitM] at hy
      simp only [ProbOracleComp.sample_pure, pure_bind] at hy
      exact ⟨st0, .inr ⟨rfl, rfl⟩, hy⟩
  obtain ⟨⟨r, st'⟩, hr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hrest
  cases WordInterface.eq_of_mem_lowerWith_pure hret
  obtain ⟨hrep, hsz⟩ := step_corruptRouter_fotFixedLen hOT p e st hr
  have hrep' : (otRoutedIface.reply e r).length ≤ (sc.enc st).length + 12 := hrep
  have hsz' : (sc.enc st').length ≤ (sc.enc st).length + 11 := hsz
  change (otRoutedIface.reply e r).length ≤
      (encList (encProd encSID sc.enc) tbl).length + (4 * S + 2 * initB + 25) ∧
    (encList (encProd encSID sc.enc) (Cslib.ForMathlib.List.upsertAssoc sid st' tbl)).length ≤
      (encList (encProd encSID sc.enc) tbl).length + (4 * S + 2 * initB + 25)
  rcases hst with hlk | ⟨hlk, rfl⟩
  · have hle := length_le_encList_of_lookup_some encSID sc.enc hlk
    have hbal := length_encList_upsertAssoc_of_some (encProd encSID sc.enc) st' hlk
    exact ⟨by omega, by enc_len at hbal ⊢⟩
  · have hadd := length_encList_upsertAssoc_of_none (encProd encSID sc.enc) st' hlk
    exact ⟨by omega, by enc_len at hadd ⊢⟩

private theorem repliesFitOn_of_step {ιJ α σ : Type} {J : ιJ → Type}
    {m : Machine OracleSpec.empty J} {iJ : WordInterface J} {b G L : ℕ}
    {qPred : ιJ → Prop} {sz : m.State → ℕ}
    (step : ∀ q s (y : J q × m.State), qPred q →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ sz s + G ∧ sz y.2 ≤ sz s + G)
    (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    (prog : ProbOracleComp J α) :
    ∀ {k : ℕ} (s : m.State) (t : σ), prog.IsQueryBounded k → prog.QueriesSatisfy qPred →
      sz s + k * G ≤ L → RepliesFitOn m WordInterface.empty iJ b L o prog s t := by
  induction prog with
  | pure a => exact fun s t _ _ _ => .pure a s t
  | liftBind op cont ih =>
    intro k s t hk hq hL
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hk
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hq
    cases op with
    | inl _ => exact .coin fun u => ih u s t (hcont u) (hq.2 u) hL
    | inr q =>
      dsimp only [Sum.elim_inr] at hle hcont
      have hmul : (k - 1) * G + G = k * G := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hle]
      refine .query (fun x hx => ?_) (fun x hx => ?_)
      · exact (step q s x.1 hq.1 (ProbOracleComp.mem_support_of_mem o hx)).1.trans (by omega)
      · have hs := (step q s x.1 hq.1 (ProbOracleComp.mem_support_of_mem o hx)).2
        exact ih x.1.1 x.1.2 x.2 (hcont x.1.1) (hq.2 x.1.1) (by omega)

private theorem runFrom_support_of_step {ιJ α : Type} {J : ιJ → Type}
    {m : Machine OracleSpec.empty J} {iJ : WordInterface J} {b G L : ℕ}
    {qPred : ιJ → Prop} {sz : m.State → ℕ}
    (step : ∀ q s (y : J q × m.State), qPred q →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ sz s + G ∧ sz y.2 ≤ sz s + G)
    (prog : ProbOracleComp J α) :
    ∀ {k : ℕ} (s : m.State) (x : α × m.State), prog.IsQueryBounded k → prog.QueriesSatisfy qPred →
      sz s + k * G ≤ L →
      x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b (m.runFrom prog s)) →
      x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L prog) ∧ sz x.2 ≤ sz s + k * G := by
  induction prog with
  | pure a =>
    intro _ s x _ _ _ hx
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hx
    exact ⟨by simp [ProbOracleComp.lowerWith, OracleComp.support], Nat.le_add_right _ _⟩
  | liftBind op cont ih =>
    intro k s x hk hq hL hx
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hk
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hq
    cases op with
    | inl r =>
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (m.runFrom (ProbOracleComp.sample (ProbComp.unifFin r) >>= cont) s)) at hx
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left] at hx
      obtain ⟨u, _, hu⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
      obtain ⟨h1, h2⟩ := ih u s x (hcont u) (hq.2 u) hL hu
      exact ⟨OracleComp.mem_supportWith_bind_iff.mpr
        ⟨u, by simp [PMF.uniformOfFintype_apply], h1⟩, h2⟩
    | inr q =>
      dsimp only [Sum.elim_inr] at hle hcont
      have hmul : (k - 1) * G + G = k * G := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hle]
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (m.runFrom (ProbOracleComp.query q >>= cont) s)) at hx
      rw [Machine.runFrom_bind, Machine.runFrom_query, ProbOracleComp.lowerWith_bind] at hx
      obtain ⟨y, hy, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain ⟨hrep, hsz⟩ := step q s y hq.1 hy
      obtain ⟨h1, h2⟩ := ih y.1 y.2 x (hcont y.1) (hq.2 y.1) (by omega) hrest
      exact ⟨OracleComp.mem_supportWith_bind_iff.mpr
        ⟨y.1, WordInterface.mem_support_lowerWith_query iJ q y.1 L (by omega), h1⟩, by omega⟩

private theorem isQueryBounded_hComWrap (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComInput) ⊕ HComCompNetQ) (s : HComHybridWordState) :
    (((hComWrapFamily cap κ C).handle q).run s).IsQueryBounded (8 * κ + 2) := by
  have hb := (isBounded_dynHybridWrap
    (NQ := RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (NR := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)
    (hComHybrid0Word_polyBounded cap κ C)).2 q s
  exact (hb.of_le fun | .inl _ => Nat.zero_le _ | .inr _ => le_rfl).mono (by simp)

private theorem runWith_padded_hComProto_eq {cap : ℕ → ℕ}
    (certA : PPTCertificate (hComWrapFamily cap) otSessIface hComProtoIface)
    (hcodecA : certA.codec = fun _ _ => WordCodec.ofDecoder hComHybridWordStateDecoder)
    (certD : PPTCertificate (otRouterFamily (hComOTLen cap)) WordInterface.empty otSessIface)
    (p : PPTParam 2) (ch : hComProtoIface.Channel) (w sw : List Bool) (L : ℕ) {σ : Type}
    (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)) (t : σ)
    (hfit : RepliesFitOn (otRouterFamily (hComOTLen cap) p.secParam p.corrupted)
      WordInterface.empty otSessIface p.replyBound L o
      (((hComWrapFamily cap p.secParam p.corrupted).handle
        (hComProtoIface.decodeQuery ch w)).run
        (hComHybridWordStateDecoder.decode (undelimit (undelimit sw))))
      ((certD.codec p.secParam p.corrupted).decode (dropDelimited (undelimit sw))) t) :
    let post (res : (List Bool × List Bool) × List Bool) : List Bool × List Bool :=
      (res.1.1, padJointWord p.secParam (encProd encBits encBits (res.1.2, res.2)))
    let cD := certD.codec p.secParam p.corrupted
    ProbOracleComp.runWith o (post <$>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (wordHandle (otRouterFamily (hComOTLen cap)) WordInterface.empty otSessIface
            certD.codec p))
        (wordHandle (hComWrapFamily cap) otSessIface hComProtoIface certA.codec
          (p.withCap L) (ch, w) (undelimit (undelimit sw)))).run
        (cD.enc (cD.decode (dropDelimited (undelimit sw))))) t =
    ProbOracleComp.runWith o (wordHandle (hComProtocol0Word cap) WordInterface.empty hComProtoIface
      (fun κ C => paddedJointCodec κ (certD.codec κ C)) p (ch, w) sw) t := by
  let q := hComProtoIface.decodeQuery ch w
  let sa := hComHybridWordStateDecoder.decode (undelimit (undelimit sw))
  let sd := (certD.codec p.secParam p.corrupted).decode (dropDelimited (undelimit sw))
  let prog := ((hComWrapFamily cap p.secParam p.corrupted).handle q).run sa
  have hstep := runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit
    (otRouterFamily (hComOTLen cap)) WordInterface.empty otSessIface certD.codec p
    L prog o sd t hfit
  have hwA : wordHandle (hComWrapFamily cap) otSessIface hComProtoIface certA.codec
      (p.withCap L) (ch, w) (undelimit (undelimit sw)) =
      (fun r => (hComProtoIface.reply q r.1, encHComHybridWordState r.2)) <$>
        ProbOracleComp.lowerWith otSessIface L prog := by
    simp only [wordHandle, hcodecA, PPTParam.withCap]
    rfl
  have hwR : wordHandle (hComProtocol0Word cap) WordInterface.empty hComProtoIface
      (fun κ C => paddedJointCodec κ (certD.codec κ C)) p (ch, w) sw =
      (fun r => (hComProtoIface.reply q r.1,
          (paddedJointCodec p.secParam (certD.codec p.secParam p.corrupted)).enc r.2)) <$>
        (Equiv.prodAssoc _ _ _ <$> ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          ((otRouterFamily (hComOTLen cap) p.secParam p.corrupted).runFrom prog sd)) := by
    rw [← ProbOracleComp.lowerWith_map]
    rfl
  dsimp only
  dsimp only [sd] at hstep
  rw [hwA, hwR]
  simp only [OracleComp.interpret_map, StateT.run_map, ProbOracleComp.runWith_map]
  rw [hstep]
  simp only [PMF.map_comp]
  rfl

private theorem oppt_padded_hComProto_handle {cap : ℕ → ℕ}
    (certA : PPTCertificate (hComWrapFamily cap) otSessIface hComProtoIface)
    (hcodecA : certA.codec = fun _ _ => WordCodec.ofDecoder hComHybridWordStateDecoder)
    (certD : PPTCertificate (otRouterFamily (hComOTLen cap)) WordInterface.empty otSessIface)
    (extra : PPTParam 2 → List Bool → ℕ)
    (hextra : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => extra x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary)
    (hfits : ∀ (p : PPTParam 2) (ch : hComProtoIface.Channel) (w : List Bool)
      (s : HComHybridWordState)
      (tbl : (otRouterFamily (hComOTLen cap) p.secParam p.corrupted).State) (σ : Type)
      (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)) (t : σ),
      RepliesFitOn (otRouterFamily (hComOTLen cap) p.secParam p.corrupted)
        WordInterface.empty otSessIface p.replyBound
        (((certD.codec p.secParam p.corrupted).enc tbl).length + extra p w) o
        (((hComWrapFamily cap p.secParam p.corrupted).handle
          (hComProtoIface.decodeQuery ch w)).run s) tbl t) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite hComProtoIface.Channel) encBits)
      (encProd encBits encBits) fun x =>
        wordHandle (hComProtocol0Word cap) WordInterface.empty hComProtoIface
          (fun κ C => paddedJointCodec κ (certD.codec κ C)) x.1 x.2.1 x.2.2 := by
  let W := WordCodec.callEnc (ch := hComProtoIface.Channel) 2
  have _ := WordCodec.call_param_pt (n := 2) (ch := hComProtoIface.Channel)
  have _ := WordCodec.call_ch_pt (n := 2) (ch := hComProtoIface.Channel)
  have _ := WordCodec.call_pay_pt (n := 2) (ch := hComProtoIface.Channel)
  have _ := WordCodec.call_sw_pt (n := 2) (ch := hComProtoIface.Channel)
  let initD (x : WordCodec.Call 2 hComProtoIface.Channel) : List Bool :=
    let c := certD.codec x.param.secParam x.param.corrupted
    c.enc (c.decode (dropDelimited (undelimit x.stateWord)))
  have hinitD : ComputableInPolyTime initD W encBits :=
    certD.normalize.comp (g := fun x : WordCodec.Call 2 hComProtoIface.Channel =>
      (x.param, dropDelimited (undelimit x.stateWord))) (by realize_ppt)
  let lim (x : WordCodec.Call 2 hComProtoIface.Channel) : ℕ :=
    (initD x).length + extra x.param x.request.payload
  have hprep : ComputableInPolyTime (fun x : WordCodec.Call 2 hComProtoIface.Channel =>
      (x.param.withCap (lim x), (x.request.channel, x.request.payload),
        undelimit (undelimit x.stateWord)))
      W (encHandlerCall (encPPTParam 2) (encFinite hComProtoIface.Channel) encBits) := by
    unfold lim PPTParam.withCap encHandlerCall
    realize_ppt
  have hD : IsOraclePPTOn (Operation := WordInterface.empty.Channel)
      (encProd W (encProd (encProd (encFinite otSessIface.Channel) encBits) encBits))
      (encProd encBits encBits)
      (fun x => wordHandle (otRouterFamily (hComOTLen cap)) WordInterface.empty otSessIface
        certD.codec x.1.param x.2.1 x.2.2) :=
    certD.handle.preprocess (prepare := fun x :
        WordCodec.Call 2 hComProtoIface.Channel ×
          (otSessIface.Channel × List Bool) × List Bool => (x.1.param, x.2)) (by
      unfold encHandlerCall
      realize_ppt)
  have hg := certD.growth_poly.comp (show ComputableInPolyTime
      (fun x : WordCodec.Call 2 hComProtoIface.Channel × List Bool => (x.1.param, x.2))
      (encProd W encBits) (encProd (encPPTParam 2) encBits) by
        realize_ppt).polyBounded_length
  have hsim := IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (Operation := otSessIface.Channel) (External := WordInterface.empty.Channel)
    (operationEncoding := encFinite otSessIface.Channel)
    (program := fun y : PPTParam 2 × (hComProtoIface.Channel × List Bool) × List Bool =>
      wordHandle (hComWrapFamily cap) otSessIface hComProtoIface certA.codec y.1 y.2.1 y.2.2)
    (handler := fun x => wordHandle (otRouterFamily (hComOTLen cap)) WordInterface.empty
      otSessIface certD.codec x.param)
    certA.handle hprep hD hinitD
    (fun x s => s ∈ Set.range (certD.codec x.param.secParam x.param.corrupted).enc)
    (fun _ => ⟨_, rfl⟩) hg
    (fun x req s hinv r hr => certD.preserve_wordHandle x.param req s hinv r hr)
  let post (x : WordCodec.Call 2 hComProtoIface.Channel)
      (res : (List Bool × List Bool) × List Bool) : List Bool × List Bool :=
    (res.1.1, padJointWord x.param.secParam (encProd encBits encBits (res.1.2, res.2)))
  have hpost : ComputableInPolyTime (fun z => post z.1 z.2)
      (encProd W (encProd (encProd encBits encBits) encBits)) (encProd encBits encBits) := by
    have _ := computable_padJointWord
    unfold post W
    realize_ppt
  exact ((hsim.map_with (f := post) hpost).preprocess (WordCodec.callEnc_of_handler 2)).congr
    fun ⟨p, ⟨ch, w⟩, sw⟩ σ o t =>
      runWith_padded_hComProto_eq certA hcodecA certD p ch w sw (lim ⟨p, ⟨ch, w⟩, sw⟩) o t
        (hfits p ch w _ _ σ o t)

private theorem chal_growth_hComWrap (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {L : ℕ}
    (q : (Fin 2 × HComInput) ⊕ HComCompNetQ) (s : HComHybridWordState)
    {y : protocolSpec 2 HComInput HComOutput HComCompNetQ HComCompNetR q × HComHybridWordState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith otSessIface L
      (((hComWrapFamily cap κ C).handle q).run s))) :
    (encHComHybridWordState y.2).length +
        (if y.2.receiver.chal.isNone then 32 * κ * L else 0) ≤
      (encHComHybridWordState s).length +
        (if s.receiver.chal.isNone then 32 * κ * L else 0) +
        16 * (hComProtoIface.request q).length + 64 * ((κ + 1) * (cap κ + κ + 1)) := by
  rcases q with pq | nq | ⟨sid, rq⟩
  · dsimp only [hComWrapFamily, dynHybridWrap, hybridWrapWith, StateT.run] at hy
    rw [support_lowerWith_liftDynParty] at hy
    exact length_hComHybrid0Word_handle_chal_le cap κ C otIface
      (fun q u hu => delivered_length_le q u hu) (.inl pq) s hy
  · dsimp only [hComWrapFamily, dynHybridWrap, hybridWrapWith, DynNetQ.split, StateT.run] at hy
    rw [support_lowerWith_liftDynParty] at hy
    obtain ⟨z, hz, rfl⟩ := mem_support_lowerWith_stateMap (iI := otIface)
      (f := Sum.inl (β := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))
      (m := (hComHybrid0Word cap κ C).handle (.inr nq)) (s := s) (y := y) hy
    have hg := length_hComHybrid0Word_handle_chal_le cap κ C otIface
      (fun q u hu => delivered_length_le q u hu) (.inr nq) s hz
    have hnq : (hComNetPort.query nq).length ≤ (hComCompNetPort.query (.outer nq)).length := by
      change _ ≤ (false :: hComNetPort.query nq).length
      simp
    dsimp only [hComProtoIface, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, Sum.elim_inr] at hg ⊢
    omega
  · dsimp only [hComWrapFamily, dynHybridWrap, hybridWrapWith, DynNetQ.split, StateT.run,
      StateT.lift] at hy
    obtain ⟨_, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    cases WordInterface.eq_of_mem_lowerWith_pure hret
    dsimp only
    omega

private theorem preserve_hComProtocol0Word (cap : ℕ → ℕ)
    {certOT : PPTCertificate (fotFixedLen (hComOTLen cap)).toProtocol WordInterface.empty
      (WordInterface.protocol fotFixedLenPartyPort fotBoolBackPort)}
    (hOT : StepPolyBounded certOT 11 0) (initB : PPTParam 2 → ℕ)
    (hinit : ∀ p, ((certOT.codec p.secParam p.corrupted).enc
      { msgLen := hComOTLen cap p.secParam }).length ≤ initB p)
    (p : PPTParam 2) (req : hComProtoIface.Channel × List Bool)
    (st : (hComProtocol0Word cap p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (hComProtocol0Word cap) WordInterface.empty
      hComProtoIface
      (fun κ C => paddedJointCodec κ (assocTableCodec Decoder.nat (certOT.codec κ C))) p req
      ((paddedJointCodec p.secParam
        (assocTableCodec Decoder.nat (certOT.codec p.secParam p.corrupted))).enc st))) :
    let extra := (8 * p.secParam + 2) *
      (4 * (4 * p.secParam + protoReqLen req.2) + 2 * initB p + 25)
    res.2.length ≤ ((paddedJointCodec p.secParam
        (assocTableCodec Decoder.nat (certOT.codec p.secParam p.corrupted))).enc st).length +
      (4 * (32 * p.secParam * extra + 16 * protoReqLen req.2 +
        64 * ((p.secParam + 1) * (cap p.secParam + p.secParam + 1))) + 2 * extra) := by
  intro extra
  let cT := assocTableCodec Decoder.nat (certOT.codec p.secParam p.corrupted)
  let s : HComHybridWordState := st.1
  let tbl : List (ℕ × ((fotFixedLen (hComOTLen cap)).toProtocol p.secParam p.corrupted).State) :=
    st.2
  have hres' : res ∈ OracleComp.support
      ((fun result => (hComProtoIface.reply (hComProtoIface.decodeQuery req.1 req.2) result.1,
          (paddedJointCodec p.secParam cT).enc result.2)) <$>
        ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (((hComProtocol0Word cap p.secParam p.corrupted).handle
            (hComProtoIface.decodeQuery req.1 req.2)).run
            ((paddedJointCodec p.secParam cT).decode
              ((paddedJointCodec p.secParam cT).enc (s, tbl))))) := hres
  rw [(paddedJointCodec p.secParam cT).decode_enc] at hres'
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres'
  simp only [hComProtocol0Word, composeDynWord, Machine.comp, StateT.run,
    ProbOracleComp.lowerWith_map] at hy
  obtain ⟨⟨⟨rep, s'⟩, tbl'⟩, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  let L := (cT.enc tbl).length + extra
  obtain ⟨hcaller, htbl⟩ := runFrom_support_of_step
    (m := otRouterFamily (hComOTLen cap) p.secParam p.corrupted) (iJ := otSessIface)
    (sz := fun t => (cT.enc t).length)
    (step := step_otRouter Decoder.nat hOT p (hinit p)) _ tbl ((rep, s'), tbl')
    (isQueryBounded_hComWrap cap p.secParam p.corrupted _ s)
    (queriesSatisfy_hComWrap cap p.secParam p.corrupted req.1 req.2 s) (le_refl L) hv
  have hcg := chal_growth_hComWrap cap p.secParam p.corrupted _ s (y := (rep, s')) hcaller
  have hreq := request_decodeQuery_le_protoReqLen req.1 req.2
  have htbl' : (cT.enc tbl').length ≤ (cT.enc tbl).length + extra := htbl
  have hp1 : (if s'.receiver.chal.isNone then 32 * p.secParam * (cT.enc tbl').length else 0) ≤
      (if s'.receiver.chal.isNone then 32 * p.secParam * L else 0) := by
    split_ifs
    exacts [Nat.mul_le_mul_left _ htbl', le_rfl]
  have hp2 : (if s.receiver.chal.isNone then 32 * p.secParam * L else 0) ≤
      (if s.receiver.chal.isNone then 32 * p.secParam * (cT.enc tbl).length else 0) +
        32 * p.secParam * extra := by
    split_ifs
    exacts [by simp only [L, Nat.mul_add, le_refl], Nat.zero_le _]
  dsimp only at hcg
  refine (length_paddedJointCodec p.secParam cT s' tbl').le.trans (le_trans ?_
    (Nat.add_le_add_right (length_paddedJointCodec p.secParam cT s tbl).ge _))
  omega

private noncomputable def hComProtocol0WordCertificate {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {certOT : PPTCertificate (fotFixedLen (hComOTLen cap)).toProtocol WordInterface.empty
      (WordInterface.protocol fotFixedLenPartyPort fotBoolBackPort)}
    (hOT : StepPolyBounded certOT 11 0) (initB : PPTParam 2 → ℕ)
    (hinitB_le : ∀ p, ((certOT.codec p.secParam p.corrupted).enc
      { msgLen := hComOTLen cap p.secParam }).length ≤ initB p)
    (hinitB_pt : ComputableInPolyTime initB (encPPTParam 2) encUnary) :
    PPTCertificate (hComProtocol0Word cap) WordInterface.empty hComProtoIface :=
  let certA := (hComHybrid0WordCertificate hcap).dynHybridWrap Decoder.nat fotFixedLenIdealNetPort
  let certD := (certOT.routeCorrupt (WordPort.computable_partyIndex fotBitsIn)).parFinLazyWord
    Decoder.nat
  have hcodecD : certD.codec =
      fun κ C => assocTableCodec Decoder.nat (certOT.codec κ C) :=
    funext fun κ => funext fun C => PPTCertificate.parFinLazyWord_codec Decoder.nat _ κ C
  let extra (p : PPTParam 2) (w : List Bool) : ℕ :=
    (8 * p.secParam + 2) * (4 * (4 * p.secParam + protoReqLen w) + 2 * initB p + 25)
  have hextra : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => extra x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := computable_protoReqLen
    unfold extra
    realize_ppt
  let growth (p : PPTParam 2) (w : List Bool) : ℕ :=
    4 * (32 * p.secParam * extra p w + 16 * protoReqLen w +
      64 * ((p.secParam + 1) * (cap p.secParam + p.secParam + 1))) + 2 * extra p w
  have hgrowth_pt : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => growth x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := computable_protoReqLen
    unfold growth
    realize_ppt
  have hbaseNorm := WordCodec.normalize_prod
    (fun _ : PPTParam 2 => WordCodec.ofDecoder hComHybridWordStateDecoder)
    (fun p : PPTParam 2 => certD.codec p.secParam p.corrupted)
    (WordCodec.computable_normalize_ofDecoder hComHybridWordStateDecoder) certD.normalize
  have hpad := computable_padJointWord
  { codec κ C := paddedJointCodec κ (certD.codec κ C)
    init := ((WordCodec.init_prod
      (fun _ : PPTParam 2 => WordCodec.ofDecoder hComHybridWordStateDecoder)
      (fun p : PPTParam 2 => certD.codec p.secParam p.corrupted)
      (hComHybrid0WordCertificate hcap).init certD.init).map_with
        (f := fun p w => padJointWord p.secParam w) (by realize_ppt)).congr fun p => by
      simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
      rfl
    handle := oppt_padded_hComProto_handle certA
      (PPTCertificate.dynHybridWrap_codec Decoder.nat _ _) certD extra hextra
      fun p ch w s tbl _ o t => by
        rw [hcodecD]
        exact repliesFitOn_of_step
          (m := otRouterFamily (hComOTLen cap) p.secParam p.corrupted) (iJ := otSessIface)
          (sz := fun t => ((assocTableCodec Decoder.nat
            (certOT.codec p.secParam p.corrupted)).enc t).length)
          (step_otRouter Decoder.nat hOT p (hinitB_le p)) o _ tbl t
          (isQueryBounded_hComWrap cap p.secParam p.corrupted _ s)
          (queriesSatisfy_hComWrap cap p.secParam p.corrupted ch w s) le_rfl
    normalize := (hpad.comp
      ((by realize_ppt : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.secParam)
          (encProd (encPPTParam 2) encBits) encUnary).prod
        (hbaseNorm.comp (by realize_ppt : ComputableInPolyTime
          (fun x : PPTParam 2 × List Bool => (x.1, undelimit x.2))
          (encProd (encPPTParam 2) encBits) (encProd (encPPTParam 2) encBits))))).of_enc_eq
      fun _ => rfl
    growth := growth
    growth_poly := hgrowth_pt.polyBounded_length.mono fun _ => by simp
    preserve p req st res hres := by
      rw [hcodecD] at hres ⊢
      exact preserve_hComProtocol0Word cap hOT initB hinitB_le p req st res hres }

/-- **Strict PPT of the composed word-state commitment protocol:** in the two-party word-port UC
model over `hcomPartyPort` and `hComCompNetPort`, `hComProtocol0Word cap` (composing
`hComHybrid0Word cap` with `fotFixedLen (hComOTLen cap)` via `composeDynWord`) is uniform strict PPT
whenever `cap` is computable in polynomial time from unary `κ` to unary. -/
theorem hComProtocol0Word_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (hComProtocol0Word cap).IsPPT hcomPartyPort hComCompNetPort := by
  have hlen : ComputableInPolyTime (hComOTLen cap) encUnary encUnary := by
    unfold hComOTLen
    realize_ppt
  obtain ⟨certOT, hOT⟩ := fotFixedLen_exists_stepPolyBounded hlen
  obtain ⟨cI, dI, hI⟩ := certOT.init.length_le
  refine ⟨hComProtocol0WordCertificate hcap hOT
    (fun p => cI * ((encPPTParam 2 p).length + 1) ^ dI)
    (fun p => hI p _ (by
      simp only [IdealFunctionality.toProtocol, fotFixedLen, map_pure, ProbComp.eval_pure,
        PMF.mem_support_pure_iff]
      rfl)) ?_⟩
  have _ := ComputableInPolyTime.encoding_length (encPPTParam 2)
  realize_ppt

end ComposedPPT

/-! ### Instantiation checks -/

/- The premise on `cap` holds for a constant and for the linear capacity `κ ↦ κ`. -/
private example :
    (hComHybrid0Word fun _ => 4).IsPPT Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort ∧
      (hComHybrid0Word id).IsPPT Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort :=
  ⟨hComHybrid0Word_isPPT (.const 4), hComHybrid0Word_isPPT .id'⟩

/- The certificate applies to the hybrid protocol called by `hComProtocol0Word`, whose composition
keeps the UC output distribution of `hComProtocol0`. -/
private example (A : ExecAdversary 2 HComInput HComOutput
      (DynNetQ ℕ HComNetQ (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (HComNetR ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) HComNetQ HComNetR)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput HComNetQ HComNetR) (κ : ℕ)
    (z : List Bool) :
    (hComHybrid0Word id).IsPPT Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort ∧
      (exec (hComProtocol0Word id) A C Z κ z).eval = (exec (hComProtocol0 id) A C Z κ z).eval :=
  ⟨hComHybrid0Word_isPPT .id', eval_exec_hComProtocol0Word_eq id A C Z κ z⟩

end Cslib.Crypto.Protocols.UC

end
