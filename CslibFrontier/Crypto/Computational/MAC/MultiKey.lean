/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Crypto.Computational.MAC.VerificationQueries
public import CslibFrontier.Crypto.Game.Forgery.MultiKey
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Vector.Perm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-key MAC security with verification queries

One slot is served by the single-key verification-query challenger and all other slots use local
keys. The operation tag selects signing or verification. Each payload starts with a framed unary
slot, so the operation type remains finite as the count varies. The handler logs signing replies
by slot and switches to local default replies after the first fresh accepted verification.
Signing replies are capped before being returned or logged.

The real word game uses the same query framing and rejects out-of-range slots and messages of the
wrong length. It preserves the finite game's treatment of replays: a previously signed pair can
receive a positive verdict, and only a fresh accepted pair wins. Attack Game 6.2
([BonehShoup2023], Version 0.6, printed p. 221) excludes previously signed pairs from verification
queries.

The reduction runs the adversary's private setup before drawing a dyadic slot and sampling the
remaining keys. An encoded-state growth bound permits a strict oracle-PPT run of the complete
simulation.

## Main definitions

* `Cslib.Crypto.MACScheme.multiKeyVqWordGame`: run the real game with a fixed number of keys.
* `Cslib.Crypto.MACScheme.multiKeyVqWordGameWithSetup`: let the adversary choose the key count.
* `Cslib.Crypto.MACScheme.multiKeyVqWordReduction`: sample the caller data and run the
  indexed simulation with a single-key challenger.

## Main results

* `Cslib.Crypto.MACScheme.SUFCMAVq.negligible_multiKeyVqWordGameWithSetup`: single-key
  verification-query security implies multi-key security with an adversary-chosen key count.
* `Cslib.Crypto.MACScheme.multiKeyVqWordGameWithSetup_le_mul_single`: concrete loss bounded by
  twice a cap on the chosen key count.
* `Cslib.Crypto.MACScheme.isOraclePPT_multiKeyVqWordReduction`: strict oracle-PPT
  certificate for the reduction including the private setup and key draws.
* `Cslib.Crypto.MACScheme.eval_multiKeyVqWordGame`: equality of the real word game's law and the
  finite indexed game's law on the translated program.
* `Cslib.Crypto.MACScheme.eval_multiKeyVqWordReduction`: the word reduction in the single-key
  game has the finite dyadic reduction's law after translating the word queries.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal

private def decodeIndexedVqWord (request : Bool × List Bool) : (ℕ × Bool) × List Bool :=
  (((undelimit request.2).length, request.1), dropDelimited request.2)

/-- Decode the first framed word's length as the slot and forward an in-range request with a
message of the required length. Return local defaults for all other requests. -/
@[expose] def multiKeyVqQueryToTyped (msgLen count : ℕ) (request : Bool × List Bool) :
    ProbOracleComp (forgeVqSpec (Fin count × List Bool) (List Bool)) (List Bool) :=
  let slot := (undelimit request.2).length
  let verifying := request.1
  let payload := dropDelimited request.2
  if hslot : slot < count then
    let i : Fin count := ⟨slot, hslot⟩
    if verifying then
      let msg := undelimit payload
      if msg.length = msgLen then
        (fun ok => [ok]) <$> ProbOracleComp.query (Sum.inr ((i, msg), dropDelimited payload))
      else pure [false]
    else if payload.length = msgLen then
      ProbOracleComp.query (Sum.inl (i, payload))
    else pure []
  else pure (if verifying then [false] else [])

/-- Run an adversary against independently sampled keys using the indexed word framing.
Invalid slots and messages of the wrong length are answered locally. Verification returns the
verdict for every admitted pair, while success requires a fresh accepted pair. -/
@[expose] def MACScheme.multiKeyVqWordGame (M : MACScheme) (n count : ℕ)
    (adversary : FunctionOracleComp Bool Unit) : Experiment := do
  let keys ← OracleComp.replicateFin count (M.keyGen n)
  let oracle := vqOracle (Signer.ofSign fun keys (i, msg) => M.sign (keys i) msg)
    (fun () keys (i, msg) tag => M.verify (keys i) msg tag) () keys
  let (_, st) ← (adversary.runState fun req =>
    (multiKeyVqQueryToTyped (M.msgLen n) count req).runState oracle).run ⟨[], false⟩
  return st.won

/-- The word game has the finite indexed game's Boolean law when each admitted word request
is translated to a typed query and invalid requests are answered locally. -/
theorem MACScheme.eval_multiKeyVqWordGame (M : MACScheme) (n count : ℕ)
    (adversary : FunctionOracleComp Bool Unit) :
    (M.multiKeyVqWordGame n count adversary).eval =
      (multiKeyVqForgeExperiment (M.keyGen n) M.sign M.verify
        (ProbOracleComp.simulate (multiKeyVqQueryToTyped (M.msgLen n) count) adversary)).eval := by
  simp only [MACScheme.multiKeyVqWordGame, multiKeyVqForgeExperiment,
    vqForgeExperimentWithFreshness,
    rhl_inline, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  refine congrArg (PMF.bind _) (funext fun keys => ?_)
  congr 2
  funext req st
  exact ProbOracleComp.eval_runState _ _ st

/-- Caller data for one call of the function-oracle reduction. -/
private structure MultiKeyVqCaller where
  /-- Unary security parameter used to check the message length. -/
  parameter : ℕ
  /-- Index of the slot served by the external challenger. -/
  guess : ℕ
  /-- Unary limit on the length of signing replies. -/
  tagLimit : ℕ
  /-- Keys of the remaining slots in ascending order, skipping the guessed slot. -/
  localKeys : List (List Bool)
  /-- Auxiliary word passed to the adversary. -/
  aux : List Bool

/-- Frame the unary parameter, guessed slot, tag limit and key list, followed by the auxiliary
word. -/
private enc_structure encMultiKeyVqCaller : MultiKeyVqCaller where
  parameter : encUnary,
  guess : encUnary,
  tagLimit : encUnary,
  localKeys : (encList encBits),
  aux : encBits

/-- Encode the framed list of signing entries followed by the first-win latch. Each entry
contains the unary slot index, message word, and tag word in that order. -/
private enc_structure encMultiKeyVqState : VqOracleState (ℕ × List Bool) (List Bool) where
  log : (encList (encProd (encProd encUnary encBits) encBits)),
  won : encBool

/-- Inputs of a handler call, pairing the caller with the request and current signing state. -/
private structure MultiKeyVqHandlerInput where
  /-- Reduction caller metadata. -/
  caller : MultiKeyVqCaller
  /-- Raw function-oracle request pairing the operation tag with the payload word. -/
  request : Bool × List Bool
  /-- Current indexed signing log and first-win latch. -/
  state : VqOracleState (ℕ × List Bool) (List Bool)

/-- Frame the caller before the right-nested request and signing state. -/
private enc_structure encMultiKeyVqHandlerInput : MultiKeyVqHandlerInput where
  caller : encMultiKeyVqCaller,
  request : (encProd encBool encBits),
  state : encMultiKeyVqState

private def MultiKeyVqCaller.keyAt (caller : MultiKeyVqCaller) (slot : ℕ) : List Bool :=
  caller.localKeys.getD (if slot < caller.guess then slot else slot - 1) []

private def wordSigningReply (M : MACScheme) (caller : MultiKeyVqCaller) (slot : ℕ)
    (msg : List Bool) : FunctionOracleComp Bool (List Bool) :=
  if slot = caller.guess then
    List.take caller.tagLimit <$> ProbOracleComp.query (false, msg)
  else
    ProbOracleComp.sample (List.take caller.tagLimit <$> M.sign (caller.keyAt slot) msg)

private def wordVerificationReply (M : MACScheme) (caller : MultiKeyVqCaller) (slot : ℕ)
    (payload : List Bool) : FunctionOracleComp Bool Bool :=
  if slot = caller.guess then
    (fun reply => reply.headD false) <$> (List.take 1 <$> ProbOracleComp.query (true, payload))
  else
    pure (M.verify (caller.keyAt slot) (undelimit payload) (dropDelimited payload))

private theorem keyAt_succAbove {count : ℕ} (slot : Fin (count + 1))
    (keys : Fin count → List Bool) (n cap : ℕ) (aux : List Bool) (i : Fin count) :
    (MultiKeyVqCaller.mk n slot.val cap (List.ofFn keys) aux).keyAt
      (slot.succAbove i).val = keys i := by
  by_cases hi : i.castSucc < slot
  · have hlt : i.val < slot.val := hi
    simp [MultiKeyVqCaller.keyAt, Fin.succAbove_of_castSucc_lt _ _ hi,
      hlt, i.isLt]
  · have hle : slot.val ≤ i.val := Nat.le_of_not_gt hi
    have hnlt : ¬ i.val + 1 < slot.val := by omega
    simp [MultiKeyVqCaller.keyAt, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hi),
      hnlt, i.isLt]

private theorem runWith_wordSigningReply (M : MACScheme) {count : ℕ}
    (slot i : Fin (count + 1)) (keys : Fin count → List Bool) (sk : List Bool)
    (n cap : ℕ) (aux msg : List Bool) (hmsg : msg.length = M.msgLen n)
    (hcap : ∀ tag ∈ (M.sign (slot.insertNth (α := fun _ => List Bool) sk keys i) msg).eval.support,
      tag.length ≤ cap)
    (st : VqOracleState (List Bool) (List Bool)) :
    ProbOracleComp.runWith (fun q state => (M.sufCmaVqOracle n sk q state).eval)
        (wordSigningReply M ⟨n, slot.val, cap, List.ofFn keys, aux⟩ i.val msg) st =
      (M.sign (slot.insertNth (α := fun _ => List Bool) sk keys i) msg).eval.map (fun tag =>
        (tag, if i = slot then ⟨(msg, tag) :: st.log, st.won⟩ else st)) := by
  rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
  · simp only [wordSigningReply, Fin.insertNth_apply_same,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, MACScheme.sufCmaVqOracle,
      Bool.false_eq_true, hmsg, beq_self_eq_true, ↓reduceIte, rhl_inline] at hcap ⊢
    rw [← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun tag htag => ?_
    simp [List.take_of_length_le (hcap tag htag), Prod.map]
  · have hne := Fin.val_ne_iff.mpr (Fin.succAbove_ne slot j)
    simp only [wordSigningReply, keyAt_succAbove, hne, ite_false, Fin.succAbove_ne,
      Fin.insertNth_apply_succAbove, ProbOracleComp.runWith_sample, rhl_inline] at hcap ⊢
    refine PMF.map_congr_on_support _ _ _ fun tag htag => ?_
    simp [List.take_of_length_le (hcap tag htag)]

private theorem runWith_wordVerificationReply (M : MACScheme) {count : ℕ}
    (slot i : Fin (count + 1)) (keys : Fin count → List Bool) (sk : List Bool)
    (n cap : ℕ) (aux payload : List Bool) (hmsg : (undelimit payload).length = M.msgLen n)
    (st : VqOracleState (List Bool) (List Bool)) :
    let msg := undelimit payload
    let tag := dropDelimited payload
    let ok := M.verify (slot.insertNth (α := fun _ => List Bool) sk keys i) msg tag
    ProbOracleComp.runWith (fun q state => (M.sufCmaVqOracle n sk q state).eval)
        (wordVerificationReply M ⟨n, slot.val, cap, List.ofFn keys, aux⟩ i.val payload) st =
      PMF.pure (ok, if i = slot then
        ⟨st.log, st.won || (ok && !st.log.contains (msg, tag))⟩ else st) := by
  rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
  · simp [wordVerificationReply, MACScheme.sufCmaVqOracle, hmsg, runWith_norm, rhl_inline, Prod.map]
  · have hne := Fin.val_ne_iff.mpr (Fin.succAbove_ne slot j)
    simp [wordVerificationReply, keyAt_succAbove, hne, runWith_norm, rhl_inline]

private def indexedWordHandler (M : MACScheme) (caller : MultiKeyVqCaller)
    (request : (ℕ × Bool) × List Bool) :
    StateT (VqOracleState (ℕ × List Bool) (List Bool)) (FunctionOracleComp Bool) (List Bool) :=
  fun st =>
    let slot := request.1.1
    let payload := request.2
    if request.1.2 then
      let msg := undelimit payload
      if st.won || caller.localKeys.length < slot || msg.length != M.msgLen caller.parameter then
        pure ([false], st)
      else
        (fun ok => ([ok], ⟨st.log, ok && !st.log.contains ((slot, msg), dropDelimited payload)⟩))
          <$> wordVerificationReply M caller slot payload
    else if st.won || caller.localKeys.length < slot ||
        payload.length != M.msgLen caller.parameter then
      pure ([], st)
    else
      (fun tag => (tag, ⟨((slot, payload), tag) :: st.log, false⟩))
        <$> wordSigningReply M caller slot payload

private def indexedWordState {count : ℕ} (st : IndexedVqState count (List Bool) (List Bool)) :
    VqOracleState (ℕ × List Bool) (List Bool) :=
  ⟨st.log.reverse.map (fun ((i, msg), tag) => ((i.val, msg), tag)),
    st.winningSlots.head?.isSome⟩

private def challengerWordState {count : ℕ} (slot : Fin count)
    (st : IndexedVqState count (List Bool) (List Bool)) : VqOracleState (List Bool) (List Bool) :=
  ⟨(projectSlotLog slot st.log).reverse, decide (st.winningSlots.head? = some slot)⟩

private theorem freshPair_indexedWordState {count : ℕ} (i : Fin count) (msg tag : List Bool)
    (st : IndexedVqState count (List Bool) (List Bool)) :
    (!(indexedWordState st).log.contains ((i.val, msg), tag)) = freshPair (i, msg) tag st.log := by
  simp [indexedWordState, List.contains_eq_mem, freshPair, List.mem_map, Fin.val_inj]

private theorem freshPair_challengerWordState {count : ℕ} (slot : Fin count)
    (msg tag : List Bool) (st : IndexedVqState count (List Bool) (List Bool)) :
    (!(challengerWordState slot st).log.contains (msg, tag)) =
      freshPair (slot, msg) tag st.log := by
  rw [← freshPair_projectSlotLog]
  simp [challengerWordState, List.contains_eq_mem, freshPair]

private theorem runWith_multiKeyVqWordStep (M : MACScheme) {count : ℕ}
    (slot : Fin (count + 1)) (keys : Fin count → List Bool) (sk : List Bool)
    (n cap : ℕ) (aux : List Bool)
    (hcap : ∀ (i : Fin (count + 1)) (msg : List Bool), msg.length = M.msgLen n →
      ∀ tag ∈ (M.sign (slot.insertNth (α := fun _ => List Bool) sk keys i) msg).eval.support,
        tag.length ≤ cap)
    (request : Bool × List Bool) (st : IndexedVqState (count + 1) (List Bool) (List Bool)) :
    (ProbOracleComp.runWith
      (fun q state => (M.sufCmaVqOracle n sk q state).eval)
      (indexedWordHandler M ⟨n, slot.val, cap, List.ofFn keys, aux⟩
        (decodeIndexedVqWord request) (indexedWordState st))
      (challengerWordState slot st)).map (fun ((reply, wordState), outer) =>
        (reply, wordState, outer)) =
      (ProbOracleComp.runWith
        (fun q state => (recordFirstWinningSlot M.sign M.verify
          (slot.insertNth (α := fun _ => List Bool) sk keys) q state).eval)
        (multiKeyVqQueryToTyped (M.msgLen n) (count + 1) request) st).map
        (fun (reply, state) =>
          (reply, indexedWordState state, challengerWordState slot state)) := by
  obtain ⟨op, raw⟩ := request
  simp only [multiKeyVqQueryToTyped]
  set index := (undelimit raw).length
  set payload := dropDelimited raw
  have decoded : decodeIndexedVqWord (op, raw) = ((index, op), payload) := rfl
  simp only [decoded]
  by_cases valid : index < count + 1
  · let i : Fin (count + 1) := ⟨index, valid⟩
    have hvalid : ¬ count < index := by omega
    simp only [valid, ↓reduceDIte, indexedWordHandler, List.length_ofFn, hvalid, decide_false]
    by_cases hne : st.winningSlots ≠ []
    · cases op
      · by_cases hmsg : payload.length = M.msgLen n <;>
          simp [indexedWordState, hne, hmsg, recordFirstWinningSlot_eq, runWith_norm, rhl_inline,
            show (default : List Bool) = [] from rfl]
      · by_cases hmsg : (undelimit payload).length = M.msgLen n <;>
          simp [indexedWordState, hne, hmsg, recordFirstWinningSlot_eq, runWith_norm, rhl_inline]
    have hn : st.winningSlots = [] := not_not.mp hne
    have stopped : ¬ st.winningSlots.head?.isSome = true := by simp [hn]
    cases op with
    | false =>
      by_cases hmsg : payload.length = M.msgLen n
      · have hsign := runWith_wordSigningReply M slot i keys sk n cap aux payload hmsg
          (hcap i payload hmsg) (challengerWordState slot st)
        simp only [Bool.false_eq_true, ↓reduceIte, hmsg, bne_self_eq_false, Bool.or_false,
          show (indexedWordState st).won = false by simp [indexedWordState, hn],
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          recordFirstWinningSlot_eq, stopped, vqOracle, vqOracleWithFreshness, rhl_inline]
        rw [hsign]
        by_cases hi : i = slot <;>
          simp [i, hi, indexedWordState, challengerWordState, hn, projectSlotLog,
            List.filterMap_append, List.reverse_append, Prod.map, rhl_inline, ← PMF.bind_pure_comp]
        simp only [show index = slot.val from congrArg Fin.val hi]
      · simp [indexedWordState, stopped, hmsg, runWith_norm, rhl_inline]
    | true =>
      by_cases hmsg : (undelimit payload).length = M.msgLen n
      · have hverify := runWith_wordVerificationReply M slot i keys sk n cap aux payload hmsg
          (challengerWordState slot st)
        dsimp only at hverify
        have hf := freshPair_indexedWordState i (undelimit payload) (dropDelimited payload) st
        change (!(indexedWordState st).log.contains
          ((index, undelimit payload), dropDelimited payload)) = _ at hf
        simp only [Bool.false_eq_true, ↓reduceIte, hmsg, bne_self_eq_false, Bool.or_false,
          show (indexedWordState st).won = false by simp [indexedWordState, hn],
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          recordFirstWinningSlot_eq, stopped, vqOracle, vqOracleWithFreshness, rhl_inline, hf]
        rw [hverify, freshPair_challengerWordState]
        let msg := undelimit payload
        let tag := dropDelimited payload
        by_cases hi : i = slot
        · cases hok : M.verify sk msg tag <;> cases hfresh : freshPair (slot, msg) tag st.log <;>
            simp [i, msg, tag, hi, indexedWordState, challengerWordState, hn,
              hok, hfresh, Prod.map]
        · cases M.verify (slot.insertNth (α := fun _ => List Bool) sk keys i) msg tag <;>
            cases freshPair (i, msg) tag st.log <;>
            simp [i, hi, indexedWordState, challengerWordState, hn, Prod.map]
      · simp [indexedWordState, stopped, hmsg, runWith_norm, rhl_inline]
  · have hindex : count < index := by omega
    cases op <;> simp [valid, hindex, indexedWordHandler, List.length_ofFn, runWith_norm,
      rhl_inline]

/-- Handler inputs after decoding the unary slot prefix from the raw word request. -/
private structure IndexedWordInput where
  /-- Reduction caller metadata. -/
  caller : MultiKeyVqCaller
  /-- Decoded request carrying the unary slot, operation tag, and remaining payload word. -/
  request : (ℕ × Bool) × List Bool
  /-- Current indexed signing log and first-win latch. -/
  state : VqOracleState (ℕ × List Bool) (List Bool)

/-- Frame the caller before the right-nested decoded request and signing state. -/
private enc_structure encIndexedWordInput : IndexedWordInput where
  caller : encMultiKeyVqCaller,
  request : (encProd (encProd encUnary encBool) encBits),
  state : encMultiKeyVqState

/-- Run one indexed signing or verification request. Slots beyond the key count and messages of
the wrong length receive local defaults. The challenger answers verification at the guessed slot.
The slot is decoded as the length of the first framed word, with total decoding via `undelimit`.
The handler credits freshness against the indexed log and makes no further calls after a win. -/
private def MACScheme.multiKeyVqWordHandler (M : MACScheme) (caller : MultiKeyVqCaller)
    (request : Bool × List Bool) :
    StateT (VqOracleState (ℕ × List Bool) (List Bool)) (FunctionOracleComp Bool) (List Bool) :=
  indexedWordHandler M caller (decodeIndexedVqWord request)

/-- One handler call is uniformly strict oracle PPT in its encoded caller, request, and state. -/
private theorem MACScheme.isOraclePPTOn_multiKeyVqWordHandler (M : MACScheme) :
    IsOraclePPTOn encMultiKeyVqHandlerInput (encProd encBits encMultiKeyVqState)
      (fun x : MultiKeyVqHandlerInput => M.multiKeyVqWordHandler x.caller x.request x.state) := by
  have hindexed : IsOraclePPTOn encIndexedWordInput (encProd encBits encMultiKeyVqState)
      (fun x : IndexedWordInput => indexedWordHandler M x.caller x.request x.state) := by
    realize_ppt [indexedWordHandler, wordSigningReply, wordVerificationReply,
      MultiKeyVqCaller.keyAt]
  exact hindexed.preprocess (prepare := fun x : MultiKeyVqHandlerInput =>
    ⟨x.caller, decodeIndexedVqWord x.request, x.state⟩) (by realize_ppt [decodeIndexedVqWord])

private theorem wordSigningReply_length_le (M : MACScheme) (caller : MultiKeyVqCaller)
    (slot : ℕ) (msg tag : List Bool)
    (htag : tag ∈ OracleComp.support (wordSigningReply M caller slot msg)) :
    tag.length ≤ caller.tagLimit := by
  unfold wordSigningReply at htag
  split_ifs at htag
  · obtain ⟨reply, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp htag
    exact List.length_take_le _ reply
  · rw [ProbOracleComp.support_sample, ProbComp.eval_map, PMF.mem_support_map_iff] at htag
    obtain ⟨reply, -, rfl⟩ := htag
    exact List.length_take_le _ reply

/-- An indexed call returns a bounded reply and grows the encoded state by at most the cost of
one compact signing entry. The allowance charges the raw payload and the caller's tag limit,
and holds for all external replies. -/
private theorem MACScheme.multiKeyVqWordHandler_size_le (M : MACScheme) (caller : MultiKeyVqCaller)
    (request : Bool × List Bool) (st : VqOracleState (ℕ × List Bool) (List Bool))
    (result : List Bool × VqOracleState (ℕ × List Bool) (List Bool))
    (hresult : result ∈ OracleComp.support (M.multiKeyVqWordHandler caller request st)) :
    result.1.length ≤ 8 * request.2.length + 4 * caller.tagLimit + 14 ∧
      (encMultiKeyVqState result.2).length ≤ (encMultiKeyVqState st).length +
        (8 * request.2.length + 4 * caller.tagLimit + 14) := by
  simp only [MACScheme.multiKeyVqWordHandler, decodeIndexedVqWord] at hresult
  simp only [indexedWordHandler] at hresult
  split_ifs at hresult
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
    exact ⟨by simp, by simp⟩
  · obtain ⟨ok, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    refine ⟨by simp, ?_⟩
    enc_len [encMultiKeyVqState_apply, encMultiKeyVqStateFields]
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
    exact ⟨by simp, by simp⟩
  · obtain ⟨tag, htag, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    have htagLen := wordSigningReply_length_le M caller _ _ tag htag
    have hpayload := length_undelimit_add_dropDelimited_le request.2
    refine ⟨by dsimp only; omega, ?_⟩
    enc_len [encMultiKeyVqState_apply, encMultiKeyVqStateFields]

/-- Run the word adversary on the supplied parameter and auxiliary word with an empty indexed
signing log. The adversary's Boolean operation tags select signing and verification, and its
payloads carry the framed slot. -/
private def MACScheme.runMultiKeyVqWordForger (M : MACScheme) {α : Type}
    (adversary : ℕ → List Bool → FunctionOracleComp Bool α) (caller : MultiKeyVqCaller) :
    FunctionOracleComp Bool (α × VqOracleState (ℕ × List Bool) (List Bool)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (M.multiKeyVqWordHandler caller)) (adversary caller.parameter caller.aux)).run ⟨[], false⟩

private theorem runWith_runMultiKeyVqWordForger_won (M : MACScheme) {count : ℕ}
    (slot : Fin (count + 1)) (keys : Fin count → List Bool) (sk : List Bool)
    (n cap : ℕ) (aux : List Bool) (A : ℕ → List Bool → FunctionOracleComp Bool Unit)
    (hcap : ∀ (i : Fin (count + 1)) (msg : List Bool), msg.length = M.msgLen n →
      ∀ tag ∈ (M.sign (slot.insertNth (α := fun _ => List Bool) sk keys i) msg).eval.support,
        tag.length ≤ cap) :
    (ProbOracleComp.runWith
      (fun q state => (M.sufCmaVqOracle n sk q state).eval)
      (Prod.fst <$> M.runMultiKeyVqWordForger A ⟨n, slot.val, cap, List.ofFn keys, aux⟩)
      ⟨[], false⟩).map (fun result => result.2.won) =
      (ProbOracleComp.runWith
        (fun q state => (recordFirstWinningSlot M.sign M.verify
          (slot.insertNth (α := fun _ => List Bool) sk keys) q state).eval)
        (ProbOracleComp.simulate (multiKeyVqQueryToTyped (M.msgLen n) (count + 1)) (A n aux))
        ⟨[], []⟩).map (fun (_, state) => decide (state.winningSlots.head? = some slot)) := by
  rw [ProbOracleComp.runWith_simulate]
  have hrun := ProbOracleComp.runWith_run_interpret_map
    (M.multiKeyVqWordHandler ⟨n, slot.val, cap, List.ofFn keys, aux⟩)
    (fun q state => (M.sufCmaVqOracle n sk q state).eval)
    (fun q => ProbOracleComp.runWith
      (fun q' state => (recordFirstWinningSlot M.sign M.verify
        (slot.insertNth (α := fun _ => List Bool) sk keys) q' state).eval)
      (multiKeyVqQueryToTyped (M.msgLen n) (count + 1) q))
    indexedWordState (challengerWordState slot)
    (fun q st => (runWith_multiKeyVqWordStep M slot keys sk n cap aux hcap q st).symm)
    (A n aux) ⟨[], []⟩
  simpa only [MACScheme.runMultiKeyVqWordForger, ProbOracleComp.runWith_map, PMF.map_comp,
    Function.comp_def, Prod.map, id_eq, indexedWordState, challengerWordState, projectSlotLog,
    List.reverse_nil, List.filterMap_nil, List.map_nil, List.head?_nil, Option.isSome_none,
    reduceCtorEq, decide_false] using congrArg (PMF.map fun r => r.2.won) hrun

/-- With a fixed guessed slot and a cap on honest signing replies, the word router wins the
single-key game with the probability that the guessed slot is the first winner of the translated
finite game. Both games sample the other keys independently. -/
private theorem MACScheme.eval_sufCmaVqGame_runMultiKeyVqWordForger (M : MACScheme)
    {count : ℕ} (slot : Fin (count + 1)) (n cap : ℕ) (aux : List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Bool Unit)
    (hcap : ∀ sk ∈ (M.keyGen n).eval.support, ∀ msg : List Bool, msg.length = M.msgLen n →
      ∀ tag ∈ (M.sign sk msg).eval.support, tag.length ≤ cap) :
    (M.sufCmaVqGame (fun _ _ => do
      let keys ← ProbOracleComp.sample (OracleComp.replicate count (M.keyGen n))
      Prod.fst <$> M.runMultiKeyVqWordForger A ⟨n, slot.val, cap, keys, aux⟩) n).eval =
      (multiKeyVqFirstWinExperiment (M.keyGen n) M.sign M.verify
        (ProbOracleComp.simulate (multiKeyVqQueryToTyped (M.msgLen n) (count + 1))
          (A n aux))).eval.map
        (fun winner => decide (winner = some slot)) := by
  simp only [MACScheme.sufCmaVqGame, multiKeyVqFirstWinExperiment, rhl_inline,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_sample_bind, ← OracleComp.map_ofFn_replicateFin count,
    ProbComp.eval_replicateFin_insertNth slot]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hkey (i : Fin (count + 1)) :
      slot.insertNth (α := fun _ => List Bool) sk keys i ∈ (M.keyGen n).eval.support := by
    rcases slot.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
    · simpa only [Fin.insertNth_apply_same] using hsk
    · rw [Fin.insertNth_apply_succAbove]
      exact (ProbComp.mem_support_replicateFin_iff _ _ _).mp hkeys j
  simpa only [← PMF.bind_pure_comp, Function.comp_def] using
    runWith_runMultiKeyVqWordForger_won M slot keys sk n cap aux A (fun i => hcap _ (hkey i))

/-- Given the encoded caller data, the full indexed simulation preserves strict oracle-PPT
admissibility. The linear per-call resource allowance is independent of the log size. -/
private theorem MACScheme.isOraclePPTOn_runMultiKeyVqWordForger (M : MACScheme) {α : Type}
    {output : α ↪ List Bool} {adversary : ℕ → List Bool → FunctionOracleComp Bool α}
    (hadversary : IsOraclePPT output adversary) :
    IsOraclePPTOn encMultiKeyVqCaller (encProd output encMultiKeyVqState)
      (M.runMultiKeyVqWordForger adversary) := by
  have hhandler : IsOraclePPTOn (encHandlerCall encMultiKeyVqCaller encBool encMultiKeyVqState)
      (encProd encBits encMultiKeyVqState)
      (fun x => M.multiKeyVqWordHandler x.1 x.2.1 x.2.2) :=
    M.isOraclePPTOn_multiKeyVqWordHandler.preprocess
      (prepare := fun p : MultiKeyVqCaller ×
          ((Bool × List Bool) × VqOracleState (ℕ × List Bool) (List Bool)) =>
        ⟨p.1, p.2.1, p.2.2⟩) (by realize_ppt [encHandlerCall])
  unfold MACScheme.runMultiKeyVqWordForger
  apply hadversary.run_interpret_preprocess_open
    (operationEncoding := encBool) (stateEncoding := encMultiKeyVqState)
    (prepare := fun caller => (caller.parameter, caller.aux))
    (resources := fun caller query => 8 * query.length + 4 * caller.tagLimit + 14)
    (by fun_prop) hhandler (by fun_prop)
    (fun _ _ => True) (fun _ => trivial) (by fun_prop)
  intro caller request st _ result hresult
  exact ⟨trivial, M.multiKeyVqWordHandler_size_le caller request st result hresult⟩

/-- The adversary's sampled positive key count and private continuation data. -/
structure MultiKeyVqWordSetup where
  /-- Number of keys other than the guessed one. -/
  additionalKeys : ℕ
  /-- Auxiliary word retained by the adversary after choosing the count. -/
  aux : List Bool

/-- Frame the unary number of additional keys before the continuation word. -/
enc_structure encMultiKeyVqWordSetup : MultiKeyVqWordSetup where
  additionalKeys : encUnary,
  aux : encBits

/-- Sample the adversary's positive key count and continuation word, then run the multi-key
verification game with that many independently generated keys. -/
@[expose] def MACScheme.multiKeyVqWordGameWithSetup (M : MACScheme)
    (setup : ℕ → ProbComp MultiKeyVqWordSetup)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool Unit) (n : ℕ) : Experiment := do
  let choice ← setup n
  M.multiKeyVqWordGame n (choice.additionalKeys + 1) (adversary n choice.aux)

/-- Run the adversary's setup, then guess one of its chosen slots using fair coins. Valid
guesses sample the remaining keys independently and run the indexed simulation. A padding
index returns without a challenger call. The tag limit caps both local and external replies
to signing queries. -/
noncomputable def MACScheme.multiKeyVqWordReduction (M : MACScheme) (tagLimit : ℕ → ℕ)
    (setup : ℕ → List Bool → ProbComp MultiKeyVqWordSetup)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool Unit) :
    ℕ → List Bool → FunctionOracleComp Bool Unit := fun n aux => do
  let choice ← ProbOracleComp.sample (setup n aux)
  let guess ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex choice.additionalKeys)
  if guess ≤ choice.additionalKeys then
    let keys ← ProbOracleComp.sample (OracleComp.replicate choice.additionalKeys (M.keyGen n))
    Prod.fst <$> M.runMultiKeyVqWordForger adversary ⟨n, guess, tagLimit n, keys, choice.aux⟩
  else
    return ()

/-- When honest signing replies fit the tag cap, the reduction's single-key game has the
same law as the finite dyadic first-win reduction, averaged over the adversary's setup. -/
theorem MACScheme.eval_multiKeyVqWordReduction (M : MACScheme) (tagLimit : ℕ → ℕ)
    (setup : ℕ → ProbComp MultiKeyVqWordSetup)
    (A : ℕ → List Bool → FunctionOracleComp Bool Unit) (n : ℕ)
    (hcap : ∀ sk ∈ (M.keyGen n).eval.support, ∀ msg : List Bool, msg.length = M.msgLen n →
      ∀ tag ∈ (M.sign sk msg).eval.support, tag.length ≤ tagLimit n) :
    (M.sufCmaVqGame (M.multiKeyVqWordReduction tagLimit (fun m _ => setup m) A) n).eval =
      (setup n).eval.bind fun choice =>
        (vqForgeExperiment (((), ·) <$> M.keyGen n) (Signer.ofSign M.sign)
          (fun () => M.verify) (fun () =>
            multiKeyVqToSingleDyadicForger (M.keyGen n) M.sign M.verify
              (ProbOracleComp.simulate
                (multiKeyVqQueryToTyped (M.msgLen n) (choice.additionalKeys + 1))
                (A n choice.aux)))).eval := by
  simp only [MACScheme.sufCmaVqGame, MACScheme.multiKeyVqWordReduction,
    eval_vqForgeExperiment_multiKeyVqToSingleDyadicForger, rhl_inline,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample_bind,
    ProbComp.eval_sampleDyadicIndex]
  rhl_swap left sk after x
  refine congrArg (PMF.bind _) (funext fun choice => congrArg (PMF.bind _) (funext fun guess => ?_))
  by_cases valid : guess.val ≤ choice.additionalKeys
  · let slot : Fin (choice.additionalKeys + 1) := ⟨guess.val, Nat.lt_succ_of_le valid⟩
    have hword := M.eval_sufCmaVqGame_runMultiKeyVqWordForger slot n (tagLimit n) choice.aux A hcap
    simpa only [valid, Nat.lt_succ_iff, ite_true, dite_true, MACScheme.sufCmaVqGame, rhl_inline,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_sample_bind] using hword
  · have hlt : ¬ guess.val < choice.additionalKeys + 1 := by omega
    simp [valid, hlt, runWith_norm, rhl_inline]

/-- A cap on the chosen number of keys bounds the word reduction's loss by twice that cap.
The range for each guess has power-of-two size, and draws beyond the chosen keys never win. -/
theorem MACScheme.multiKeyVqWordGameWithSetup_le_mul_single (M : MACScheme) (tagLimit : ℕ → ℕ)
    (setup : ℕ → ProbComp MultiKeyVqWordSetup)
    (A : ℕ → List Bool → FunctionOracleComp Bool Unit) (n maxKeys : ℕ)
    (hcap : ∀ sk ∈ (M.keyGen n).eval.support, ∀ msg : List Bool, msg.length = M.msgLen n →
      ∀ tag ∈ (M.sign sk msg).eval.support, tag.length ≤ tagLimit n)
    (hkeys : ∀ choice ∈ (setup n).eval.support, choice.additionalKeys + 1 ≤ maxKeys) :
    Game.succProbability (M.multiKeyVqWordGameWithSetup setup A n).eval ≤
      (2 * maxKeys : ℕ) * Game.succProbability
        (M.sufCmaVqGame (M.multiKeyVqWordReduction tagLimit (fun m _ => setup m) A) n).eval := by
  let reduction := M.multiKeyVqWordReduction tagLimit (fun m _ => setup m) A
  have hpoint : (M.multiKeyVqWordGameWithSetup setup A n).eval true ≤
      ((2 * maxKeys : ℕ) : ℝ≥0∞) * (M.sufCmaVqGame reduction n).eval true := by
    rw [MACScheme.multiKeyVqWordGameWithSetup, ProbComp.eval_bind,
      M.eval_multiKeyVqWordReduction tagLimit setup A n hcap]
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun choice hchoice => ?_
    rw [M.eval_multiKeyVqWordGame, multiKeyVqForgeExperiment_eq_mul_singleDyadic]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((dyadicSize_le choice.additionalKeys).trans
        (Nat.mul_le_mul_left 2 (hkeys choice hchoice)))) zero_le
  ennreal_to_nnreal [Game.succProbability] using hpoint

/-- A strict private setup and strict function-oracle adversary give a strict single-key reduction.
The unary output of setup charges the chosen number of keys. The tag limit is a plain
polynomial-time schedule; honest tags fit a schedule supplied by
`MACScheme.exists_tag_length_bound_of_length_eq`. -/
theorem MACScheme.isOraclePPT_multiKeyVqWordReduction (M : MACScheme) {tagLimit : ℕ → ℕ}
    (hlimit : ComputableInPolyTime tagLimit encUnary encUnary)
    {setup : ℕ → List Bool → ProbComp MultiKeyVqWordSetup}
    (hsetup : IsPPTOn (encProd encUnary encBits) encMultiKeyVqWordSetup
      (fun input => setup input.1 input.2))
    {adversary : ℕ → List Bool → FunctionOracleComp Bool Unit}
    (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    IsOraclePPT (encFinEnum Unit) (M.multiKeyVqWordReduction tagLimit setup adversary) := by
  have _ := M.isOraclePPTOn_runMultiKeyVqWordForger hadversary
  exact IsOraclePPTOn.isOraclePPT (by realize_ppt [MACScheme.multiKeyVqWordReduction])

/-- The security implication in [BonehShoup2023], Version 0.6, Exercise 6.3(b), printed
pp. 246–247, in the strict function-oracle model. An efficient adversary chooses a positive number
of keys and its continuation before the challenger samples the keys. Lean replies to previously
signed pairs and gives win credit only to fresh accepted pairs. The reduction uses a bounded
fair-coin draw, so its loss is at most twice the number of keys for a fixed choice. -/
theorem MACScheme.SUFCMAVq.negligible_multiKeyVqWordGameWithSetup {M : MACScheme}
    (h : M.SUFCMAVq) {setup : ℕ → ProbComp MultiKeyVqWordSetup}
    (hsetup : IsPPTOn encUnary encMultiKeyVqWordSetup setup)
    {A : ℕ → List Bool → FunctionOracleComp Bool Unit} (hA : IsOraclePPT (encFinEnum Unit) A) :
    Negligible (fun n => Game.succProbability (M.multiKeyVqWordGameWithSetup setup A n).eval) := by
  obtain ⟨tagLimit, hpolyTag, hcap⟩ := M.exists_tag_length_bound_of_length_eq
  let reduction := M.multiKeyVqWordReduction tagLimit (fun m _ => setup m) A
  have hred : IsOraclePPT (encFinEnum Unit) reduction :=
    M.isOraclePPT_multiKeyVqWordReduction hpolyTag
      (hsetup.preprocess (ComputableInPolyTime.fst encUnary encBits)) hA
  obtain ⟨c, d, hlen⟩ := hsetup.length_le
  let maxKeys (n : ℕ) := c * (n + 1) ^ d + 1
  have hkeys (n : ℕ) (choice : MultiKeyVqWordSetup) (hchoice : choice ∈ (setup n).eval.support) :
      choice.additionalKeys + 1 ≤ maxKeys n := by
    have hcount : choice.additionalKeys ≤ (encMultiKeyVqWordSetup choice).length := by
      enc_len [encMultiKeyVqWordSetup_apply, encMultiKeyVqWordSetupFields]
    have hbound := hlen n choice hchoice
    simp only [encUnary_apply, List.length_replicate] at hbound
    exact Nat.succ_le_succ (hcount.trans hbound)
  have _ := h.negligible reduction hred
  negligible using fun n =>
    M.multiKeyVqWordGameWithSetup_le_mul_single tagLimit setup A n (maxKeys n) (hcap n) (hkeys n)

end Cslib.Crypto
