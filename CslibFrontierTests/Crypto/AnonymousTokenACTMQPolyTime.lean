/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Tests for polynomial-time VOLE-ACT-MQ reduction witnesses (`ACTMQPolyTime`)

Exercises `Cslib.Crypto.AnonymousToken.ACTMQ` word-level definitions, `WordActMQOps` realizations,
PPT reduction certificates, `PMF` law equalities, `(V4)` range checks, non-vacuity checks, and
the headline conservation theorem via a `module` client with ordinary imports:
* `wordClawClaimDecoder` and `wordClawClaimListDecoder` round-trips and explicit non-codeword
  total decoding behavior;
* a concrete `WordActMQOps` instance `intWordOps` over `Param := Unit`, `Nullifier _ := List Bool`,
  `Context _ := List Bool`, `Message _ := ℤ` (`encIntBin` / `Decoder.intBin`), and
  `Tail _ := List Bool` (`id` binding block), with an explicit `(V4)` `Set.InjOn` witness on
  `NoteInRange 2` and an out-of-range collision example showing why `(V4)` range bounds are
  necessary;
* `actAcceptRequestWord_eq` concrete issue/spend checks, `isOraclePPT_rangeBoundedAdversaryWord`,
  `isOraclePPT_clawReductionWord`, `isPPTOn_gCollisionFinderWord`, and
  `isOraclePPTOn_actNoteForgerWord` plus `eval_*` `PMF` law equalities;
* concrete `clawWordGame` non-vacuity (`¬ WordStructuredClawUnforgeable` on `echoSigScheme` with
  probability `1` forgery), concrete `actMQConservationWordGame` evaluations (probability `0`
  on honest issue, probability `0` when an out-of-range request is dropped by `(V4)`, and
  probability `1` overspend when `echoSigScheme` is used without claw-unforgeability), unconditional
  `CollisionResistantFor` on `G _ r := r`, and an instantiation of
  `negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable`;
* a finite-field `Fin 4 → ZMod 257` instantiation `zmodWordOps` over typed `ZMod 257` nullifiers
  and contexts with `bound = 256`, proving `Set.InjOn` non-vacuously into a finite `Message` space,
  instantiating `negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable`, checking
  concrete finite-field game outcomes (honest `= 0`, out-of-range `257` alias dropped `= 0`,
  forged spend `= 1`), proving the pigeonhole obstruction against unbounded `List Bool` nullifiers
  into `Fin 4 → ZMod 257`, and verifying rejection of out-of-width colliding nullifier/context
  words in both `actAcceptRequestWord` and `actMQConservationWordGame`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenACTMQPolyTime

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.ACTMQ
open Cslib.Crypto.AnonymousToken.Conservation Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Total decoders for `WordClawClaim` and `List WordClawClaim` -/

private def sampleClawClaim : WordClawClaim :=
  { message := [true, false], opening := [false], preimage := [true, true] }

example : wordClawClaimDecoder.decode (encWordClawClaim sampleClawClaim) = sampleClawClaim :=
  wordClawClaimDecoder.decode_enc _

example :
    wordClawClaimListDecoder.decode (encWordClawClaimList [sampleClawClaim]) =
      [sampleClawClaim] :=
  wordClawClaimListDecoder.decode_enc _

-- Malformed word `[false]` is outside the range of `encWordClawClaimList` yet decodes cleanly to
-- `[⟨[], [], []⟩]` under the total decoder `wordClawClaimListDecoder`.
example :
    (∀ claims : List WordClawClaim, encWordClawClaimList claims ≠ [false]) ∧
      wordClawClaimListDecoder.decode [false] = [⟨[], [], []⟩] := by
  refine ⟨?_, ?_⟩
  · intro claims h
    cases claims with
    | nil => cases h
    | cons c cs =>
      have hc : 1 ≤ (encWordClawClaim c).length := by
        change 1 ≤ (encProd encBits (encProd encBits encBits) _).length
        enc_len
      have hlen : 2 ≤ (encWordClawClaimList (c :: cs)).length := by
        change 2 ≤ (encList encWordClawClaim (c :: cs)).length
        enc_len
      have h1 : (encWordClawClaimList (c :: cs)).length = 1 := congrArg List.length h
      omega
  · have hf : frames [false] = [[]] := by
      rw [frames_of_ne_nil (by decide)]
      simp [undelimit, dropDelimited]
    simp [wordClawClaimListDecoder, Decoder.list, hf, wordClawClaimDecoder, Decoder.map,
      Decoder.pair, Decoder.bits, undelimit, dropDelimited]

/-! ### 2. Concrete signature scheme, `Unit` parameter, and `ℤ`-valued `WordActMQOps` -/

private def echoSigScheme : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ msg := pure msg
  verify _ msg sig := decide (msg = sig)
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ _ msg sig hsig
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    subst hsig
    simp

private def idSigBound (_ k : ℕ) : ℕ := k

private theorem computableInPolyTime_idSigBound :
    ComputableInPolyTime (fun p : ℕ × ℕ => idSigBound p.1 p.2) encNatPair encUnary :=
  ComputableInPolyTime.snd encUnary encUnary

private theorem idSigBound_holds (n : ℕ) (keys : List Bool × List Bool)
    (_ : keys ∈ (ProbComp.eval (echoSigScheme.keyGen n)).support)
    (msg sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (echoSigScheme.sign keys.2 msg)).support) :
    sig.length ≤ idSigBound n msg.length := by
  simp only [echoSigScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
  subst hsig
  exact le_rfl

private def testBound (_ : ℕ) : ℕ := 2

private theorem computableInPolyTime_testBound :
    ComputableInPolyTime testBound encUnary encNat := by
  unfold testBound
  polytime

private def unitParamEnc : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

private theorem computableInPolyTime_unitParamEnc :
    ComputableInPolyTime unitParamEnc unitParamEnc encBits :=
  ComputableInPolyTime.const []

private def bitsNfEnc (_ : Unit) : List Bool ↪ List Bool := encBits
private def bitsNfDec (d : Unit) : Decoder (bitsNfEnc d) := Decoder.bits
private def bitsCtxEnc (_ : Unit) : List Bool ↪ List Bool := encBits
private def bitsCtxDec (d : Unit) : Decoder (bitsCtxEnc d) := Decoder.bits
private def intMsgEnc (_ : Unit) : ℤ ↪ List Bool := encIntBin
private def intMsgDec (d : Unit) : Decoder (intMsgEnc d) := Decoder.intBin
private def bitsTailEnc (_ : Unit) : List Bool ↪ List Bool := encBits
private def bitsTailDec (d : Unit) : Decoder (bitsTailEnc d) := Decoder.bits

private def fMap (_ : Unit) (r : List Bool) : ℤ := Decoder.intBin.decode r
private def gMap (_ : Unit) (r : List Bool) : List Bool := r

private def comPrefixWord (nf ctx : List Bool) (t : ℕ) : List Bool :=
  encProd encBits (encProd encBits encNat) (nf, ctx, t)

private theorem comPrefixWord_injective :
    Function.Injective (fun p : List Bool × List Bool × ℕ =>
      comPrefixWord p.1 p.2.1 p.2.2) := by
  intro ⟨nf₁, ctx₁, t₁⟩ ⟨nf₂, ctx₂, t₂⟩ h
  have hinj := (encProd encBits (encProd encBits encNat)).injective h
  simpa using hinj

private theorem binaryValue_true_cons (word : List Bool) :
    Cslib.BitString.binaryValue (true :: word) =
      2 ^ word.length + Cslib.BitString.binaryValue word := by
  induction word using List.reverseRecOn with
  | nil => simp [Cslib.BitString.binaryValue]
  | append_singleton w b ih =>
    have hcons : true :: (w ++ [b]) = (true :: w) ++ [b] := rfl
    rw [hcons, Cslib.BitString.binaryValue_snoc, Cslib.BitString.binaryValue_snoc, ih,
      List.length_append, List.length_singleton, Nat.pow_succ]
    omega

private theorem binaryValue_true_cons_injective :
    Function.Injective (fun word : List Bool => Cslib.BitString.binaryValue (true :: word)) := by
  intro w₁ w₂ h
  have hb₁ : 2 ^ w₁.length ≤ Cslib.BitString.binaryValue (true :: w₁) := by
    rw [binaryValue_true_cons]; omega
  have hb₂ : 2 ^ w₂.length ≤ Cslib.BitString.binaryValue (true :: w₂) := by
    rw [binaryValue_true_cons]; omega
  have hu₁ : Cslib.BitString.binaryValue (true :: w₁) < 2 ^ (w₁.length + 1) := by
    have hl := Cslib.BitString.binaryValue_lt_two_pow w₁
    rw [binaryValue_true_cons, Nat.pow_succ]
    omega
  have hu₂ : Cslib.BitString.binaryValue (true :: w₂) < 2 ^ (w₂.length + 1) := by
    have hl := Cslib.BitString.binaryValue_lt_two_pow w₂
    rw [binaryValue_true_cons, Nat.pow_succ]
    omega
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (w₁.length + 1) ≤ 2 ^ w₂.length :=
        Nat.pow_le_pow_right (by decide) hlt
      exact absurd h (Nat.ne_of_lt (lt_of_lt_of_le hu₁ (hpow.trans hb₂)))
    · have hpow : 2 ^ (w₂.length + 1) ≤ 2 ^ w₁.length :=
        Nat.pow_le_pow_right (by decide) hgt
      exact absurd h.symm (Nat.ne_of_lt (lt_of_lt_of_le hu₂ (hpow.trans hb₁)))
  have hlen' : (true :: w₁).length = (true :: w₂).length := by simp [hlen]
  exact (List.cons.inj (Cslib.BitString.binaryValue_injective_of_length_eq hlen' h)).2

private def encodeStateZ (_ : Unit) (nf ctx : List Bool) (t : ℕ) : ℤ :=
  2 * (Cslib.BitString.binaryValue (true :: comPrefixWord nf ctx t) : ℤ)

private def refundEmbedZ (_ : Unit) (x : ℕ) : ℤ := (x : ℤ)

private theorem actEmbed_injOn_two :
    Set.InjOn (actEmbed (encodeStateZ ()) (refundEmbedZ ()))
      {note : Credit.Note (List Bool) (List Bool) | NoteInRange 2 note} := by
  intro n₁ hn₁ n₂ hn₂ heq
  rcases hn₁ with ⟨_, hr₁⟩
  rcases hn₂ with ⟨_, hr₂⟩
  dsimp only [actEmbed, encodeStateZ, refundEmbedZ] at heq
  have hmod : n₁.refund = n₂.refund := by omega
  have hnat :
      Cslib.BitString.binaryValue (true :: comPrefixWord n₁.nullifier n₁.context n₁.credit) =
        Cslib.BitString.binaryValue
          (true :: comPrefixWord n₂.nullifier n₂.context n₂.credit) := by
    omega
  have hpref : comPrefixWord n₁.nullifier n₁.context n₁.credit =
      comPrefixWord n₂.nullifier n₂.context n₂.credit :=
    binaryValue_true_cons_injective hnat
  have hfields :=
    comPrefixWord_injective (a₁ := (n₁.nullifier, n₁.context, n₁.credit))
      (a₂ := (n₂.nullifier, n₂.context, n₂.credit)) hpref
  rcases n₁ with ⟨nf₁, ctx₁, cr₁, rf₁⟩
  rcases n₂ with ⟨nf₂, ctx₂, cr₂, rf₂⟩
  simp only [Prod.mk.injEq] at hfields
  rcases hfields with ⟨rfl, rfl, rfl⟩
  subst hmod
  rfl

-- Negative `(V4)` boundary example: dropping `refund < 2` breaks injectivity of `actEmbed`.
example :
    ∃ n₁ n₂ : Credit.Note (List Bool) (List Bool),
      n₁ ≠ n₂ ∧
        actEmbed (encodeStateZ ()) (refundEmbedZ ()) n₁ =
          actEmbed (encodeStateZ ()) (refundEmbedZ ()) n₂ := by
  let base : ℤ := encodeStateZ () [] [] 0
  have hdiff : encodeStateZ () [] [] 0 ≤ encodeStateZ () [true] [] 0 := by
    have h1 : Cslib.BitString.binaryValue (true :: comPrefixWord [] [] 0) <
        2 ^ ((comPrefixWord [] [] 0).length + 1) := by
      have := Cslib.BitString.binaryValue_lt_two_pow (comPrefixWord [] [] 0)
      rw [binaryValue_true_cons, Nat.pow_succ]; omega
    have h2 : 2 ^ (comPrefixWord [true] [] 0).length ≤
        Cslib.BitString.binaryValue (true :: comPrefixWord [true] [] 0) := by
      rw [binaryValue_true_cons]; omega
    have hlen : (comPrefixWord [] [] 0).length + 1 ≤ (comPrefixWord [true] [] 0).length := by
      simp [comPrefixWord, encProd_apply, encBits_apply]
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hlen
    dsimp only [encodeStateZ]
    omega
  let delta : ℕ := (encodeStateZ () [true] [] 0 - base).toNat
  refine ⟨⟨[], [], 0, delta⟩, ⟨[true], [], 0, 0⟩, by decide, ?_⟩
  simp only [actEmbed, refundEmbedZ]
  omega

private def intWordOps :
    WordActMQOps unitParamEnc bitsNfDec bitsCtxDec intMsgDec bitsTailDec
      fMap gMap encodeStateZ refundEmbedZ where
  canonNullifierWord _ w := w
  canonContextWord _ w := w
  canonMsgWord _ w := encIntBin (Decoder.intBin.decode w)
  canonTailWord _ w := w
  addMsgWord _ w₁ w₂ := encIntBin (Decoder.intBin.decode w₁ + Decoder.intBin.decode w₂)
  fWord _ r := encIntBin (Decoder.intBin.decode r)
  gWord _ r := r
  encodeStateWord _ nf ctx t := encIntBin (encodeStateZ () nf ctx t)
  refundEmbedWord _ x := encIntBin (refundEmbedZ () x)
  canonNullifierWord_polyTime := ComputableInPolyTime.snd encBits encBits
  canonContextWord_polyTime := ComputableInPolyTime.snd encBits encBits
  canonMsgWord_polyTime := by
    have hs := ComputableInPolyTime.snd encBits encBits
    have hd := computableInPolyTime_decodeIntBin.comp hs
    exact hd.of_enc_eq fun _ => rfl
  canonTailWord_polyTime := ComputableInPolyTime.snd encBits encBits
  addMsgWord_polyTime := by
    have hrest := ComputableInPolyTime.snd encBits (encProd encBits encBits)
    have h1 := computableInPolyTime_decodeIntBin.comp hrest.fst'
    have h2 := computableInPolyTime_decodeIntBin.comp hrest.snd'
    exact (ComputableInPolyTime.intBin_add.comp (h1.prod h2)).of_enc_eq fun _ => rfl
  fWord_polyTime :=
    (computableInPolyTime_decodeIntBin.comp (ComputableInPolyTime.snd encBits encBits)).of_enc_eq
      fun _ => rfl
  gWord_polyTime := ComputableInPolyTime.snd encBits encBits
  encodeStateWord_polyTime := by
    have h2 := ComputableInPolyTime.snd encBits Conservation.encComInput
    have hnf := encComInput_nullifier_polyTime h2
    have hctx := encComInput_context_polyTime h2
    have ht := encComInput_credit_polyTime h2
    have hpref : ComputableInPolyTime
        (fun p : List Bool × ComInput => comPrefixWord p.2.nullifier p.2.context p.2.credit)
        (encProd encBits encComInput) encBits :=
      (ComputableInPolyTime.of_eq (f := encProd encBits (encProd encBits encNat))
        (encOut := encBits) fun _ => rfl).comp (hnf.prod (hctx.prod ht))
    have hcons := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) hpref
    have hbv := ComputableInPolyTime.bitsBinaryValue.comp hcons
    have hcast := ComputableInPolyTime.intBin_natCast.comp hbv
    have hmul := ComputableInPolyTime.intBin_mul.comp
      ((ComputableInPolyTime.const (2 : ℤ)).prod hcast)
    exact hmul.of_enc_eq fun _ => rfl
  refundEmbedWord_polyTime :=
    (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd encBits encNat)).of_enc_eq
      fun _ => rfl
  canonNullifierWord_eq := fun () _ => rfl
  canonContextWord_eq := fun () _ => rfl
  canonMsgWord_eq := fun () _ => rfl
  canonTailWord_eq := fun () _ => rfl
  addMsgWord_eq := fun () _ _ => rfl
  fWord_eq := fun () _ => rfl
  gWord_eq := fun () _ => rfl
  encodeStateWord_eq := fun () _ _ _ => rfl
  refundEmbedWord_eq := fun () _ => rfl

private theorem collisionResistant_gMap :
    CollisionResistantFor unitParamEnc (fun _ => PMF.pure ()) gMap := by
  refine CollisionResistantForOn.of_negligible fun adv _ => ?_
  have hfalse : ∀ n d m₁ m₂, isCollisionFor gMap (fun _ _ _ => true) n d m₁ m₂ = false := by
    intro n d m₁ m₂
    by_contra h
    rw [Bool.not_eq_false, isCollisionFor_eq_true_iff] at h
    exact h.2.2.1 h.2.2.2
  have hzero : (fun n => Game.succProbability
      (collisionGameFor (fun _ => PMF.pure ()) gMap (fun _ _ _ => true) adv n)) =
      fun _ => 0 := by
    funext n
    simp only [Game.succProbability, collisionGameFor, Game.withSetup, collisionExperiment,
      hfalse, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [Cslib.Probability.PMF.bind_apply_of_forall _ fun _ => rfl]
    simp
  simpa only [hzero] using negligible_zero

/-! ### 3. Concrete adversaries, certificates, `eval` laws, and non-vacuity checks -/

private def sampleNote : Credit.Note (List Bool) (List Bool) :=
  { nullifier := [false], context := [true], credit := 1, refund := 0 }

private def sampleIssueReq : IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) :=
  { ctx := [true]
    amount := 1
    commitment := intWordOps.comWord [] [false] [true] 1 []
    nullifier := [false]
    opening := [] }

private def sampleOutOfRangeIssueReq :
    IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) :=
  { ctx := [true]
    amount := 2
    commitment := intWordOps.comWord [] [false] [true] 2 []
    nullifier := [false]
    opening := [] }

private def sampleSpendForgedReq :
    SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
  { ctx := [true]
    nullifier := [false]
    debit := 1
    refund := 0
    changeCommitment := intWordOps.comWord [] [true] [true] 0 []
    oldCredit := 1
    oldOpening := []
    oldRefund := 0
    signature := intWordOps.targetWord [] (intWordOps.embedWord [] sampleNote) []
    newNullifier := [true]
    newCredit := 0
    newOpening := [] }

-- Concrete `actAcceptRequestWord_eq` check on an honest issuance request and forged spend request.
example (n : ℕ) (spk : List Bool) :
    intWordOps.actAcceptRequestWord echoSigScheme (unitParamEnc ()) spk []
        (.issue sampleIssueReq) =
      Conservation.acceptRequest (actCom (fMap ()) (gMap ()) (encodeStateZ ()))
        (actTag (refundEmbedZ ())) (targetScheme echoSigScheme (encProd (intMsgEnc ())
          (bitsTailEnc ())) n) spk []
        (requestMap (bitsNfDec ()).decode (bitsCtxDec ()).decode
          (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode (.issue sampleIssueReq)) :=
  intWordOps.actAcceptRequestWord_eq echoSigScheme n () spk [] (.issue sampleIssueReq)

example (n : ℕ) (spk : List Bool) :
    intWordOps.actAcceptRequestWord echoSigScheme (unitParamEnc ()) spk []
        (.spend sampleSpendForgedReq) =
      Conservation.acceptRequest (actCom (fMap ()) (gMap ()) (encodeStateZ ()))
        (actTag (refundEmbedZ ())) (targetScheme echoSigScheme (encProd (intMsgEnc ())
          (bitsTailEnc ())) n) spk []
        (requestMap (bitsNfDec ()).decode (bitsCtxDec ()).decode
          (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode (.spend sampleSpendForgedReq)) :=
  intWordOps.actAcceptRequestWord_eq echoSigScheme n () spk [] (.spend sampleSpendForgedReq)

private def honestIssueAdversary : WordExtractedAdversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encWordRequest (.issue sampleIssueReq))
  return [true]

private theorem isOraclePPT_honestIssueAdversary : IsOraclePPT encBits honestIssueAdversary := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun _ : ℕ × List Bool =>
        List.take 0 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encWordRequest (.issue sampleIssueReq))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 0)
  have hret : ComputableInPolyTime (fun _ : List Bool => ([true] : List Bool)) encBits encBits :=
    ComputableInPolyTime.const _
  simpa only [honestIssueAdversary, bind_pure_comp] using (hq.map hret).isOraclePPT

private def outOfRangeIssueAdversary : WordExtractedAdversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encWordRequest (.issue sampleOutOfRangeIssueReq))
  return [true]

private theorem isOraclePPT_outOfRangeIssueAdversary :
    IsOraclePPT encBits outOfRangeIssueAdversary := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun _ : ℕ × List Bool =>
        List.take 0 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encWordRequest (.issue sampleOutOfRangeIssueReq))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 0)
  have hret : ComputableInPolyTime (fun _ : List Bool => ([true] : List Bool)) encBits encBits :=
    ComputableInPolyTime.const _
  simpa only [outOfRangeIssueAdversary, bind_pure_comp] using (hq.map hret).isOraclePPT

private def forgingSpendAdversary : WordExtractedAdversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encWordRequest (.spend sampleSpendForgedReq))
  return [true]

private theorem isOraclePPT_forgingSpendAdversary :
    IsOraclePPT encBits forgingSpendAdversary := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun _ : ℕ × List Bool =>
        List.take 0 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encWordRequest (.spend sampleSpendForgedReq))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 0)
  have hret : ComputableInPolyTime (fun _ : List Bool => ([true] : List Bool)) encBits encBits :=
    ComputableInPolyTime.const _
  simpa only [forgingSpendAdversary, bind_pure_comp] using (hq.map hret).isOraclePPT

-- Concrete PPT reduction certificates and exact `PMF` law checks on `intWordOps`.
example :
    IsOraclePPT encBits
      (clawReductionWord Conservation.creditNoteDecoder echoSigScheme idSigBound
        intWordOps.targetWord intWordOps.embedWord
        (intWordOps.actNoteForgerWord idSigBound echoSigScheme
          (rangeBoundedAdversaryWord idSigBound testBound honestIssueAdversary))) :=
  isOraclePPT_clawReductionWord Conservation.creditNoteDecoder echoSigScheme
    computableInPolyTime_idSigBound intWordOps.targetWord_polyTime intWordOps.embedWord_polyTime
    (intWordOps.isOraclePPTOn_actNoteForgerWord computableInPolyTime_idSigBound echoSigScheme
      (isOraclePPT_rangeBoundedAdversaryWord computableInPolyTime_idSigBound
        computableInPolyTime_testBound isOraclePPT_honestIssueAdversary)).isOraclePPT

example :
    IsPPTOn (encProd encUnary unitParamEnc) (encProd encBits encBits)
      (fun p =>
        gCollisionFinderWord unitParamEnc echoSigScheme
          (fun _ paramWord note r => intWordOps.targetWord paramWord
            (intWordOps.embedWord paramWord note) r)
          Conservation.creditNoteDecoder
          (intWordOps.actNoteForgerWord idSigBound echoSigScheme honestIssueAdversary)
            p.1 p.2) :=
  isPPTOn_gCollisionFinderWord computableInPolyTime_unitParamEnc echoSigScheme
    (targetWord := fun _ paramWord note r =>
      intWordOps.targetWord paramWord (intWordOps.embedWord paramWord note) r)
    intWordOps.noteTargetWord_polyTime Conservation.creditNoteDecoder
    (intWordOps.isOraclePPTOn_actNoteForgerWord computableInPolyTime_idSigBound echoSigScheme
      isOraclePPT_honestIssueAdversary).isOraclePPT

example (n : ℕ) :
    (ProbComp.eval (runExtractedWord echoSigScheme
      (fun _ paramWord note r => intWordOps.targetWord paramWord
        (intWordOps.embedWord paramWord note) r)
      Conservation.creditNoteDecoder
      (intWordOps.actNoteForgerWord idSigBound echoSigScheme honestIssueAdversary) n
      (unitParamEnc ()))).map
        (executionMapMessage (noteMap (bitsNfDec ()).decode (bitsCtxDec ()).decode)) =
      ProbComp.eval (runExtracted (targetScheme echoSigScheme (encProd (intMsgEnc ())
          (bitsTailEnc ())) n)
        (Credit.target (actCom (fMap ()) (gMap ()) (encodeStateZ ())) (actTag (refundEmbedZ ())))
        (Conservation.noteForger (actCom (fMap ()) (gMap ()) (encodeStateZ ()))
          (actTag (refundEmbedZ ()))
          (targetScheme echoSigScheme (encProd (intMsgEnc ()) (bitsTailEnc ())) n)
          (toActTyped (bitsNfDec ()) (bitsCtxDec ()) (intMsgDec ()) (bitsTailDec ())
            honestIssueAdversary n (unitParamEnc ())))) :=
  intWordOps.eval_runExtracted_actNoteForgerWord_eq echoSigScheme idSigBound
    (fun m pk sk hkeys => idSigBound_holds m (pk, sk) hkeys) honestIssueAdversary n () rfl rfl

-- Non-vacuity of `WordStructuredClawUnforgeable`: a zero-query PPT claw forger breaks
-- `echoSigScheme` with probability `1`.
private def echoClawClaim : WordClawClaim :=
  { message := encIntBin 0, opening := [], preimage := encProd encIntBin encBits (0, []) }

private def echoClawForger : WordClawAdversary := fun _ _ =>
  pure (encWordClawClaimList [echoClawClaim])

private theorem isOraclePPT_echoClawForger : IsOraclePPT encBits echoClawForger := by
  unfold echoClawForger
  ppt

private theorem not_wordStructuredClawUnforgeable_echoSigScheme :
    ¬ WordStructuredClawUnforgeable unitParamEnc (fun _ => PMF.pure ()) echoSigScheme
        (fun _ => ℤ) (fun _ => List Bool) intMsgEnc intMsgDec bitsTailEnc
        (fun d => UOV.structuredTarget (fMap d) (gMap d)) := by
  intro hClaw
  have hneg := Game.Indistinguishable.negligible_succProbability hClaw echoClawForger
    isOraclePPT_echoClawForger
  have hprob : ∀ n : ℕ,
      Game.succProbability
        (clawWordGame unitParamEnc (fun _ => PMF.pure ()) echoSigScheme
          (fun _ => ℤ) (fun _ => List Bool) intMsgEnc intMsgDec bitsTailEnc
          (fun d => UOV.structuredTarget (fMap d) (gMap d)) echoClawForger n) = 1 := by
    intro n
    have hkg : echoSigScheme.keyGen n = pure ([], []) := rfl
    simp only [Game.succProbability, clawWordGame, Game.withSetup_pure, clawExperiment, runClaw,
      WordClawAdversary.toTyped, echoClawForger, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, targetScheme_keyGen, hkg, PMF.pure_bind,
      ProbOracleComp.runLog, ProbOracleComp.runState, ProbOracleComp.simulate_pure,
      map_pure, wordClawClaimListDecoder.decode_enc, OracleComp.interpret_pure,
      StateT.run_pure, PMF.pure_map]
    have hmsg0 : (intMsgDec ()).decode echoClawClaim.message = 0 := Decoder.intBin.decode_enc 0
    have h0 : Decoder.intBin.decode [] = 0 := by
      simp [Decoder.intBin, decodeIntBin, Decoder.nat, ofBits]
    have hacc : clawAccept (targetScheme echoSigScheme (encProd (intMsgEnc ()) (bitsTailEnc ())) n)
        (UOV.structuredTarget (fMap ()) (gMap ()))
        { publicKey := []
          claims := ([echoClawClaim]).map
            fun c => ⟨(intMsgDec ()).decode c.message, c.opening, c.preimage⟩
          log := [] } = true := by
      rw [List.map_cons, List.map_nil, hmsg0]
      simp [clawAccept, echoClawClaim, targetScheme, echoSigScheme, UOV.structuredTarget,
        fMap, gMap, intMsgEnc, bitsTailEnc, h0]
    rw [hacc]
    simp
  exact not_negligible_const one_ne_zero (by simpa [hprob] using hneg)

-- Concrete `actMQConservationWordGame` evaluations:
-- 1) honest in-range issuance has win probability `0`;
example (n : ℕ) :
    actMQConservationWordGame unitParamEnc (fun _ => PMF.pure ()) testBound
      bitsNfDec bitsCtxDec intMsgDec bitsTailDec fMap gMap encodeStateZ refundEmbedZ
      echoSigScheme honestIssueAdversary n true = 0 := by
  have hkg : echoSigScheme.keyGen n = pure ([], []) := rfl
  have hdec : Conservation.wordRequestDecoder.decode (encWordRequest (.issue sampleIssueReq)) =
      .issue sampleIssueReq := Conservation.wordRequestDecoder.decode_enc _
  simp only [actMQConservationWordGame, Game.withSetup_pure, actMQConservationExperiment,
    Conservation.extractedConservationExperiment, Conservation.runExtractedConservation,
    rangeBoundedAdversary, toActTyped, honestIssueAdversary, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, targetScheme_keyGen, hkg, PMF.pure_bind,
    bind_pure_comp, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    ProbOracleComp.runLogWith, ProbOracleComp.runState_map, StateT.run_map]
  rw [hdec]
  have hbound :
      requestInRange (testBound n)
          (requestMap (bitsNfDec ()).decode (bitsCtxDec ()).decode
            (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode
            ((.issue sampleIssueReq :
              Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
                (List Bool)))) = true := by
    simp [requestInRange, testBound, requestMap, sampleIssueReq]
  simp only [hbound, ↓reduceIte, ProbOracleComp.runState_query,
    ProbOracleComp.logOracle_run, Conservation.extractedIssuerOracle, List.map_nil]
  have hc :
      intWordOps.comWord [] [false] [true] 1 [] =
        encProd (intMsgEnc ()) (bitsTailEnc ())
          (actCom (fMap ()) (gMap ()) (encodeStateZ ()) [false] [true] 1 []) :=
    intWordOps.comWord_eq () [false] [true] 1 []
  have hacc : Conservation.acceptRequest (actCom (fMap ()) (gMap ()) (encodeStateZ ()))
      (actTag (refundEmbedZ ()))
      (targetScheme echoSigScheme (encProd (intMsgEnc ()) (bitsTailEnc ())) n) [] []
      (requestMap (bitsNfDec ()).decode (bitsCtxDec ()).decode
        (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode (.issue sampleIssueReq)) = true := by
    simp only [requestMap, sampleIssueReq, bitsNfDec, bitsCtxDec, Decoder.bits]
    rw [hc, (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode_enc]
    simp [Conservation.acceptRequest, Conservation.acceptLocal]
  have hsign (msg : List Bool) : echoSigScheme.sign [] msg = pure msg := rfl
  simp only [hacc, ↓reduceIte, targetScheme_sign, hsign, map_pure, ProbComp.eval_pure,
    PMF.pure_map]
  simp [Conservation.extractedConservationAccept, Conservation.issuedAmount, Conservation.issuesIn,
    Conservation.grantedRefund, Conservation.spentDebit, Conservation.spendsIn, Conservation.spends,
    requestMap, sampleIssueReq, bitsCtxDec, Decoder.bits]

-- 2) `(V4)` out-of-range issuance (`amount = 2`) is rejected by `rangeBoundedAdversary`
-- (`prob = 0`);
example (n : ℕ) :
    actMQConservationWordGame unitParamEnc (fun _ => PMF.pure ()) testBound
      bitsNfDec bitsCtxDec intMsgDec bitsTailDec fMap gMap encodeStateZ refundEmbedZ
      echoSigScheme outOfRangeIssueAdversary n true = 0 := by
  have hkg : echoSigScheme.keyGen n = pure ([], []) := rfl
  have hdec : Conservation.wordRequestDecoder.decode
      (encWordRequest (.issue sampleOutOfRangeIssueReq)) = .issue sampleOutOfRangeIssueReq :=
    Conservation.wordRequestDecoder.decode_enc _
  simp only [actMQConservationWordGame, Game.withSetup_pure, actMQConservationExperiment,
    Conservation.extractedConservationExperiment, Conservation.runExtractedConservation,
    rangeBoundedAdversary, toActTyped, outOfRangeIssueAdversary, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, targetScheme_keyGen, hkg, PMF.pure_bind,
    bind_pure_comp, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rw [hdec]
  have hbound :
      requestInRange (testBound n)
          (requestMap (bitsNfDec ()).decode (bitsCtxDec ()).decode
            (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode
            ((.issue sampleOutOfRangeIssueReq :
              Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
                (List Bool)))) = false := by
    simp [requestInRange, testBound, requestMap, sampleOutOfRangeIssueReq]
  simp only [hbound, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_map, ProbOracleComp.runState_pure, StateT.run_map, StateT.run_pure]
  simp [Conservation.extractedConservationAccept, Conservation.issuedAmount, Conservation.issuesIn,
    Conservation.grantedRefund, Conservation.spentDebit, Conservation.spendsIn, Conservation.spends]

-- 3) uncertified spend against `echoSigScheme` succeeds in violating conservation (`prob = 1`).
example (n : ℕ) :
    actMQConservationWordGame unitParamEnc (fun _ => PMF.pure ()) testBound
      bitsNfDec bitsCtxDec intMsgDec bitsTailDec fMap gMap encodeStateZ refundEmbedZ
      echoSigScheme forgingSpendAdversary n true = 1 := by
  have hkg : echoSigScheme.keyGen n = pure ([], []) := rfl
  have hdec : Conservation.wordRequestDecoder.decode
      (encWordRequest (.spend sampleSpendForgedReq)) = .spend sampleSpendForgedReq :=
    Conservation.wordRequestDecoder.decode_enc _
  simp only [actMQConservationWordGame, Game.withSetup_pure, actMQConservationExperiment,
    Conservation.extractedConservationExperiment, Conservation.runExtractedConservation,
    rangeBoundedAdversary, toActTyped, forgingSpendAdversary, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, targetScheme_keyGen, hkg, PMF.pure_bind,
    bind_pure_comp, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rw [hdec]
  have hbound :
      requestInRange (testBound n)
          (requestMap (bitsNfDec ()).decode (bitsCtxDec ()).decode
            (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode
            (.spend sampleSpendForgedReq)) = true := by
    simp [requestInRange, testBound, requestMap, sampleSpendForgedReq]
  simp only [hbound, ↓reduceIte, ProbOracleComp.runLogWith, ProbOracleComp.runState_map,
    ProbOracleComp.runState_query, StateT.run_map, ProbOracleComp.logOracle_run,
    Conservation.extractedIssuerOracle, List.map_nil]
  have hc2 :
      intWordOps.comWord [] [true] [true] 0 [] =
        encProd (intMsgEnc ()) (bitsTailEnc ())
          (actCom (fMap ()) (gMap ()) (encodeStateZ ()) [true] [true] 0 []) :=
    intWordOps.comWord_eq () [true] [true] 0 []
  have he :
      intWordOps.embedWord [] sampleNote =
        intMsgEnc () (actEmbed (encodeStateZ ()) (refundEmbedZ ()) sampleNote) :=
    intWordOps.embedWord_eq () sampleNote
  have ht :
      intWordOps.targetWord [] (intWordOps.embedWord [] sampleNote) [] =
        encProd (intMsgEnc ()) (bitsTailEnc ())
          (UOV.structuredTarget (fMap ()) (gMap ())
            ((intMsgDec ()).decode (intWordOps.embedWord [] sampleNote)) []) :=
    intWordOps.targetWord_eq () (intWordOps.embedWord [] sampleNote) []
  have hacc : Conservation.acceptRequest (actCom (fMap ()) (gMap ()) (encodeStateZ ()))
      (actTag (refundEmbedZ ()))
      (targetScheme echoSigScheme (encProd (intMsgEnc ()) (bitsTailEnc ())) n) [] []
      (requestMap (bitsNfDec ()).decode (bitsCtxDec ()).decode
        (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode
        (.spend sampleSpendForgedReq)) = true := by
    simp only [requestMap, sampleSpendForgedReq, bitsNfDec, bitsCtxDec, Decoder.bits]
    rw [hc2, ht, he, (intMsgDec ()).decode_enc,
      (Decoder.pair (intMsgDec ()) (bitsTailDec ())).decode_enc]
    simp [Conservation.acceptRequest, Conservation.acceptLocal, Conservation.hasSpentNullifier,
      Conservation.SpendRequest.inputNote, targetScheme_verify, echoSigScheme,
      credit_target_actCom_actTag, sampleNote]
  have hsign (msg : List Bool) : echoSigScheme.sign [] msg = pure msg := rfl
  simp only [hacc, ↓reduceIte, targetScheme_sign, hsign, map_pure, ProbComp.eval_pure,
    PMF.pure_map]
  simp [Conservation.extractedConservationAccept, Conservation.issuedAmount, Conservation.issuesIn,
    Conservation.grantedRefund, Conservation.spentDebit, Conservation.spendsIn,
    Conservation.spends, requestMap, sampleSpendForgedReq, bitsCtxDec, Decoder.bits]

-- Headline theorem instantiation on `intWordOps` and `gMap` (`CollisionResistantFor` proved
-- above): assuming `WordStructuredClawUnforgeable` on `S`, any PPT adversary such as
-- `forgingSpendAdversary` has negligible winning probability in `actMQConservationWordGame`.
example (S : WordSignatureScheme)
    (hClaw : WordStructuredClawUnforgeable unitParamEnc (fun _ => PMF.pure ()) S
      (fun _ => ℤ) (fun _ => List Bool) intMsgEnc intMsgDec bitsTailEnc
      (fun d => UOV.structuredTarget (fMap d) (gMap d))) :
    Negligible (fun n => Game.succProbability
      (actMQConservationWordGame unitParamEnc (fun _ => PMF.pure ()) testBound
        bitsNfDec bitsCtxDec intMsgDec bitsTailDec fMap gMap encodeStateZ refundEmbedZ
        S forgingSpendAdversary n)) :=
  negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable
    computableInPolyTime_unitParamEnc (fun _ => PMF.pure ()) testBound
    computableInPolyTime_testBound bitsNfDec bitsCtxDec intMsgDec bitsTailDec fMap gMap
    encodeStateZ refundEmbedZ intWordOps (fun _ _ _ => actEmbed_injOn_two) S hClaw
    collisionResistant_gMap forgingSpendAdversary isOraclePPT_forgingSpendAdversary

/-! ### 4. Finite-field `Fin 4 → ZMod 257` instantiation and boundary regressions -/

private def zmod257Enc : ZMod 257 ↪ List Bool :=
  ⟨fun a => encNat a.val, encNat.injective.comp (ZMod.val_injective 257)⟩

private def zmod257Dec : Decoder zmod257Enc where
  decode w := (Decoder.nat.decode w : ZMod 257)
  decode_enc a := by
    simp only [zmod257Enc, Function.Embedding.coeFn_mk, Decoder.nat.decode_enc,
      ZMod.natCast_zmod_val]
  computable :=
    ((ComputableInPolyTime.binary_mod' Decoder.nat.computableInPolyTime
      (ComputableInPolyTime.const 257)).of_enc_eq fun w => by
        simp only [zmod257Enc, Function.Embedding.coeFn_mk, ZMod.val_natCast]).exists_degree

private def zmodNfEnc (_ : Unit) : ZMod 257 ↪ List Bool := zmod257Enc
private def zmodNfDec (d : Unit) : Decoder (zmodNfEnc d) := zmod257Dec
private def zmodCtxEnc (_ : Unit) : ZMod 257 ↪ List Bool := zmod257Enc
private def zmodCtxDec (d : Unit) : Decoder (zmodCtxEnc d) := zmod257Dec
private def fin4ZModEnc (_ : Unit) : (Fin 4 → ZMod 257) ↪ List Bool := encFinFn 4 zmod257Enc
private def fin4ZModDec (d : Unit) : Decoder (fin4ZModEnc d) := Decoder.finFn 4 zmod257Dec

private def bound256 (_ : ℕ) : ℕ := 256

private theorem computableInPolyTime_bound256 :
    ComputableInPolyTime bound256 encUnary encNat := by
  unfold bound256
  polytime

private def fMapZMod (_ : Unit) (r : List Bool) : Fin 4 → ZMod 257 :=
  (fin4ZModDec ()).decode r

private def encodeStateZMod (_ : Unit) (nf ctx : ZMod 257) (t : ℕ) : Fin 4 → ZMod 257 :=
  ![nf, ctx, (t : ZMod 257), 0]

private def refundEmbedZMod (_ : Unit) (x : ℕ) : Fin 4 → ZMod 257 :=
  ![0, 0, 0, (x : ZMod 257)]

private theorem zmod257_natCast_inj {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (heq : (a : ZMod 257) = (b : ZMod 257)) : a = b := by
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hval
  exact hval

-- Non-vacuous finite-field `(V4)` injectivity on `Credit.Note (ZMod 257) (ZMod 257)` into
-- `Fin 4 → ZMod 257`.
private theorem actEmbed_fin4_zmod257_injOn :
    Set.InjOn (actEmbed (encodeStateZMod ()) (refundEmbedZMod ()))
      {note : Credit.Note (ZMod 257) (ZMod 257) | NoteInRange 256 note} := by
  refine actEmbed_injOn_of_disjoint 256 (fun i : Fin 4 => decide (i = 3))
    (encodeStateZMod ()) (refundEmbedZMod ()) ?_ ?_ ?_ ?_
  · intro nf ctx t i hi
    simp only [decide_eq_true_eq] at hi
    subst hi
    rfl
  · intro x i hi
    simp only [decide_eq_false_iff_not] at hi
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hi
  · intro nf₁ nf₂ ctx₁ ctx₂ t₁ t₂ ht₁ ht₂ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [encodeStateZMod, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    exact ⟨h0, h1, zmod257_natCast_inj ht₁ ht₂ h2⟩
  · intro x₁ hx₁ x₂ hx₂ h
    have h3 := congrFun h 3
    simp only [refundEmbedZMod, Matrix.cons_val] at h3
    exact zmod257_natCast_inj hx₁ hx₂ h3

-- Negative pigeonhole boundary test: with unbounded `List Bool` nullifiers/contexts and any
-- positive bound `b > 0`, NO `actEmbed` into the finite space `Fin 4 → ZMod 257` can satisfy
-- `Set.InjOn` on `{note | NoteInRange b note}`.
example (encodeState : List Bool → List Bool → ℕ → (Fin 4 → ZMod 257))
    (refundEmbed : ℕ → (Fin 4 → ZMod 257)) {b : ℕ} (hb : 0 < b) :
    ¬ Set.InjOn (actEmbed encodeState refundEmbed)
        {note : Credit.Note (List Bool) (List Bool) | NoteInRange b note} := by
  intro hinj
  have hnatInj : Function.Injective
      (fun k : ℕ => actEmbed encodeState refundEmbed ⟨List.replicate k true, [], 0, 0⟩) := by
    intro k₁ k₂ h
    have heq := hinj (show NoteInRange b ⟨List.replicate k₁ true, [], 0, 0⟩ from ⟨hb, hb⟩)
      (show NoteInRange b ⟨List.replicate k₂ true, [], 0, 0⟩ from ⟨hb, hb⟩) h
    have hnf := congrArg (List.length ∘ Credit.Note.nullifier) heq
    simpa only [Function.comp_def, List.length_replicate] using hnf
  have _ : Finite ℕ := Finite.of_injective _ hnatInj
  exact not_finite ℕ

private theorem computableInPolyTime_zmod257Add :
    ComputableInPolyTime (fun p : ZMod 257 × ZMod 257 => p.1 + p.2)
      (encProd zmod257Enc zmod257Enc) zmod257Enc := by
  have h1 : ComputableInPolyTime (fun p : ZMod 257 × ZMod 257 => p.1.val)
      (encProd zmod257Enc zmod257Enc) encNat :=
    (ComputableInPolyTime.fst zmod257Enc zmod257Enc).of_enc_eq fun _ => rfl
  have h2 : ComputableInPolyTime (fun p : ZMod 257 × ZMod 257 => p.2.val)
      (encProd zmod257Enc zmod257Enc) encNat :=
    (ComputableInPolyTime.snd zmod257Enc zmod257Enc).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' h1 h2)
    (ComputableInPolyTime.const 257)).of_enc_eq fun p => by
      simp only [zmod257Enc, Function.Embedding.coeFn_mk, ZMod.val_add]

private theorem computableInPolyTime_zmod257NatCast :
    ComputableInPolyTime (fun x : ℕ => (x : ZMod 257)) encNat zmod257Enc :=
  (ComputableInPolyTime.binary_mod' ComputableInPolyTime.id'
    (ComputableInPolyTime.const 257)).of_enc_eq fun x => by
      simp only [zmod257Enc, Function.Embedding.coeFn_mk, ZMod.val_natCast]

private def zmodWordOps :
    WordActMQOps unitParamEnc zmodNfDec zmodCtxDec fin4ZModDec bitsTailDec
      fMapZMod gMap encodeStateZMod refundEmbedZMod where
  canonNullifierWord _ w := zmod257Enc (zmod257Dec.decode w)
  canonContextWord _ w := zmod257Enc (zmod257Dec.decode w)
  canonMsgWord _ w := fin4ZModEnc () ((fin4ZModDec ()).decode w)
  canonTailWord _ w := w
  addMsgWord _ w₁ w₂ := fin4ZModEnc () ((fin4ZModDec ()).decode w₁ + (fin4ZModDec ()).decode w₂)
  fWord _ r := fin4ZModEnc () ((fin4ZModDec ()).decode r)
  gWord _ r := r
  encodeStateWord _ nf ctx t :=
    fin4ZModEnc () (encodeStateZMod () (zmod257Dec.decode nf) (zmod257Dec.decode ctx) t)
  refundEmbedWord _ x := fin4ZModEnc () (refundEmbedZMod () x)
  canonNullifierWord_polyTime :=
    (zmod257Dec.computableInPolyTime.comp
      (ComputableInPolyTime.snd encBits encBits)).of_enc_eq fun _ => rfl
  canonContextWord_polyTime :=
    (zmod257Dec.computableInPolyTime.comp
      (ComputableInPolyTime.snd encBits encBits)).of_enc_eq fun _ => rfl
  canonMsgWord_polyTime :=
    ((fin4ZModDec ()).computableInPolyTime.comp
      (ComputableInPolyTime.snd encBits encBits)).of_enc_eq fun _ => rfl
  canonTailWord_polyTime := ComputableInPolyTime.snd encBits encBits
  addMsgWord_polyTime :=
    (ComputableInPolyTime.finFn fun i =>
      computableInPolyTime_zmod257Add.comp
        (((ComputableInPolyTime.finFn_apply zmod257Enc i).comp
            ((fin4ZModDec ()).computableInPolyTime.comp
              (ComputableInPolyTime.snd encBits (encProd encBits encBits)).fst')).prod
          ((ComputableInPolyTime.finFn_apply zmod257Enc i).comp
            ((fin4ZModDec ()).computableInPolyTime.comp
              (ComputableInPolyTime.snd encBits (encProd encBits encBits)).snd')))).of_enc_eq
      fun _ => rfl
  fWord_polyTime :=
    ((fin4ZModDec ()).computableInPolyTime.comp
      (ComputableInPolyTime.snd encBits encBits)).of_enc_eq fun _ => rfl
  gWord_polyTime := ComputableInPolyTime.snd encBits encBits
  encodeStateWord_polyTime :=
    (ComputableInPolyTime.finFn fun
      | ⟨0, _⟩ => zmod257Dec.computableInPolyTime.comp
          (encComInput_nullifier_polyTime
            (ComputableInPolyTime.snd encBits Conservation.encComInput))
      | ⟨1, _⟩ => zmod257Dec.computableInPolyTime.comp
          (encComInput_context_polyTime
            (ComputableInPolyTime.snd encBits Conservation.encComInput))
      | ⟨2, _⟩ => computableInPolyTime_zmod257NatCast.comp
          (encComInput_credit_polyTime
            (ComputableInPolyTime.snd encBits Conservation.encComInput))
      | ⟨3, _⟩ => ComputableInPolyTime.const (0 : ZMod 257)).of_enc_eq fun _ => rfl
  refundEmbedWord_polyTime :=
    (ComputableInPolyTime.finFn fun
      | ⟨0, _⟩ => ComputableInPolyTime.const (0 : ZMod 257)
      | ⟨1, _⟩ => ComputableInPolyTime.const (0 : ZMod 257)
      | ⟨2, _⟩ => ComputableInPolyTime.const (0 : ZMod 257)
      | ⟨3, _⟩ => computableInPolyTime_zmod257NatCast.comp
          (ComputableInPolyTime.snd encBits encNat)).of_enc_eq fun _ => rfl
  canonNullifierWord_eq := fun () _ => rfl
  canonContextWord_eq := fun () _ => rfl
  canonMsgWord_eq := fun () _ => rfl
  canonTailWord_eq := fun () _ => rfl
  addMsgWord_eq := fun () _ _ => rfl
  fWord_eq := fun () _ => rfl
  gWord_eq := fun () _ => rfl
  encodeStateWord_eq := fun () _ _ _ => rfl
  refundEmbedWord_eq := fun () _ => rfl

private def zmodSampleNote : Credit.Note (List Bool) (List Bool) :=
  { nullifier := zmod257Enc 0, context := zmod257Enc 1, credit := 1, refund := 0 }

private def zmodIssueReq : IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) :=
  { ctx := zmod257Enc 1
    amount := 1
    commitment := zmodWordOps.comWord [] (zmod257Enc 0) (zmod257Enc 1) 1 []
    nullifier := zmod257Enc 0
    opening := [] }

private def zmodOutOfRangeIssueReq :
    IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) :=
  { ctx := zmod257Enc 1
    amount := 257
    commitment := zmodWordOps.comWord [] (zmod257Enc 0) (zmod257Enc 1) 257 []
    nullifier := zmod257Enc 0
    opening := [] }

private def zmodSpendForgedReq :
    SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
  { ctx := zmod257Enc 1
    nullifier := zmod257Enc 0
    debit := 1
    refund := 0
    changeCommitment := zmodWordOps.comWord [] (zmod257Enc 2) (zmod257Enc 1) 0 []
    oldCredit := 1
    oldOpening := []
    oldRefund := 0
    signature := zmodWordOps.targetWord [] (zmodWordOps.embedWord [] zmodSampleNote) []
    newNullifier := zmod257Enc 2
    newCredit := 0
    newOpening := [] }

-- Out-of-width colliding spend: uses raw 9-bit `encNat 257 ≠ zmod257Enc 0` and
-- `encNat 258 ≠ zmod257Enc 1`, both aliasing `(0, 1) : ZMod 257 × ZMod 257`.
private def zmodCollidingSpendReq :
    SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
  { zmodSpendForgedReq with
    ctx := encNat 258
    nullifier := encNat 257 }

private def zmodForgingSpendAdversary : WordExtractedAdversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encWordRequest (.spend zmodSpendForgedReq))
  return zmod257Enc 1

private theorem isOraclePPT_zmodForgingSpendAdversary :
    IsOraclePPT encBits zmodForgingSpendAdversary := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun _ : ℕ × List Bool =>
        List.take 0 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encWordRequest (.spend zmodSpendForgedReq))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 0)
  have hret : ComputableInPolyTime (fun _ : List Bool => zmod257Enc 1) encBits encBits :=
    ComputableInPolyTime.const _
  simpa only [zmodForgingSpendAdversary, bind_pure_comp] using (hq.map hret).isOraclePPT

private def zmodOutOfRangeIssueAdversary : WordExtractedAdversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encWordRequest (.issue zmodOutOfRangeIssueReq))
  return zmod257Enc 1

-- Positive finite-field instantiation of the headline conservation theorem on `Fin 4 → ZMod 257`
-- (`bound = 256`), with non-vacuous `hembed := actEmbed_fin4_zmod257_injOn`.
example (S : WordSignatureScheme)
    (hClaw : WordStructuredClawUnforgeable unitParamEnc (fun _ => PMF.pure ()) S
      (fun _ => Fin 4 → ZMod 257) (fun _ => List Bool) fin4ZModEnc fin4ZModDec bitsTailEnc
      (fun d => UOV.structuredTarget (fMapZMod d) (gMap d))) :
    Negligible (fun n => Game.succProbability
      (actMQConservationWordGame unitParamEnc (fun _ => PMF.pure ()) bound256
        zmodNfDec zmodCtxDec fin4ZModDec bitsTailDec fMapZMod gMap encodeStateZMod refundEmbedZMod
        S zmodForgingSpendAdversary n)) :=
  negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable
    computableInPolyTime_unitParamEnc (fun _ => PMF.pure ()) bound256
    computableInPolyTime_bound256 zmodNfDec zmodCtxDec fin4ZModDec bitsTailDec fMapZMod gMap
    encodeStateZMod refundEmbedZMod zmodWordOps (fun _ _ _ => actEmbed_fin4_zmod257_injOn) S hClaw
    collisionResistant_gMap zmodForgingSpendAdversary isOraclePPT_zmodForgingSpendAdversary

private theorem zmodIssue_accept (n : ℕ) :
    Conservation.acceptRequest (actCom (fMapZMod ()) (gMap ()) (encodeStateZMod ()))
      (actTag (refundEmbedZMod ()))
      (targetScheme echoSigScheme (encProd (fin4ZModEnc ()) (bitsTailEnc ())) n) [] []
      (requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
        (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode
        (.issue zmodIssueReq)) = true := by
  have hup : unitParamEnc () = [] := rfl
  have hc := zmodWordOps.comWord_eq () (zmod257Enc 0) (zmod257Enc 1) 1 []
  rw [hup] at hc
  simp only [requestMap, zmodIssueReq]
  rw [hc, (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode_enc]
  simp [Conservation.acceptRequest, Conservation.acceptLocal]

private theorem zmodSpend_accept (n : ℕ) (acc : List _)
    (hfresh : Conservation.hasSpentNullifier acc ((zmodCtxDec ()).decode (zmod257Enc 1))
      ((zmodNfDec ()).decode (zmod257Enc 0)) = false) :
    Conservation.acceptRequest (actCom (fMapZMod ()) (gMap ()) (encodeStateZMod ()))
      (actTag (refundEmbedZMod ()))
      (targetScheme echoSigScheme (encProd (fin4ZModEnc ()) (bitsTailEnc ())) n) [] acc
      (requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
        (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode
        (.spend zmodSpendForgedReq)) = true := by
  have hup : unitParamEnc () = [] := rfl
  have hc := zmodWordOps.comWord_eq () (zmod257Enc 2) (zmod257Enc 1) 0 []
  have he := zmodWordOps.embedWord_eq () zmodSampleNote
  have ht := zmodWordOps.targetWord_eq () (zmodWordOps.embedWord [] zmodSampleNote) []
  rw [hup] at hc he ht
  simp only [requestMap, zmodSpendForgedReq]
  rw [hc, ht, he, (fin4ZModDec ()).decode_enc,
    (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode_enc]
  simp [Conservation.acceptRequest, Conservation.acceptLocal, Conservation.SpendRequest.inputNote,
    targetScheme_verify, echoSigScheme, credit_target_actCom_actTag, noteMap, zmodSampleNote,
    hfresh]

private theorem zmodColliding_reject (n : ℕ) (pre : List _) :
    Conservation.acceptRequest (actCom (fMapZMod ()) (gMap ()) (encodeStateZMod ()))
      (actTag (refundEmbedZMod ()))
      (targetScheme echoSigScheme (encProd (fin4ZModEnc ()) (bitsTailEnc ())) n) []
      (pre ++ [requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
        (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode (.spend zmodSpendForgedReq)])
      (requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
        (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode
        (.spend zmodCollidingSpendReq)) = false := by
  have hctx : (zmodCtxDec ()).decode (Nat.bits 258) = (zmodCtxDec ()).decode (zmod257Enc 1) := by
    decide
  have hnf : (zmodNfDec ()).decode (Nat.bits 257) = (zmodNfDec ()).decode (zmod257Enc 0) := by
    decide
  simp [Conservation.acceptRequest, Conservation.hasSpentNullifier, requestMap,
    zmodSpendForgedReq, zmodCollidingSpendReq, hctx, hnf]

-- Positive finite-field winnability witness: forged spend against `echoSigScheme` wins
-- `actMQConservationWordGame` over `Fin 4 → ZMod 257` with probability `1`.
example (n : ℕ) :
    actMQConservationWordGame unitParamEnc (fun _ => PMF.pure ()) bound256
      zmodNfDec zmodCtxDec fin4ZModDec bitsTailDec fMapZMod gMap encodeStateZMod refundEmbedZMod
      echoSigScheme zmodForgingSpendAdversary n true = 1 := by
  have hkg : echoSigScheme.keyGen n = pure ([], []) := rfl
  have hdec : Conservation.wordRequestDecoder.decode
      (encWordRequest (.spend zmodSpendForgedReq)) = .spend zmodSpendForgedReq :=
    Conservation.wordRequestDecoder.decode_enc _
  simp only [actMQConservationWordGame, Game.withSetup_pure, actMQConservationExperiment,
    Conservation.extractedConservationExperiment, Conservation.runExtractedConservation,
    rangeBoundedAdversary, toActTyped, zmodForgingSpendAdversary, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, targetScheme_keyGen, hkg, PMF.pure_bind,
    bind_pure_comp, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rw [hdec]
  have hbound : requestInRange (bound256 n)
      (requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
        (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode
        (.spend zmodSpendForgedReq)) = true := by
    simp [requestInRange, bound256, requestMap, zmodSpendForgedReq]
  simp only [hbound, ↓reduceIte, ProbOracleComp.runLogWith, ProbOracleComp.runState_map,
    ProbOracleComp.runState_query, StateT.run_map, ProbOracleComp.logOracle_run,
    Conservation.extractedIssuerOracle, List.map_nil]
  have hacc := zmodSpend_accept n [] rfl
  have hsign (msg : List Bool) : echoSigScheme.sign [] msg = pure msg := rfl
  simp only [hacc, ↓reduceIte, targetScheme_sign, hsign, map_pure, ProbComp.eval_pure,
    PMF.pure_map]
  simp [Conservation.extractedConservationAccept, Conservation.issuedAmount, Conservation.issuesIn,
    Conservation.grantedRefund, Conservation.spentDebit, Conservation.spendsIn,
    Conservation.spends, requestMap, zmodSpendForgedReq]

-- Negative `(V4)` wraparound boundary test on `Fin 4 → ZMod 257`: `amount = 257` aliases `0` in
-- `ZMod 257` yet is dropped by `rangeBoundedAdversary` (`prob = 0`).
example (n : ℕ) :
    actMQConservationWordGame unitParamEnc (fun _ => PMF.pure ()) bound256
      zmodNfDec zmodCtxDec fin4ZModDec bitsTailDec fMapZMod gMap encodeStateZMod refundEmbedZMod
      echoSigScheme zmodOutOfRangeIssueAdversary n true = 0 := by
  have hkg : echoSigScheme.keyGen n = pure ([], []) := rfl
  have hdec : Conservation.wordRequestDecoder.decode
      (encWordRequest (.issue zmodOutOfRangeIssueReq)) = .issue zmodOutOfRangeIssueReq :=
    Conservation.wordRequestDecoder.decode_enc _
  simp only [actMQConservationWordGame, Game.withSetup_pure, actMQConservationExperiment,
    Conservation.extractedConservationExperiment, Conservation.runExtractedConservation,
    rangeBoundedAdversary, toActTyped, zmodOutOfRangeIssueAdversary, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, targetScheme_keyGen, hkg, PMF.pure_bind,
    bind_pure_comp, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rw [hdec]
  have hbound : requestInRange (bound256 n)
      (requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
        (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode
        ((.issue zmodOutOfRangeIssueReq :
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))) =
      false := by
    simp [requestInRange, bound256, requestMap, zmodOutOfRangeIssueReq]
  simp only [hbound, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_map, ProbOracleComp.runState_pure, StateT.run_map, StateT.run_pure]
  simp [Conservation.extractedConservationAccept, Conservation.issuedAmount, Conservation.issuesIn,
    Conservation.grantedRefund, Conservation.spentDebit, Conservation.spendsIn, Conservation.spends]

-- Negative colliding / out-of-width nullifier & context boundary test: distinct non-canonical
-- words `encNat 257 ≠ zmod257Enc 0` and `encNat 258 ≠ zmod257Enc 1` decode to the same
-- `(ZMod 257)` values, so a second spend attempting double-spend via out-of-width words is
-- rejected by both `actAcceptRequestWord` and typed `Conservation.acceptRequest`.
example (n : ℕ) :
    encNat 257 ≠ zmod257Enc 0 ∧
      encNat 258 ≠ zmod257Enc 1 ∧
      zmod257Dec.decode (encNat 257) = zmod257Dec.decode (zmod257Enc 0) ∧
      zmod257Dec.decode (encNat 258) = zmod257Dec.decode (zmod257Enc 1) ∧
      zmodWordOps.actAcceptRequestWord echoSigScheme (unitParamEnc ()) [] []
        (.spend zmodSpendForgedReq) = true ∧
      zmodWordOps.actAcceptRequestWord echoSigScheme (unitParamEnc ()) []
        [.spend zmodSpendForgedReq] (.spend zmodCollidingSpendReq) = false ∧
      Conservation.acceptRequest (actCom (fMapZMod ()) (gMap ()) (encodeStateZMod ()))
        (actTag (refundEmbedZMod ()))
        (targetScheme echoSigScheme (encProd (fin4ZModEnc ()) (bitsTailEnc ())) n) []
        [requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
          (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode (.spend zmodSpendForgedReq)]
        (requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
          (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode
          (.spend zmodCollidingSpendReq)) = false := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, zmodColliding_reject n []⟩
  · rw [zmodWordOps.actAcceptRequestWord_eq echoSigScheme n () [] [] (.spend zmodSpendForgedReq),
      List.map_nil]
    exact zmodSpend_accept n [] rfl
  · rw [zmodWordOps.actAcceptRequestWord_eq echoSigScheme n () [] [.spend zmodSpendForgedReq]
      (.spend zmodCollidingSpendReq), List.map_singleton]
    exact zmodColliding_reject n []

-- Negative game-level double-spend test: issuing `1` credit under canonical `(0, 1)`, spending it
-- once with canonical `(0, 1)`, and attempting a second spend with colliding out-of-width
-- `(encNat 257, encNat 258)` rejects the second spend (`prob = 0` in `actMQConservationWordGame`).
private def zmodDoubleSpendAdversary : WordExtractedAdversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encWordRequest (.issue zmodIssueReq))
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encWordRequest (.spend zmodSpendForgedReq))
  let _ ← List.take 0 <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool)
    ((), encWordRequest (.spend zmodCollidingSpendReq))
  return zmod257Enc 1

example (n : ℕ) :
    actMQConservationWordGame unitParamEnc (fun _ => PMF.pure ()) bound256
      zmodNfDec zmodCtxDec fin4ZModDec bitsTailDec fMapZMod gMap encodeStateZMod refundEmbedZMod
      echoSigScheme zmodDoubleSpendAdversary n true = 0 := by
  have hkg : echoSigScheme.keyGen n = pure ([], []) := rfl
  have hdec1 := Conservation.wordRequestDecoder.decode_enc (.issue zmodIssueReq)
  have hdec2 := Conservation.wordRequestDecoder.decode_enc (.spend zmodSpendForgedReq)
  have hdec3 := Conservation.wordRequestDecoder.decode_enc (.spend zmodCollidingSpendReq)
  have hacc1 := zmodIssue_accept n
  have hacc2 := zmodSpend_accept n
    [requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
      (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode (.issue zmodIssueReq)] rfl
  have hacc3 := zmodColliding_reject n
    [requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
      (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode (.issue zmodIssueReq)]
  simp only [List.singleton_append] at hacc3
  have hb1 : requestInRange (bound256 n)
      (requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
        (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode
        ((.issue zmodIssueReq :
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))) =
      true := by
    simp [requestInRange, bound256, requestMap, zmodIssueReq]
  have hb2 : requestInRange (bound256 n)
      (requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
        (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode
        (.spend zmodSpendForgedReq)) = true := by
    simp [requestInRange, bound256, requestMap, zmodSpendForgedReq]
  have hb3 : requestInRange (bound256 n)
      (requestMap (zmodNfDec ()).decode (zmodCtxDec ()).decode
        (Decoder.pair (fin4ZModDec ()) (bitsTailDec ())).decode
        (.spend zmodCollidingSpendReq)) = true := by
    simp [requestInRange, bound256, requestMap, zmodCollidingSpendReq, zmodSpendForgedReq]
  have hsign (msg : List Bool) : echoSigScheme.sign [] msg = pure msg := rfl
  simp only [actMQConservationWordGame, Game.withSetup_pure, actMQConservationExperiment,
    Conservation.extractedConservationExperiment, Conservation.runExtractedConservation,
    rangeBoundedAdversary, toActTyped, zmodDoubleSpendAdversary, ProbComp.eval_pure,
    targetScheme_keyGen, hkg, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, pure_bind, hdec1, hdec2, hdec3,
    hb1, hb2, hb3, ↓reduceIte, ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_map, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_map, StateT.run_pure, ProbOracleComp.logOracle_run,
    Conservation.extractedIssuerOracle, List.map_nil, List.map_cons, List.nil_append,
    List.cons_append, hacc1, hacc2, hacc3, Bool.false_eq_true, targetScheme_sign, hsign,
    map_pure]
  simp [Conservation.extractedConservationAccept, Conservation.issuedAmount, Conservation.issuesIn,
    Conservation.grantedRefund, Conservation.spentDebit, Conservation.spendsIn,
    Conservation.spends, requestMap, zmodIssueReq, zmodSpendForgedReq]

end CslibFrontierTests.Crypto.AnonymousTokenACTMQPolyTime
