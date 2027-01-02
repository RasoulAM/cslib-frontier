/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Separations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level Definition 3 Games, Law Equalities, and Oracle-PPT Reduction Certificates

Provides the word-level Definition 3 anonymity games (`wordDef3WorldGame`,
`wordHijackDef3WorldGame`), uniform strict oracle-PPT realizations for all three Definition 3
adversary reductions from `VoleIHAT.Separations` (`wrapSingletonAnonAdv`,
`unwrapHijackAnonAdv`, `twoAnchorCompletenessAdv`), and exact `PMF` law-equality theorems
connecting every `*Word` reduction back to `def3WorldGame` (and to the word-level games) under
the reply-length bound `WordDef3ReplyBounded`:

* **Word-level Definition 3 oracles and games (`wordDef3Oracle`, `wordDef3WorldGame`,
  `wordHijackDef3Oracle`, `wordHijackDef3WorldGame`, `WordDef3ReplyBounded`):** model adaptive
  single-channel `List Bool` adversaries interacting with `def3Oracle` via total query decoding
  and framed reply encoding, reusing `Cslib.Crypto.AnonymousToken.encParamInput` directly for
  `(n, word)` schedules.
* **`wrapSingletonAnonAdvWord` (`isOraclePPT_wrapSingletonAnonAdvWord`,
  `eval_wordDef3WorldGame_wrapSingletonAnonAdvWord_eq`,
  `advantage_wordDef3WorldGame_sabotageSingleton_eq`):** strict oracle-PPT certificate and exact
  `PMF` law and advantage equality linking `sabotageSingleton` back to `def3WorldGame` and
  `wordDef3WorldGame`.
* **`unwrapHijackAnonAdvWord` (`isOraclePPT_unwrapHijackAnonAdvWord`,
  `eval_wordDef3WorldGame_unwrapHijackAnonAdvWord_eq`,
  `advantage_wordHijackDef3WorldGame_eq`):** strict oracle-PPT certificate and exact `PMF` law
  and advantage equality linking `piHijack` back to `def3WorldGame` and `wordDef3WorldGame`.
* **`twoAnchorCompletenessAdvWord` (`WordMultiShowScheme`, `TwoAnchorWordInput`,
  `isOraclePPTOn_twoAnchorCompletenessAdvWord`,
  `eval_wordDef3WorldGame_twoAnchorCompletenessAdvWord_eq`,
  `maliciousAnchor_failure_le_of_anon_two_anchors_word`):** strict oracle-PPT certificate for an
  adaptive malicious responder `malResp`, exact `PMF` law equality to `def3WorldGame`, and the
  resulting word-level `|P| ≥ 2` completeness bound.

## Main definitions

* `Cslib.Crypto.AnonymousToken.VoleIHAT.wordMultiShowTypes`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.WordDef3Adversary`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.WordIssueInput`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.WordVrfyInput`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.WordMultiShowScheme`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.TwoAnchorWordInput`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.wordDef3Oracle`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.wordDef3WorldGame`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.WordDef3ReplyBounded`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.wordHijackDef3Oracle`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.wordHijackDef3WorldGame`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def3WordToTyped`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def3HijackWordToTyped`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.wrapSingletonAnonAdvWord`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.unwrapHijackAnonAdvWord`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.twoAnchorCompletenessAdvWord`.

## Main results

* `Cslib.Crypto.AnonymousToken.VoleIHAT.isOraclePPT_wrapSingletonAnonAdvWord`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.eval_wordDef3WorldGame_wrapSingletonAnonAdvWord_eq`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.advantage_wordDef3WorldGame_sabotageSingleton_eq`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.isOraclePPT_unwrapHijackAnonAdvWord`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.eval_wordDef3WorldGame_unwrapHijackAnonAdvWord_eq`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.advantage_wordHijackDef3WorldGame_eq`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.isOraclePPTOn_twoAnchorCompletenessAdvWord`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.eval_wordDef3WorldGame_twoAnchorCompletenessAdvWord_eq`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.maliciousAnchor_failure_le_of_anon_two_anchors_word`.
-/

namespace Cslib.Crypto.AnonymousToken.VoleIHAT

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp Cslib.Crypto.AnonymousToken
open Turing.MultiTapeTM
open scoped NNReal

public section

/-! ### Public word-level carriers, scheme family, and input records -/

/-- Bit-string carrier bundle for word-level efficiency certification of Definition 3 reductions. -/
abbrev wordMultiShowTypes : MultiShowTypes where
  PK := List Bool
  SK := List Bool
  Key := List Bool
  Context := List Bool
  Challenge := List Bool
  Nullifier := List Bool
  State := List Bool
  Req := List Bool
  Resp := List Bool
  Endorsement := List Bool
  Proof := List Bool

/-- Adaptive word-level Definition 3 adversary on the single `Unit` word channel. -/
abbrev WordDef3Adversary : Type :=
  ℕ → List Bool → FunctionOracleComp Unit Bool

/-- Framed encoding of `IHAT.KeyPair (List Bool) (List Bool)`. -/
enc_structure encWordKeyPair : IHAT.KeyPair (List Bool) (List Bool) where
  pk : encBits, sk : encBits

/-- Input record for polynomial-time `issue` certification on `wordMultiShowTypes`. -/
structure WordIssueInput where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Anchor secret key `sk`. -/
  sk : List Bool
  /-- Issuance context `ctxIss`. -/
  ctxIss : List Bool
  /-- Issuance request `req`. -/
  req : List Bool

/-- Framed encoding of `WordIssueInput`. -/
enc_structure encWordIssueInput : WordIssueInput where
  secParam : encUnary, sk : encBits, ctxIss : encBits, req : encBits

/-- Input record for polynomial-time `vrfy` certification on `wordMultiShowTypes`. -/
structure WordVrfyInput where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Candidate redemption proof `π`. -/
  proof : List Bool
  /-- Ordered policy list `P`. -/
  policy : List (List Bool)
  /-- Issuance context `ctxIss`. -/
  ctxIss : List Bool
  /-- Redemption context `ctxRed`. -/
  ctxRed : List Bool
  /-- Challenge digest `chal`. -/
  chal : List Bool
  /-- Show bound `B`. -/
  bound : ℕ

/-- Framed encoding of `WordVrfyInput`. -/
enc_structure encWordVrfyInput : WordVrfyInput where
  secParam : encUnary, proof : encBits, policy : (encList encBits),
  ctxIss : encBits, ctxRed : encBits, chal : encBits, bound : encNat

/-- Uniform bit-string multi-show IHAT scheme family with strict-PPT `keyGen` and `issue` and
polynomial-time `vrfy`. -/
structure WordMultiShowScheme where
  /-- Underlying `MultiShowScheme` at security parameter `n`. -/
  scheme : ℕ → MultiShowScheme wordMultiShowTypes
  /-- Key generation is uniform strict PPT in unary `n`. -/
  keyGen_ppt : IsPPTOn encUnary encWordKeyPair (fun n => (scheme n).keyGen)
  /-- Issuance is uniform strict PPT in `(n, sk, ctxIss, req)`. -/
  issue_ppt : IsPPTOn encWordIssueInput (encSilentOption encBits)
    (fun p => (scheme p.secParam).issue p.sk p.ctxIss p.req)
  /-- Verification is polynomial-time computable in `(n, proof, policy, ctxIss, ctxRed, chal, B)`.
  -/
  vrfy_poly : ComputableInPolyTime
    (fun p => (scheme p.secParam).vrfy p.proof p.policy p.ctxIss p.ctxRed p.chal p.bound)
    encWordVrfyInput (encSilentOption encBits)

/-- Input record for `twoAnchorCompletenessAdvWord`. -/
structure TwoAnchorWordInput where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Adversarially chosen valid public key `pk₁`. -/
  pk1 : List Bool
  /-- Remaining policy keys `P_rest`. -/
  pRest : List (List Bool)
  /-- Issuance context `ctxIss`. -/
  ctxIss : List Bool
  /-- Redemption context `ctxRed`. -/
  ctxRed : List Bool
  /-- Challenge digest `chal`. -/
  chal : List Bool
  /-- Show bound `B`. -/
  bound : ℕ
  /-- Show counter `ctr`. -/
  ctr : ℕ

/-- Framed encoding of `TwoAnchorWordInput`. -/
enc_structure encTwoAnchorWordInput : TwoAnchorWordInput where
  secParam : encUnary, pk1 : encBits, pRest : (encList encBits), ctxIss : encBits,
  ctxRed : encBits, chal : encBits, bound : encNat, ctr : encNat

end

/-! ### Private internal query/reply codecs and channel adapters -/

private abbrev encWordOptBits : Option (List Bool) ↪ List Bool := encSilentOption encBits

private abbrev encWordChalReply :
    Option (Option (List Bool) × Option (List Bool)) ↪ List Bool :=
  encSilentOption (encProd encWordOptBits encWordOptBits)

private structure WordDef3RedeemArgs where
  client : ClientId
  policy : List (List Bool)
  ctxRed : List Bool
  chal : List Bool
  bound : ℕ
  ctr : ℕ
  deriving DecidableEq

private dec_structure encWordDef3RedeemArgs wordDef3RedeemArgsDecoder :
    WordDef3RedeemArgs where
  client : Decoder.bool, policy : (Decoder.list Decoder.bits), ctxRed : Decoder.bits,
  chal : Decoder.bits, bound : Decoder.nat, ctr : Decoder.nat

private dec_structure encWordDef3Challenge wordDef3ChallengeDecoder :
    Def3Challenge wordMultiShowTypes where
  ctr0 : Decoder.nat, ctr1 : Decoder.nat, policy : (Decoder.list Decoder.bits),
  ctxRed : Decoder.bits, chal : Decoder.bits, bound : Decoder.nat

private dec_structure encWordHijackProof wordHijackProofDecoder :
    HijackProof wordMultiShowTypes (List Bool) where
  nf : Decoder.bits, ticket : Decoder.bits, honestProof : Decoder.bits,
  honestPolicy : (Decoder.list Decoder.bits), honestChal : Decoder.bits, honestBound : Decoder.nat

private abbrev encWordHijackSumProof :
    (List Bool ⊕ HijackProof wordMultiShowTypes (List Bool)) ↪ List Bool :=
  encSum encBits encWordHijackProof

private abbrev encWordOptHijackProof :
    Option (List Bool ⊕ HijackProof wordMultiShowTypes (List Bool)) ↪ List Bool :=
  encSilentOption encWordHijackSumProof

private abbrev encWordHijackChalReply :
    Option (Option (List Bool ⊕ HijackProof wordMultiShowTypes (List Bool)) ×
      Option (List Bool ⊕ HijackProof wordMultiShowTypes (List Bool))) ↪ List Bool :=
  encSilentOption (encProd encWordOptHijackProof encWordOptHijackProof)

private abbrev WordDef3QuerySum : Type :=
  List Bool ⊕ (ClientId × List Bool) ⊕ (ClientId × List Bool) ⊕
    WordDef3RedeemArgs ⊕ Def3Challenge wordMultiShowTypes

private def wordDef3QueryEquivSum : Def3Query wordMultiShowTypes ≃ WordDef3QuerySum where
  toFun
    | .setCtxIss ctx => .inl ctx
    | .request h pk => .inr (.inl (h, pk))
    | .finalize h resp => .inr (.inr (.inl (h, resp)))
    | .redeem h P ctxRed chal B ctr => .inr (.inr (.inr (.inl ⟨h, P, ctxRed, chal, B, ctr⟩)))
    | .challenge c => .inr (.inr (.inr (.inr c)))
  invFun
    | .inl ctx => .setCtxIss ctx
    | .inr (.inl (h, pk)) => .request h pk
    | .inr (.inr (.inl (h, resp))) => .finalize h resp
    | .inr (.inr (.inr (.inl args))) =>
      .redeem args.client args.policy args.ctxRed args.chal args.bound args.ctr
    | .inr (.inr (.inr (.inr c))) => .challenge c
  left_inv q := by cases q <;> rfl
  right_inv s := by
    rcases s with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _, _⟩ | _ <;> rfl

private abbrev encWordDef3QuerySum : WordDef3QuerySum ↪ List Bool :=
  encSum encBits (encSum (encProd encBool encBits) (encSum (encProd encBool encBits)
    (encSum encWordDef3RedeemArgs encWordDef3Challenge)))

private abbrev encWordDef3Query : Def3Query wordMultiShowTypes ↪ List Bool :=
  encOfEquiv wordDef3QueryEquivSum encWordDef3QuerySum

private def wordDef3QuerySumDecoder : Decoder encWordDef3QuerySum :=
  Decoder.sum Decoder.bits
    (Decoder.sum (Decoder.pair Decoder.bool Decoder.bits)
      (Decoder.sum (Decoder.pair Decoder.bool Decoder.bits)
        (Decoder.sum wordDef3RedeemArgsDecoder wordDef3ChallengeDecoder)))

private def wordDef3QueryDecoder : Decoder encWordDef3Query :=
  wordDef3QuerySumDecoder.mapEquiv wordDef3QueryEquivSum

private def wordChalReplyDecoder : Decoder encWordChalReply :=
  Decoder.option (Decoder.pair (Decoder.option Decoder.bits) (Decoder.option Decoder.bits))

private def encWordDef3Reply :
    (q : Def3Query wordMultiShowTypes) → def3Reply wordMultiShowTypes q → List Bool
  | .setCtxIss _, b => encBool b
  | .request _ _, r => encWordOptBits r
  | .finalize _ _, b => encBool b
  | .redeem _ _ _ _ _ _, r => encWordOptBits r
  | .challenge _, r => encWordChalReply r

private def decWordDef3Reply :
    (q : Def3Query wordMultiShowTypes) → List Bool → def3Reply wordMultiShowTypes q
  | .setCtxIss _, w => Decoder.bool.decode w
  | .request _ _, w => (Decoder.option Decoder.bits).decode w
  | .finalize _ _, w => Decoder.bool.decode w
  | .redeem _ _ _ _ _ _, w => (Decoder.option Decoder.bits).decode w
  | .challenge _, w => wordChalReplyDecoder.decode w

private lemma decWordDef3Reply_encWordDef3Reply (q : Def3Query wordMultiShowTypes)
    (r : def3Reply wordMultiShowTypes q) :
    decWordDef3Reply q (encWordDef3Reply q r) = r := by
  cases q with
  | setCtxIss _ => exact Decoder.bool.decode_enc r
  | request _ _ => exact (Decoder.option Decoder.bits).decode_enc r
  | finalize _ _ => exact Decoder.bool.decode_enc r
  | redeem _ _ _ _ _ _ => exact (Decoder.option Decoder.bits).decode_enc r
  | challenge _ => exact wordChalReplyDecoder.decode_enc r

private def castWordDef3QueryToHijack :
    Def3Query wordMultiShowTypes → Def3Query (piHijackTypes wordMultiShowTypes (List Bool))
  | .setCtxIss ctx => .setCtxIss ctx
  | .request h pk => .request h pk
  | .finalize h resp => .finalize h resp
  | .redeem h P ctxRed chal B ctr => .redeem h P ctxRed chal B ctr
  | .challenge c => .challenge ⟨c.ctr0, c.ctr1, c.policy, c.ctxRed, c.chal, c.bound⟩

private def encWordHijackDef3Reply :
    (q : Def3Query (piHijackTypes wordMultiShowTypes (List Bool))) →
      def3Reply (piHijackTypes wordMultiShowTypes (List Bool)) q → List Bool
  | .setCtxIss _, b => encBool b
  | .request _ _, r => encWordOptBits r
  | .finalize _ _, b => encBool b
  | .redeem _ _ _ _ _ _, r => encWordOptHijackProof r
  | .challenge _, r => encWordHijackChalReply r

private def def3WordToWordQuery (replyCap : List Bool → ℕ)
    (q : Def3Query wordMultiShowTypes) :
    FunctionOracleComp Unit (def3Reply wordMultiShowTypes q) :=
  let w := encWordDef3Query q
  decWordDef3Reply q <$> (List.take (replyCap w) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w))

public section

/-! ### Word-level Definition 3 oracles, games, and reply-length bound -/

/-- Single-channel word-level Definition 3 oracle for a bit-string scheme `S`: decodes each
query word via the total query decoder, runs `def3Oracle S b`, and encodes the dependent reply
as a bit string. -/
def wordDef3Oracle (S : MultiShowScheme wordMultiShowTypes) (b : Bool)
    (req : Unit × List Bool) : StateT (Def3State wordMultiShowTypes) ProbComp (List Bool) :=
  fun st =>
    let q := wordDef3QueryDecoder.decode req.2
    (fun p => (encWordDef3Reply q p.1, p.2)) <$> (def3Oracle S b q).run st

/-- Word-level Definition 3 anonymity game running a single-channel word adversary `A` against
`wordDef3Oracle S b`. -/
@[expose] def wordDef3WorldGame (S : MultiShowScheme wordMultiShowTypes)
    (A : FunctionOracleComp Unit Bool) (b : Bool) : Experiment :=
  Prod.fst <$> ((A.runState (wordDef3Oracle S b)).run Def3State.init)

/-- Reply-length bound ensuring `replyCap w` never truncates any supported reply produced by
`wordDef3Oracle S b ((), w)`. -/
@[expose] def WordDef3ReplyBounded (S : MultiShowScheme wordMultiShowTypes)
    (replyCap : List Bool → ℕ) : Prop :=
  ∀ (b : Bool) (w : List Bool) (st : Def3State wordMultiShowTypes) reply st',
    (reply, st') ∈ (ProbComp.eval ((wordDef3Oracle S b ((), w)).run st)).support →
      reply.length ≤ replyCap w

/-- Single-channel word-level Definition 3 oracle for `piHijack S verifyTicket`. -/
def wordHijackDef3Oracle (S : MultiShowScheme wordMultiShowTypes)
    (verifyTicket : List Bool → List Bool → List Bool → List Bool → Bool) (b : Bool)
    (req : Unit × List Bool) :
    StateT (Def3State (piHijackTypes wordMultiShowTypes (List Bool))) ProbComp (List Bool) :=
  fun st =>
    let q := castWordDef3QueryToHijack (wordDef3QueryDecoder.decode req.2)
    (fun p => (encWordHijackDef3Reply q p.1, p.2)) <$>
      (def3Oracle (piHijack S verifyTicket) b q).run st

/-- Word-level Definition 3 anonymity game for `piHijack S verifyTicket`. -/
@[expose] def wordHijackDef3WorldGame (S : MultiShowScheme wordMultiShowTypes)
    (verifyTicket : List Bool → List Bool → List Bool → List Bool → Bool)
    (A : FunctionOracleComp Unit Bool) (b : Bool) : Experiment :=
  Prod.fst <$> ((A.runState (wordHijackDef3Oracle S verifyTicket b)).run Def3State.init)

/-- Adapt a single-channel word program into a typed `Def3Adversary wordMultiShowTypes`. -/
def def3WordToTyped (A : FunctionOracleComp Unit Bool) :
    Def3Adversary wordMultiShowTypes :=
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      let q := wordDef3QueryDecoder.decode req.2
      encWordDef3Reply q <$> ProbOracleComp.query q)
    A

/-- Adapt a single-channel word program into a typed `piHijack` Definition 3 adversary. -/
def def3HijackWordToTyped (A : FunctionOracleComp Unit Bool) :
    Def3Adversary (piHijackTypes wordMultiShowTypes (List Bool)) :=
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      let q := castWordDef3QueryToHijack (wordDef3QueryDecoder.decode req.2)
      encWordHijackDef3Reply q <$> ProbOracleComp.query q)
    A

private lemma eval_wordDef3WorldGame_eq_def3WorldGame_toTyped
    (S : MultiShowScheme wordMultiShowTypes) (A : FunctionOracleComp Unit Bool) (b : Bool) :
    ProbComp.eval (wordDef3WorldGame S A b) =
      ProbComp.eval (def3WorldGame S (def3WordToTyped A) b) := by
  unfold wordDef3WorldGame def3WorldGame def3WordToTyped
  simp only [ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  congr 2
  funext req st
  simp only [wordDef3Oracle, runWith_norm, ProbComp.eval_map]
  rfl

private lemma eval_wordHijackDef3WorldGame_eq_def3WorldGame_toTyped
    (S : MultiShowScheme wordMultiShowTypes)
    (verifyTicket : List Bool → List Bool → List Bool → List Bool → Bool)
    (A : FunctionOracleComp Unit Bool) (b : Bool) :
    ProbComp.eval (wordHijackDef3WorldGame S verifyTicket A b) =
      ProbComp.eval (def3WorldGame (piHijack S verifyTicket) (def3HijackWordToTyped A) b) := by
  unfold wordHijackDef3WorldGame def3WorldGame def3HijackWordToTyped
  simp only [ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  congr 2
  funext req st
  simp only [wordHijackDef3Oracle, runWith_norm, ProbComp.eval_map]
  rfl

private lemma eval_wordDef3WorldGame_simulate_eq
    (S : MultiShowScheme wordMultiShowTypes) (cap : List Bool → ℕ) (b : Bool)
    (hcap : WordDef3ReplyBounded S cap) (P : Def3Adversary wordMultiShowTypes) :
    ProbComp.eval (wordDef3WorldGame S (ProbOracleComp.simulate (def3WordToWordQuery cap) P) b) =
      ProbComp.eval (def3WorldGame S P b) := by
  unfold wordDef3WorldGame def3WorldGame
  simp only [ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  congr 2
  funext q st
  simp only [def3WordToWordQuery, runWith_norm]
  have hdec : wordDef3QueryDecoder.decode (encWordDef3Query q) = q :=
    wordDef3QueryDecoder.decode_enc q
  have hword :
      ProbComp.eval ((wordDef3Oracle S b ((), encWordDef3Query q)).run st) =
        (ProbComp.eval ((def3Oracle S b q).run st)).map
          (fun p => (encWordDef3Reply q p.1, p.2)) := by
    change ProbComp.eval ((fun p => (encWordDef3Reply _ p.1, p.2)) <$>
      (def3Oracle S b _).run st) = _
    rw [hdec, ProbComp.eval_map]
  change PMF.map _ (PMF.map _ (ProbComp.eval ((wordDef3Oracle S b ((), encWordDef3Query q)).run
    st))) = _
  rw [PMF.map_comp, hword, PMF.map_comp, PMF.map]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_).trans (PMF.bind_pure _)
  have hmem : (encWordDef3Reply q p.1, p.2) ∈
      (ProbComp.eval ((wordDef3Oracle S b ((), encWordDef3Query q)).run st)).support := by
    rw [hword, PMF.support_map]
    exact ⟨p, hp, rfl⟩
  have hlen : (encWordDef3Reply q p.1).length ≤ cap (encWordDef3Query q) :=
    hcap b (encWordDef3Query q) st (encWordDef3Reply q p.1) p.2 hmem
  simp only [Function.comp_def, Prod.map, id_eq, List.take_of_length_le hlen,
    decWordDef3Reply_encWordDef3Reply]

private def wordDef3MapHandler (replyCap : ℕ → List Bool → ℕ)
    (fRedeem : WordDef3RedeemArgs → Option (List Bool) → List Bool)
    (fChal : Def3Challenge wordMultiShowTypes →
      Option (Option (List Bool) × Option (List Bool)) → List Bool)
    (p : ℕ × List Bool) (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let s := wordDef3QuerySumDecoder.decode req.2
  let w := encWordDef3QuerySum s
  match s with
  | .inl _ =>
    (fun r => encBool (Decoder.bool.decode r)) <$>
      (List.take (replyCap p.1 w) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w))
  | .inr (.inl _) =>
    (fun r => encWordOptBits ((Decoder.option Decoder.bits).decode r)) <$>
      (List.take (replyCap p.1 w) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w))
  | .inr (.inr (.inl _)) =>
    (fun r => encBool (Decoder.bool.decode r)) <$>
      (List.take (replyCap p.1 w) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w))
  | .inr (.inr (.inr (.inl args))) =>
    (fun r => fRedeem args ((Decoder.option Decoder.bits).decode r)) <$>
      (List.take (replyCap p.1 w) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w))
  | .inr (.inr (.inr (.inr c))) =>
    (fun r => fChal c (wordChalReplyDecoder.decode r)) <$>
      (List.take (replyCap p.1 w) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w))

private theorem isOraclePPT_simulate_wordDef3MapHandler
    {replyCap : ℕ → List Bool → ℕ}
    (hCap : ComputableInPolyTime (fun p : ℕ × List Bool => replyCap p.1 p.2)
      encParamInput encUnary)
    {fRedeem : WordDef3RedeemArgs → Option (List Bool) → List Bool}
    (hfRedeem : ComputableInPolyTime (fun p : WordDef3RedeemArgs × Option (List Bool) =>
      fRedeem p.1 p.2) (encProd encWordDef3RedeemArgs encWordOptBits) encBits)
    {fChal : Def3Challenge wordMultiShowTypes →
      Option (Option (List Bool) × Option (List Bool)) → List Bool}
    (hfChal : ComputableInPolyTime (fun p : Def3Challenge wordMultiShowTypes ×
      Option (Option (List Bool) × Option (List Bool)) => fChal p.1 p.2)
      (encProd encWordDef3Challenge encWordChalReply) encBits)
    {A prog : WordDef3Adversary} (hA : IsOraclePPT encBool A)
    (hEq : ∀ n aux, ProbOracleComp.simulate
      (wordDef3MapHandler replyCap fRedeem fChal (n, aux)) (A n aux) = prog n aux) :
    IsOraclePPT encBool prog := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encParamInput encUnit) encBits
      (fun pair => wordDef3MapHandler replyCap fRedeem fChal pair.1 pair.2) := by
    dsimp only [wordDef3MapHandler, encStatelessHandlerCall, encParamInput]
    realize_ppt
  have hSim :
      IsOraclePPT encBool (fun n aux => ProbOracleComp.simulate
        (wordDef3MapHandler replyCap fRedeem fChal (n, aux)) (A n aux)) :=
    hA.isOraclePPTOn_simulate (input := encParamInput) (operationEncoding := encUnit)
      (ComputableInPolyTime.id') hHandler
  exact hSim.congr fun n aux _ _ _ => by rw [hEq n aux]

/-! ### `wrapSingletonAnonAdvWord`: strict oracle-PPT witness and exact law equality -/

/-- Word-level realization of `wrapSingletonAnonAdv`: adapts a word adversary `A` to
`Def3Adversary wordMultiShowTypes`, wraps it with `wrapSingletonAnonAdv isBadPK`, and forwards
queries to the `Unit` word oracle with `replyCap` truncation. -/
def wrapSingletonAnonAdvWord (isBadPK : List Bool → Bool)
    (replyCap : ℕ → List Bool → ℕ) (A : WordDef3Adversary)
    (n : ℕ) (aux : List Bool) : FunctionOracleComp Unit Bool :=
  ProbOracleComp.simulate (def3WordToWordQuery (replyCap n))
    (wrapSingletonAnonAdv isBadPK (def3WordToTyped (A n aux)))

/-- `wrapSingletonAnonAdvWord` is uniform strict oracle PPT whenever `isBadPK`, `replyCap`, and
`A` are efficient. -/
theorem isOraclePPT_wrapSingletonAnonAdvWord
    {isBadPK : List Bool → Bool} (hBad : ComputableInPolyTime isBadPK encBits encBool)
    {replyCap : ℕ → List Bool → ℕ}
    (hCap : ComputableInPolyTime (fun p : ℕ × List Bool => replyCap p.1 p.2)
      encParamInput encUnary)
    {A : WordDef3Adversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (wrapSingletonAnonAdvWord isBadPK replyCap A) := by
  have hSab : ComputableInPolyTime (isSabotagedSingleton (T := wordMultiShowTypes) isBadPK)
      (encList encBits) encBool := by
    unfold isSabotagedSingleton
    realize_ppt
  let fRedeem (args : WordDef3RedeemArgs) (r : Option (List Bool)) : List Bool :=
    encWordOptBits (if isSabotagedSingleton (T := wordMultiShowTypes) isBadPK args.policy then none
      else r)
  let fChal (c : Def3Challenge wordMultiShowTypes)
      (r : Option (Option (List Bool) × Option (List Bool))) : List Bool :=
    encWordChalReply
      (if isSabotagedSingleton (T := wordMultiShowTypes) isBadPK c.policy then
        Option.map (fun _ => (none, none)) r
      else r)
  have hfR : ComputableInPolyTime (fun p : WordDef3RedeemArgs × Option (List Bool) =>
      fRedeem p.1 p.2) (encProd encWordDef3RedeemArgs encWordOptBits) encBits := by
    dsimp only [fRedeem]
    realize_ppt
  have hfC : ComputableInPolyTime (fun p : Def3Challenge wordMultiShowTypes ×
      Option (Option (List Bool) × Option (List Bool)) => fChal p.1 p.2)
      (encProd encWordDef3Challenge encWordChalReply) encBits := by
    dsimp only [fChal]
    realize_ppt
  refine isOraclePPT_simulate_wordDef3MapHandler hCap hfR hfC hA fun n aux => ?_
  unfold wrapSingletonAnonAdvWord wrapSingletonAnonAdv def3WordToTyped
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  congr 1
  funext req
  dsimp only [wordDef3MapHandler, fRedeem, fChal, wordDef3QueryDecoder, Decoder.mapEquiv,
    Decoder.map]
  rcases hs : wordDef3QuerySumDecoder.decode req.2 with
    ctx | ⟨h, pk⟩ | ⟨h, resp⟩ | ⟨h, P, ctxRed, chal, B, ctr⟩ | c <;>
    simp [wordDef3QueryEquivSum, wrapSingletonQuery, def3WordToWordQuery, encWordDef3Reply,
      decWordDef3Reply, encWordDef3Query, encOfEquiv]

/-- Exact `PMF` law equality connecting `wrapSingletonAnonAdvWord` in `wordDef3WorldGame` directly
to `wrapSingletonAnonAdv` in `def3WorldGame` under `WordDef3ReplyBounded`. -/
theorem eval_wordDef3WorldGame_wrapSingletonAnonAdvWord_eq
    (S : MultiShowScheme wordMultiShowTypes) (isBadPK : List Bool → Bool)
    (replyCap : ℕ → List Bool → ℕ) (A : WordDef3Adversary) (n : ℕ) (aux : List Bool) (b : Bool)
    (hcap : WordDef3ReplyBounded S (replyCap n)) :
    ProbComp.eval (wordDef3WorldGame S (wrapSingletonAnonAdvWord isBadPK replyCap A n aux) b) =
      ProbComp.eval (def3WorldGame S
        (wrapSingletonAnonAdv isBadPK (def3WordToTyped (A n aux))) b) :=
  eval_wordDef3WorldGame_simulate_eq S (replyCap n) b hcap _

/-- Word-level zero-loss Definition 3 anonymity preservation for `sabotageSingleton` under
`WordDef3ReplyBounded`. -/
theorem advantage_wordDef3WorldGame_sabotageSingleton_eq
    (S : MultiShowScheme wordMultiShowTypes) (isBadPK : List Bool → Bool)
    (replyCap : ℕ → List Bool → ℕ) (A : WordDef3Adversary) (n : ℕ) (aux : List Bool)
    (hcap : WordDef3ReplyBounded S (replyCap n)) :
    Experiment.advantage
        (wordDef3WorldGame (sabotageSingleton S isBadPK) (A n aux) false)
        (wordDef3WorldGame (sabotageSingleton S isBadPK) (A n aux) true) =
      Experiment.advantage
        (wordDef3WorldGame S (wrapSingletonAnonAdvWord isBadPK replyCap A n aux) false)
        (wordDef3WorldGame S (wrapSingletonAnonAdvWord isBadPK replyCap A n aux) true) := by
  have hWorld (b : Bool) :
      ProbComp.eval (wordDef3WorldGame (sabotageSingleton S isBadPK) (A n aux) b) =
        ProbComp.eval (wordDef3WorldGame S (wrapSingletonAnonAdvWord isBadPK replyCap A n aux) b) :=
    (eval_wordDef3WorldGame_eq_def3WorldGame_toTyped _ _ b).trans <|
      (eval_def3WorldGame_sabotageSingleton_eq S isBadPK _ b).trans
        (eval_wordDef3WorldGame_wrapSingletonAnonAdvWord_eq S isBadPK replyCap A n aux b hcap).symm
  simp only [Experiment.advantage, hWorld false, hWorld true]

/-! ### `unwrapHijackAnonAdvWord`: strict oracle-PPT witness and exact law equality -/

/-- Word-level realization of `unwrapHijackAnonAdv`: adapts a word adversary `A` to a `piHijack`
adversary, unwraps it via `unwrapHijackAnonAdv`, and forwards queries to the `Unit` word oracle
with `replyCap` truncation. -/
def unwrapHijackAnonAdvWord (replyCap : ℕ → List Bool → ℕ)
    (A : WordDef3Adversary) (n : ℕ) (aux : List Bool) : FunctionOracleComp Unit Bool :=
  ProbOracleComp.simulate (def3WordToWordQuery (replyCap n))
    (unwrapHijackAnonAdv (T := wordMultiShowTypes) (Ticket := List Bool)
      (def3HijackWordToTyped (A n aux)))

/-- `unwrapHijackAnonAdvWord` is uniform strict oracle PPT whenever `replyCap` and `A` are
efficient. -/
theorem isOraclePPT_unwrapHijackAnonAdvWord
    {replyCap : ℕ → List Bool → ℕ}
    (hCap : ComputableInPolyTime (fun p : ℕ × List Bool => replyCap p.1 p.2)
      encParamInput encUnary)
    {A : WordDef3Adversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (unwrapHijackAnonAdvWord replyCap A) := by
  let fRedeem (_ : WordDef3RedeemArgs) (r : Option (List Bool)) : List Bool :=
    encWordOptHijackProof (Option.map Sum.inl r)
  let fChal (_ : Def3Challenge wordMultiShowTypes)
      (r : Option (Option (List Bool) × Option (List Bool))) : List Bool :=
    encWordHijackChalReply
      (Option.map (fun pr : Option (List Bool) × Option (List Bool) =>
        (Option.map Sum.inl pr.1, Option.map Sum.inl pr.2)) r)
  have hfR : ComputableInPolyTime (fun p : WordDef3RedeemArgs × Option (List Bool) =>
      fRedeem p.1 p.2) (encProd encWordDef3RedeemArgs encWordOptBits) encBits := by
    dsimp only [fRedeem]
    realize_ppt
  have hfC : ComputableInPolyTime (fun p : Def3Challenge wordMultiShowTypes ×
      Option (Option (List Bool) × Option (List Bool)) => fChal p.1 p.2)
      (encProd encWordDef3Challenge encWordChalReply) encBits := by
    dsimp only [fChal]
    realize_ppt
  refine isOraclePPT_simulate_wordDef3MapHandler hCap hfR hfC hA fun n aux => ?_
  unfold unwrapHijackAnonAdvWord unwrapHijackAnonAdv def3HijackWordToTyped
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  congr 1
  funext req
  dsimp only [wordDef3MapHandler, fRedeem, fChal, wordDef3QueryDecoder, Decoder.mapEquiv,
    Decoder.map]
  rcases hs : wordDef3QuerySumDecoder.decode req.2 with
    ctx | ⟨h, pk⟩ | ⟨h, resp⟩ | ⟨h, P, ctxRed, chal, B, ctr⟩ | c <;>
    simp [wordDef3QueryEquivSum, castWordDef3QueryToHijack, unwrapHijackQuery,
      def3WordToWordQuery, encWordHijackDef3Reply, decWordDef3Reply, encWordDef3Query,
      encOfEquiv]

/-- Exact `PMF` law equality connecting `unwrapHijackAnonAdvWord` in `wordDef3WorldGame` directly
to `unwrapHijackAnonAdv` in `def3WorldGame` under `WordDef3ReplyBounded`. -/
theorem eval_wordDef3WorldGame_unwrapHijackAnonAdvWord_eq
    (S : MultiShowScheme wordMultiShowTypes) (replyCap : ℕ → List Bool → ℕ)
    (A : WordDef3Adversary) (n : ℕ) (aux : List Bool) (b : Bool)
    (hcap : WordDef3ReplyBounded S (replyCap n)) :
    ProbComp.eval (wordDef3WorldGame S (unwrapHijackAnonAdvWord replyCap A n aux) b) =
      ProbComp.eval (def3WorldGame S
        (unwrapHijackAnonAdv (T := wordMultiShowTypes) (Ticket := List Bool)
          (def3HijackWordToTyped (A n aux))) b) :=
  eval_wordDef3WorldGame_simulate_eq S (replyCap n) b hcap _

/-- Word-level zero-loss Definition 3 anonymity preservation for `piHijack` under
`WordDef3ReplyBounded`. -/
theorem advantage_wordHijackDef3WorldGame_eq
    (S : MultiShowScheme wordMultiShowTypes)
    (verifyTicket : List Bool → List Bool → List Bool → List Bool → Bool)
    (replyCap : ℕ → List Bool → ℕ) (A : WordDef3Adversary) (n : ℕ) (aux : List Bool)
    (hcap : WordDef3ReplyBounded S (replyCap n)) :
    Experiment.advantage
        (wordHijackDef3WorldGame S verifyTicket (A n aux) false)
        (wordHijackDef3WorldGame S verifyTicket (A n aux) true) =
      Experiment.advantage
        (wordDef3WorldGame S (unwrapHijackAnonAdvWord replyCap A n aux) false)
        (wordDef3WorldGame S (unwrapHijackAnonAdvWord replyCap A n aux) true) := by
  have hWorld (b : Bool) :
      ProbComp.eval (wordHijackDef3WorldGame S verifyTicket (A n aux) b) =
        ProbComp.eval (wordDef3WorldGame S (unwrapHijackAnonAdvWord replyCap A n aux) b) :=
    (eval_wordHijackDef3WorldGame_eq_def3WorldGame_toTyped S verifyTicket _ b).trans <|
      (eval_def3WorldGame_piHijack_eq S verifyTicket _ b).trans
        (eval_wordDef3WorldGame_unwrapHijackAnonAdvWord_eq S replyCap A n aux b hcap).symm
  simp only [Experiment.advantage, hWorld false, hWorld true]

/-! ### `twoAnchorCompletenessAdvWord`: strict oracle-PPT witness and exact law equality -/

/-- Word-level realization of `twoAnchorCompletenessAdv` for an adaptive malicious responder
`malResp`, forwarding all six Definition 3 oracle queries through `def3WordToWordQuery` with
`replyCap` truncation. -/
def twoAnchorCompletenessAdvWord (S : WordMultiShowScheme)
    (malResp : ℕ → List Bool → List Bool) (replyCap : ℕ → List Bool → ℕ)
    (inp : TwoAnchorWordInput) : FunctionOracleComp Unit Bool :=
  ProbOracleComp.simulate (def3WordToWordQuery (replyCap inp.secParam))
    (twoAnchorCompletenessAdv (S.scheme inp.secParam) inp.pk1 (malResp inp.secParam) inp.pRest
      inp.ctxIss inp.ctxRed inp.chal inp.bound inp.ctr)

/-- `twoAnchorCompletenessAdvWord` is uniform strict oracle PPT in `TwoAnchorWordInput` whenever
`malResp` and `replyCap` are polynomial-time computable. -/
theorem isOraclePPTOn_twoAnchorCompletenessAdvWord (S : WordMultiShowScheme)
    {malResp : ℕ → List Bool → List Bool}
    (hMalResp : ComputableInPolyTime (fun p : ℕ × List Bool => malResp p.1 p.2)
      encParamInput encBits)
    {replyCap : ℕ → List Bool → ℕ}
    (hCap : ComputableInPolyTime (fun p : ℕ × List Bool => replyCap p.1 p.2)
      encParamInput encUnary) :
    IsOraclePPTOn encTwoAnchorWordInput encBool
      (twoAnchorCompletenessAdvWord S malResp replyCap) := by
  let issueF (p : WordIssueInput) : ProbComp (Option (List Bool)) :=
    (S.scheme p.secParam).issue p.sk p.ctxIss p.req
  let vrfyF (p : WordVrfyInput) : Option (List Bool) :=
    (S.scheme p.secParam).vrfy p.proof p.policy p.ctxIss p.ctxRed p.chal p.bound
  have _ : IsPPTOn encUnary encWordKeyPair (fun n => (S.scheme n).keyGen) := S.keyGen_ppt
  have _ : IsPPTOn encWordIssueInput encWordOptBits issueF := S.issue_ppt
  have _ : ComputableInPolyTime vrfyF encWordVrfyInput encWordOptBits := S.vrfy_poly
  let qWord (n : ℕ) (s : WordDef3QuerySum) : FunctionOracleComp Unit (List Bool) :=
    let w := encWordDef3QuerySum s
    List.take (replyCap n w) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w)
  let prog (inp : TwoAnchorWordInput) : FunctionOracleComp Unit Bool := do
    let _ ← Decoder.bool.decode <$> qWord inp.secParam (.inl inp.ctxIss)
    let kp₀ ← ProbOracleComp.sample ((S.scheme inp.secParam).keyGen)
    let req₀? ← (Decoder.option Decoder.bits).decode <$>
      qWord inp.secParam (.inr (.inl (false, kp₀.pk)))
    match req₀? with
    | none => return false
    | some req₀ =>
      let resp₀? ← ProbOracleComp.sample (issueF ⟨inp.secParam, kp₀.sk, inp.ctxIss, req₀⟩)
      match resp₀? with
      | none => return false
      | some resp₀ =>
        let _ ← Decoder.bool.decode <$> qWord inp.secParam (.inr (.inr (.inl (false, resp₀))))
        let req₁? ← (Decoder.option Decoder.bits).decode <$>
          qWord inp.secParam (.inr (.inl (true, inp.pk1)))
        match req₁? with
        | none => return false
        | some req₁ =>
          let _ ← Decoder.bool.decode <$>
            qWord inp.secParam (.inr (.inr (.inl (true, malResp inp.secParam req₁))))
          let P := kp₀.pk :: inp.pRest
          let optPair ← wordChalReplyDecoder.decode <$>
            qWord inp.secParam (.inr (.inr (.inr (.inr ⟨inp.ctr, inp.ctr, P, inp.ctxRed, inp.chal,
              inp.bound⟩))))
          match optPair with
          | none => return false
          | some pair =>
            match pair.1 with
            | none => return true
            | some pf =>
              match vrfyF ⟨inp.secParam, pf, P, inp.ctxIss, inp.ctxRed, inp.chal, inp.bound⟩ with
              | none => return true
              | some _ => return false
  have hProg : IsOraclePPTOn encTwoAnchorWordInput encBool prog := by
    dsimp only [prog, qWord]
    realize_ppt
  refine hProg.congr fun inp State oracle st => ?_
  suffices hEq : prog inp = twoAnchorCompletenessAdvWord S malResp replyCap inp by rw [hEq]
  unfold prog qWord issueF vrfyF twoAnchorCompletenessAdvWord twoAnchorCompletenessAdv
    def3WordToWordQuery
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.simulate_query, encWordDef3Query, encOfEquiv, wordDef3QueryEquivSum]
  refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun kp₀ =>
    congrArg (Bind.bind _) (funext fun req₀? => ?_)))
  cases req₀? with
  | none => simp only [ProbOracleComp.simulate_pure]
  | some req₀ =>
    dsimp only
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    refine congrArg (Bind.bind _) (funext fun resp₀? => ?_)
    cases resp₀? with
    | none => simp only [ProbOracleComp.simulate_pure]
    | some resp₀ =>
      dsimp only
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      refine congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun req₁? => ?_))
      cases req₁? with
      | none => simp only [ProbOracleComp.simulate_pure]
      | some req₁ =>
        dsimp only
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
        refine congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun optPair => ?_))
        cases optPair with
        | none => simp only [ProbOracleComp.simulate_pure]
        | some pair =>
          rcases pair with ⟨pfFirst, pfSecond⟩
          cases pfFirst with
          | none => simp only [ProbOracleComp.simulate_pure]
          | some pf =>
            dsimp only
            cases (S.scheme inp.secParam).vrfy pf (kp₀.pk :: inp.pRest) inp.ctxIss inp.ctxRed
              inp.chal inp.bound <;> simp only [ProbOracleComp.simulate_pure, Option.isNone]

/-- Exact `PMF` law equality connecting `twoAnchorCompletenessAdvWord` in `wordDef3WorldGame`
directly to `twoAnchorCompletenessAdv` in `def3WorldGame` under `WordDef3ReplyBounded`. -/
theorem eval_wordDef3WorldGame_twoAnchorCompletenessAdvWord_eq
    (S : WordMultiShowScheme) (malResp : ℕ → List Bool → List Bool)
    (replyCap : ℕ → List Bool → ℕ) (inp : TwoAnchorWordInput) (b : Bool)
    (hcap : WordDef3ReplyBounded (S.scheme inp.secParam) (replyCap inp.secParam)) :
    ProbComp.eval (wordDef3WorldGame (S.scheme inp.secParam)
        (twoAnchorCompletenessAdvWord S malResp replyCap inp) b) =
      ProbComp.eval (def3WorldGame (S.scheme inp.secParam)
        (twoAnchorCompletenessAdv (S.scheme inp.secParam) inp.pk1 (malResp inp.secParam) inp.pRest
          inp.ctxIss inp.ctxRed inp.chal inp.bound inp.ctr) b) :=
  eval_wordDef3WorldGame_simulate_eq (S.scheme inp.secParam) (replyCap inp.secParam) b hcap _

/-- Word-level positive `|P| ≥ 2` completeness implication from `wordDef3WorldGame` anonymity
under `WordDef3ReplyBounded`. -/
theorem maliciousAnchor_failure_le_of_anon_two_anchors_word
    (S : WordMultiShowScheme) (malResp : ℕ → List Bool → List Bool)
    (replyCap : ℕ → List Bool → ℕ) (inp : TwoAnchorWordInput)
    (hcap : WordDef3ReplyBounded (S.scheme inp.secParam) (replyCap inp.secParam)) :
    Experiment.succProbability
        (twoAnchorFailureExp (S.scheme inp.secParam) inp.pk1 (malResp inp.secParam) inp.pRest
          inp.ctxIss inp.ctxRed inp.chal inp.bound inp.ctr true) ≤
      Experiment.succProbability
          (twoAnchorFailureExp (S.scheme inp.secParam) inp.pk1 (malResp inp.secParam) inp.pRest
            inp.ctxIss inp.ctxRed inp.chal inp.bound inp.ctr false) +
        Experiment.advantage
          (wordDef3WorldGame (S.scheme inp.secParam)
            (twoAnchorCompletenessAdvWord S malResp replyCap inp) false)
          (wordDef3WorldGame (S.scheme inp.secParam)
            (twoAnchorCompletenessAdvWord S malResp replyCap inp) true) := by
  have hAdv :
      Experiment.advantage
          (def3WorldGame (S.scheme inp.secParam)
            (twoAnchorCompletenessAdv (S.scheme inp.secParam) inp.pk1 (malResp inp.secParam)
              inp.pRest inp.ctxIss inp.ctxRed inp.chal inp.bound inp.ctr) false)
          (def3WorldGame (S.scheme inp.secParam)
            (twoAnchorCompletenessAdv (S.scheme inp.secParam) inp.pk1 (malResp inp.secParam)
              inp.pRest inp.ctxIss inp.ctxRed inp.chal inp.bound inp.ctr) true) =
        Experiment.advantage
          (wordDef3WorldGame (S.scheme inp.secParam)
            (twoAnchorCompletenessAdvWord S malResp replyCap inp) false)
          (wordDef3WorldGame (S.scheme inp.secParam)
            (twoAnchorCompletenessAdvWord S malResp replyCap inp) true) := by
    simp only [Experiment.advantage,
      eval_wordDef3WorldGame_twoAnchorCompletenessAdvWord_eq S malResp replyCap inp false hcap,
      eval_wordDef3WorldGame_twoAnchorCompletenessAdvWord_eq S malResp replyCap inp true hcap]
  rw [← hAdv]
  exact maliciousAnchor_failure_le_of_anon_two_anchors (S.scheme inp.secParam) inp.pk1
    (malResp inp.secParam) inp.pRest inp.ctxIss inp.ctxRed inp.chal inp.bound inp.ctr

/-- Concrete non-vacuity inhabitant of `WordMultiShowScheme` and `WordDef3ReplyBounded` with
non-trivial `List Bool` verification (accepting non-empty proofs and rejecting empty proofs). -/
private example :
    ∃ (S : WordMultiShowScheme) (cap : List Bool → ℕ),
      WordDef3ReplyBounded (S.scheme 0) cap ∧
      (S.scheme 0).vrfy [true] [[false]] [] [] [] 1 = some [true] ∧
      (S.scheme 0).vrfy [] [[false]] [] [] [] 1 = none := by
  let base (n : ℕ) : MultiShowScheme wordMultiShowTypes :=
    { validPK := fun pk => decide (pk.length ≤ n + 1)
      keyGen := pure ⟨[false], [true]⟩
      keyGen_validPK := fun kp hkp => by
        supp_cases hkp
        simp
      keySample := pure [false]
      request := fun _ _ key => pure (key, key)
      issue := fun _ _ req => pure (some req)
      finalize := fun _ _ => some [false]
      redeem := fun _ _ _ _ _ _ _ => pure (some [false])
      vrfy := fun pf _ _ _ _ _ => if pf.isEmpty then none else some pf
      nullifierFn := fun key _ _ => key }
  have hKeyGen : IsPPTOn encUnary encWordKeyPair (fun n => (base n).keyGen) := by
    dsimp only [base]
    realize_ppt
  have hIssue : IsPPTOn encWordIssueInput (encSilentOption encBits)
      (fun p => (base p.secParam).issue p.sk p.ctxIss p.req) := by
    dsimp only [base]
    realize_ppt
  have hVrfy : ComputableInPolyTime
      (fun p => (base p.secParam).vrfy p.proof p.policy p.ctxIss p.ctxRed p.chal p.bound)
      encWordVrfyInput (encSilentOption encBits) := by
    dsimp only [base]
    realize_ppt
  let S : WordMultiShowScheme := ⟨base, hKeyGen, hIssue, hVrfy⟩
  refine ⟨S, fun _ => 64, ?_, rfl, rfl⟩
  intro b w st reply st' hmem
  dsimp only [StateT.run, wordDef3Oracle] at hmem
  simp only [ProbComp.eval_map, PMF.support_map, Set.mem_image] at hmem
  rcases hmem with ⟨⟨r, st₁⟩, hr, hreply⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hreply
  generalize wordDef3QueryDecoder.decode w = q at r hr ⊢
  cases q with
  | setCtxIss _ | finalize _ _ =>
    cases r <;> dsimp only [encWordDef3Reply] <;> decide
  | request _ _ | redeem _ _ _ _ _ _ =>
    dsimp only [StateT.run, def3Oracle, S, base] at hr
    split at hr <;> try split at hr
    all_goals
      supp_cases hr
      dsimp only [encWordDef3Reply]
      decide
  | challenge _ =>
    dsimp only [StateT.run, def3Oracle, S, base] at hr
    split at hr <;> try split at hr <;> try split at hr
    all_goals
      supp_cases hr
      dsimp only [encWordDef3Reply]
      decide

end

end Cslib.Crypto.AnonymousToken.VoleIHAT
