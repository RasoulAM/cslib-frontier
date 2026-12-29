/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level ACT-MQ primitives and request acceptance

Bundles polynomial-time word-level implementations of the VOLE-ACT-MQ primitives
`(F, G, encodeState, refundEmbed)` in `WordActMQOps` and derives certified word-level commitment,
note embedding, structured target, request output target, and request acceptance operations
(`#7068`).

## Main results

* `Cslib.Crypto.AnonymousToken.ACTMQ.WordActMQOps`: word-level nullifier, context, message, and
  tail canonicalizers, message addition, `F`, `G`, `encodeState`, and `refundEmbed` together with
  their polynomial-time certificates and encoding equations.
* `WordActMQOps.canonRequestWord`, `WordActMQOps.comWord`, `WordActMQOps.embedWord`,
  `WordActMQOps.targetWord`, `WordActMQOps.requestTargetWord`: derived word operations with
  `@[simp]` semantic bridges (`comWord_eq`, `embedWord_eq`, `targetWord_eq`,
  `requestMap_canonRequestWord`, `noteMap_canonRequestWord_outputPayload`,
  `canonRequestWord_outputPayload_opening`), request canonicalization
  (`canonRequestWord_idempotent`, `findNoteForgery_map_of_canon`), and polynomial-time
  certificates (`canonRequestWord_polyTime`, `comWord_polyTime`, `embedWord_polyTime`,
  `targetWord_polyTime`, `noteTargetWord_polyTime`, `requestTargetWord_polyTime`,
  `decodedRequestTargetWord_polyTime`).
* `WordActMQOps.actAcceptRequestWord`, `WordActMQOps.actAcceptRequestWord_eq`, and
  `WordActMQOps.actAcceptRequestWord_polyTime`: word-level `Conservation.acceptRequest` check
  matching `ACTMQ.actCom` / `ACTMQ.actTag`.

## Implementation notes

The primitive and derived encoding equations (`canonNullifierWord_eq`, `canonContextWord_eq`,
`canonMsgWord_eq`, ..., `targetWord_eq`) are tagged `@[simp]` so word-level operations applied at
`encParam d` normalize automatically to `enc*` of the corresponding typed operations.
`canonRequestWord` normalizes raw nullifier and context bit strings into canonical encoded words
so duplicate-nullifier and note-forgery equality checks match the typed `Nullifier d` and
`Context d` domains. `requestTargetWord` names the signing target of a conservation request's
output note so downstream reply-bound hypotheses avoid inline `let` bindings.
-/

namespace Cslib.Crypto.AnonymousToken.ACTMQ

open Probability Turing.MultiTapeTM

@[expose] public section

/-! ### Word-level ACT-MQ primitive bundle -/

/-- Word-level computational implementation of VOLE-ACT-MQ cryptographic primitives
`(F, G, encodeState, refundEmbed)` relative to parameter encoding `encParam`, nullifier decoders
`decNf`, context decoders `decCtx`, message decoders `decMsg`, and tail decoders `decTail`. -/
structure WordActMQOps {Param : Type} (encParam : Param ↪ List Bool)
    {Nullifier Context Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
    {encNf : ∀ d, Nullifier d ↪ List Bool} (decNf : ∀ d, Decoder (encNf d))
    {encCtx : ∀ d, Context d ↪ List Bool} (decCtx : ∀ d, Decoder (encCtx d))
    {encMsg : ∀ d, Message d ↪ List Bool} (decMsg : ∀ d, Decoder (encMsg d))
    {encTail : ∀ d, Tail d ↪ List Bool} (decTail : ∀ d, Decoder (encTail d))
    (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
    (encodeState : ∀ d, Nullifier d → Context d → ℕ → Message d)
    (refundEmbed : ∀ d, ℕ → Message d) where
  /-- Word-level canonicalizer `w ↦ encNf d ((decNf d).decode w)`. -/
  canonNullifierWord : List Bool → List Bool → List Bool
  /-- Word-level canonicalizer `w ↦ encCtx d ((decCtx d).decode w)`. -/
  canonContextWord : List Bool → List Bool → List Bool
  /-- Word-level canonicalizer `w ↦ encMsg d ((decMsg d).decode w)`. -/
  canonMsgWord : List Bool → List Bool → List Bool
  /-- Word-level canonicalizer `w ↦ encTail d ((decTail d).decode w)`. -/
  canonTailWord : List Bool → List Bool → List Bool
  /-- Word-level addition `(w₁, w₂) ↦ encMsg d ((decMsg d).decode w₁ + (decMsg d).decode w₂)`. -/
  addMsgWord : List Bool → List Bool → List Bool → List Bool
  /-- Word-level public map `F`: `(paramWord, r) ↦ encMsg d (F d r)`. -/
  fWord : List Bool → List Bool → List Bool
  /-- Word-level binding hash `G`: `(paramWord, r) ↦ encTail d (G d r)`. -/
  gWord : List Bool → List Bool → List Bool
  /-- Word-level state encoder mapping `(paramWord, nf, ctx, t)` to
  `encMsg d (encodeState d ((decNf d).decode nf) ((decCtx d).decode ctx) t)`. -/
  encodeStateWord : List Bool → List Bool → List Bool → ℕ → List Bool
  /-- Word-level refund encoder `(paramWord, x) ↦ encMsg d (refundEmbed d x)`. -/
  refundEmbedWord : List Bool → ℕ → List Bool
  canonNullifierWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => canonNullifierWord p.1 p.2) (encProd encBits encBits) encBits
  canonContextWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => canonContextWord p.1 p.2) (encProd encBits encBits) encBits
  canonMsgWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => canonMsgWord p.1 p.2) (encProd encBits encBits) encBits
  canonTailWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => canonTailWord p.1 p.2) (encProd encBits encBits) encBits
  addMsgWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool => addMsgWord p.1 p.2.1 p.2.2)
    encWordTriple encBits
  fWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => fWord p.1 p.2) (encProd encBits encBits) encBits
  gWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => gWord p.1 p.2) (encProd encBits encBits) encBits
  encodeStateWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × Conservation.ComInput =>
      encodeStateWord p.1 p.2.nullifier p.2.context p.2.credit)
    (encProd encBits Conservation.encComInput) encBits
  refundEmbedWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × ℕ => refundEmbedWord p.1 p.2) (encProd encBits encNat) encBits
  canonNullifierWord_eq : ∀ d w,
    canonNullifierWord (encParam d) w = encNf d ((decNf d).decode w)
  canonContextWord_eq : ∀ d w,
    canonContextWord (encParam d) w = encCtx d ((decCtx d).decode w)
  canonMsgWord_eq : ∀ d w,
    canonMsgWord (encParam d) w = encMsg d ((decMsg d).decode w)
  canonTailWord_eq : ∀ d w,
    canonTailWord (encParam d) w = encTail d ((decTail d).decode w)
  addMsgWord_eq : ∀ d w₁ w₂,
    addMsgWord (encParam d) w₁ w₂ = encMsg d ((decMsg d).decode w₁ + (decMsg d).decode w₂)
  fWord_eq : ∀ d r, fWord (encParam d) r = encMsg d (F d r)
  gWord_eq : ∀ d r, gWord (encParam d) r = encTail d (G d r)
  encodeStateWord_eq : ∀ d nf ctx t,
    encodeStateWord (encParam d) nf ctx t =
      encMsg d (encodeState d ((decNf d).decode nf) ((decCtx d).decode ctx) t)
  refundEmbedWord_eq : ∀ d x,
    refundEmbedWord (encParam d) x = encMsg d (refundEmbed d x)

attribute [simp] WordActMQOps.canonNullifierWord_eq WordActMQOps.canonContextWord_eq
  WordActMQOps.canonMsgWord_eq WordActMQOps.canonTailWord_eq WordActMQOps.addMsgWord_eq
  WordActMQOps.fWord_eq WordActMQOps.gWord_eq WordActMQOps.encodeStateWord_eq
  WordActMQOps.refundEmbedWord_eq

namespace WordActMQOps

section DerivedOps

variable {Param : Type} {encParam : Param ↪ List Bool}
  {Nullifier Context Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
  {encNf : ∀ d, Nullifier d ↪ List Bool} {decNf : ∀ d, Decoder (encNf d)}
  {encCtx : ∀ d, Context d ↪ List Bool} {decCtx : ∀ d, Decoder (encCtx d)}
  {encMsg : ∀ d, Message d ↪ List Bool} {decMsg : ∀ d, Decoder (encMsg d)}
  {encTail : ∀ d, Tail d ↪ List Bool} {decTail : ∀ d, Decoder (encTail d)}
  {F : ∀ d, List Bool → Message d} {G : ∀ d, List Bool → Tail d}
  {encodeState : ∀ d, Nullifier d → Context d → ℕ → Message d}
  {refundEmbed : ∀ d, ℕ → Message d}
  (ops : WordActMQOps encParam decNf decCtx decMsg decTail F G encodeState refundEmbed)

/-- Word-level canonicalizer replacing each nullifier and context field in a conservation request
with its canonical encoded form via `canonNullifierWord` and `canonContextWord`. -/
def canonRequestWord (paramWord : List Bool)
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
  requestMap (ops.canonNullifierWord paramWord) (ops.canonContextWord paramWord) id req

private theorem canonRequestWord_eq (d : Param)
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    ops.canonRequestWord (encParam d) req =
      requestMap (encNf d) (encCtx d) id
        (requestMap (decNf d).decode (decCtx d).decode id req) := by
  cases req <;> simp [canonRequestWord, requestMap]

/-- `canonRequestWord` is idempotent at every encoded parameter `encParam d`. -/
theorem canonRequestWord_idempotent (d : Param)
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    ops.canonRequestWord (encParam d) (ops.canonRequestWord (encParam d) req) =
      ops.canonRequestWord (encParam d) req := by
  cases req <;> simp [canonRequestWord, requestMap, (decNf d).decode_enc, (decCtx d).decode_enc]

/-- Decoding a request after `canonRequestWord (encParam d)` gives the same typed request as
decoding the raw request directly. -/
@[simp] theorem requestMap_canonRequestWord (d : Param) {C : Type} (fC : List Bool → C)
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    requestMap (decNf d).decode (decCtx d).decode fC (ops.canonRequestWord (encParam d) req) =
      requestMap (decNf d).decode (decCtx d).decode fC req := by
  cases req <;> simp [canonRequestWord, requestMap, (decNf d).decode_enc, (decCtx d).decode_enc]

/-- Decoding the output note of a canonicalized request matches decoding the raw request's output
note. -/
@[simp] theorem noteMap_canonRequestWord_outputPayload (d : Param)
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    noteMap (decNf d).decode (decCtx d).decode
        (ops.canonRequestWord (encParam d) req).outputPayload.message =
      noteMap (decNf d).decode (decCtx d).decode req.outputPayload.message := by
  cases req <;>
    simp [canonRequestWord, requestMap, noteMap, Conservation.Request.outputPayload,
      (decNf d).decode_enc, (decCtx d).decode_enc]

/-- `canonRequestWord` preserves a request's output payload opening. -/
@[simp] theorem canonRequestWord_outputPayload_opening (paramWord : List Bool)
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    (ops.canonRequestWord paramWord req).outputPayload.opening = req.outputPayload.opening := by
  cases req <;> rfl

/-- On any request list whose elements are fixed by `canonRequestWord (encParam d)`, mapping
`Conservation.findNoteForgery` via `noteMap (decNf d).decode (decCtx d).decode` agrees with
`Conservation.findNoteForgery` on the decoded typed request list. -/
theorem findNoteForgery_map_of_canon (d : Param)
    [DecidableEq (Nullifier d)] [DecidableEq (Context d)]
    {C : Type} (fC : List Bool → C)
    {acc : List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool))}
    (hcanon : ∀ r ∈ acc, ops.canonRequestWord (encParam d) r = r) :
    (Conservation.findNoteForgery acc).map
        (fun tok => ⟨⟨noteMap (decNf d).decode (decCtx d).decode tok.payload.message,
          tok.payload.opening⟩, tok.signature⟩) =
      Conservation.findNoteForgery
        (acc.map (requestMap (decNf d).decode (decCtx d).decode fC)) := by
  have haccEq : acc = (acc.map (requestMap (decNf d).decode (decCtx d).decode id)).map
      (requestMap (encNf d) (encCtx d) id) := by
    calc acc = acc.map (ops.canonRequestWord (encParam d)) :=
          ((List.map_congr_left hcanon).trans (List.map_id acc)).symm
      _ = _ := by
          rw [List.map_map]
          exact List.map_congr_left fun r _ => ops.canonRequestWord_eq d r
  have hrepEq : acc.map (requestMap (decNf d).decode (decCtx d).decode fC) =
      (acc.map (requestMap (decNf d).decode (decCtx d).decode id)).map
        (requestMap id id fC) := by
    simp only [List.map_map, Function.comp_def, requestMap_comp]
    rfl
  conv_lhs => rw [haccEq]
  rw [hrepEq, findNoteForgery_map_requestMap _ _ _ (encNf d).injective (encCtx d).injective,
    findNoteForgery_map_requestMap id id _ Function.injective_id Function.injective_id,
    Option.map_map]
  have hid : ((fun tok : Token (Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool) =>
      ⟨⟨noteMap (decNf d).decode (decCtx d).decode tok.payload.message, tok.payload.opening⟩,
        tok.signature⟩) ∘
      fun tok : Token (Credit.Note (Nullifier d) (Context d)) (List Bool) (List Bool) =>
        ⟨⟨noteMap (encNf d) (encCtx d) tok.payload.message, tok.payload.opening⟩,
          tok.signature⟩) = id := by
    funext ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩
    simp [noteMap, (decNf d).decode_enc, (decCtx d).decode_enc]
  have hidR : (fun tok : Token (Credit.Note (Nullifier d) (Context d)) (List Bool) (List Bool) =>
      ⟨⟨noteMap id id tok.payload.message, tok.payload.opening⟩, tok.signature⟩) = id := by
    funext ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩
    rfl
  rw [hid, hidR]

/-- `canonRequestWord` is polynomial-time computable in `(paramWord, req)`. -/
theorem canonRequestWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool ×
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.canonRequestWord p.1 p.2)
      (encProd encBits Conservation.encWordRequest) Conservation.encWordRequest := by
  have _ := ops.canonNullifierWord_polyTime
  have _ := ops.canonContextWord_polyTime
  have hsymm : ComputableInPolyTime Conservation.requestEquiv.symm
      Conservation.encRequestSum Conservation.encWordRequest :=
    ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
      (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl
  have _ : ComputableInPolyTime
      (Conservation.Request.issue (Nullifier := List Bool) (Context := List Bool)
        (Opening := List Bool) (Commitment := List Bool) (Sig := List Bool))
      Conservation.encIssueRequest Conservation.encWordRequest :=
    hsymm.comp (ComputableInPolyTime.sumInl Conservation.encIssueRequest
      Conservation.encSpendRequest)
  have _ : ComputableInPolyTime
      (Conservation.Request.spend (Nullifier := List Bool) (Context := List Bool)
        (Opening := List Bool) (Commitment := List Bool) (Sig := List Bool))
      Conservation.encSpendRequest Conservation.encWordRequest :=
    hsymm.comp (ComputableInPolyTime.sumInr Conservation.encIssueRequest
      Conservation.encSpendRequest)
  exact Conservation.computableInPolyTime_requestElim
    (fun p i => ops.canonRequestWord p.1 (.issue i))
    (fun p s => ops.canonRequestWord p.1 (.spend s))
    (ComputableInPolyTime.snd _ _)
    (by realize_ppt [canonRequestWord, requestMap])
    (by realize_ppt [canonRequestWord, requestMap])
    fun p => by cases p.2 <;> rfl

/-- Word-level canonicalizer for `encProd (encMsg d) (encTail d)` commitments decoded via
`Decoder.pair (decMsg d) (decTail d)`. -/
private def canonCommitWord (paramWord cWord : List Bool) : List Bool :=
  let (wM, wT) := wordPairDecoder.decode cWord
  encWordPair (ops.canonMsgWord paramWord wM, ops.canonTailWord paramWord wT)

@[simp] private theorem canonCommitWord_eq (d : Param) (cWord : List Bool) :
    ops.canonCommitWord (encParam d) cWord =
      encProd (encMsg d) (encTail d) ((Decoder.pair (decMsg d) (decTail d)).decode cWord) := by
  dsimp only [canonCommitWord, wordPairDecoder, Decoder.pair, encWordPair]
  simp [Decoder.bits]

private theorem canonCommitWord_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => ops.canonCommitWord p.1 p.2)
      (encProd encBits encBits) encBits := by
  realize_ppt [canonCommitWord]

/-- Word-level realization of `ACTMQ.actCom`. -/
def comWord (paramWord nf ctx : List Bool) (credit : ℕ) (opening : List Bool) : List Bool :=
  encWordPair
    (ops.addMsgWord paramWord (ops.fWord paramWord opening)
      (ops.encodeStateWord paramWord nf ctx credit),
     ops.gWord paramWord opening)

@[simp] theorem comWord_eq (d : Param) (nf ctx : List Bool) (credit : ℕ) (opening : List Bool) :
    ops.comWord (encParam d) nf ctx credit opening =
      encProd (encMsg d) (encTail d)
        (actCom (F d) (G d) (encodeState d) ((decNf d).decode nf) ((decCtx d).decode ctx)
          credit opening) := by
  simp [comWord, actCom, encWordPair, (decMsg d).decode_enc]

theorem comWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × Conservation.ComInput =>
        ops.comWord p.1 p.2.nullifier p.2.context p.2.credit p.2.opening)
      (encProd encBits Conservation.encComInput) encBits := by
  realize_ppt [comWord]

/-- Word-level realization of `ACTMQ.actEmbed`. -/
def embedWord (paramWord : List Bool) (note : Credit.Note (List Bool) (List Bool)) : List Bool :=
  ops.addMsgWord paramWord
    (ops.encodeStateWord paramWord note.nullifier note.context note.credit)
    (ops.refundEmbedWord paramWord note.refund)

@[simp] theorem embedWord_eq (d : Param) (note : Credit.Note (List Bool) (List Bool)) :
    ops.embedWord (encParam d) note =
      encMsg d (actEmbed (encodeState d) (refundEmbed d)
        (noteMap (decNf d).decode (decCtx d).decode note)) := by
  simp [embedWord, actEmbed, noteMap, (decMsg d).decode_enc]

theorem embedWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × Credit.Note (List Bool) (List Bool) => ops.embedWord p.1 p.2)
      (encProd encBits Conservation.encCreditNote) encBits := by
  have henc : ComputableInPolyTime
      (fun p : List Bool × Credit.Note (List Bool) (List Bool) =>
        ops.encodeStateWord p.1 p.2.nullifier p.2.context p.2.credit)
      (encProd encBits Conservation.encCreditNote) encBits :=
    ops.encodeStateWord_polyTime.comp
      (g := fun p : List Bool × Credit.Note (List Bool) (List Bool) =>
        (p.1, Conservation.ComInput.mk p.2.nullifier p.2.context p.2.credit [])) (by realize_ppt)
  realize_ppt [embedWord]

/-- Word-level realization of `UOV.structuredTarget F G`. -/
def targetWord (paramWord mWord r : List Bool) : List Bool :=
  encWordPair
    (ops.addMsgWord paramWord (ops.fWord paramWord r) (ops.canonMsgWord paramWord mWord),
     ops.gWord paramWord r)

@[simp] theorem targetWord_eq (d : Param) (w r : List Bool) :
    ops.targetWord (encParam d) w r =
      encProd (encMsg d) (encTail d)
        (UOV.structuredTarget (F d) (G d) ((decMsg d).decode w) r) := by
  simp [targetWord, UOV.structuredTarget, encWordPair, (decMsg d).decode_enc]

theorem targetWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => ops.targetWord p.1 p.2.1 p.2.2)
      encWordTriple encBits := by
  realize_ppt [targetWord]

/-- Evaluating `ops.targetWord` on an embedded note is polynomial-time under `encTargetArgsOf`. -/
theorem noteTargetWord_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × Credit.Note (List Bool) (List Bool) × List Bool =>
        ops.targetWord p.2.1 (ops.embedWord p.2.1 p.2.2.1) p.2.2.2)
      (encTargetArgsOf Conservation.encCreditNote) encBits := by
  have := ops.targetWord_polyTime
  have := ops.embedWord_polyTime
  realize_ppt

/-- Word-level signing target for a conservation request's output note. -/
def requestTargetWord (paramWord : List Bool)
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    List Bool :=
  ops.targetWord paramWord
    (ops.embedWord paramWord req.outputPayload.message)
    req.outputPayload.opening

theorem requestTargetWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool ×
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.requestTargetWord p.1 p.2)
      (encProd encBits Conservation.encWordRequest) encBits := by
  have := Conservation.computableInPolyTime_requestOutputPayload
  have := ops.embedWord_polyTime
  have := ops.targetWord_polyTime
  realize_ppt [requestTargetWord]

/-- Decoding a raw request bit string via `Conservation.wordRequestDecoder` and computing its
output signing target via `requestTargetWord` is polynomial-time. -/
theorem decodedRequestTargetWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        ops.requestTargetWord p.1 (Conservation.wordRequestDecoder.decode p.2))
      (encProd encBits encBits) encBits := by
  have := ops.requestTargetWord_polyTime
  realize_ppt

/-- Word-level `Conservation.acceptLocal` check for VOLE-ACT-MQ over `WordActMQOps` and `S`. -/
private def actAcceptLocalWord (S : WordSignatureScheme) (paramWord spk : List Bool) :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → Bool
  | .issue req =>
      decide (ops.comWord paramWord req.nullifier req.ctx req.amount req.opening =
        ops.canonCommitWord paramWord req.commitment)
  | .spend req =>
      S.verify spk (ops.targetWord paramWord (ops.embedWord paramWord req.inputNote) req.oldOpening)
          req.signature &&
        decide (ops.comWord paramWord req.newNullifier req.ctx req.newCredit req.newOpening =
          ops.canonCommitWord paramWord req.changeCommitment) &&
        decide (req.oldCredit + req.oldRefund = req.newCredit + req.debit)

private theorem actAcceptLocalWord_eq (S : WordSignatureScheme) (n : ℕ) (d : Param)
    [DecidableEq (Message d)] [DecidableEq (Tail d)] (spk : List Bool)
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    ops.actAcceptLocalWord S (encParam d) spk req =
      Conservation.acceptLocal (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
        (targetScheme S (encProd (encMsg d) (encTail d)) n) spk
        (requestMap (decNf d).decode (decCtx d).decode (Decoder.pair (decMsg d) (decTail d)).decode
          req) := by
  cases req with
  | issue ir =>
    simp only [actAcceptLocalWord, Conservation.acceptLocal, requestMap]
    rw [ops.comWord_eq, ops.canonCommitWord_eq]
    simp only [(encProd (encMsg d) (encTail d)).injective.eq_iff]
  | spend sr =>
    simp only [actAcceptLocalWord, Conservation.acceptLocal, requestMap]
    rw [ops.comWord_eq, ops.canonCommitWord_eq, ops.embedWord_eq, ops.targetWord_eq,
      (decMsg d).decode_enc]
    simp only [targetScheme_verify, Conservation.SpendRequest.inputNote, noteMap,
      credit_target_actCom_actTag, (encProd (encMsg d) (encTail d)).injective.eq_iff]

end DerivedOps

end WordActMQOps

end

public section

namespace WordActMQOps

section AcceptRequest

variable {Param : Type} {encParam : Param ↪ List Bool}
  {Nullifier Context Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
  {encNf : ∀ d, Nullifier d ↪ List Bool} {decNf : ∀ d, Decoder (encNf d)}
  {encCtx : ∀ d, Context d ↪ List Bool} {decCtx : ∀ d, Decoder (encCtx d)}
  {encMsg : ∀ d, Message d ↪ List Bool} {decMsg : ∀ d, Decoder (encMsg d)}
  {encTail : ∀ d, Tail d ↪ List Bool} {decTail : ∀ d, Decoder (encTail d)}
  {F : ∀ d, List Bool → Message d} {G : ∀ d, List Bool → Tail d}
  {encodeState : ∀ d, Nullifier d → Context d → ℕ → Message d}
  {refundEmbed : ∀ d, ℕ → Message d}
  (ops : WordActMQOps encParam decNf decCtx decMsg decTail F G encodeState refundEmbed)

/-- Word-level `Conservation.acceptRequest` check for VOLE-ACT-MQ over `WordActMQOps` and `S`,
canonicalizing nullifier and context words before duplicate-nullifier lookup. -/
def actAcceptRequestWord (S : WordSignatureScheme) (paramWord spk : List Bool)
    (accepted : List (Conservation.Request (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool))) :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → Bool
  | .issue req => ops.actAcceptLocalWord S paramWord spk (.issue req)
  | .spend req =>
      ops.actAcceptLocalWord S paramWord spk (.spend req) &&
        !Conservation.hasSpentNullifier
          (accepted.map (ops.canonRequestWord paramWord))
          (ops.canonContextWord paramWord req.ctx)
          (ops.canonNullifierWord paramWord req.nullifier)

/-- `actAcceptRequestWord` at `encParam d` agrees with typed `Conservation.acceptRequest` on
requests mapped via `decNf d`, `decCtx d`, and `Decoder.pair (decMsg d) (decTail d)`. -/
theorem actAcceptRequestWord_eq (S : WordSignatureScheme) (n : ℕ) (d : Param)
    [DecidableEq (Nullifier d)] [DecidableEq (Context d)]
    [DecidableEq (Message d)] [DecidableEq (Tail d)] (spk : List Bool)
    (accepted : List (Conservation.Request (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool)))
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    ops.actAcceptRequestWord S (encParam d) spk accepted req =
      Conservation.acceptRequest (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
        (targetScheme S (encProd (encMsg d) (encTail d)) n) spk
        (accepted.map (requestMap (decNf d).decode (decCtx d).decode
          (Decoder.pair (decMsg d) (decTail d)).decode))
        (requestMap (decNf d).decode (decCtx d).decode
          (Decoder.pair (decMsg d) (decTail d)).decode req) := by
  cases req with
  | issue ir =>
    simpa [actAcceptRequestWord, Conservation.acceptRequest, requestMap] using
      ops.actAcceptLocalWord_eq S n d spk (.issue ir)
  | spend sr =>
    have hcanon : accepted.map (ops.canonRequestWord (encParam d)) =
        (accepted.map (requestMap (decNf d).decode (decCtx d).decode id)).map
          (requestMap (encNf d) (encCtx d) id) := by
      rw [List.map_map]
      exact List.map_congr_left fun r _ => ops.canonRequestWord_eq d r
    have htyped : accepted.map (requestMap (decNf d).decode (decCtx d).decode
          (Decoder.pair (decMsg d) (decTail d)).decode) =
        (accepted.map (requestMap (decNf d).decode (decCtx d).decode id)).map
          (requestMap id id (Decoder.pair (decMsg d) (decTail d)).decode) := by
      simp only [List.map_map, Function.comp_def, requestMap_comp]
      rfl
    have hspent : Conservation.hasSpentNullifier (accepted.map (ops.canonRequestWord (encParam d)))
          (ops.canonContextWord (encParam d) sr.ctx)
          (ops.canonNullifierWord (encParam d) sr.nullifier) =
        Conservation.hasSpentNullifier
          (accepted.map (requestMap (decNf d).decode (decCtx d).decode
            (Decoder.pair (decMsg d) (decTail d)).decode))
          ((decCtx d).decode sr.ctx) ((decNf d).decode sr.nullifier) := by
      rw [hcanon, htyped, ops.canonContextWord_eq, ops.canonNullifierWord_eq,
        hasSpentNullifier_map_requestMap _ _ _ (encNf d).injective (encCtx d).injective]
      exact (hasSpentNullifier_map_requestMap id id _ Function.injective_id Function.injective_id
        _ _ _).symm
    simp only [actAcceptRequestWord, Conservation.acceptRequest, requestMap,
      ops.actAcceptLocalWord_eq S n d spk (.spend sr), hspent]

/-- `actAcceptRequestWord` is polynomial-time computable in `(paramWord, spk, accepted, req)`. -/
theorem actAcceptRequestWord_polyTime (S : WordSignatureScheme) :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) ×
          List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.actAcceptRequestWord S p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encWordPair (encProd Conservation.encRequestLog Conservation.encWordRequest))
      encBool := by
  have := ops.canonCommitWord_polyTime
  have := ops.canonNullifierWord_polyTime
  have := ops.canonContextWord_polyTime
  have := ops.targetWord_polyTime
  have := ops.embedWord_polyTime
  have := Conservation.computableInPolyTime_hasSpentNullifier
  let ETy := (List Bool × List Bool) ×
    List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
  let encE := encProd encWordPair (encProd Conservation.encRequestLog Conservation.encWordRequest)
  have hcanonList : ComputableInPolyTime
      (fun q : ETy ×
          Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        q.1.2.1.map (ops.canonRequestWord q.1.1.1))
      (encProd encE Conservation.encSpendRequest) Conservation.encRequestLog :=
    ComputableInPolyTime.mapWith (encP := encBits) (encA := Conservation.encWordRequest)
      (encB := Conservation.encWordRequest) ops.canonRequestWord_polyTime
      (by realize_ppt) (by realize_ppt)
  -- Certify `comWord` on issue and spend request fields separately before applying `requestElim`.
  have hcomI : ComputableInPolyTime
      (fun q : ETy × Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.comWord q.1.1.1 q.2.nullifier q.2.ctx q.2.amount q.2.opening)
      (encProd encE Conservation.encIssueRequest) encBits :=
    ops.comWord_polyTime.comp
      (g := fun q : ETy ×
          Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) =>
        (q.1.1.1, Conservation.ComInput.mk q.2.nullifier q.2.ctx q.2.amount q.2.opening))
      (by realize_ppt)
  have hcomS : ComputableInPolyTime
      (fun q : ETy ×
          Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.comWord q.1.1.1 q.2.newNullifier q.2.ctx q.2.newCredit q.2.newOpening)
      (encProd encE Conservation.encSpendRequest) encBits :=
    ops.comWord_polyTime.comp
      (g := fun q : ETy ×
          Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        (q.1.1.1,
          Conservation.ComInput.mk q.2.newNullifier q.2.ctx q.2.newCredit q.2.newOpening))
      (by realize_ppt)
  exact Conservation.computableInPolyTime_requestElim
    (fun p i => ops.actAcceptLocalWord S p.1.1 p.1.2 (.issue i))
    (fun p s => ops.actAcceptLocalWord S p.1.1 p.1.2 (.spend s) &&
      !Conservation.hasSpentNullifier (p.2.1.map (ops.canonRequestWord p.1.1))
        (ops.canonContextWord p.1.1 s.ctx) (ops.canonNullifierWord p.1.1 s.nullifier))
    ((ComputableInPolyTime.snd _ _).snd')
    (by realize_ppt [actAcceptLocalWord])
    (by realize_ppt [actAcceptLocalWord, Conservation.SpendRequest.inputNote])
    fun p => by cases p.2.2 <;> rfl

end AcceptRequest

end WordActMQOps

end

end Cslib.Crypto.AnonymousToken.ACTMQ
