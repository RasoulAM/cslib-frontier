/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.WordInterface

/-!
# Decoding a fixed finite word interface

The interface certifies normalization on all words. A change of finite encoding then gives
`WordInterface.computable_fixedDecodeQuery` for finite request types,
`WordInterface.computable_fixedDecodeReply` for each query whose reply type is finite, and
`WordPort.computable_partyIndex_of_finite` for extracting the `Fin n` party index from any
`WordPort (Fin n × In) R` with finite `In`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.WordInterface

open Turing.MultiTapeTM

variable {A T K : Type} {input : A ↪ List Bool} {keys : K ↪ List Bool} {output : T ↪ List Bool}

/-- Decode using a certified normalizer and a finite change of encoding. -/
private theorem computable_fixedDecode [Finite T] {canonical : T → K}
    {decode : A → T} {normalize : A → K} (hc : Function.Injective canonical)
    (hn : ComputableInPolyTime normalize input keys)
    (hround : ∀ x, canonical (decode x) = normalize x) :
    ComputableInPolyTime decode input output := by
  let enc := (⟨canonical, hc⟩ : T ↪ K).trans keys
  have hd : ComputableInPolyTime decode input enc :=
    hn.of_enc_eq fun x => congrArg keys (hround x)
  exact (ComputableInPolyTime.of_finite (encIn := enc) (encOut := output) id).comp hd

/-- For fixed finite request types, an interface's request normalization certifies its total
decoder. -/
theorem computable_fixedDecodeQuery {ι : Type} {S : ι → Type} [Finite ι]
    (W : WordInterface S) :
    ComputableInPolyTime (fun x : W.Channel × List Bool => W.decodeQuery x.1 x.2)
      (encProd (encFinite W.Channel) encBits) (encFinite ι) := by
  refine computable_fixedDecode (canonical := fun q => (W.channel q, W.request q)) ?_
    ((ComputableInPolyTime.fst _ _).prod W.computable_requestNormalize) ?_
  · intro q q' h
    have hh := congrArg (fun p : W.Channel × List Bool => W.decodeQuery p.1 p.2) h
    simpa only [W.decodeQuery_request] using hh
  · intro x
    exact Prod.ext (W.request_decodeQuery x.1 x.2).1 (W.request_decodeQuery x.1 x.2).2

/-- For a fixed finite reply type, an interface's reply normalization certifies its total
decoder. -/
theorem computable_fixedDecodeReply {ι : Type} {S : ι → Type}
    (W : WordInterface S) (q : ι) [Finite (S q)] :
    ComputableInPolyTime (W.decodeReply q) encBits (encFinite (S q)) :=
  computable_fixedDecode (canonical := W.reply q) (W.reply q).injective
    (W.computable_replyNormalize.comp
      ((ComputableInPolyTime.const (W.channel q)).prod ComputableInPolyTime.id'))
    (W.reply_decodeReply q)

end Cslib.Crypto.Protocols.UC.WordInterface

namespace Cslib.Crypto.Protocols.UC.WordPort

open Turing.MultiTapeTM

/-- For a fixed party count `n` and finite input type `In`, any `WordPort (Fin n × In) R` exposes
its decoded party index `Fin n` in polynomial time (not restricted to `WordPort.party`, and not
uniform in `n` or the cardinality of `In`). -/
theorem computable_partyIndex_of_finite {n : ℕ} {In R : Type} [Finite In]
    (port : WordPort (Fin n × In) R) :
    ComputableInPolyTime (fun w => (port.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)) :=
  (ComputableInPolyTime.of_finite (encIn := port.query) (encOut := encFinite (Fin n))
    Prod.fst).comp port.queryDecoder.computableInPolyTime

end Cslib.Crypto.Protocols.UC.WordPort
