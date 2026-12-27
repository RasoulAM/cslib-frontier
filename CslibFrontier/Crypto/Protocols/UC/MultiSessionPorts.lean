/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.MultiSession
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Sum

/-!
# Binary word port for homogeneous `MultiNetQ`

Defines the canonical computable untagged binary word port `WordPort.multiNet` for homogeneous
`m`-session composed networks `MultiNetQ m NetQ SubQ` and untagged replies `NetR ⊕ SubR`, for every
fixed arity `m : ℕ` (including `m = 0`, where the `.sub` summand is empty and every word's tail is
decoded as `.outer`, and `0 < m`, where `.sub` queries pair unary `WordPort.finDecoder m` with the
subroutine query decoder).

This module stays at the port layer (depending only on `MultiSession` and `WordInterface`) so
protocol port modules can reuse `WordPort.multiNet` without pulling in strict-PPT composition.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiNetQEquiv`: sum equivalence
  `MultiNetQ m NetQ SubQ ≃ NetQ ⊕ (Fin m × SubQ)`.
* `Cslib.Crypto.Protocols.UC.WordPort.multiNet`: computable total `WordPort` for
  `(MultiNetQ m NetQ SubQ, NetR ⊕ SubR)` for every `m : ℕ` (including `m = 0`).

## Main results

* `Cslib.Crypto.Protocols.UC.WordPort.multiNet_decode`: explicit decoding equation for
  `WordPort.multiNet`.

These are original library constructions for this library's static-corruption, pull-based word-port
UC model; `m` is a fixed constant, not a function of the security parameter.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-- Sum equivalence separating outer queries from session-indexed subroutine queries in
`MultiNetQ m NetQ SubQ`. -/
@[expose] def multiNetQEquiv (m : ℕ) (NetQ SubQ : Type) :
    MultiNetQ m NetQ SubQ ≃ NetQ ⊕ (Fin m × SubQ) where
  toFun
    | .outer q => .inl q
    | .sub j q => .inr (j, q)
  invFun
    | .inl q => .outer q
    | .inr (j, q) => .sub j q
  left_inv
    | .outer _ => rfl
    | .sub _ _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr (_, _) => rfl

/-- Total computable word port for the untagged homogeneous composed network
`(MultiNetQ m NetQ SubQ, NetR ⊕ SubR)`. When `0 < m`, `.sub` queries pair unary
`WordPort.finDecoder m` with `subNet.queryDecoder`; when `m = 0`, the `.sub` summand is empty and
every word's tail is decoded as an `.outer` query. -/
@[expose] def WordPort.multiNet (m : ℕ) {NetQ NetR SubQ SubR : Type}
    (net : WordPort NetQ NetR) (subNet : WordPort SubQ SubR) :
    WordPort (MultiNetQ m NetQ SubQ) (NetR ⊕ SubR) :=
  let dPayload : Decoder (encSum net.query (encProd (encFinEnum (Fin m)) subNet.query)) :=
    if hm : 0 < m then
      letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
      net.queryDecoder.sum ((WordPort.finDecoder m).pair subNet.queryDecoder)
    else
      { decode := fun w => .inl (net.queryDecoder.decode w.tail)
        decode_enc := fun
          | .inl q => by simp [net.queryDecoder.decode_enc]
          | .inr ⟨j, _⟩ => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) hm
        computable := by
          obtain ⟨_, _, hA⟩ := net.queryDecoder.computable
          exact ⟨_, _, (ComputableInDegree.inl _ _).comp
            (hA.comp Turing.MultiTapeTM.Internal.DecoderWords.tail_degree)⟩ }
  { query := _
    queryDecoder := dPayload.mapEquiv (multiNetQEquiv m NetQ SubQ)
    reply := _
    replyDecoder := net.replyDecoder.sum subNet.replyDecoder }

/-- Explicit decoding equation for `WordPort.multiNet`, splitting on the leading tag bit and
whether `0 < m`. -/
theorem WordPort.multiNet_decode (m : ℕ) {NetQ NetR SubQ SubR : Type}
    (net : WordPort NetQ NetR) (subNet : WordPort SubQ SubR) (w : List Bool) :
    (WordPort.multiNet m net subNet).queryDecoder.decode w =
      if w.headD false then
        if hm : 0 < m then
          let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
          .sub ((WordPort.finDecoder m).decode (undelimit w.tail))
            (subNet.queryDecoder.decode (dropDelimited w.tail))
        else .outer (net.queryDecoder.decode w.tail)
      else .outer (net.queryDecoder.decode w.tail) := by
  rcases w with _ | ⟨_ | _, _⟩ <;> by_cases hm : 0 < m <;>
    simp [WordPort.multiNet, Decoder.mapEquiv, Decoder.map, Decoder.sum, Decoder.pair,
      multiNetQEquiv, hm]

end Cslib.Crypto.Protocols.UC

end
