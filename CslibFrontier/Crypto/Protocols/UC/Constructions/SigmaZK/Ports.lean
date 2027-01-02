/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge.Ports
import CslibFrontier.Tactic.EncLen

/-!
# Certified Binary Word Ports for UC Sigma Zero-Knowledge

Port module constructing total, polynomial-time-decodable `WordPort` presentations and length lemmas
for the party, backdoor, commitment-hybrid, and routed network interfaces of `sigmaZKProtocol` and
`fzkMembership` in this library's static-corruption, two-party, single-session, pull-based word
model (#8377, #5293; no equivalence with polynomial-time ITM UC [Canetti2020] is claimed).

Each payload inductive (`ZKInput`, `ZKOutput`, `ZKBackdoor`, `SigmaZKNetQ`, `SigmaZKNetR`) is
mapped bijectively onto nested `Bool`, `Option`, `Sum`, and `Prod` representations via an explicit
`Equiv`, deriving its injective encoder and total polynomial-time decoder via `Decoder.mapEquiv`
from caller-supplied total `Decoder`s on `X`, `W`, `T`, `E`, and `Z`. The polymorphic `fcomVal`
word ports (`valComInputPort`, `valComPartyPort`, `valComBackPort`, `valComNetPort`) and their
reply-length lemmas come from `CslibFrontier/Crypto/Protocols/UC/Functionality/Commitment.lean`.

Every sub-port uses `WordPort.party` and `WordPort.sum`, so `sigmaZKRealNetPort` matches the
nested sum layout of `Computational.outerNetPort` definitionally and `zkPartyPort` exposes the
decoded party index in polynomial time via `WordPort.computable_partyIndex`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigmaZKNetQ.equivSum`: bijective payload representation for the
  outer Sigma-protocol channel queries.
* `Cslib.Crypto.Protocols.UC.zkBackPort`, `Cslib.Crypto.Protocols.UC.zkIdealNetPort`: certified
  backdoor and routed ideal network word ports for `fzkMembership` (re-exporting `zkInputPort` and
  `zkPartyPort` from `CslibFrontier/Crypto/Protocols/UC/Functionality/ZeroKnowledge/Ports.lean`).
* `Cslib.Crypto.Protocols.UC.sigmaZKNetPort`, `Cslib.Crypto.Protocols.UC.sigmaZKRawNetPort`,
  `Cslib.Crypto.Protocols.UC.sigmaZKRealNetPort`: certified outer, unrouted hybrid, and
  corruption-routed real network word ports for `sigmaZKProtocol`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

section Equivs

variable {X T E Z : Type}

/-! ### Payload equivalence -/

/-- Bijective payload representation of `SigmaZKNetQ X T Z` as `Option Bool ⊕ ((X × T) ⊕ Z)`:
`initChallenge ↦ .inl none`, `readCommit ↦ .inl (some false)`, `readResp ↦ .inl (some true)`,
`deliverCommit x t ↦ .inr (.inl (x, t))`, `deliverResp z ↦ .inr (.inr z)`. -/
@[expose] def SigmaZKNetQ.equivSum : SigmaZKNetQ X T Z ≃ Option Bool ⊕ ((X × T) ⊕ Z) where
  toFun
    | .initChallenge => .inl none
    | .readCommit => .inl (some false)
    | .readResp => .inl (some true)
    | .deliverCommit x t => .inr (.inl (x, t))
    | .deliverResp z => .inr (.inr z)
  invFun
    | .inl none => .initChallenge
    | .inl (some false) => .readCommit
    | .inl (some true) => .readResp
    | .inr (.inl (x, t)) => .deliverCommit x t
    | .inr (.inr z) => .deliverResp z
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro ((_ | (_ | _)) | (⟨_, _⟩ | _)) <;> rfl

end Equivs

section Ports

variable {W X T E Z : Type}
  {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
  {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}

/-! ### Certified binary word ports -/

/-- Certified backdoor `WordPort` for `fzkMembership` (`ZKBackdoor X → Option X`).

Wire layout:
* *Query*: `query ↦ [false, false]`, `deliver ↦ [false, true]`,
  `corruptProve x ↦ true :: encX x`.
* *Reply*: `none ↦ []`, `some x ↦ true :: encX x`. -/
@[expose] def zkBackPort (decX : Decoder encX) : WordPort (ZKBackdoor X) (Option X) :=
  let eqQ : ZKBackdoor X ≃ Bool ⊕ X :=
    ⟨fun | .query => .inl false | .deliver => .inl true | .corruptProve x => .inr x,
     fun | .inl false => .query | .inl true => .deliver | .inr x => .corruptProve x,
     by rintro (_ | _ | _) <;> rfl,
     by rintro ((_ | _) | _) <;> rfl⟩
  { query := eqQ.toEmbedding.trans (encSum encBool encX)
    queryDecoder := (Decoder.sum Decoder.bool decX).mapEquiv eqQ
    reply := encSilentOption encX
    replyDecoder := Decoder.option decX }

/-- Certified routed ideal network `WordPort` for `fzkMembership` behind static two-party
corruption routing: `WordPort.sum (zkPartyPort decX decW) (zkBackPort decX)` (`false :: ...` for
routed party queries, `true :: ...` for backdoor queries). -/
abbrev zkIdealNetPort (decX : Decoder encX) (decW : Decoder encW) :
    WordPort (RoutedNetQ 2 (ZKInput X W) (ZKBackdoor X))
      (RoutedNetR (ZKOutput X) (Option X)) :=
  WordPort.sum (zkPartyPort decX decW) (zkBackPort decX)

/-- Certified outer network `WordPort` for `sigmaZKHybrid`
(`SigmaZKNetQ X T Z → SigmaZKNetR X T Z`).

Wire layout:
* *Query*: `initChallenge ↦ [false]`, `readCommit ↦ [false, true, false]`,
  `readResp ↦ [false, true, true]`, `deliverCommit x t ↦ true :: false :: encProd encX encT (x, t)`,
  `deliverResp z ↦ true :: true :: encZ z`.
* *Reply*: `ack ↦ []`, `commitMsg m ↦ true :: false :: encSilentOption (encProd encX encT) m`,
  `respMsg m ↦ true :: true :: encSilentOption encZ m`. -/
@[expose] def sigmaZKNetPort (decX : Decoder encX) (decT : Decoder encT) (decZ : Decoder encZ) :
    WordPort (SigmaZKNetQ X T Z) (SigmaZKNetR X T Z) :=
  let eqR : SigmaZKNetR X T Z ≃ Option (Option (X × T) ⊕ Option Z) :=
    ⟨fun | .ack => none | .commitMsg m => some (.inl m) | .respMsg m => some (.inr m),
     fun | none => .ack | some (.inl m) => .commitMsg m | some (.inr m) => .respMsg m,
     by rintro (_ | _ | _) <;> rfl,
     by rintro (_ | (_ | _)) <;> rfl⟩
  { query := SigmaZKNetQ.equivSum.toEmbedding.trans
      (encSum (encSilentOption encBool) (encSum (encProd encX encT) encZ))
    queryDecoder :=
      (Decoder.sum (Decoder.option Decoder.bool)
        (Decoder.sum (Decoder.pair decX decT) decZ)).mapEquiv SigmaZKNetQ.equivSum
    reply := eqR.toEmbedding.trans
      (encSilentOption (encSum (encSilentOption (encProd encX encT)) (encSilentOption encZ)))
    replyDecoder :=
      (Decoder.option (Decoder.sum (Decoder.option (Decoder.pair decX decT))
        (Decoder.option decZ))).mapEquiv eqR }

/-- Certified unrouted hybrid network `WordPort` for `sigmaZKProtocol`
(`SigmaZKFullNetQ X T E Z → SigmaZKFullNetR X T E Z`): left branch (`false :: ...`) carries
`sigmaZKNetPort` and right branch (`true :: ...`) carries `valComNetPort`. -/
abbrev sigmaZKRawNetPort (decX : Decoder encX) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) :
    WordPort (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) :=
  WordPort.sum (sigmaZKNetPort decX decT decZ) (valComNetPort decE)

/-- Certified corruption-routed real network `WordPort` for `sigmaZKProtocol` in this library's
static-corruption, two-party, pull-based word model (#8377, #5293; not ITM UC [Canetti2020]).
Matches `Computational.outerNetPort (zkPartyPort decX decW) (sigmaZKNetPort decX decT decZ)
(valComPartyPort decE) (valComBackPort decE)` definitionally. -/
abbrev sigmaZKRealNetPort (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) :
    WordPort (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)) :=
  WordPort.sum (zkPartyPort decX decW) (sigmaZKRawNetPort decX decT decE decZ)

/-! ### Encoding-length lemmas -/

/-- Exact length of an encoded `sigmaZKNetPort` reply. -/
@[simp] theorem length_sigmaZKNetPort_reply (decX : Decoder encX) (decT : Decoder encT)
    (decZ : Decoder encZ) (r : SigmaZKNetR X T Z) :
    ((sigmaZKNetPort decX decT decZ).reply r).length = match r with
      | .ack => 0
      | .commitMsg none => 2
      | .commitMsg (some (x, t)) => 2 * (encX x).length + (encT t).length + 4
      | .respMsg none => 2
      | .respMsg (some z) => (encZ z).length + 3 := by
  rcases r with (_ | ⟨x, t⟩) | (_ | z) | _ <;> simp [sigmaZKNetPort]
  omega

/-- An encoded statement inside an ideal backdoor reply is no longer than the full
`zkIdealNetPort` reply word. -/
theorem length_encX_le_zkIdealNetPort_reply (decX : Decoder encX) (decW : Decoder encW) (x : X) :
    (encX x).length ≤ ((zkIdealNetPort decX decW).reply (.inr (some x))).length := by
  simp [zkIdealNetPort, zkBackPort, WordPort.sum]; omega

/-- The encoded statement inside a `deliverCommit x t` query is no longer than the full
`sigmaZKRealNetPort` query word. -/
theorem length_encX_le_sigmaZKRealNetPort_deliverCommit (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) (x : X) (t : T) :
    (encX x).length ≤
      ((sigmaZKRealNetPort decX decW decT decE decZ).query
        (.inr (.inl (.deliverCommit x t)))).length := by
  enc_len [sigmaZKRealNetPort, sigmaZKRawNetPort, sigmaZKNetPort, WordPort.sum,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, SigmaZKNetQ.equivSum, Equiv.coe_fn_mk]

/-- The encoded commitment inside a `deliverCommit x t` query is no longer than the full
`sigmaZKRealNetPort` query word. -/
theorem length_encT_le_sigmaZKRealNetPort_deliverCommit (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) (x : X) (t : T) :
    (encT t).length ≤
      ((sigmaZKRealNetPort decX decW decT decE decZ).query
        (.inr (.inl (.deliverCommit x t)))).length := by
  enc_len [sigmaZKRealNetPort, sigmaZKRawNetPort, sigmaZKNetPort, WordPort.sum,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, SigmaZKNetQ.equivSum, Equiv.coe_fn_mk]

/-- The encoded committed value inside a routed `fcomVal` `commit e` query is no longer than the
full `sigmaZKRealNetPort` query word. -/
theorem length_encE_le_sigmaZKRealNetPort_commit (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) (i : Fin 2) (e : E) :
    (encE e).length ≤
      ((sigmaZKRealNetPort decX decW decT decE decZ).query
        (.inr (.inr (.inl (i, .commit e))))).length := by
  enc_len [sigmaZKRealNetPort, sigmaZKRawNetPort, valComNetPort, valComPartyPort,
    valComInputPort, WordPort.sum, WordPort.party, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, ValComInput.equivSum, Equiv.coe_fn_mk]

end Ports

end Cslib.Crypto.Protocols.UC

end
