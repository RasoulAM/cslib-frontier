/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge
public import CslibFrontier.Crypto.Protocols.UC.WordInterface

/-!
# Certified Binary Party Ports for UC Zero-Knowledge Functionalities

Shared party-interface `WordPort` presentations for two-party zero-knowledge functionalities
(`fzkMembership` and `fzk`) over `ZKInput X W` and `ZKOutput X`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.zkInputPort`: per-party certified `WordPort` for
  `ZKInput X W → ZKOutput X`.
* `Cslib.Crypto.Protocols.UC.zkPartyPort`: `WordPort.party`-indexed certified two-party port for
  `Fin 2 × ZKInput X W → Option (ZKOutput X)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

variable {W X : Type} {encX : X ↪ List Bool} {encW : W ↪ List Bool}

/-- Per-party certified `WordPort` for `fzkMembership`, `fzk`, and `sigmaZKProtocol`:
* *Query*: `query ↦ []`, `prove x w ↦ true :: encProd encX encW (x, w)`.
* *Reply*: `verified x ↦ encX x`. -/
@[expose] def zkInputPort (decX : Decoder encX) (decW : Decoder encW) :
    WordPort (ZKInput X W) (ZKOutput X) :=
  let eqQ : ZKInput X W ≃ Option (X × W) :=
    ⟨fun | .query => none | .prove x w => some (x, w),
     fun | none => .query | some (x, w) => .prove x w,
     by rintro (_ | _) <;> rfl,
     by rintro (_ | ⟨_, _⟩) <;> rfl⟩
  let eqR : ZKOutput X ≃ X :=
    ⟨fun | .verified x => x, .verified, by rintro ⟨_⟩; rfl, fun _ => rfl⟩
  { query := eqQ.toEmbedding.trans (encSilentOption (encProd encX encW))
    queryDecoder := (Decoder.option (Decoder.pair decX decW)).mapEquiv eqQ
    reply := eqR.toEmbedding.trans encX
    replyDecoder := decX.mapEquiv eqR }

/-- Certified two-party `WordPort` for `fzkMembership`, `fzk`, and `sigmaZKProtocol`
(`Fin 2 × ZKInput X W → Option (ZKOutput X)`), built via `WordPort.party`.

Wire layout:
* *Query `(i, inp)`*: framed unary `encUnary i.val` (`0 ↦ []`, `1 ↦ [true]`), followed by unframed
  `query ↦ []` or `prove x w ↦ true :: encProd encX encW (x, w)`.
* *Reply `r`*: `none ↦ []`, `some (.verified x) ↦ true :: encX x`. -/
abbrev zkPartyPort (decX : Decoder encX) (decW : Decoder encW) :
    WordPort (Fin 2 × ZKInput X W) (Option (ZKOutput X)) :=
  WordPort.party (zkInputPort decX decW)

end Cslib.Crypto.Protocols.UC

end
