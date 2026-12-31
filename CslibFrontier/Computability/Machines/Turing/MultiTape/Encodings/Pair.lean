/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
public import Cslib.Computability.Encoding.Basic
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id
import Cslib.Computability.Machines.Turing.MultiTape.Encodings.Prod

/-!
# The framed encoding of pairs

`encProd enc₁ enc₂` encodes a pair as its framed first component (`Cslib.Encoding.delimit`)
followed by its second component. It has the capabilities of `Turing.MultiTapeTM.PairEncoding`.

Upstream's unfolding lemmas that `@[simps]` generates, such as `Cslib.Encoding.encProd_apply`, do
not rewrite in types. They are restated here and in the modules of the other encodings by `rfl`,
which does, and upstream's get low `simp` priority, so that the restatements apply first.

## Main definitions

* `Cslib.Encoding.encDelimited`: an encoding with every encoded value framed.
* `Cslib.Encoding.encProd`: the framed encoding of pairs.

## Main results

* `Turing.MultiTapeTM.length_le_encProd_left`, `Turing.MultiTapeTM.length_le_encProd_right`: each
  component's encoding length is bounded by the encoded pair length.
-/

attribute [simp low] Cslib.Encoding.encDelimited_apply Cslib.Encoding.encProd_apply

namespace Turing.MultiTapeTM

universe u v

variable {α : Type u} {β : Type v}

export Cslib.Encoding (encDelimited encProd length_encProd)

/-- Unfolding equation for `encDelimited`: frames `enc a` via `delimit`. -/
@[simp, nolint simpNF]
public lemma encDelimited_apply (enc : α ↪ List Bool) (a : α) :
    encDelimited enc a = delimit (enc a) := rfl

variable {enc₁ : α ↪ List Bool} {enc₂ : β ↪ List Bool}

-- Below the default priority: clients name it in `simp [encProd_apply]`, which would otherwise be
-- an unused argument.
/-- Unfolding equation for `encProd`: encodes a pair as `delimit (enc₁ p.1) ++ enc₂ p.2`. -/
@[simp 500, nolint simpNF]
public lemma encProd_apply (p : α × β) : encProd enc₁ enc₂ p = delimit (enc₁ p.1) ++ enc₂ p.2 :=
  rfl

/-- The encoded length of a pair is at least the encoded length of its first component. -/
public lemma length_le_encProd_left (enc₁ : α ↪ List Bool) (enc₂ : β ↪ List Bool) (p : α × β) :
    (enc₁ p.1).length ≤ (encProd enc₁ enc₂ p).length := by
  rw [length_encProd]; omega

/-- The encoded length of a pair is at least the encoded length of its second component. -/
public lemma length_le_encProd_right (enc₁ : α ↪ List Bool) (enc₂ : β ↪ List Bool) (p : α × β) :
    (enc₂ p.2).length ≤ (encProd enc₁ enc₂ p).length := by
  rw [length_encProd]; omega

/-- The framed pair encoding `encProd` supports linear projections and pairing. -/
public instance : PairEncoding enc₁ enc₂ (encProd enc₁ enc₂) where
  fst := ⟨⟨_, _, DegreeBounded.self.add_const 1, DegreeBounded.const 0,
    (computableInTimeAndSpace_id (enc := encProd enc₁ enc₂)).prod_fst⟩,
    DegreeBounded.self.mono (length_le_encProd_left enc₁ enc₂)⟩
  snd := ⟨⟨_, _, DegreeBounded.self.add_const 1, DegreeBounded.const 0,
    (computableInTimeAndSpace_id (enc := encProd enc₁ enc₂)).prod_snd⟩,
    DegreeBounded.self.mono (length_le_encProd_right enc₁ enc₂)⟩
  pairOn := fun {_ _ _ _ _ _} hf hg =>
    -- CSLib uses 5 * t + 4 steps and 6 * s work space for equal input bounds.
    ⟨6, (hf.prod_mk hg).mono (fun _ => by omega) (fun _ => by omega)⟩

end Turing.MultiTapeTM
